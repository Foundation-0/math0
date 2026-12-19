#include "kernel.h"

static void scalar(const Product *p)
{
    size_t w = p->w;
    for (size_t i = 0; i < p->m; ++i)
        for (size_t j = 0; j < p->n; ++j)
            for (size_t t = 0; t < w; ++t) {
                int64_t sum = 0;
                for (size_t h = 0; h < p->k; ++h)
                    sum += p->a[(i*p->k + h)*w + t] * p->b[(h*p->n + j)*w + t];
                p->out[(i*p->n + j)*w + t] = sum;
            }
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))

/* Each lane is a pair of unsigned base-2^32 digits. Modulo 2^64, only
   the low product and the low halves of the two cross products survive.
   The preflight bound makes these bits the exact signed product. */
AVX2 static inline __m256i wide4(__m256i a, __m256i b)
{
    __m256i x = _mm256_mul_epu32(a, _mm256_srli_epi64(b, 32));
    __m256i y = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), b);
    return _mm256_add_epi64(_mm256_mul_epu32(a, b),
                            _mm256_slli_epi64(_mm256_add_epi64(x, y), 32));
}

AVX512F static inline __m512i wide8(__m512i a, __m512i b)
{
    __m512i x = _mm512_mul_epu32(a, _mm512_srli_epi64(b, 32));
    __m512i y = _mm512_mul_epu32(_mm512_srli_epi64(a, 32), b);
    return _mm512_add_epi64(_mm512_mul_epu32(a, b),
                            _mm512_slli_epi64(_mm512_add_epi64(x, y), 32));
}

AVX2 static void avx2(const Product *p)
{
    size_t w = p->w;
    for (size_t i = 0; i < p->m; ++i)
        for (size_t j = 0; j < p->n; ++j)
            for (size_t t = 0; t < w; t += 4) {
                __m256i sum = _mm256_setzero_si256();
                for (size_t h = 0; h < p->k; ++h) {
                    __m256i a = _mm256_loadu_si256((const __m256i *)(p->a + (i*p->k + h)*w + t));
                    __m256i b = _mm256_loadu_si256((const __m256i *)(p->b + (h*p->n + j)*w + t));
                    __m256i ab = p->narrow ? _mm256_mul_epi32(a, b) : wide4(a, b);
                    sum = _mm256_add_epi64(sum, ab);
                }
                _mm256_storeu_si256((__m256i *)(p->out + (i*p->n + j)*w + t), sum);
            }
}

AVX512F static void avx512f(const Product *p)
{
    size_t w = p->w;
    for (size_t i = 0; i < p->m; ++i)
        for (size_t j = 0; j < p->n; ++j)
            for (size_t t = 0; t < w; t += 8) {
                __m512i sum = _mm512_setzero_si512();
                for (size_t h = 0; h < p->k; ++h) {
                    __m512i a = _mm512_loadu_si512(p->a + (i*p->k + h)*w + t);
                    __m512i b = _mm512_loadu_si512(p->b + (h*p->n + j)*w + t);
                    __m512i ab = p->narrow ? _mm512_mul_epi32(a, b) : wide8(a, b);
                    sum = _mm512_add_epi64(sum, ab);
                }
                _mm512_storeu_si512(p->out + (i*p->n + j)*w + t, sum);
            }
}
#endif

size_t engines(Engine available[3])
{
    size_t n = 0;
    available[n++] = (Engine){"scalar", scalar};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        available[n++] = (Engine){"avx2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        available[n++] = (Engine){"avx512f", avx512f};
#endif
    return n;
}
