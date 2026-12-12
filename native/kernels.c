#include "engine.h"

#define TARGET
#define DOT scalar_dot
#define EVALUATE scalar_evaluate
#define WORD int64_t
#define WIDTH 1
#define BROADCAST(x) (x)
#define LOAD(p) (*(p))
#define STORE(p, v) (*(p) = (v))
#define ADD(a, b) ((a) + (b))
#define MUL(a, b) ((a) * (b))
#include "kernels.inc"

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

/* Low 64 bits of (lo(a) + 2^32 hi(a)) (lo(b) + 2^32 hi(b)).
   This works for signed inputs by reduction modulo 2^64. The verified
   range makes the signed interpretation exact, including negative values.
   Both paths use just 32-by-32 widening multiplies. */
static inline __attribute__((target("avx2")))
__m256i product4(__m256i a, __m256i b)
{
    __m256i ab = _mm256_mul_epu32(a, b);
    __m256i u = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), b);
    __m256i v = _mm256_mul_epu32(a, _mm256_srli_epi64(b, 32));
    return _mm256_add_epi64(ab, _mm256_slli_epi64(_mm256_add_epi64(u, v), 32));
}

#define TARGET __attribute__((target("avx2")))
#define DOT avx2_dot
#define EVALUATE avx2_evaluate
#define WORD __m256i
#define WIDTH 4
#define BROADCAST _mm256_set1_epi64x
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p, v) _mm256_storeu_si256((__m256i_u *)(p), (v))
#define ADD _mm256_add_epi64
#define MUL product4
#include "kernels.inc"

static inline __attribute__((target("avx512f")))
__m512i product8(__m512i a, __m512i b)
{
    __m512i ab = _mm512_mul_epu32(a, b);
    __m512i u = _mm512_mul_epu32(_mm512_srli_epi64(a, 32), b);
    __m512i v = _mm512_mul_epu32(a, _mm512_srli_epi64(b, 32));
    return _mm512_add_epi64(ab, _mm512_slli_epi64(_mm512_add_epi64(u, v), 32));
}

#define TARGET __attribute__((target("avx512f")))
#define DOT avx512f_dot
#define EVALUATE avx512f_evaluate
#define WORD __m512i
#define WIDTH 8
#define BROADCAST _mm512_set1_epi64
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define ADD _mm512_add_epi64
#define MUL product8
#include "kernels.inc"
#endif

int available(struct engine engines[3])
{
    int n = 0;
    engines[n++] = (struct engine){"scalar", scalar_dot, scalar_evaluate};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = (struct engine){"AVX2", avx2_dot, avx2_evaluate};
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = (struct engine){"AVX-512F", avx512f_dot, avx512f_evaluate};
#endif
    return n;
}
