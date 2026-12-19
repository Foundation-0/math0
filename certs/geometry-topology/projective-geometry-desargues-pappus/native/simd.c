#include "geometry.h"

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define FN(id) avx2_##id
#define TARGET __attribute__((target("avx2")))
#define V __m256i
#define OP(id) _mm256_##id
#define LOAD(p) _mm256_loadu_si256((const __m256i *)(p))
#define STORE(p, v) _mm256_storeu_si256((__m256i *)(p), v)
#define ZERO_MASK(v) _mm256_cmpeq_epi64(v, _mm256_setzero_si256())
#define IF_ZERO(t, a, b) _mm256_blendv_epi8(b, a, ZERO_MASK(t))
#include "packed.h"

#define FN(id) avx512_##id
#define TARGET __attribute__((target("avx512f")))
#define V __m512i
#define OP(id) _mm512_##id
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, v) _mm512_storeu_si512(p, v)
#define IS_ZERO(v) _mm512_cmpeq_epi64_mask(v, _mm512_setzero_si512())
#define ZERO_MASK(v) _mm512_maskz_set1_epi64(IS_ZERO(v), -1)
#define IF_ZERO(t, a, b) _mm512_mask_blend_epi64(IS_ZERO(t), b, a)
#include "packed.h"
#undef IS_ZERO
#endif

size_t available(Engine engines[3])
{
    size_t n = 0;
    engines[n++] = (Engine){"scalar", scalar};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = (Engine){"AVX2", avx2_run};
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = (Engine){"AVX-512F", avx512_run};
#endif
    return n;
}
