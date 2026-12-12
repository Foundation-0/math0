/* Each vector path uses only the advertised ISA. The scalar kernel also
 * serves as a fallback on non-x86 hosts. */
static void scalar_update(int64_t d, int64_t *last, int64_t *count)
{
    if (d != 0) {
        *count += (*last < 0) != (d < 0);
        *last = d;
    }
}

#define TARGET
#define V int64_t
#define FN(name) scalar_##name
#define LANES 1
#define load(x) (*(x))
#define store(x, y) (*(x) = (y))
#define broadcast(x) ((int64_t)(x))
#define add(x, y) ((x) + (y))
#define sub(x, y) ((x) - (y))
#define mul(x, y) ((x) * (y))
#define narrow mul
#define update scalar_update
#include "kernel.h"

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define SIMD 1

/* Compute the low 64 product bits as lo*lo + 2^32 (lo*hi + hi*lo).
 * The mathematical result is always in int64_t range. For products
 * whose inputs each fit a signed 32-bit word, narrow uses a single
 * widening multiplication. This applies to the Green terms, small
 * factors of the minor recurrence, and spherical steps through m=5.
 * The largest derivative input to an odd-factor multiplication is
 * bounded by 8*8*5*R4 = 774635520. The final W products and both
 * products involving prior minors always use full multiplication. */
#define TARGET __attribute__((target("avx2")))
#define V __m256i
#define FN(name) avx2_##name
#define LANES 4
#define load(x) _mm256_loadu_si256((const __m256i_u *)(x))
#define store(x, y) _mm256_storeu_si256((__m256i_u *)(x), (y))
#define broadcast _mm256_set1_epi64x
#define add _mm256_add_epi64
#define sub _mm256_sub_epi64
#define mul avx2_mul
#define narrow _mm256_mul_epi32
#define update avx2_update
static TARGET inline V mul(V a, V b)
{
    V ab = _mm256_mul_epu32(a, b);
    V hi = add(_mm256_mul_epu32(a, _mm256_srli_epi64(b, 32)),
               _mm256_mul_epu32(b, _mm256_srli_epi64(a, 32)));
    return add(ab, _mm256_slli_epi64(hi, 32));
}
static TARGET inline void update(V d, V *last, V *count)
{
    V skip = _mm256_cmpeq_epi64(d, _mm256_setzero_si256());
    V diff = _mm256_cmpgt_epi64(_mm256_setzero_si256(), _mm256_xor_si256(d, *last));
    *count = sub(*count, _mm256_andnot_si256(skip, diff));
    *last = _mm256_blendv_epi8(d, *last, skip);
}
#include "kernel.h"

#define TARGET __attribute__((target("avx512f")))
#define V __m512i
#define FN(name) avx512_##name
#define LANES 8
#define load _mm512_loadu_si512
#define store _mm512_storeu_si512
#define broadcast _mm512_set1_epi64
#define add _mm512_add_epi64
#define sub _mm512_sub_epi64
#define mul avx512_mul
#define narrow _mm512_mul_epi32
#define update avx512_update
static TARGET inline V mul(V a, V b)
{
    V ab = _mm512_mul_epu32(a, b);
    V hi = add(_mm512_mul_epu32(a, _mm512_srli_epi64(b, 32)),
               _mm512_mul_epu32(b, _mm512_srli_epi64(a, 32)));
    return add(ab, _mm512_slli_epi64(hi, 32));
}
static TARGET inline void update(V d, V *last, V *count)
{
    V zero = _mm512_setzero_si512();
    __mmask8 valid = _mm512_cmpneq_epi64_mask(d, zero);
    __mmask8 diff = _mm512_cmplt_epi64_mask(_mm512_xor_si512(d, *last), zero);
    *count = _mm512_mask_add_epi64(*count, valid & diff, *count, broadcast(1));
    *last = _mm512_mask_mov_epi64(*last, valid, d);
}
#include "kernel.h"
#else
#define SIMD 0
#endif
