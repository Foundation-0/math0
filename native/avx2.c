#include <immintrin.h>
#include "kernels.h"

#define KERNEL avx2
enum { LANES = 4 };
typedef __m256i vec;

#define vadd _mm256_add_epi64
#define vsub _mm256_sub_epi64
#define vor _mm256_or_si256
#define vmul32 _mm256_mul_epu32
#define upper(x) _mm256_srli_epi64((x), 32)
#define lower(x) _mm256_and_si256((x), _mm256_set1_epi64x(UINT32_MAX))
#define shift_up(x) _mm256_slli_epi64((x), 32)
#define vzero _mm256_setzero_si256

static inline vec load(const uint64_t *src)
{
    return _mm256_loadu_si256((const __m256i_u *)src);
}

static inline void store(uint64_t *dst, vec x)
{
    _mm256_storeu_si256((__m256i_u *)dst, x);
}

static inline int fits32(vec x)
{
    return _mm256_testz_si256(upper(x), upper(x));
}

static inline vec apply_borrow(vec high, vec x, vec y)
{
    /* Flipping the sign bit makes signed comparison order unsigned words.
       The true comparison mask is -1, so addition subtracts the borrow. */
    const vec bias = _mm256_set1_epi64x(INT64_MIN);
    const vec mask = _mm256_cmpgt_epi64(_mm256_xor_si256(y, bias),
                                        _mm256_xor_si256(x, bias));
    return vadd(high, mask);
}

#include "simd.h"
