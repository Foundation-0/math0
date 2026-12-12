#include <immintrin.h>
#include "kernels.h"

#define KERNEL avx512
enum { LANES = 8 };
typedef __m512i vec;

#define vadd _mm512_add_epi64
#define vsub _mm512_sub_epi64
#define vor _mm512_or_si512
#define vmul32 _mm512_mul_epu32
#define upper(x) _mm512_srli_epi64((x), 32)
#define lower(x) _mm512_and_si512((x), _mm512_set1_epi64(UINT32_MAX))
#define shift_up(x) _mm512_slli_epi64((x), 32)
#define vzero _mm512_setzero_si512
#define load _mm512_loadu_si512
#define store _mm512_storeu_si512

static inline int fits32(vec x)
{
    return _mm512_test_epi64_mask(upper(x), upper(x)) == 0;
}

static inline vec apply_borrow(vec high, vec x, vec y)
{
    const __mmask8 mask = _mm512_cmplt_epu64_mask(x, y);
    return _mm512_mask_sub_epi64(high, mask, high, _mm512_set1_epi64(1));
}

#include "simd.h"
