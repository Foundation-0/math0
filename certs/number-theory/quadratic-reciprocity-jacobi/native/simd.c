#include "engine.h"

#include <immintrin.h>

/* Instantiate the same arithmetic for four and eight independent 64-bit
   lanes. Masks differ in representation. Only 32 x 32 -> 64 multiplies
   are needed, so the eight-lane path requires AVX-512F alone. */
#define JOIN_RAW(x, y) x##y
#define JOIN(x, y) JOIN_RAW(x, y)

#define LANES 4
#define TARGET __attribute__((target("avx2")))
#define FN(name) JOIN(name, _avx2)
#define OP(name) JOIN(_mm256_, name)
#define VEC __m256i
#define MASK __m256i
#define WORD _mm256_set1_epi64x
#define EQ _mm256_cmpeq_epi64
#define NEG(x) _mm256_cmpgt_epi64(ZERO(), (x))
#define KEEP(mask, x) _mm256_and_si256((mask), (x))
#define SELECT(mask, yes, no) _mm256_blendv_epi8((no), (yes), (mask))
#define AND _mm256_and_si256
#define XOR _mm256_xor_si256
#include "lanes.inc"

#define LANES 8
#define TARGET __attribute__((target("avx512f")))
#define FN(name) JOIN(name, _avx512)
#define OP(name) JOIN(_mm512_, name)
#define VEC __m512i
#define MASK __mmask8
#define WORD _mm512_set1_epi64
#define EQ _mm512_cmpeq_epi64_mask
#define NEG(x) _mm512_cmplt_epi64_mask((x), ZERO())
#define KEEP(mask, x) _mm512_maskz_mov_epi64((mask), (x))
#define SELECT(mask, yes, no) _mm512_mask_blend_epi64((mask), (no), (yes))
#define AND _mm512_and_si512
#define XOR _mm512_xor_si512
#include "lanes.inc"
