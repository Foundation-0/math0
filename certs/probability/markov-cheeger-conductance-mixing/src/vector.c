#include "walk.h"
#include <immintrin.h>

#define ISA "avx2"
#define FUNCTION avx2
#define LANES 8
#define Vec __m256i
#define Mask __m256i
#define SET _mm256_set1_epi32
#define ADD _mm256_add_epi32
#define SUB _mm256_sub_epi32
#define MUL _mm256_mullo_epi32
#define ABS _mm256_abs_epi32
#define SHIFT _mm256_srlv_epi32
#define AND _mm256_and_si256
#define VALID(n) _mm256_cmpgt_epi32(SET((n) < 8 ? (int)(n) : 8), _mm256_setr_epi32(0,1,2,3,4,5,6,7))
#define LOAD _mm256_maskload_epi32
#define STORE _mm256_maskstore_epi32
#include "vector.inc"

#undef ISA
#undef FUNCTION
#undef LANES
#undef Vec
#undef Mask
#undef SET
#undef ADD
#undef SUB
#undef MUL
#undef ABS
#undef SHIFT
#undef AND
#undef VALID
#undef LOAD
#undef STORE

#define ISA "avx512f"
#define FUNCTION avx512f
#define LANES 16
#define Vec __m512i
#define Mask __mmask16
#define SET _mm512_set1_epi32
#define ADD _mm512_add_epi32
#define SUB _mm512_sub_epi32
#define MUL _mm512_mullo_epi32
#define ABS _mm512_abs_epi32
#define SHIFT _mm512_srlv_epi32
#define AND _mm512_and_si512
#define VALID(n) ((Mask)((n) >= LANES ? 0xffffu : (1u << (n)) - 1u))
#define LOAD(p, m) _mm512_maskz_loadu_epi32(m, p)
#define STORE _mm512_mask_storeu_epi32
#include "vector.inc"
