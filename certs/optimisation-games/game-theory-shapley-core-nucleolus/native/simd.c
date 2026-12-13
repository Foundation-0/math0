#include "engine.h"

#ifdef HAVE_TARGETS
#include <immintrin.h>

/* Signed 32 x 32 -> 64 widening products. The reader bounds every factor
   (including a marginal difference) to fit a signed 32-bit word. */
#define TARGET __attribute__((target("avx2")))
#define NAME avx2
#define WIDTH 4
#define V __m256i
#define MASK __m256i
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p, v) _mm256_storeu_si256((__m256i_u *)(p), (v))
#define SPLAT _mm256_set1_epi64x
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#define GT _mm256_cmpgt_epi64
#define EQ _mm256_cmpeq_epi64
#define ALL _mm256_and_si256
#define NOT(m) _mm256_xor_si256((m), SPLAT(-1))
#define BIT(m) _mm256_and_si256((m), SPLAT(1))
#include "lanes.inc"

#define TARGET __attribute__((target("avx512f")))
#define NAME avx512f
#define WIDTH 8
#define V __m512i
#define MASK __mmask8
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define SPLAT _mm512_set1_epi64
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#define GT _mm512_cmpgt_epi64_mask
#define EQ _mm512_cmpeq_epi64_mask
#define ALL(a, b) ((a) & (b))
#define NOT(m) ((MASK)~(m))
#define BIT(m) _mm512_maskz_set1_epi64((m), 1)
#include "lanes.inc"
#endif
