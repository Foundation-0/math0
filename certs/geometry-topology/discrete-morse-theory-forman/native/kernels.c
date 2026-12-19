/* Compile this translation unit once for each instruction set. */
#include "kernels.h"

#if WIDTH == 1
typedef uint32_t Word;
#define LOAD(p) (*(p))
#define STORE(p, x) (*(p) = (x))
#define SPLAT(x) ((uint32_t)(x))
#define ADD(a, b) ((a) + (b))
#define SUB(a, b) ((a) - (b))
#define MUL(a, b) ((a) * (b))
#define AND(a, b) ((a) & (b))
#define OR(a, b) ((a) | (b))
#define XOR(a, b) ((a) ^ (b))
#define EQ(a, b) ((a) == (b) ? UINT32_MAX : 0u)
#elif WIDTH == 8
#include <immintrin.h>
typedef __m256i Word;
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p, x) _mm256_storeu_si256((__m256i_u *)(p), (x))
#define SPLAT(x) _mm256_set1_epi32(x)
#define ADD _mm256_add_epi32
#define SUB _mm256_sub_epi32
#define MUL _mm256_mullo_epi32
#define AND _mm256_and_si256
#define OR _mm256_or_si256
#define XOR _mm256_xor_si256
#define EQ _mm256_cmpeq_epi32
#elif WIDTH == 16
#include <immintrin.h>
typedef __m512i Word;
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define SPLAT(x) _mm512_set1_epi32(x)
#define ADD _mm512_add_epi32
#define SUB _mm512_sub_epi32
#define MUL _mm512_mullo_epi32
#define AND _mm512_and_si512
#define OR _mm512_or_si512
#define XOR _mm512_xor_si512
#define EQ(a, b) _mm512_maskz_set1_epi32(_mm512_cmpeq_epi32_mask((a), (b)), -1)
#else
#error "Unsupported lane count"
#endif

#define INPUT(c) LOAD(&in->column[c][i])

#if WIDTH > 1
#define TAIL(k) do { if (i < n) scalar.run[k](in, out, i, n); } while (0)
#else
#define TAIL(k) ((void)0)
#endif

/* Columns 0..3 and 4..7 are corresponding incidence coefficients,
 * encoded as unsigned residues of -1, 0 or 1. A simplex has at most
 * four facets here, so the signed result is in [-4,4]. Residue zero
 * is equivalent to integer zero. */
static void square(const Batch *in, uint32_t *out, size_t i, size_t n)
{
    for (; i + WIDTH <= n; i += WIDTH) {
        Word sum = SPLAT(0);
        for (unsigned j = 0; j < TERMS; ++j)
            sum = ADD(sum, MUL(INPUT(j), INPUT(j + TERMS)));
        STORE(out + i, sum);
    }
    TAIL(SQUARE);
}

/* Column j counts pairs on the incident Hasse edge obtained by
 * toggling vertex j. Each input count is at most two. */
static void star(const Batch *in, uint32_t *out, size_t i, size_t n)
{
    for (; i + WIDTH <= n; i += WIDTH) {
        Word degree = SPLAT(0);
        for (unsigned j = 0; j < VERTICES; ++j)
            degree = ADD(degree, INPUT(j));
        Word ok = OR(EQ(degree, SPLAT(0)), EQ(degree, SPLAT(1)));
        STORE(out + i, ok);
    }
    TAIL(STAR);
}

/* Non-empty proper face, differing by precisely one vertex. */
static inline Word facet(Word lo, Word hi)
{
    Word extra = XOR(lo, hi);
    Word one_bit = AND(extra, SUB(extra, SPLAT(1)));
    Word proper = OR(EQ(lo, SPLAT(0)), EQ(extra, SPLAT(0)));
    Word subset = EQ(AND(lo, hi), lo);
    return AND(AND(subset, EQ(one_bit, SPLAT(0))), EQ(proper, SPLAT(0)));
}

/* Columns are the vertex masks of x, b, y, the stored partner of x,
 * and a membership indicator for b. The output is a full-word mask. */
static void step(const Batch *in, uint32_t *out, size_t i, size_t n)
{
    for (; i + WIDTH <= n; i += WIDTH) {
        Word x = INPUT(0), b = INPUT(1), y = INPUT(2);
        Word matched = EQ(INPUT(3), b);
        Word present = EQ(INPUT(4), SPLAT(1));
        Word distinct = EQ(EQ(x, y), SPLAT(0));
        Word both = AND(facet(x, b), facet(y, b));
        STORE(out + i, AND(AND(matched, present), AND(distinct, both)));
    }
    TAIL(STEP);
}

#define STRINGIFY_EXPANDED(x) #x
#define STRINGIFY(x) STRINGIFY_EXPANDED(x)
const Backend NAME = { STRINGIFY(NAME), { square, star, step } };
