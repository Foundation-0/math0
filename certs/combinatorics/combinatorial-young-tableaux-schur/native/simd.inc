/* WIDE selects AVX-512F masks or AVX2 full-width truth values. Keep the
   intrinsic sets separate so the 512-bit path needs no extra subsets. */
#if WIDE
#define TARGET __attribute__((target("avx512f")))
#define V __m512i
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, x) _mm512_storeu_si512(p, x)
#define MASK64 __mmask8
#define SET64 _mm512_set1_epi64
#define GT64 _mm512_cmpgt_epi64_mask
#define GE64 _mm512_cmpge_epi64_mask
#define EQ64 _mm512_cmpeq_epi64_mask
#define SELECT64(m, x, y) _mm512_mask_blend_epi64(m, y, x)
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL32 _mm512_mul_epu32
#define HIGH(x) _mm512_srli_epi64(x, 32)
#define RAISE(x) _mm512_slli_epi64(x, 32)
#define SHL64 _mm512_sllv_epi64
#define MASK32 __mmask16
#define SET32 _mm512_set1_epi32
#define GT32 _mm512_cmpgt_epi32_mask
#define GE32 _mm512_cmpge_epi32_mask
#define EQ32 _mm512_cmpeq_epi32_mask
#define SELECT32(m, x, y) _mm512_mask_blend_epi32(m, y, x)
#define SUB32 _mm512_sub_epi32
#define SHL32 _mm512_sllv_epi32
#define DOMINANCE dominance512
#define HOOKS hooks512
#define TABLE32 tableau32_512
#define TABLE64 tableau64_512
#define ENGINE avx512f
#define NAME "AVX-512F"
#else
#define TARGET __attribute__((target("avx2")))
#define V __m256i
#define LOAD(p) _mm256_loadu_si256((const void *)(p))
#define STORE(p, x) _mm256_storeu_si256((void *)(p), x)
#define MASK64 V
#define SET64 _mm256_set1_epi64x
#define GT64 _mm256_cmpgt_epi64
#define GE64(x, y) (~GT64(y, x))
#define EQ64 _mm256_cmpeq_epi64
#define SELECT64(m, x, y) _mm256_blendv_epi8(y, x, m)
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL32 _mm256_mul_epu32
#define HIGH(x) _mm256_srli_epi64(x, 32)
#define RAISE(x) _mm256_slli_epi64(x, 32)
#define SHL64 _mm256_sllv_epi64
#define MASK32 V
#define SET32 _mm256_set1_epi32
#define GT32 _mm256_cmpgt_epi32
#define GE32(x, y) (~GT32(y, x))
#define EQ32 _mm256_cmpeq_epi32
#define SELECT32(m, x, y) _mm256_blendv_epi8(y, x, m)
#define SUB32 _mm256_sub_epi32
#define SHL32 _mm256_sllv_epi32
#define DOMINANCE dominance256
#define HOOKS hooks256
#define TABLE32 tableau32_256
#define TABLE64 tableau64_256
#define ENGINE avx2
#define NAME "AVX2"
#endif

static TARGET void DOMINANCE(size_t count, int side, const int64_t *a,
                             const int64_t *b, int64_t *out)
{
    const size_t lanes = sizeof(V) / sizeof(*out);
    const V zero = SET64(0);
    size_t k = 0;
    for (; count - k >= lanes; k += lanes) {
        V x = zero, y = zero, last_a = SET64(INT64_MAX), last_b = last_a;
        MASK64 ok = EQ64(zero, zero);
        for (int i = 0; i < side; ++i) {
            V u = LOAD(a + i * count + k), v = LOAD(b + i * count + k);
            ok &= GE64(last_a, u) & GE64(last_b, v);
            ok &= GE64(u, zero) & GE64(v, zero);
            last_a = u;
            last_b = v;
            /* Intrinsics add modulo 2^64. The first overflow on nonnegative
               summands sets the sign bit, permanently rejecting that lane. */
            x = ADD(x, u);
            y = ADD(y, v);
            ok &= GE64(x, y) & GE64(y, zero);
        }
        ok &= EQ64(x, y) & GT64(x, zero);
        STORE(out + k, SELECT64(ok, SET64(1), zero));
    }
    for (; k < count; ++k)
        out[k] = dominates(count, side, a + k, b + k);
}

static TARGET void HOOKS(size_t count, int side, const int64_t *rows,
                         const int64_t *cols, const int64_t *claim, int64_t *out)
{
    if (side < 1 || side > MAX_CELLS) {
        memset(out, 0, count * sizeof(*out));
        return;
    }
    const size_t lanes = sizeof(V) / sizeof(*out);
    const V zero = SET64(0), one = SET64(1), limit = SET64(side);
    size_t k = 0;
    for (; count - k >= lanes; k += lanes) {
        V total = zero, product = one;
        MASK64 ok = EQ64(zero, zero);
        for (int i = 0; i < side; ++i) {
            V row = LOAD(rows + i * count + k);
            V col = LOAD(cols + i * count + k);
            ok &= GE64(row, zero) & GE64(limit, row);
            ok &= GE64(col, zero) & GE64(limit, col);
            total = ADD(total, row);
        }
        ok &= GT64(total, zero) & GE64(SET64(MAX_CELLS), total);
        for (int i = 0; i < side; ++i) {
            V row = LOAD(rows + i * count + k);
            V arm = SUB(row, SET64(i + 1));
            for (int j = 0; j < side; ++j) {
                V col = LOAD(cols + j * count + k);
                MASK64 occupied = GT64(row, SET64(j));
                /* Equality of both incidence diagrams implies both lists
                   are nonincreasing and conjugate within the square. */
                ok &= ~(occupied ^ GT64(col, SET64(i)));
                V hook = ADD(arm, SUB(col, SET64(j)));
                V factor = SELECT64(occupied, hook, one);
                /* Exact 64 x 32 via two 32 x 32 products. Valid factors
                   are at most 20 and their full product is at most 20!.
                   Arithmetic on rejected lanes is modular and discarded. */
                product = ADD(MUL32(product, factor),
                              RAISE(MUL32(HIGH(product), factor)));
            }
        }
        ok &= EQ64(product, LOAD(claim + k));
        STORE(out + k, SELECT64(ok, product, zero));
    }
    for (; k < count; ++k)
        out[k] = checked_product(count, side, rows + k, cols + k, claim[k]);
}

#define TABLE TABLE32
#define LABEL int32_t
#define SCALAR valid32
#define MASK MASK32
#define SET SET32
#define GT GT32
#define GE GE32
#define EQ EQ32
#define SHL SHL32
#define MINUS SUB32
#define SELECT SELECT32
#include "simd_tableau.inc"

#define TABLE TABLE64
#define LABEL int64_t
#define SCALAR valid64
#define MASK MASK64
#define SET SET64
#define GT GT64
#define GE GE64
#define EQ EQ64
#define SHL SHL64
#define MINUS SUB
#define SELECT SELECT64
#include "simd_tableau.inc"

static const struct engine ENGINE = { NAME, DOMINANCE, HOOKS, TABLE32, TABLE64 };

#undef TARGET
#undef V
#undef LOAD
#undef STORE
#undef MASK64
#undef SET64
#undef GT64
#undef GE64
#undef EQ64
#undef SELECT64
#undef ADD
#undef SUB
#undef MUL32
#undef HIGH
#undef RAISE
#undef SHL64
#undef MASK32
#undef SET32
#undef GT32
#undef GE32
#undef EQ32
#undef SELECT32
#undef SUB32
#undef SHL32
#undef DOMINANCE
#undef HOOKS
#undef TABLE32
#undef TABLE64
#undef ENGINE
#undef NAME
