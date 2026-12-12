/* Instantiate this file for four or eight signed 64-bit lanes. */
#if WIDTH == 4
#define TARGET __attribute__((target("avx2")))
#define CROSS cross_avx2
#define POLES poles_avx2
#define V __m256i
#define MASK __m256i
#define LOAD(x) _mm256_loadu_si256((const __m256i_u *)&(x)[i])
#define STORE(x, y) _mm256_storeu_si256((__m256i_u *)&(x)[i], (y))
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#define POS(x) _mm256_cmpgt_epi64((x), _mm256_setzero_si256())
#define ZERO(x) _mm256_cmpeq_epi64((x), _mm256_setzero_si256())
#define BIT(mask, bit) _mm256_and_si256((mask), _mm256_set1_epi64x(bit))
#else
#define TARGET __attribute__((target("avx512f")))
#define CROSS cross_avx512
#define POLES poles_avx512
#define V __m512i
#define MASK __mmask8
#define LOAD(x) _mm512_loadu_si512(&(x)[i])
#define STORE(x, y) _mm512_storeu_si512(&(x)[i], (y))
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#define POS(x) _mm512_cmpgt_epi64_mask((x), _mm512_setzero_si512())
#define ZERO(x) _mm512_cmpeq_epi64_mask((x), _mm512_setzero_si512())
#define BIT(mask, bit) _mm512_maskz_set1_epi64((mask), (bit))
#endif

TARGET static void CROSS(const Grid *g, Residuals *out, size_t n)
{
    size_t i = 0;
    for (; i + WIDTH <= n; i += WIDTH) {
        const V x = LOAD(g->x), q = LOAD(g->q);
        const V a = SUB(x, MUL(q, LOAD(g->a)));
        const V b = SUB(x, MUL(q, LOAD(g->b)));
        const V c = SUB(x, MUL(q, LOAD(g->c)));
        const V bc = MUL(b, c), abc = MUL(a, bc);
        const V q2 = MUL(q, q);
        const V num = ADD(MUL(LOAD(g->n1), x), MUL(LOAD(g->n0), q));
        const V lead = MUL(ADD(x, MUL(q, LOAD(g->d2))), x);
        const V den = ADD(MUL(ADD(lead, MUL(q2, LOAD(g->d1))), x),
                          MUL(MUL(q2, q), LOAD(g->d0)));
        const V pair = ADD(MUL(LOAD(g->rb), c), MUL(LOAD(g->rc), b));
        const V sum = ADD(MUL(LOAD(g->ra), bc), MUL(a, pair));
        const V rhs = MUL(MUL(q, LOAD(g->scale)), num);
        const V vg = ADD(MUL(LOAD(g->v), x), MUL(LOAD(g->w), q));
        STORE(out->partial, SUB(MUL(sum, den), MUL(rhs, abc)));
        STORE(out->product, SUB(MUL(MUL(LOAD(g->u), vg), den), MUL(num, abc)));
    }
    cross_range(g, out, i, n);
}

TARGET static void POLES(const Quartics *h, Decisions *out, size_t n)
{
    size_t i = 0;
    for (; i + WIDTH <= n; i += WIDTH) {
        const V b = LOAD(h->b), c = LOAD(h->c), d = LOAD(h->d), e = LOAD(h->e);
        const V delta2 = SUB(MUL(b, c), d);
        const V delta3 = SUB(MUL(d, delta2), MUL(MUL(b, b), e));
        const MASK leading = POS(b) & POS(delta2);
        const MASK stable = leading & POS(delta3) & POS(e);
        const MASK admissible = stable | (ZERO(e) & leading & POS(d));
        STORE(out->delta2, delta2);
        STORE(out->delta3, delta3);
        STORE(out->flags, ADD(BIT(stable, BIBO), BIT(admissible, FVT)));
    }
    poles_range(h, out, i, n);
}

#undef TARGET
#undef CROSS
#undef POLES
#undef V
#undef MASK
#undef LOAD
#undef STORE
#undef ADD
#undef SUB
#undef MUL
#undef POS
#undef ZERO
#undef BIT
