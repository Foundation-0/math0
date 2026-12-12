/* The two instruction sets have 32x32 -> 64 multiplication. In the low
   64 bits of a product, only the low limbs and two cross terms matter.
   This identity holds modulo 2^64 for signed operands as well. */
static inline TARGET V FN(mul)(V a, V b)
{
    V lo = OP(mul_epu32)(a, b);
    V cross = OP(add_epi64)(OP(mul_epu32)(OP(srli_epi64)(a, 32), b),
                            OP(mul_epu32)(a, OP(srli_epi64)(b, 32)));
    return OP(add_epi64)(lo, OP(slli_epi64)(cross, 32));
}

static inline TARGET void FN(add_row)(size_t b, const int64_t *restrict src,
                                       int64_t *restrict dst)
{
    size_t k = 0;
    for (; k + LANES <= b; k += LANES)
        STORE(dst + k, OP(add_epi64)(LOAD(dst + k), LOAD(src + k)));
    for (; k < b; k++)
        dst[k] += src[k];
}

static TARGET void FN(apply)(const struct graph *g, bool csr, bool lazy, size_t b,
                             const int64_t *restrict x, int64_t *restrict out)
{
#if LANES == 4
    V degree = OP(set1_epi64x)((int64_t)g->d);
#else
    V degree = OP(set1_epi64)((int64_t)g->d);
#endif
    for (size_t i = 0; i < g->n; i++) {
        int64_t *row = out + i*b;
        if (lazy) {
            size_t k = 0;
            for (; k + LANES <= b; k += LANES)
                STORE(row + k, FN(mul)(degree, LOAD(x + i*b + k)));
            for (; k < b; k++)
                row[k] = (int64_t)g->d * x[i*b + k];
        } else {
            memset(row, 0, b * sizeof(*row));
        }

        if (csr) {
            for (size_t p = g->off[i]; p < g->off[i+1]; p++)
                FN(add_row)(b, x + g->col[p]*b, row);
        } else {
            for (size_t j = 0; j < g->n; j++)
                if (g->adj[i*g->n + j])
                    FN(add_row)(b, x + j*b, row);
        }
    }
}

static TARGET void FN(moments)(size_t n, size_t b, const int64_t *restrict x,
                               const int64_t *restrict ax, int64_t *restrict q,
                               int64_t *restrict r)
{
    memset(q, 0, b * sizeof(*q));
    memset(r, 0, b * sizeof(*r));
    for (size_t i = 0; i < n; i++) {
        size_t k = 0;
        for (; k + LANES <= b; k += LANES) {
            V v = LOAD(x + i*b + k);
            V w = LOAD(ax + i*b + k);
            STORE(q + k, OP(add_epi64)(LOAD(q + k), FN(mul)(v, w)));
            STORE(r + k, OP(add_epi64)(LOAD(r + k), FN(mul)(w, w)));
        }
        for (; k < b; k++) {
            size_t u = i*b + k;
            q[k] += x[u] * ax[u];
            r[k] += ax[u] * ax[u];
        }
    }
}

static TARGET void FN(cuts)(size_t n, size_t b, const int64_t *restrict s,
                            const int64_t *restrict at, int64_t *restrict out)
{
    memset(out, 0, b*b * sizeof(*out));
    for (size_t a = 0; a < b; a++)
        for (size_t i = 0; i < n; i++)
            if (s[i*b + a])
                FN(add_row)(b, at + i*b, out + a*b);
}

static const struct engine FN(engine) = {
#if LANES == 4
    "avx2",
#else
    "avx512f",
#endif
    FN(apply), FN(moments), FN(cuts)
};

#undef TARGET
#undef FN
#undef OP
#undef V
#undef LANES
#undef LOAD
#undef STORE
