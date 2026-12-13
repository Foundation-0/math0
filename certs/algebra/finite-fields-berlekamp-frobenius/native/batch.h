/* Instantiated by kernels.c for each word type. All loads and stores use
   memcpy so the input arrays need no special alignment or aliasing rules. */
#define WIDTH (sizeof(U32) / sizeof(uint32_t))

/* Bit i encodes the coefficient of x^i. Reducing after each shift keeps
   the multiplicand below 2^n. A negative unsigned bit gives a lane mask. */
#define BINARY(name, lane, vec)                                                \
static TARGET void FN(name)(const Field *f, size_t count, const lane *a,        \
                            const lane *b, lane *out)                          \
{                                                                              \
    for (size_t i = 0; i < count; i += sizeof(vec) / sizeof(lane)) {           \
        vec x, y, z = {0};                                                     \
        memcpy(&x, a + i, sizeof x);                                           \
        memcpy(&y, b + i, sizeof y);                                           \
        for (uint32_t k = 0; k < f->n; ++k) {                                  \
            z ^= x & (-(y & (lane)1));                                         \
            x = (x << 1) ^ ((-(x >> (f->n - 1))) & (lane)f->code);             \
            y >>= 1;                                                           \
        }                                                                      \
        memcpy(out + i, &z, sizeof z);                                         \
    }                                                                          \
}
BINARY(binary32, uint32_t, U32)
BINARY(binary64, uint64_t, U64)
#undef BINARY

/* x <= 32 * 6^2 and p <= 7. Rounding 2^16/p up perturbs x/p by
   less than 1/p, so its floor is unchanged even at residue p-1. */
static TARGET U32 FN(residue)(U32 x, uint32_t p, uint32_t reciprocal)
{
    return x - ((x * reciprocal) >> 16) * p;
}

static TARGET void FN(matvec)(uint32_t p, uint32_t d, const Matrix *a,
                              const Vectors *v, Vectors *out)
{
    const uint32_t reciprocal = (65535u + p) / p;
    for (size_t base = 0; base < LANES; base += WIDTH) {
        for (uint32_t i = 0; i < d; ++i) {
            U32 sum = {0};
            for (uint32_t j = 0; j < d; ++j) {
                U32 entry;
                memcpy(&entry, &v->c[j][base], sizeof entry);
                sum += entry * a->c[i][j];
            }
            sum = FN(residue)(sum, p, reciprocal);
            memcpy(&out->c[i][base], &sum, sizeof sum);
        }
    }
}

/* Dense convolution followed by descending monic division. A coefficient
   sees at most n product terms and n-1 corrections before its reduction. */
static TARGET void FN(multiply)(const Field *f, uint32_t reciprocal,
                                U32 *out, const U32 *a, const U32 *b)
{
    U32 t[2 * DEG - 1] = {0};
    const uint32_t n = f->n, p = f->p;
    for (uint32_t i = 0; i < n; ++i)
        for (uint32_t j = 0; j < n; ++j)
            t[i + j] += a[i] * b[j];
    for (uint32_t k = 2 * n - 1; k-- > n;) {
        U32 lead = FN(residue)(t[k], p, reciprocal);
        for (uint32_t j = 0; j < n; ++j)
            t[k - n + j] += lead * (p - f->coeff[j]);
    }
    for (uint32_t i = 0; i < n; ++i)
        out[i] = FN(residue)(t[i], p, reciprocal);
}

static TARGET void FN(conjugates)(const Field *f, const Elements *input,
                                  Elements *trace, Elements *norm)
{
    const uint32_t n = f->n, p = f->p, reciprocal = (65535u + p) / p;
    for (size_t base = 0; base < LANES; base += WIDTH) {
        U32 x[DEG], tr[DEG] = {0}, prod[DEG] = {0};
        prod[0] += 1u;
        for (uint32_t i = 0; i < n; ++i)
            memcpy(&x[i], &input->c[i][base], sizeof(U32));
        for (uint32_t k = 0; k < n; ++k) {
            for (uint32_t i = 0; i < n; ++i)
                tr[i] += x[i];
            FN(multiply)(f, reciprocal, prod, prod, x);
            if (k + 1 < n) {
                U32 old[DEG];
                memcpy(old, x, n * sizeof(U32));
                for (uint32_t e = 1; e < p; ++e)
                    FN(multiply)(f, reciprocal, x, x, old);
            }
        }
        for (uint32_t i = 0; i < n; ++i) {
            tr[i] = FN(residue)(tr[i], p, reciprocal);
            memcpy(&trace->c[i][base], &tr[i], sizeof(U32));
            memcpy(&norm->c[i][base], &prod[i], sizeof(U32));
        }
    }
}

static const Engine FN(engine) = {
    LABEL, FN(binary32), FN(binary64), FN(conjugates), FN(matvec)
};
#undef LABEL
#undef TARGET
#undef U32
#undef U64
#undef WIDTH
#undef FN
