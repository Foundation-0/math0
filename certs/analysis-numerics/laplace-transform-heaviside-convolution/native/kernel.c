#include "kernel.h"

/*
 * The generator bounds every multiply operand, including corruptions.
 * |x| <= 64, 1 <= q <= 13, |a,b,c| <= 7 and |u,v,w| <= 9.
 * |A,B,C| <= 155, |scale| <= 2745, |ri| <= 7169, |N| <= 5005.
 * |D| < 3.8e6, |sum| <= 3*7169*155^2, |q*scale*N| < 1.8e8.
 * The two final differences have magnitude below 3e15.
 *
 * For quartics |b,c,d,e| <= (120,5799,143920,1598400) respectively.
 * |b*c-d| < 840000 and |delta3| < 1.5e11.
 *
 * All multiplicands thus fit signed 32 bits. Both vector paths use
 * signed 32 x 32 -> 64 multiplies on the low halves of 64-bit lanes.
 * Sums, subtractions, comparisons and outputs use all 64 bits.
 */
static void cross_range(const Grid *g, Residuals *out, size_t i, size_t n)
{
    for (; i < n; ++i) {
        const int64_t x = g->x[i], q = g->q[i];
        const int64_t a = x - q * g->a[i];
        const int64_t b = x - q * g->b[i];
        const int64_t c = x - q * g->c[i];
        const int64_t abc = a * b * c;
        const int64_t num = g->n1[i] * x + g->n0[i] * q;
        const int64_t den = ((x + q * g->d2[i]) * x + q * q * g->d1[i]) * x
                            + q * q * q * g->d0[i];
        const int64_t sum = g->ra[i] * b * c + g->rb[i] * a * c + g->rc[i] * a * b;
        out->partial[i] = sum * den - q * g->scale[i] * num * abc;
        out->product[i] = g->u[i] * (g->v[i] * x + g->w[i] * q) * den - num * abc;
    }
}

static void poles_range(const Quartics *h, Decisions *out, size_t i, size_t n)
{
    for (; i < n; ++i) {
        const int64_t b = h->b[i], c = h->c[i], d = h->d[i], e = h->e[i];
        const int64_t delta2 = b * c - d;
        const int64_t delta3 = d * delta2 - b * b * e;
        const int hurwitz3 = (b > 0) & (delta2 > 0) & (d > 0);
        const int stable = (b > 0) & (delta2 > 0) & (delta3 > 0) & (e > 0);
        const int admissible = stable | ((e == 0) & hurwitz3);
        out->delta2[i] = delta2;
        out->delta3[i] = delta3;
        out->flags[i] = BIBO * stable + FVT * admissible;
    }
}

static void cross_scalar(const Grid *g, Residuals *out, size_t n)
{
    cross_range(g, out, 0, n);
}

static void poles_scalar(const Quartics *h, Decisions *out, size_t n)
{
    poles_range(h, out, 0, n);
}

#if defined(__i386__) || defined(__x86_64__)
#include <immintrin.h>
#define WIDTH 4
#include "vector.inc"
#undef WIDTH
#define WIDTH 8
#include "vector.inc"
#undef WIDTH
#endif

size_t detect_engines(Engine engines[MAX_ENGINES])
{
    size_t count = 0;
    engines[count++] = (Engine){"scalar", cross_scalar, poles_scalar};
#if defined(__i386__) || defined(__x86_64__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[count++] = (Engine){"AVX2", cross_avx2, poles_avx2};
    if (__builtin_cpu_supports("avx512f"))
        engines[count++] = (Engine){"AVX-512F", cross_avx512, poles_avx512};
#endif
    return count;
}
