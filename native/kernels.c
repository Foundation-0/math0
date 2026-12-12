#include "kernels.h"

#include <immintrin.h>
#include <string.h>

#define MASK30 ((UINT64_C(1) << 30) - 1)

/* Scalar multiplication splits each factor after bit 30. As 2^61 = 1
   modulo P, the high product has weight 2 and the cross term folds at
   bit 30. Including the previous residue, the sum is below 6 * 2^61. */
static uint64_t multiply_add(uint64_t x, uint64_t y, uint64_t residue)
{
    const uint64_t mask = (UINT64_C(1) << 31) - 1;
    const uint64_t xl = x & mask, xh = x >> 31;
    const uint64_t yl = y & mask, yh = y >> 31;
    const uint64_t cross = xl * yh + xh * yl;
    uint64_t v = xl * yl + 2 * xh * yh + residue
                 + ((cross & MASK30) << 31) + (cross >> 30);
    v = (v & MODULUS) + (v >> 61);
    return v >= MODULUS ? v - MODULUS : v;
}

static void scalar_triangle(size_t n, size_t stride, const uint64_t *a,
                            const uint64_t *b, uint64_t *out)
{
    memset(out, 0, n * stride * sizeof *out);
    for (size_t i = 0; i < n; ++i) {
        uint64_t *row = out + i * stride;
        for (size_t k = 0; k <= i; ++k) {
            uint64_t x = a[i * stride + k];
            if (x == 0)
                continue;
            for (size_t j = 0; j <= k; ++j)
                row[j] = multiply_add(x, b[k * stride + j], row[j]);
        }
    }
}

static void scalar_touchard(size_t count, const uint64_t *lhs,
                            const uint64_t *b0, const uint64_t *b1,
                            const uint64_t *p, uint64_t *out)
{
    for (size_t i = 0; i < count; ++i) {
        uint64_t sum = b0[i] + b1[i];
        if (sum >= p[i])
            sum -= p[i];
        out[i] = (lhs[i] < sum ? lhs[i] + p[i] : lhs[i]) - sum;
    }
}

/* Each coefficient receives at most three products of 30-bit digits
   and a carry smaller than 3 * 2^30. */
static void product(size_t step, const uint64_t *x, const uint64_t *y,
                    uint64_t digits[6])
{
    uint64_t z[6] = {0};
    for (size_t i = 0; i < 3; ++i)
        for (size_t j = 0; j < 3; ++j)
            z[i + j] += x[i * step] * y[j * step];
    for (size_t i = 0; i < 5; ++i) {
        digits[i] = z[i] & MASK30;
        z[i + 1] += z[i] >> 30;
    }
    digits[5] = z[5];
}

static void scalar_harper(size_t count, const uint64_t *left,
                          const uint64_t *centre, const uint64_t *right,
                          uint64_t *out)
{
    for (size_t i = 0; i < count; ++i) {
        uint64_t square[6], neighbours[6];
        product(count, centre + i, centre + i, square);
        product(count, left + i, right + i, neighbours);
        size_t j = 5;
        while (j > 0 && square[j] == neighbours[j])
            --j;
        out[i] = square[j] > neighbours[j];
    }
}

const Kernels scalar = {scalar_triangle, scalar_touchard, scalar_harper};

/* The two vector widths share the arithmetic in kernels.inc. Each
   unsigned multiply takes the low 32 bits of a lane and returns 64. */
#define LANES 4
#include "kernels.inc"
#undef LANES
#define LANES 8
#include "kernels.inc"
#undef LANES

const Kernels avx2 = {avx2_triangle, avx2_touchard, avx2_harper};
const Kernels avx512 = {avx512_triangle, avx512_touchard, avx512_harper};
