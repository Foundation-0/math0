#include <float.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

static int64_t squared_length(const int64_t *v, size_t dim)
{
    int64_t sum = 0;
    for (size_t i = 0; i < dim; ++i)
        sum += v[i] * v[i];
    return sum;
}

/* Check the residual cell directly. At a midpoint, rounding upwards
   leaves the negative endpoint in the cell and excludes the positive. */
static int gaussian(const int64_t *a)
{
    const int64_t *b = a + 2, *ab = a + 4, *q = a + 6, *r = a + 8;
    const int64_t d = squared_length(b, 2);
    if (d == 0 || 2 * squared_length(r, 2) > d)
        return 0;
    if (ab[0] != a[0]*b[0] - a[1]*b[1] || ab[1] != a[1]*b[0] + a[0]*b[1] ||
        squared_length(ab, 2) != squared_length(a, 2) * d)
        return 0;
    if (a[0] != q[0]*b[0] - q[1]*b[1] + r[0] ||
        a[1] != q[1]*b[0] + q[0]*b[1] + r[1])
        return 0;
    const int64_t x = 2 * (r[0]*b[0] + r[1]*b[1]);
    const int64_t y = 2 * (r[1]*b[0] - r[0]*b[1]);
    return -d <= x && x < d && -d <= y && y < d;
}

/* Raw Hamilton product, with no rescaling or loss of low bits. */
static void multiply(const int64_t *a, const int64_t *b, int64_t p[4])
{
    p[0] = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    for (size_t i = 1; i <= 3; ++i) {
        const size_t j = i % 3 + 1, k = j % 3 + 1;
        p[i] = a[0]*b[i] + a[i]*b[0] + a[j]*b[k] - a[k]*b[j];
    }
}

static int nearest(const int64_t *b, const int64_t *q, const int64_t *r, int64_t d)
{
    const int64_t conjugate[4] = {b[0], -b[1], -b[2], -b[3]};
    int64_t error[4], other[4];
    multiply(r, conjugate, error);
    for (size_t i = 0; i < 4; ++i) {
        /* In doubled coordinates the spacing in either coset is 2.
           The closest point of the other coset is one step away per axis. */
        error[i] *= 2;
        if (error[i] < -d || error[i] >= d)
            return 0;
        other[i] = d - (error[i] < 0 ? -error[i] : error[i]);
    }
    const int64_t own = squared_length(error, 4);
    const int64_t alt = squared_length(other, 4);
    return own < alt || (own == alt && q[0] % 2 == 0);
}

static int hurwitz(const int64_t *a)
{
    const int64_t *b = a + 4, *ab = a + 8, *ba = a + 12, *q = a + 16, *r = a + 20;
    /* The squared length modulo four counts odd coordinates modulo four.
       Hence zero is equivalent to membership of one of the two cosets. */
    for (size_t i = 0; i < 24; i += 4)
        if (squared_length(a + i, 4) % 4 != 0)
            return 0;
    const int64_t d = squared_length(b, 4);
    if (d == 0 || 2 * squared_length(r, 4) > d)
        return 0;
    const int64_t target = squared_length(a, 4) * d;
    if (4 * squared_length(ab, 4) != target || 4 * squared_length(ba, 4) != target)
        return 0;
    int64_t forward[4], reverse[4], qb[4];
    multiply(a, b, forward);
    multiply(b, a, reverse);
    multiply(q, b, qb);
    for (size_t i = 0; i < 4; ++i)
        if (forward[i] != 2*ab[i] || reverse[i] != 2*ba[i] ||
            qb[i] + 2*r[i] != 2*a[i])
            return 0;
    return nearest(b, q, r, d);
}

static int examples(const int64_t *a, size_t index)
{
    /* ij, the centre, a tie between cosets, and an integral dividend. */
    static const int64_t inputs[4][8] = {
        {0, 2, 0, 0, 0, 0, 2, 0},
        {1, 1, 1, 1, 2, 0, 0, 0},
        {2, 2, 0, 0, 4, 0, 0, 0},
        {2, 2, 2, 2, 4, 0, 0, 0}
    };
    if (memcmp(a, inputs[index], sizeof inputs[index]) != 0)
        return 0;
    if (index == 0)
        return a[11] == 2 && a[15] == -2;  /* ij = k, ji = -k */
    if (index == 2)
        return 2 * squared_length(a + 20, 4) == squared_length(a + 4, 4);
    /* Every nearest integer quaternion is a vertex. Compare its
       squared distance with the divisor norm in the same scale. */
    for (unsigned vertex = 0; vertex < 16; ++vertex) {
        int64_t delta[4];
        for (size_t i = 0; i < 4; ++i)
            delta[i] = a[i] - a[4] * ((vertex >> i) & 1u);
        if (squared_length(delta, 4) != squared_length(a + 4, 4))
            return 0;
    }
    return squared_length(a + 20, 4) == 0;
}

static int divisions(const char *dir, size_t dim)
{
    FILE *f = open_table(dir, dim == 2 ? "gaussian.txt" : "hurwitz.txt");
    if (!f)
        return 0;
    const size_t count = dim == 2 ? 10 : 24;
    int boundary = 0, integral = 0, half = 0;
    for (size_t i = 0; i < 4096; ++i) {
        int64_t row[24];
        if (!read_row(f, row, count))
            goto invalid;
        /* Guard every field before any arithmetic on untrusted data.
           Even a raw product component has magnitude at most 4*63*16384. */
        for (size_t j = 0; j < count; ++j) {
            const int64_t bound = j < 2*dim ? 63 : 16384;
            if (row[j] < -bound || row[j] > bound)
                goto invalid;
        }
        if (dim == 2) {
            if (!gaussian(row))
                goto invalid;
        } else {
            if (!hurwitz(row) || (i < 4 && !examples(row, i)))
                goto invalid;
            integral |= row[16] % 2 == 0;
            half |= row[16] % 2 != 0;
        }
        boundary |= 2 * squared_length(row + count - dim, dim) == squared_length(row + dim, dim);
    }
    return end_table(f) && boundary && (dim == 2 || (integral && half));

invalid:
    fclose(f);
    return 0;
}

_Static_assert(sizeof(double) == sizeof(uint64_t) && FLT_RADIX == 2 &&
               DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024, "binary64 required");

/* Only the collision experiment crosses the floating-point boundary. */
static uint64_t binary64_bits(uint64_t n)
{
    const double rounded = (double)n;
    uint64_t bits;
    memcpy(&bits, &rounded, sizeof bits);
    return bits;
}

static int collision(const char *dir)
{
    FILE *f = open_table(dir, "collision.txt");
    if (!f)
        return 0;
    int64_t row[4];
    if (!read_row(f, row, 4)) {
        fclose(f);
        return 0;
    }
    if (!end_table(f) || row[0] != 94906266)
        return 0;
    const uint64_t x = (uint64_t)row[0], low = x*x, high = low + 1;
    return (uint64_t)row[1] == low && (uint64_t)row[2] == high &&
           low < high && binary64_bits(low) == (uint64_t)row[3] &&
           binary64_bits(high) == (uint64_t)row[3];
}

int check_algebra(const char *dir)
{
    return divisions(dir, 2) && divisions(dir, 4) && collision(dir);
}
