#include "kernels.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { BATCH = 65, GRID = 16, DEPTH = 8 };

static size_t calls, values;

static void check_status(int actual, int expected, int line)
{
    if (actual != expected) {
        fprintf(stderr, "line %d expected status %d, got %d\n", line, expected, actual);
        exit(EXIT_FAILURE);
    }
    ++calls;
}

#define EXPECT(expr, result) check_status((expr), (result), __LINE__)

static void compare(int64_t actual, int64_t expected, int isa, int k, size_t i)
{
    if (actual != expected) {
        fprintf(stderr, "isa %d degree %d column %zu expected %" PRId64
                ", got %" PRId64 "\n", isa, k, i, expected, actual);
        exit(EXIT_FAILURE);
    }
    ++values;
}

/* Forward basis evaluation. Inputs are small fixed fixtures. */
static int64_t forward(int family, int degree, const int32_t *c, int x, int q)
{
    int64_t prior = 0, current = 1, sum = c[0];
    for (int k = 1; k <= degree; ++k) {
        int64_t value;
        if (family == OP_CHEBYSHEV_T)
            value = k == 1 ? x : 2 * x * current - q * q * prior;
        else if (family == OP_LEGENDRE)
            value = (2 * k - 1) * x * current - (k - 1) * (k - 1) * q * q * prior;
        else
            value = 2 * (x * current - (k - 1) * q * q * prior);
        sum += c[k] * value;
        prior = current;
        current = value;
    }
    return sum;
}

/* k-th forward difference of the product of two falling factorials. */
static int64_t discrete(int j, int n, int k)
{
    int64_t a[DEPTH + 1];
    for (int l = 0; l <= k; ++l) {
        a[l] = 1;
        for (int h = 0; h < k; ++h)
            a[l] *= (j + l - h) * (j + l - n - h);
    }
    for (int d = k; d > 0; --d)
        for (int l = 0; l < d; ++l)
            a[l] = a[l + 1] - a[l];
    return a[0];
}

static void verify(int isa, size_t width)
{
    int32_t x[BATCH], data[BATCH * GRID];
    int64_t out[BATCH * (DEPTH + 1)];
    const int32_t coeff[] = {3, -2, 5, 8, -4, 0, -3, 7, 2};
    for (size_t i = 0; i < width; ++i) {
        x[i] = (int)(i % 7) - 3;
        for (size_t j = 0; j < GRID; ++j)
            data[j * width + i] = (int)((i * i + 7 * j * (1 + i)) % 29) - 14;
    }
    for (int f = OP_CHEBYSHEV_T; f <= OP_HERMITE_H; ++f) {
        for (int q = 1; q <= 4; q *= 2) {
            for (int d = 0; d <= DEPTH; ++d) {
                EXPECT(op_clenshaw(isa, f, q, d, coeff, x, width, out), OP_OK);
                for (size_t i = 0; i < width; ++i)
                    compare(out[i], forward(f, d, coeff, x[i], q), isa, d, i);
            }
        }
    }
    for (int n = 1; n <= GRID; ++n) {
        int d = n <= DEPTH ? n - 1 : DEPTH;
        EXPECT(op_transform(isa, n, d, data, width, out), OP_OK);
        for (int k = 0; k <= d; ++k) {
            for (size_t i = 0; i < width; ++i) {
                int64_t sum = 0;
                for (int j = 0; j < n; ++j)
                    sum += discrete(j, n, k) * data[j * width + i];
                compare(out[k * width + i], sum, isa, k, i);
            }
        }
    }
}

static void boundaries(int isa)
{
    int32_t a[65] = {0};
    int32_t data[64 * 9] = {0};
    int64_t dst[64 * 9] = {0};
    a[64] = 1;
    EXPECT(op_clenshaw(isa, OP_CHEBYSHEV_T, 1, 64, a, data, 9, dst), OP_OK);
    for (size_t i = 0; i < 9; ++i)
        compare(dst[i], 1, isa, 64, i);
    a[1] = INT32_MIN;
    for (size_t i = 0; i < 9; ++i)
        data[i] = i % 2 ? INT32_MAX : INT32_MIN;
    EXPECT(op_clenshaw(isa, OP_LEGENDRE, 32768, 1, a, data, 9, dst), OP_OK);
    for (size_t i = 0; i < 9; ++i)
        compare(dst[i], (int64_t)INT32_MIN * data[i], isa, 1, i);
    EXPECT(op_clenshaw(isa, OP_HERMITE_H, 1, 1, a, data, 9, dst), OP_OVERFLOW);
    EXPECT(op_clenshaw(isa, OP_LEGENDRE, 1, 64, a, data, 9, dst), OP_OVERFLOW);
    EXPECT(op_transform(isa, 64, 63, data, 9, dst), OP_OVERFLOW);
    for (size_t i = 0; i < 9; ++i)
        compare(dst[i], (int64_t)INT32_MIN * data[i], isa, 1, i);
    EXPECT(op_clenshaw(isa, 0, 3, 1, a, data, 9, dst), OP_INVALID);
    EXPECT(op_clenshaw(isa, 0, 1, 65, a, data, 9, dst), OP_INVALID);
    EXPECT(op_clenshaw(isa, 0, 1, -1, a, data, 9, dst), OP_INVALID);
    EXPECT(op_clenshaw(isa, 3, 1, 1, a, data, 9, dst), OP_INVALID);
    EXPECT(op_clenshaw(isa, 0, 1, 1, NULL, data, 9, dst), OP_INVALID);
    EXPECT(op_clenshaw(isa, 0, 1, 1, a, data, SIZE_MAX, dst), OP_INVALID);
    EXPECT(op_transform(isa, 8, 8, data, 9, dst), OP_INVALID);
    EXPECT(op_transform(isa, 65, 0, data, 9, dst), OP_INVALID);
    EXPECT(op_transform(isa, 64, 0, data, SIZE_MAX, dst), OP_INVALID);
    EXPECT(op_transform(isa, 8, 4, data, 9, NULL), OP_INVALID);
}

int main(void)
{
    const size_t widths[] = {0, 1, 3, 4, 7, 8, 9, 17, 31, BATCH};
    for (int isa = OP_SCALAR; isa <= OP_AUTO; ++isa) {
        if (!op_supported(isa)) {
            int32_t sample = 1;
            int64_t out;
            EXPECT(op_clenshaw(isa, 0, 1, 0, &sample, &sample, 1, &out), OP_UNSUPPORTED);
            EXPECT(op_transform(isa, 1, 0, &sample, 1, &out), OP_UNSUPPORTED);
            continue;
        }
        for (size_t i = 0; i < sizeof widths / sizeof widths[0]; ++i)
            verify(isa, widths[i]);
        boundaries(isa);
    }
    printf("Native checks passed, %zu calls, %zu integer comparisons\n", calls, values);
    return EXIT_SUCCESS;
}
