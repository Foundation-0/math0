#include "lp.h"

#include <stdio.h>
#include <stdlib.h>

static size_t checks;
static int current;

#define CHECK(expr) do {                                                        \
    ++checks;                                                                  \
    if (!(expr)) {                                                             \
        fprintf(stderr, "Backend %d failed line %d (%s)\n", current, __LINE__, #expr); \
        exit(EXIT_FAILURE);                                                    \
    }                                                                          \
} while (0)

static void panels(int isa)
{
    enum { M = 17, WIDTH = 257 };
    static const size_t widths[] = {1, 3, 4, 7, 8, 9, 15, 16, 19, 127, 128, 129, WIDTH};
    int64_t a[M * WIDTH], b[M], x[WIDTH], y[M], c[WIDTH], p[M], q[WIDTH], result[WIDTH];
    for (size_t t = 0; t < sizeof(widths) / sizeof(*widths); ++t) {
        const size_t n = widths[t], k = n / 2;
        for (size_t i = 0; i < M; ++i) {
            b[i] = (int64_t)i - 7;
            y[i] = (int64_t)(2 * i) - 25;
            for (size_t j = 0; j < n; ++j)
                a[i * n + j] = (int64_t)((i * 31 + j * 11) % 101) - 50;
        }
        int64_t dot = 0;
        for (size_t j = 0; j < n; ++j) {
            x[j] = 3 * ((int64_t)j - 21);
            c[j] = 19 - (int64_t)(j % 17);
            dot += x[j] * c[j];
        }
        CHECK(lp_residuals(isa, M, n, 16, a, b, c, x, y, p, q) == LP_OK);
        for (size_t i = 0; i < M; ++i) {
            int64_t value = b[i] * 16;
            for (size_t j = 0; j < n; ++j)
                value -= a[i * n + j] * x[j];
            CHECK(p[i] == value);
        }
        for (size_t j = 0; j < n; ++j) {
            int64_t value = -c[j] * 16;
            for (size_t i = 0; i < M; ++i)
                value += y[i] * a[i * n + j];
            CHECK(q[j] == value);
        }
        CHECK(lp_dot(isa, n, x, c, result) == LP_OK && result[0] == dot);
        CHECK(lp_pivot(isa, n, k, -3, x, c, result) == LP_OK);
        for (size_t j = 0; j < n; ++j)
            CHECK(result[j] == (x[k] / 3) * c[j] - (x[j] / 3) * c[k]);
        CHECK(lp_verify_pivot(isa, n, k, -3, x, c, result) == LP_OK);
        ++result[n - 1];
        CHECK(lp_verify_pivot(isa, n, k, -3, x, c, result) == LP_MISMATCH);
    }
}

static void optimal_pair(int isa)
{
    /* (3/2)x <= 3/4, maximize 3x. All inputs use quarter units. */
    int64_t a = 6, b = 3, c = 12, x = 2, y = 8, p, q;
    CHECK(lp_verify_optimal(isa, 1, 1, 4, &a, &b, &c, &x, &y, &p, &q) == LP_OK);
    CHECK(p == 0 && q == 0);
    x = 1;
    CHECK(lp_verify_optimal(isa, 1, 1, 4, &a, &b, &c, &x, &y, &p, &q) == LP_MISMATCH);
    x = 3;
    CHECK(lp_verify_optimal(isa, 1, 1, 4, &a, &b, &c, &x, &y, &p, &q) == LP_MISMATCH);
    x = 2;
    y = 7;
    CHECK(lp_verify_optimal(isa, 1, 1, 4, &a, &b, &c, &x, &y, &p, &q) == LP_MISMATCH);
    y = 9;
    CHECK(lp_verify_optimal(isa, 1, 1, 4, &a, &b, &c, &x, &y, &p, &q) == LP_MISMATCH);
    a = b = c = 0;
    y = -1;
    CHECK(lp_verify_optimal(isa, 1, 1, 4, &a, &b, &c, &x, &y, &p, &q) == LP_MISMATCH);
    y = 0;
    x = -1;
    CHECK(lp_verify_optimal(isa, 1, 1, 4, &a, &b, &c, &x, &y, &p, &q) == LP_MISMATCH);
}

static void rays(int isa)
{
    enum { N = 9 };
    int64_t a[2 * N], b[] = {2, -5}, y[] = {2, 1}, q[N];
    for (int j = 0; j < N; ++j) {
        a[j] = j - 3;
        a[N + j] = 6 - j;
    }
    CHECK(lp_verify_farkas(isa, 2, N, 2, a, b, y, q) == LP_OK);
    for (int j = 0; j < N; ++j)
        CHECK(q[j] == j);
    b[1] = -4;
    CHECK(lp_verify_farkas(isa, 2, N, 2, a, b, y, q) == LP_MISMATCH);
    b[1] = -5;
    a[2 * N - 1] -= N;
    CHECK(lp_verify_farkas(isa, 2, N, 2, a, b, y, q) == LP_MISMATCH);

    int64_t matrix[2 * N] = {4, [N - 1] = -4, [N] = -3};
    int64_t rhs[] = {4, -2}, c[N] = {1}, x[N] = {4}, d[N] = {4, [N - 1] = 4};
    int64_t p[2], ad[2];
    CHECK(lp_verify_unbounded(isa, 2, N, 4, matrix, rhs, c, x, d, p, ad) == LP_OK);
    CHECK(p[0] == 0 && p[1] == 4 && ad[0] == 0 && ad[1] == -12);
    d[N - 1] = 3;
    CHECK(lp_verify_unbounded(isa, 2, N, 4, matrix, rhs, c, x, d, p, ad) == LP_MISMATCH);
    d[N - 1] = 4;
    x[0] = 0;
    CHECK(lp_verify_unbounded(isa, 2, N, 4, matrix, rhs, c, x, d, p, ad) == LP_MISMATCH);
    x[0] = 4;
    c[0] = 0;
    CHECK(lp_verify_unbounded(isa, 2, N, 4, matrix, rhs, c, x, d, p, ad) == LP_MISMATCH);

    int64_t zero = 0, one = 1, two = 2, minus = -1, high = INT64_MAX;
    CHECK(lp_verify_farkas(isa, 1, 1, 1, &zero, &one, &minus, q) == LP_MISMATCH);
    CHECK(lp_verify_farkas(isa, 1, 1, 1, &high, &minus, &one, q) == LP_OK && q[0] == high);
    CHECK(lp_verify_farkas(isa, 1, 1, 1, &high, &minus, &two, q) == LP_OVERFLOW);
    CHECK(lp_verify_farkas(isa, 1, 1, 1, &zero, &high, &two, q) == LP_OVERFLOW);
    CHECK(lp_verify_farkas(isa, 1, 1, 0, &zero, &one, &one, q) == LP_INVALID);
    CHECK(lp_verify_farkas(isa, 1, 0, 1, &zero, &one, &one, q) == LP_INVALID);
    CHECK(lp_verify_unbounded(isa, 1, 1, 1, &zero, &zero, &one, &minus, &one, p, ad) == LP_MISMATCH);
    CHECK(lp_verify_unbounded(isa, 1, 1, 1, &zero, &zero, &minus, &zero, &minus, p, ad) == LP_MISMATCH);
    CHECK(lp_verify_unbounded(isa, 1, 1, 1, &minus, &zero, &one, &zero, &high, p, ad) == LP_OK);
    CHECK(p[0] == 0 && ad[0] == -high);
    CHECK(lp_verify_unbounded(isa, 1, 1, 1, &high, &zero, &one, &zero, &two, p, ad) == LP_OVERFLOW);
    CHECK(lp_verify_unbounded(isa, 1, 1, 1, &zero, &zero, &high, &zero, &two, p, ad) == LP_OVERFLOW);
    CHECK(lp_verify_unbounded(isa, 1, 1, 2, &zero, &high, &one, &zero, &one, p, ad) == LP_OVERFLOW);
    CHECK(lp_verify_unbounded(isa, 1, 1, 0, &zero, &zero, &one, &zero, &one, p, ad) == LP_INVALID);
    CHECK(lp_verify_unbounded(isa, 0, 1, 1, &zero, &zero, &one, &zero, &one, p, ad) == LP_INVALID);
}

static void limits(int isa)
{
    int64_t one = 1, two = 2, zero = 0, minus = -1, p, q;
    int64_t high = INT64_MAX, low = INT64_MIN;
    int64_t wide[] = {INT64_MIN, INT64_MAX, 1, -1}, unit[] = {1, 1, 1};
    CHECK(lp_dot(isa, 2, wide, unit, &p) == LP_OK && p == -1);
    CHECK(lp_dot(isa, 3, wide + 1, unit, &p) == LP_OVERFLOW);
    CHECK(lp_dot(isa, 1, &low, &minus, &p) == LP_OVERFLOW);
    CHECK(lp_dot(isa, 1, &high, &two, &p) == LP_OVERFLOW);
    CHECK(lp_dot(isa, 1, &minus, &low, &p) == LP_OVERFLOW);
    CHECK(lp_dot(isa, 1, &two, &low, &p) == LP_OVERFLOW);
    CHECK(lp_dot(isa, 1, &minus, &minus, &p) == LP_OK && p == 1);
    CHECK(lp_dot(isa, 0, &one, &one, &p) == LP_INVALID);
    CHECK(lp_dot(isa, SIZE_MAX, &one, &one, &p) == LP_INVALID);
    CHECK(lp_dot(isa, 1, NULL, &one, &p) == LP_INVALID);
    CHECK(lp_residuals(isa, 1, 1, 1, &high, &low, &zero, &one, &zero, &p, &q) == LP_OVERFLOW);
    CHECK(lp_residuals(isa, 1, 1, 1, &low, &low, &zero, &one, &one, &p, &q) == LP_OK);
    CHECK(p == 0 && q == low);
    CHECK(lp_residuals(isa, 1, 1, 1, &one, &one, &low, &one, &one, &p, &q) == LP_OVERFLOW);
    CHECK(lp_residuals(isa, 1, 1, 1, &high, &one, &one, &zero, &two, &p, &q) == LP_OVERFLOW);
    CHECK(lp_residuals(isa, 1, 1, 2, &one, &high, &one, &one, &one, &p, &q) == LP_OVERFLOW);
    CHECK(lp_residuals(isa, 1, 1, 2, &one, &one, &low, &one, &one, &p, &q) == LP_OVERFLOW);
    CHECK(lp_verify_optimal(isa, 1, 1, 1, &zero, &high, &zero, &zero, &two, &p, &q) == LP_OVERFLOW);
    CHECK(lp_residuals(isa, 1, 1, 0, &one, &one, &one, &one, &one, &p, &q) == LP_INVALID);
    CHECK(lp_residuals(isa, SIZE_MAX, 2, 1, &one, &one, &one, &one, &one, &p, &q) == LP_INVALID);

    int64_t r[] = {0, INT64_MIN}, v[] = {1, 1}, out[2];
    CHECK(lp_pivot(isa, 2, 0, 1, r, v, out) == LP_OK && out[1] == low);
    CHECK(lp_pivot(isa, 2, 0, -1, r, v, out) == LP_OVERFLOW);
    CHECK(lp_pivot(isa, 2, 0, low, r, v, out) == LP_OK && out[1] == 1);
    CHECK(lp_pivot(isa, 2, 0, 3, r, v, out) == LP_INEXACT);
    CHECK(lp_pivot(isa, 2, 0, 0, r, v, out) == LP_INVALID);
    CHECK(lp_pivot(isa, 2, 2, 1, r, v, out) == LP_INVALID);
    CHECK(lp_pivot(isa, 2, 0, 1, v, r, out) == LP_INVALID);
    CHECK(lp_verify_pivot(isa, 2, 0, 1, r, v, NULL) == LP_INVALID);
    r[0] = 1;
    CHECK(lp_pivot(isa, 2, 0, 1, r, v, out) == LP_OVERFLOW);
    v[0] = 2;
    CHECK(lp_pivot(isa, 2, 0, 1, r, v, out) == LP_OVERFLOW);
}

int main(void)
{
    int64_t one = 1, out;
    size_t paths = 0;
    CHECK(lp_supported(LP_SCALAR) && lp_supported(LP_AUTO));
    CHECK(!lp_supported(-1));
    CHECK(lp_dot(-1, 1, &one, &one, &out) == LP_UNSUPPORTED);
    for (current = LP_AUTO; current <= LP_AVX512F; ++current) {
        if (!lp_supported(current)) {
            CHECK(lp_dot(current, 1, &one, &one, &out) == LP_UNSUPPORTED);
            continue;
        }
        ++paths;
        panels(current);
        optimal_pair(current);
        rays(current);
        limits(current);
    }
    printf("Native self-test passed %zu checks over %zu selections including auto\n", checks, paths);
    return EXIT_SUCCESS;
}
