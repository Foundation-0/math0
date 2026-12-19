/* Standalone reference checks for normal and instrumented builds.
 * Each product is reduced one cell at a time. Star is checked by bounding
 * walk length and relaxing all incoming edges in synchronous rounds. */
#include "tropical.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { SIDE = 35, CELLS = SIDE * SIDE };

typedef union {
    int32_t i32[CELLS];
    int64_t i64[CELLS];
} matrix;

typedef struct {
    int bits, isa, maximize;
    int64_t low, high, inf;
} test_case;

static void put(const test_case *t, matrix *a, size_t i, int64_t x)
{
    if (t->bits == 32)
        a->i32[i] = (int32_t)x;
    else
        a->i64[i] = x;
}

static int64_t get(const test_case *t, const matrix *a, size_t i)
{
    return t->bits == 32 ? a->i32[i] : a->i64[i];
}

/* Bound checks before addition work even at the signed 64-bit endpoints. */
static int64_t combine(const test_case *t, int64_t best, int64_t x, int64_t y)
{
    if (x == t->inf || y == t->inf)
        return best;
    int64_t lower = t->low + t->maximize;
    int64_t upper = t->high - !t->maximize;
    int64_t sum;
    if (y < 0 && x < lower - y)
        sum = lower;
    else if (y > 0 && x > upper - y)
        sum = upper;
    else
        sum = x + y;
    return (t->maximize ? sum > best : sum < best) ? sum : best;
}

static void check(const test_case *t, const char *op, size_t i, size_t j,
                  int64_t actual, int64_t expected)
{
    if (actual != expected) {
        fprintf(stderr, "%s bits=%d isa=%d maximize=%d i=%zu j=%zu "
                "actual=%" PRId64 " expected=%" PRId64 "\n",
                op, t->bits, t->isa, t->maximize, i, j, actual, expected);
        exit(EXIT_FAILURE);
    }
}

static uint64_t draw(uint64_t *state)
{
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    return *state;
}

static int64_t endpoint(const test_case *t, size_t i)
{
    const int64_t lo = t->low, hi = t->high;
    const int64_t values[] = {
        lo, lo + 1, lo + 2, lo + 3, lo / 2, -7, -2, -1, 0,
        1, 2, 7, hi / 2, hi - 3, hi - 2, hi - 1, hi
    };
    return values[i % (sizeof(values) / sizeof(values[0]))];
}

static void product(const test_case *t, size_t m, size_t n, size_t k, uint64_t *state)
{
    matrix a = {0}, b = {0}, c;
    /* k=1 exposes every individual sum, even ones usually lost to reduction.
     * A shifted second copy exercises the last endpoint inside a vector. */
    for (size_t i = 0; i < m * k; ++i)
        put(t, &a, i, endpoint(t, k == 1 ? i : draw(state)));
    for (size_t j = 0; j < k * n; ++j)
        put(t, &b, j, endpoint(t, k == 1 ? j : draw(state)));
    int rc = t->bits == 32
        ? trop_gemm32(t->isa, t->maximize, m, n, k, a.i32, b.i32, c.i32)
        : trop_gemm64(t->isa, t->maximize, m, n, k, a.i64, b.i64, c.i64);
    check(t, "product status", m, n, rc, TROP_OK);
    for (size_t i = 0; i < m; ++i) {
        for (size_t j = 0; j < n; ++j) {
            int64_t best = t->inf;
            for (size_t h = 0; h < k; ++h)
                best = combine(t, best, get(t, &a, i * k + h), get(t, &b, h * n + j));
            check(t, "product", i, j, get(t, &c, i * n + j), best);
        }
    }
}

static int star(const test_case *t, size_t n, const matrix *a, matrix *out)
{
    return t->bits == 32
        ? trop_star32(t->isa, t->maximize, n, a->i32, out->i32)
        : trop_star64(t->isa, t->maximize, n, a->i64, out->i64);
}

static void closure(const test_case *t, size_t n, int extremes, uint64_t *state)
{
    matrix graph = {0}, result, inplace = {0};
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            int64_t w = t->inf;
            if (extremes) {
                /* Acyclic with at most two edges per path, so clipping
                 * cannot depend on parenthesization. */
                if (i < n / 3 && j == n / 3)
                    w = endpoint(t, i);
                if (i == n / 3 && j > n / 3)
                    w = endpoint(t, j);
            } else if (draw(state) % 3) {
                /* Nonnegative costs plus a telescoping difference. */
                w = (int64_t)(draw(state) % 31) + 5 * ((int64_t)i - (int64_t)j);
                if (t->maximize)
                    w = -w;
            }
            put(t, &graph, i * n + j, w);
            put(t, &inplace, i * n + j, w);
        }
    }
    check(t, "star status", n, 0, star(t, n, &graph, &result), TROP_OK);
    check(t, "in-place status", n, 0, star(t, n, &inplace, &inplace), TROP_OK);
    for (size_t s = 0; s < n; ++s) {
        int64_t d[SIDE], next[SIDE];
        for (size_t j = 0; j < n; ++j)
            d[j] = j == s ? 0 : t->inf;
        for (size_t step = 1; step < n; ++step) {
            for (size_t j = 0; j < n; ++j) {
                next[j] = d[j];
                for (size_t i = 0; i < n; ++i)
                    next[j] = combine(t, next[j], d[i], get(t, &graph, i * n + j));
            }
            for (size_t j = 0; j < n; ++j)
                d[j] = next[j];
        }
        for (size_t j = 0; j < n; ++j) {
            check(t, "star", s, j, get(t, &result, s * n + j), d[j]);
            check(t, "in-place star", s, j, get(t, &inplace, s * n + j), d[j]);
        }
    }
}

static void improving_cycles(const test_case *t)
{
    matrix a;
    int sign = t->maximize ? 1 : -1;
    put(t, &a, 0, sign);
    check(t, "loop", 0, 0, star(t, 1, &a, &a), TROP_CYCLE);
    put(t, &a, 0, t->inf);
    put(t, &a, 1, -2 * sign);
    put(t, &a, 2, 3 * sign);
    put(t, &a, 3, t->inf);
    check(t, "cycle", 0, 0, star(t, 2, &a, &a), TROP_CYCLE);
}

static void invalid_inputs(void)
{
    int32_t a[4] = {1, 2, 3, 4};
    int64_t b[4] = {5, 6, 7, 8};
    if (trop_supported(-1) || trop_supported(4) ||
        !trop_supported(TROP_SCALAR) || !trop_supported(TROP_AUTO) ||
        trop_star32(-1, 0, 2, a, a) != TROP_UNSUPPORTED ||
        trop_gemm64(4, 0, 1, 1, 1, b, b, b + 1) != TROP_UNSUPPORTED ||
        trop_star32(0, 0, 0, a, a) != TROP_INVALID ||
        trop_star64(0, 1, SIZE_MAX, b, b) != TROP_INVALID ||
        trop_gemm32(0, -1, 1, 1, 1, a, a, a + 1) != TROP_INVALID ||
        trop_gemm64(0, 1, 1, 1, SIZE_MAX, b, b, b + 1) != TROP_INVALID ||
        trop_gemm32(0, 0, 2, 1, 1, a, a, a + 1) != TROP_INVALID ||
        trop_gemm64(0, 0, 1, 2, 1, b + 3, b + 1, b) != TROP_INVALID ||
        trop_star32(0, 1, 2, NULL, a) != TROP_INVALID ||
        trop_gemm64(0, 0, 1, 1, 1, b, b, NULL) != TROP_INVALID ||
        a[0] != 1 || b[0] != 5) {
        fputs("failed argument validation\n", stderr);
        exit(EXIT_FAILURE);
    }
}

int main(void)
{
    invalid_inputs();
    unsigned cases = 0;
    for (int isa = TROP_SCALAR; isa <= TROP_AUTO; ++isa) {
        if (!trop_supported(isa))
            continue;
        for (int bits = 32; bits <= 64; bits += 32) {
            for (int mode = TROP_MIN; mode <= TROP_MAX; ++mode) {
                test_case t = {bits, isa, mode, bits == 32 ? INT32_MIN : INT64_MIN,
                               bits == 32 ? INT32_MAX : INT64_MAX, 0};
                t.inf = mode == TROP_MAX ? t.low : t.high;
                uint64_t state = 271828;
                product(&t, 17, SIDE, 1, &state);
                for (size_t n = 1; n <= SIDE; ++n)
                    product(&t, 3 + n % 5, n, 2 + n % 11, &state);
                for (size_t n = 1; n <= SIDE; n += 8)
                    closure(&t, n, 0, &state);
                closure(&t, SIDE, 1, &state);
                improving_cycles(&t);
                ++cases;
            }
        }
    }
    printf("C verifier passed %u width/mode/dispatch combinations\n", cases);
    return EXIT_SUCCESS;
}
