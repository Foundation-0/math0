#include "lp.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* One process, one thread. Each sample times a fixed number of public API
   calls, including dispatch, input screening, tails and exactness checks. */
enum { SIDE = 1024, WIDTH = 4097, SAMPLES = 5, WORK = 8388608 };
enum operation { RESIDUALS, DOT, PIVOT, VERIFY };
struct workload {
    enum operation op;
    size_t m, n;
    int64_t prev;
};

static int64_t a[SIDE * SIDE], b[SIDE], c[SIDE], x[WIDTH], y[WIDTH];
static int64_t first[WIDTH], second[SIDE], expected[WIDTH], dual[SIDE];

static void require(int ok)
{
    if (!ok) {
        fputs("Benchmark validation or timer failed\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static void evaluate(int isa, struct workload w, int64_t *p, int64_t *q)
{
    int rc;
    switch (w.op) {
    case RESIDUALS:
        rc = lp_residuals(isa, w.m, w.n, 256, a, b, c, x, y, p, q);
        break;
    case DOT:
        rc = lp_dot(isa, w.n, x, y, p);
        break;
    case PIVOT:
        rc = lp_pivot(isa, w.n, w.n / 2, w.prev, x, y, p);
        break;
    case VERIFY:
        rc = lp_verify_pivot(isa, w.n, w.n / 2, w.prev, x, y, expected);
        break;
    default:
        exit(EXIT_FAILURE);
    }
    require(rc == LP_OK);
}

static double measure(int isa, struct workload w)
{
    const size_t items = w.m * w.n;
    const size_t calls = (WORK + items - 1) / items;
    double samples[SAMPLES];
    for (size_t s = 0; s < SAMPLES; ++s) {
        clock_t start = clock();
        for (size_t r = 0; r < calls; ++r)
            evaluate(isa, w, first, second);
        clock_t stop = clock();
        require(start != (clock_t)-1 && stop != (clock_t)-1 && stop > start);
        double elapsed = (double)(stop - start) / CLOCKS_PER_SEC;
        size_t pos = s;
        while (pos && samples[pos - 1] > elapsed) {
            samples[pos] = samples[pos - 1];
            --pos;
        }
        samples[pos] = elapsed;
    }
    return 1e-6 * (double)(items * calls) / samples[SAMPLES / 2];
}

int main(void)
{
    const struct workload cases[] = {
        {RESIDUALS, 64, 64, 0},
        {RESIDUALS, 127, 257, 0},
        {RESIDUALS, 256, 512, 0},
        {RESIDUALS, SIDE, SIDE, 0},
        {DOT, 1, 4096, 0},
        {PIVOT, 1, 4096, 1},
        {VERIFY, 1, 4096, 1},
        {VERIFY, 1, WIDTH, -3}
    };
    const char *ops[] = {"residuals", "dot", "pivot", "verify"};
    const char *names[] = {"auto", "scalar", "AVX2", "AVX-512F"};
    for (size_t i = 0; i < SIDE * SIDE; ++i)
        a[i] = (int64_t)(i * 19 % 257) - 128;
    for (size_t i = 0; i < SIDE; ++i) {
        b[i] = (int64_t)(i * 11 % 43) - 21;
        c[i] = (int64_t)(i * 5 % 97) - 48;
    }
    for (size_t i = 0; i < WIDTH; ++i) {
        x[i] = 3 * ((int64_t)(i * 7 % 13) - 6);
        y[i] = (int64_t)(i * 3 % 41) + 1;
    }

    puts("Median CPU throughput over five samples in millions of entries per second");
    puts("operation      m     n   prev   backend    Mentry/s   speedup");
    for (size_t t = 0; t < sizeof(cases) / sizeof(*cases); ++t) {
        struct workload w = cases[t], reference = w;
        if (w.op == VERIFY)
            reference.op = PIVOT;
        evaluate(LP_SCALAR, reference, expected, dual);
        double baseline = 0;
        for (int isa = LP_SCALAR; isa <= LP_AVX512F; ++isa) {
            if (!lp_supported(isa))
                continue;
            evaluate(isa, w, first, second);
            if (w.op == RESIDUALS) {
                require(!memcmp(first, expected, w.m * sizeof(*first)));
                require(!memcmp(second, dual, w.n * sizeof(*second)));
            } else if (w.op != VERIFY) {
                size_t outputs = w.op == DOT ? 1 : w.n;
                require(!memcmp(first, expected, outputs * sizeof(*first)));
            }
            double rate = measure(isa, w);
            if (isa == LP_SCALAR)
                baseline = rate;
            printf("%-10s %5zu %5zu %6" PRId64 " %9s %11.2f %8.2fx\n",
                   ops[w.op], w.m, w.n, w.prev, names[isa], rate, rate / baseline);
        }
    }
    return EXIT_SUCCESS;
}
