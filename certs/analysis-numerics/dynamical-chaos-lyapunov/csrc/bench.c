#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { COUNT = 4096, STEPS = 2048, TRIALS = 7, CAT = 2 };
static const uint32_t q = 4294967291u;
static uint32_t x[COUNT], y[COUNT], ref_x[COUNT], ref_y[COUNT];
static uint8_t symbols[COUNT * STEPS], ref_symbols[COUNT * STEPS];

static void initialize(void)
{
    for (size_t i = 0; i < COUNT; ++i) {
        x[i] = (uint32_t)((i * UINT64_C(2654435761) + 1) % q);
        y[i] = (uint32_t)((i * UINT64_C(2246822519) + 3) % q);
    }
}

static void run(int map, int path)
{
    int rc = map == CAT
        ? chaos_cat(path, q, COUNT, STEPS, x, y)
        : chaos_shift(path, map, q, COUNT, STEPS, x, symbols);
    if (rc != CHAOS_OK) {
        fputs("kernel call failed\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static int compare_time(const void *lhs, const void *rhs)
{
    double a = *(const double *)lhs, b = *(const double *)rhs;
    return (a > b) - (a < b);
}

static void measure(int map)
{
    static const char *const names[] = {"doubling", "tent", "cat"};
    static const char *const isa[] = {"auto", "scalar", "AVX2", "AVX-512F"};
    double trials[CHAOS_AVX512F + 1][TRIALS];
    initialize();
    run(map, CHAOS_SCALAR);
    memcpy(ref_x, x, sizeof(x));
    memcpy(ref_y, y, sizeof(y));
    if (map != CAT)
        memcpy(ref_symbols, symbols, sizeof(symbols));

    /* Interleave paths. The first pass warms the code and output pages. */
    for (int r = -1; r < TRIALS; ++r) {
        for (int path = CHAOS_SCALAR; path <= CHAOS_AVX512F; ++path) {
            if (chaos_select(path) == CHAOS_UNSUPPORTED)
                continue;
            initialize();
            clock_t start = clock();
            run(map, path);
            clock_t stop = clock();
            if (start == (clock_t)-1 || stop == (clock_t)-1 || stop <= start) {
                fputs("insufficient clock resolution\n", stderr);
                exit(EXIT_FAILURE);
            }
            if (memcmp(x, ref_x, sizeof(x)) || memcmp(y, ref_y, sizeof(y)) ||
                (map != CAT && memcmp(symbols, ref_symbols, sizeof(symbols)))) {
                fputs("benchmark result mismatch\n", stderr);
                exit(EXIT_FAILURE);
            }
            if (r >= 0)
                trials[path][r] = (double)(stop - start) / CLOCKS_PER_SEC;
        }
    }
    for (int path = CHAOS_SCALAR; path <= CHAOS_AVX512F; ++path) {
        if (chaos_select(path) == CHAOS_UNSUPPORTED)
            continue;
        qsort(trials[path], TRIALS, sizeof(double), compare_time);
        double elapsed = trials[path][TRIALS / 2];
        printf("%-9s %-8s %9.1f Mupdates/s  %6.2fx\n", names[map], isa[path],
               (double)COUNT * STEPS / (elapsed * 1e6),
               trials[CHAOS_SCALAR][TRIALS / 2] / elapsed);
    }
}

int main(void)
{
    printf("q=%u points=%d steps=%d median of %d CPU times\n", q, COUNT, STEPS, TRIALS);
    measure(CAT);
    measure(CHAOS_DOUBLING);
    measure(CHAOS_TENT);
    return EXIT_SUCCESS;
}
