/* Single-thread CPU time for calls with a reusable, validated factor. */
#include "bp.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { ROWS = 64, COLS = 256, REPEATS = 1536, TRIALS = 5 };

static void require(int ok)
{
    if (!ok) {
        fputs("benchmark validation failed\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static int compare(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double measure(enum bp_op op, enum bp_isa isa, uint64_t *digest)
{
    int64_t matrix[ROWS * COLS], local[ROWS], first[ROWS], second[ROWS], out[COLS];
    uint64_t arg[COLS] = {0};
    const int64_t *incoming[] = {first, second};
    struct bp_plan *plan = NULL;
    for (size_t i = 0; i < ROWS * COLS; ++i)
        matrix[i] = (int64_t)((271 * i + 89 * i * i) % 997) - (op == BP_MAX_SUM ? 502 : 0);
    for (int i = 0; i < ROWS; ++i) {
        first[i] = 13 * i % 23;
        second[i] = 9 * i % 17;
        local[i] = 7 * i % 43;
    }
    require(bp_open(&plan, op, isa, ROWS, COLS, matrix) == BP_OK);
    require(bp_step(plan, local, 2, incoming, out, arg) == BP_OK);

    double times[TRIALS];
    uint64_t hash = 0;
    for (int i = 0; i < TRIALS; ++i) {
        clock_t start = clock();
        for (int k = 0; k < REPEATS; ++k) {
            local[30] = k % 61;
            require(bp_step(plan, local, 2, incoming, out, arg) == BP_OK);
        }
        clock_t end = clock();
        require(start != (clock_t)-1 && end != (clock_t)-1 && end > start);
        times[i] = (double)(end - start) / CLOCKS_PER_SEC;
        for (size_t c = 0; c < COLS; ++c)
            hash = (hash * 65537 + (uint64_t)out[c]) ^ arg[c];
    }
    bp_close(plan);
    *digest = hash;
    qsort(times, TRIALS, sizeof *times, compare);
    return ROWS * COLS * REPEATS / (times[TRIALS / 2] * 1e6);
}

int main(void)
{
    const char *names[] = {"auto", "scalar", "avx2", "avx512f"};
    const char *ops[] = {"sum-product", "max-product", "max-sum"};
    printf("%d x %d, two incoming messages, median of %d x %d updates\n",
           ROWS, COLS, TRIALS, REPEATS);
    for (int op = BP_SUM_PRODUCT; op <= BP_MAX_SUM; ++op) {
        uint64_t reference = 0;
        double baseline = 0;
        for (int isa = BP_SCALAR; isa <= BP_AVX512F; ++isa) {
            if (!bp_available(isa))
                continue;
            uint64_t digest;
            double rate = measure(op, isa, &digest);
            if (isa == BP_SCALAR) {
                reference = digest;
                baseline = rate;
            }
            require(digest == reference);
            printf("%-12s %-8s %9.2f Mcells/s %6.2fx  %016" PRIx64 "\n",
                   ops[op], names[isa], rate, rate / baseline, digest);
        }
    }
    return EXIT_SUCCESS;
}
