#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { GRID = 16, MAX_BATCH = 8192, SAMPLES = 5, TRANSFORM = 3 };

static int32_t inputs[GRID * MAX_BATCH];
static int64_t expected[GRID * MAX_BATCH], actual[GRID * MAX_BATCH];
static const int32_t coeff[] = {
    1, 5, -2, -3, 7, 4, 8, -1, 0, 3, 2, -4, 7, -1, 6, 4, 2, 0, -3, 2, 1
};

static void run(int isa, int kind, int degree, size_t count, int64_t *dst)
{
    int status = kind == TRANSFORM
        ? op_transform(isa, GRID, degree, inputs, count, dst)
        : op_clenshaw(isa, kind, 2, degree, coeff, inputs, count, dst);
    if (status != OP_OK) {
        fprintf(stderr, "unexpected benchmark status %d\n", status);
        exit(EXIT_FAILURE);
    }
}

static clock_t ticks(void)
{
    clock_t now = clock();
    if (now == (clock_t)-1) {
        fputs("process clock unavailable\n", stderr);
        exit(EXIT_FAILURE);
    }
    return now;
}

/* Median process seconds per batch, including dispatch and range checks. */
static double measure(int isa, int kind, int degree, size_t count)
{
    size_t length = kind == TRANSFORM ? count * (degree + 1) : count;
    double times[SAMPLES];
    for (int r = 0; r < SAMPLES; ++r) {
        size_t repetitions = 0, block = 1;
        clock_t start = ticks();
        double elapsed;
        do {
            for (size_t i = 0; i < block; ++i)
                run(isa, kind, degree, count, actual);
            repetitions += block;
            elapsed = (double)(ticks() - start) / CLOCKS_PER_SEC;
            block *= 2;
        } while (elapsed < 0.008);
        if (memcmp(actual, expected, length * sizeof *expected) != 0) {
            fputs("benchmark output mismatch\n", stderr);
            exit(EXIT_FAILURE);
        }
        double seconds = elapsed / repetitions;
        int i = r;
        while (i > 0 && seconds < times[i - 1]) {
            times[i] = times[i - 1];
            --i;
        }
        times[i] = seconds;
    }
    return times[SAMPLES / 2];
}

int main(void)
{
    const char *names[] = {"T", "P", "H", "discrete"};
    const char *implementations[] = {"scalar", "AVX2", "AVX-512F"};
    const int depths[][2] = {{12, 20}, {6, 10}, {8, 12}, {4, 8}};
    const size_t sizes[] = {128, MAX_BATCH};
    uint32_t state = 17;
    for (size_t i = 0; i < GRID * MAX_BATCH; ++i) {
        state = state * UINT32_C(1664525) + UINT32_C(1013904223);
        inputs[i] = (int)((state >> 8) % 5) - 2;
    }
    puts("kernel,degree,batch,isa,million_columns_per_s,speedup");
    for (int kind = 0; kind <= TRANSFORM; ++kind) {
        for (int d = 0; d < 2; ++d) {
            int degree = depths[kind][d];
            for (int i = 0; i < 2; ++i) {
                size_t count = sizes[i];
                run(OP_SCALAR, kind, degree, count, expected);
                double base = 0;
                for (int isa = OP_SCALAR; isa <= OP_AVX512F; ++isa) {
                    if (!op_supported(isa))
                        continue;
                    double seconds = measure(isa, kind, degree, count);
                    if (isa == OP_SCALAR)
                        base = seconds;
                    printf("%s,%d,%zu,%s,%.3f,%.3f\n", names[kind], degree,
                           count, implementations[isa], count / seconds / 1e6,
                           base / seconds);
                }
            }
        }
    }
    return EXIT_SUCCESS;
}
