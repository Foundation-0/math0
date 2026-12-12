#include "batch.h"
#include "check.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { ROWS = 65551, INPUTS = 8, OUTPUTS = 16, METHODS = 3, TRIALS = 7, REPEATS = 96 };
static kernel *const methods[] = {scalar, avx2, avx512f};
static const char *const names[] = {"scalar", "AVX2", "AVX-512F"};

/* The wire format is little-endian. On x86 each record can be read directly. */
static int load(const char *path, int32_t *in, int32_t *expected)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        return 0;
    for (size_t i = 0; i < ROWS; ++i) {
        int32_t row[INPUTS + OUTPUTS];
        if (fread(row, sizeof row, 1, f) != 1)
            goto invalid;
        for (size_t k = 0; k < INPUTS; ++k) {
            if (row[k] < -64 || row[k] > 64)
                goto invalid;
            in[k * ROWS + i] = row[k];
        }
        for (size_t k = 0; k < OUTPUTS; ++k)
            expected[k * ROWS + i] = row[INPUTS + k];
    }
    return end_table(f);
invalid:
    fclose(f);
    return 0;
}

static int compare(const int32_t *actual, const int32_t *expected,
                   size_t stride, size_t n, size_t method)
{
    for (size_t k = 0; k < OUTPUTS; ++k) {
        const size_t off = k * stride;
        if (memcmp(actual + off, expected + off, n * sizeof *actual) == 0)
            continue;
        for (size_t i = 0; i < n; ++i)
            if (actual[off+i] != expected[off+i]) {
                fprintf(stderr, "%s row %zu, field %zu got %" PRId32 ", expected %" PRId32 "\n",
                        names[method], i, k, actual[off+i], expected[off+i]);
                return 0;
            }
    }
    return 1;
}

/* Test every short length with guards on both sides of every column.
   Draw the test inputs from the final n rows of the table. */
static int tails(size_t method, const int32_t *in, const int32_t *expected)
{
    enum { MAX_N = 65, WIDTH = MAX_N + 2 };
    int32_t small[INPUTS * WIDTH] = {0}, result[OUTPUTS * WIDTH], want[OUTPUTS * WIDTH];
    for (size_t n = 0; n <= MAX_N; ++n) {
        for (size_t k = 0; k < INPUTS; ++k)
            memcpy(small + k*WIDTH + 1, in + (k+1)*ROWS - n, n * sizeof *in);
        memset(want, 0xa5, sizeof want);
        memset(result, 0xa5, sizeof result);
        for (size_t k = 0; k < OUTPUTS; ++k)
            memcpy(want + k*WIDTH + 1, expected + (k+1)*ROWS - n, n * sizeof *want);
        methods[method](small + 1, result + 1, WIDTH, n);
        if (!compare(result, want, WIDTH, WIDTH, method))
            return 0;
    }
    return 1;
}

static clock_t median(clock_t times[TRIALS])
{
    for (size_t i = 1; i < TRIALS; ++i) {
        clock_t t = times[i];
        size_t j = i;
        while (j && t < times[j-1]) {
            times[j] = times[j-1];
            --j;
        }
        times[j] = t;
    }
    return times[TRIALS/2];
}

/* Time identical complete passes. Calls cross a translation unit boundary.
   All parsing, transposition, warm-up and bit comparisons are outside timing. */
static int measure(const int32_t *in, const int32_t *expected, int32_t *out)
{
    clock_t times[METHODS][TRIALS], med[METHODS];
    for (int trial = 0; trial < TRIALS; ++trial) {
        for (int j = 0; j < METHODS; ++j) {
            int m = (trial + j) % METHODS;
            methods[m](in, out, ROWS, ROWS);
            clock_t start = clock();
            for (int rep = 0; rep < REPEATS; ++rep)
                methods[m](in, out, ROWS, ROWS);
            clock_t stop = clock();
            if (start == (clock_t)-1 || stop <= start || !compare(out, expected, ROWS, ROWS, m))
                return 0;
            times[m][trial] = stop - start;
        }
    }
    printf("process CPU time, %d trials, %d passes x %d rows, %ld ticks/s\n",
           TRIALS, REPEATS, ROWS, (long)CLOCKS_PER_SEC);
    for (int m = 0; m < METHODS; ++m) {
        printf("%-8s ticks", names[m]);
        for (int trial = 0; trial < TRIALS; ++trial)
            printf(" %ld", (long)times[m][trial]);
        med[m] = median(times[m]);
        const double ns = 1e9 * (double)med[m] / CLOCKS_PER_SEC / REPEATS / ROWS;
        printf("  median %.3f ns/row  %.3fx\n", ns, (double)med[0] / med[m]);
    }
    return 1;
}

int check_batch(const char *path, int benchmark)
{
    int32_t *in = malloc(INPUTS * ROWS * sizeof *in);
    int32_t *expected = malloc(OUTPUTS * ROWS * sizeof *expected);
    int32_t *out = malloc(OUTPUTS * ROWS * sizeof *out);
    int ok = in && expected && out && load(path, in, expected);
    for (size_t m = 0; ok && m < METHODS; ++m) {
        memset(out, 0xa5, OUTPUTS * ROWS * sizeof *out);
        methods[m](in, out, ROWS, ROWS);
        ok = compare(out, expected, ROWS, ROWS, m) && tails(m, in, expected);
    }
    if (ok) {
        printf("%d rows x %d fields x %d paths, 0 differing bits, tails 0..65 passed\n",
               ROWS, OUTPUTS, METHODS);
        if (benchmark)
            ok = measure(in, expected, out);
    }
    free(out);
    free(expected);
    free(in);
    return ok;
}
