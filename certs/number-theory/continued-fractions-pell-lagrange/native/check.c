#include "kernels.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { ROWS = 5222, STRIDE = ROWS + 3, TRIALS = 7, REPEATS = 2000 };
typedef void (*kernel)(size_t, size_t, const uint64_t *, uint64_t *);

static uint64_t inputs[INPUT_FIELDS * STRIDE];
static uint64_t answers[OUTPUT_FIELDS * STRIDE];
static uint64_t outputs[OUTPUT_FIELDS * STRIDE];
static const kernel functions[] = {scalar, avx2, avx512};
static const char *const names[] = {"scalar", "AVX2", "AVX-512F"};
enum { PATHS = sizeof functions / sizeof functions[0] };

static void fail(const char *message)
{
    fprintf(stderr, "%s\n", message);
    exit(2);
}

/* The test target is little-endian x86-64. Require the complete corpus. */
static void read_rows(const char *path)
{
    FILE *file = fopen(path, "rb");
    if (file == NULL)
        fail("cannot open oracle");
    for (size_t i = 0; i < ROWS; ++i) {
        uint64_t words[INPUT_FIELDS + OUTPUT_FIELDS];
        if (fread(words, sizeof words, 1, file) != 1)
            fail("short oracle");
        for (size_t f = 0; f < INPUT_FIELDS; ++f)
            inputs[f * STRIDE + i] = words[f];
        for (size_t f = 0; f < OUTPUT_FIELDS; ++f)
            answers[f * STRIDE + i] = words[INPUT_FIELDS + f];
    }
    if (fgetc(file) != EOF || ferror(file) || fclose(file))
        fail("trailing oracle data or read error");
}

static void compare(size_t path, size_t start, size_t n)
{
    const uint64_t guard = UINT64_C(0xa5a5a5a5a5a5a5a5);
    for (size_t f = 0; f < OUTPUT_FIELDS; ++f) {
        for (size_t i = 0; i < STRIDE; ++i) {
            const size_t j = f * STRIDE + i;
            const uint64_t ref = (start <= i && i < start + n) ? answers[j] : guard;
            if (outputs[j] != ref) {
                fprintf(stderr, "mismatch %s row=%zu field=%zu xor=%016" PRIx64 "\n",
                        names[path], i, f, outputs[j] ^ ref);
                exit(1);
            }
        }
    }
}

static void verify_all(void)
{
    for (size_t p = 0; p < PATHS; ++p) {
        /* Include empty calls, misaligned starts and every tail length. */
        for (size_t n = 0; n <= 17; ++n) {
            const size_t start = ROWS - 18 + n % 2;
            memset(outputs, 0xa5, sizeof outputs);
            functions[p](n, STRIDE, inputs + start, outputs + start);
            compare(p, start, n);
        }
        memset(outputs, 0xa5, sizeof outputs);
        functions[p](ROWS, STRIDE, inputs, outputs);
        compare(p, 0, ROWS);
        printf("%s: %d rows, %d output bits per row, 0 differing bits\n",
               names[p], ROWS, 64 * OUTPUT_FIELDS);
    }
}

static int order_ticks(const void *left, const void *right)
{
    const clock_t a = *(const clock_t *)left;
    const clock_t b = *(const clock_t *)right;
    return (a > b) - (a < b);
}

static void benchmark(void)
{
    clock_t ticks[PATHS][TRIALS];
    for (size_t t = 0; t < TRIALS; ++t) {
        for (size_t j = 0; j < PATHS; ++j) {
            const size_t p = (j + t) % PATHS;
            const clock_t before = clock();
            for (size_t r = 0; r < REPEATS; ++r)
                functions[p](ROWS, STRIDE, inputs, outputs);
            const clock_t after = clock();
            if (before == (clock_t)-1 || after <= before)
                fail("CPU clock unavailable");
            ticks[p][t] = after - before;
            compare(p, 0, ROWS);
        }
    }
    printf("%d CPU-time trials, %d passes of %d rows per trial\n", TRIALS, REPEATS, ROWS);
    for (size_t p = 0; p < PATHS; ++p) {
        qsort(ticks[p], TRIALS, sizeof(clock_t), order_ticks);
        const double median = (double)ticks[p][TRIALS / 2];
        const double ns = 1e9 * median / ((double)CLOCKS_PER_SEC * REPEATS * ROWS);
        printf("%-8s median %.3f ns/row, scalar ratio %.3fx\n",
               names[p], ns, (double)ticks[0][TRIALS / 2] / median);
    }
}

int main(int argc, char **argv)
{
    if (argc != 2 && !(argc == 3 && strcmp(argv[2], "--bench") == 0))
        fail("expected an oracle file and optionally --bench");
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("avx512f"))
        fail("full verification requires AVX2 and AVX-512F");
    read_rows(argv[1]);
    verify_all();
    if (argc == 3)
        benchmark();
    return 0;
}
