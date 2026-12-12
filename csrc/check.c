#include "predicates.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void require(int ok, const char *reason)
{
    if (!ok) {
        fprintf(stderr, "native check failed (%s)\n", reason);
        exit(EXIT_FAILURE);
    }
}

static void *allocate(size_t size)
{
    void *p = malloc(size);
    require(p != NULL, "allocation");
    return p;
}

static void fill(int32_t *v, size_t count)
{
    uint32_t seed = 314159265u;
    for (size_t i = 0; i < count; ++i) {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        v[i] = (int32_t)(seed % (2 * DC_LIMIT + 1)) - DC_LIMIT;
    }
}

static void check_size(int pred, size_t n)
{
    const size_t count = 2 * (size_t)pred * n;
    int32_t *v = allocate(sizeof(*v) * count);
    int32_t *out = allocate(sizeof(*out) * n);
    int32_t *ref = allocate(sizeof(*ref) * n);
    fill(v, count);
    require(dc_batch(pred, DC_SCALAR, n, v, ref) == DC_OK, "scalar");
    for (int path = DC_AUTO; path <= DC_AVX512F; ++path) {
        memset(out, 0x55, n * sizeof(*out));
        int status = dc_batch(pred, path, n, v, out);
        if (dc_resolve(path) == DC_UNSUPPORTED) {
            require(status == DC_UNSUPPORTED, "unavailable backend");
            continue;
        }
        require(status == DC_OK, "valid batch");
        require(!memcmp(out, ref, n * sizeof(*out)), "sign mismatch");
        if (n == 33) {
            /* Two full wide blocks and a scalar tail. Inject invalid
               values into every column and every lane separately. */
            const int32_t bad[] = { INT32_MIN, -DC_LIMIT-1, DC_LIMIT+1, INT32_MAX };
            for (size_t j = 0; j < count; ++j) {
                const int32_t original = v[j];
                for (size_t k = 0; k < sizeof(bad)/sizeof(*bad); ++k) {
                    v[j] = bad[k];
                    require(dc_batch(pred, path, n, v, out) == DC_RANGE, "range");
                }
                v[j] = original;
            }
        }
    }
    free(v);
    free(ref);
    free(out);
}

static void self_check(void)
{
    const int pred = DC_INCIRCLE, mode = DC_AUTO;
    int32_t input[8] = {0}, out;
    require(dc_batch(0, mode, 1, input, &out) == DC_INVALID, "predicate");
    require(dc_batch(pred, 42, 1, input, &out) == DC_INVALID, "backend");
    require(dc_batch(pred, mode, 1, NULL, &out) == DC_INVALID, "null input");
    require(dc_batch(pred, mode, 1, input, NULL) == DC_INVALID, "null output");
    require(dc_batch(pred, mode, SIZE_MAX, input, &out) == DC_INVALID, "size");
    for (int p = DC_ORIENT2D; p <= DC_INCIRCLE; ++p) {
        require(dc_batch(p, mode, 0, NULL, NULL) == DC_OK, "empty batch");
        for (size_t n = 1; n <= 65; ++n)
            check_size(p, n);
        check_size(p, 127);
        check_size(p, 4097);
    }
    puts("Native bounds and parity checks passed");
}

static double measure(int pred, int path, size_t n, const int32_t *v, int32_t *out)
{
    enum { SAMPLES = 7 };
    clock_t ticks[SAMPLES];
    const size_t reps = 4194304 / n + 1;
    require(dc_batch(pred, path, n, v, out) == DC_OK, "warmup");
    for (int trial = 0; trial < SAMPLES; ++trial) {
        const clock_t start = clock();
        for (size_t i = 0; i < reps; ++i)
            require(dc_batch(pred, path, n, v, out) == DC_OK, "benchmark");
        const clock_t end = clock();
        require(start != (clock_t)-1 && end != (clock_t)-1 && end > start, "clock");
        int j = trial;
        while (j && end-start < ticks[j-1]) {
            ticks[j] = ticks[j-1];
            --j;
        }
        ticks[j] = end-start;
    }
    return (double)(n * reps) * CLOCKS_PER_SEC / (double)ticks[SAMPLES/2] / 1e6;
}

static void benchmark(int pred, size_t n)
{
    const char *names[] = { "auto", "scalar", "avx2", "avx512f" };
    const char *what = pred == DC_ORIENT2D ? "orient2d" : "incircle";
    int32_t *v = allocate(sizeof(*v) * 2 * (size_t)pred * n);
    int32_t *out = allocate(sizeof(*out) * n);
    int32_t *ref = allocate(sizeof(*ref) * n);
    fill(v, 2 * (size_t)pred * n);
    double base = measure(pred, DC_SCALAR, n, v, ref);
    printf("%s %zu scalar %.2f M/s 1.00x\n", what, n, base);
    for (int path = DC_AVX2; path <= DC_AVX512F; ++path) {
        if (dc_resolve(path) == DC_UNSUPPORTED)
            continue;
        double rate = measure(pred, path, n, v, out);
        require(!memcmp(out, ref, n * sizeof(*out)), "benchmark mismatch");
        printf("%s %zu %s %.2f M/s %.2fx\n", what, n, names[path], rate, rate/base);
    }
    free(v);
    free(ref);
    free(out);
}

int main(int argc, char **argv)
{
    if (argc == 1) {
        self_check();
    } else if (argc == 2 && !strcmp(argv[1], "--bench")) {
        for (int pred = DC_ORIENT2D; pred <= DC_INCIRCLE; ++pred) {
            benchmark(pred, 4096);
            benchmark(pred, 65537);
        }
    } else {
        fprintf(stderr, "Usage: %s [--bench]\n", argv[0]);
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
