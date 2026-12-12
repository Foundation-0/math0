#include "engine.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N = 128, D = 8, SIZE = N*N, SAMPLES = 7 };
enum job { DENSE, CSR, RAY, CUTS, WALK, JOBS };
static const char *const labels[JOBS] = {
    "dense-A^4", "csr-A^4", "csr-rayleigh+norm", "csr-cuts", "csr-lazy^4"
};

static struct graph g;
static int64_t identity[SIZE], v[SIZE], s[SIZE], t[SIZE];
static int64_t a[SIZE], b[SIZE], baseline[SIZE];

static void run(const struct engine *e, enum job job)
{
    if (job == RAY) {
        e->apply(&g, true, false, N, v, a);
        e->moments(N, N, v, a, b, b+N);
    } else if (job == CUTS) {
        e->apply(&g, true, false, N, t, a);
        e->cuts(N, N, s, a, b);
    } else {
        for (size_t i = 0; i < 4; i++) {
            const int64_t *x = i ? (i%2 ? a : b) : (job == WALK ? v : identity);
            e->apply(&g, job != DENSE, job == WALK, N, x, i%2 ? b : a);
        }
    }
}

/* Use process CPU time. Calibrate a batch per kernel so timer quantization
   stays small, then retain the middle of seven per-call times. */
static double median(const struct engine *e, enum job job)
{
    double times[SAMPLES];
    size_t reps = 1;
    for (size_t i = 0; i < SAMPLES; ) {
        clock_t start = clock();
        for (size_t r = 0; r < reps; r++)
            run(e, job);
        clock_t end = clock();
        if (start == (clock_t)-1 || end == (clock_t)-1 || end < start)
            return 0;
        double seconds = (double)(end - start) / CLOCKS_PER_SEC;
        if (seconds < 0.005 && reps < (1u << 20)) {
            reps *= 2;
            continue;
        }
        double us = 1e6 * seconds / (double)reps;
        size_t j = i++;
        while (j && times[j-1] > us) {
            times[j] = times[j-1];
            j--;
        }
        times[j] = us;
    }
    return times[SAMPLES/2];
}

int benchmark(const struct engine **engines, size_t count)
{
    circulant(&g, N, D);
    for (size_t i = 0; i < N; i++) {
        identity[i*N + i] = 1;
        for (size_t k = 0; k < N; k++) {
            size_t u = i*N + k;
            v[u] = (int64_t)((i+1)*(k+11)*151 % 262143) - 131071;
            s[u] = (i*17 + k*k + i*k)%23 < 12;
            t[u] = (i*i + 13*k + i*k)%31 <= 15;
        }
    }
    printf("benchmark n=%d d=%d columns=%d samples=%d\n", N, D, N, SAMPLES);
    for (enum job job = DENSE; job < JOBS; job++) {
        size_t bytes = (job == RAY ? 2*N : SIZE) * sizeof(*b);
        double scalar = 0;
        printf("%-18s", labels[job]);
        for (size_t i = 0; i < count; i++) {
            const struct engine *e = engines[i];
            run(e, job);
            if (!i)
                memcpy(baseline, b, bytes);
            double us = median(e, job);
            if (us <= 0 || memcmp(baseline, b, bytes))
                return EXIT_FAILURE;
            if (!i)
                scalar = us;
            printf("  %s=%.2fus (%.2fx)", e->name, us, scalar/us);
        }
        putchar('\n');
    }
    return EXIT_SUCCESS;
}
