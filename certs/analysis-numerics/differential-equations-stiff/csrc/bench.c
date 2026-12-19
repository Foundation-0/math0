#include "stiff.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N = 32768, LONG_RUN = 128, SAMPLES = 7, RK4_MARGIN = 4 };
static int64_t x[N], y[N], initial[N], history[N], state[N], prev[N];

static int by_time(const void *a, const void *b)
{
    double t = *(const double *)a, u = *(const double *)b;
    return (t > u) - (t < u);
}

static double seconds(int isa, int kernel, int steps, uint64_t *checksum)
{
    double times[SAMPLES];
    for (int trial = -1; trial < SAMPLES; ++trial) {
        memcpy(state, initial, sizeof state);
        memcpy(prev, history, sizeof prev);
        clock_t start = clock();
        int rc = STIFF_OK;
        if (kernel == RK4_MARGIN) {
            for (int k = 0; k < steps && rc == STIFF_OK; ++k)
                rc = stiff_margin(isa, STIFF_E_RK4, N, y, state);
        } else {
            rc = stiff_step(isa, kernel, N, steps, x, state, prev);
        }
        clock_t stop = clock();
        if (rc != STIFF_OK || start == (clock_t)-1 || stop <= start) {
            fputs("Kernel or clock failure\n", stderr);
            exit(EXIT_FAILURE);
        }
        if (trial >= 0)
            times[trial] = (double)(stop - start) / CLOCKS_PER_SEC;
    }
    *checksum = 0;
    for (size_t i = 0; i < N; ++i) {
        *checksum = *checksum * 31 + (uint64_t)state[i];
        if (kernel == STIFF_BDF2)
            *checksum = *checksum * 31 + (uint64_t)prev[i];
    }
    qsort(times, SAMPLES, sizeof times[0], by_time);
    return times[SAMPLES / 2];
}

static void report(int k, int steps)
{
    const char *isa_name[] = {"auto", "scalar", "avx2", "avx512f"};
    const char *labels[] = {"BE", "CN", "Radau2", "BDF2", "E_RK4"};
    uint64_t reference = 0;
    double scalar = 0;
    for (int isa = STIFF_SCALAR; isa <= STIFF_AVX512F; ++isa) {
        if (!stiff_supported(isa))
            continue;
        uint64_t checksum;
        double t = seconds(isa, k, steps, &checksum);
        if (isa == STIFF_SCALAR) {
            reference = checksum;
            scalar = t;
        } else if (checksum != reference) {
            fputs("Checksum mismatch\n", stderr);
            exit(EXIT_FAILURE);
        }
        printf("%5d  %-7s %-8s %10.2f   %5.2fx   %016" PRIx64 "\n",
               steps, labels[k], isa_name[isa], N * steps / t / 1e6, scalar / t, checksum);
    }
}

int main(void)
{
    for (int64_t i = 0; i < N; ++i) {
        x[i] = (i * 7919) % 32768;
        y[i] = (i * 97) % 255 - 127;
        initial[i] = (i & 1 ? -1 : 1) * (STIFF_LIMIT - 1234567*i);
        history[i] = initial[i] / 2;
    }
    printf("%d modes, median of %d CPU times\n", N, SAMPLES);
    puts("steps  kernel  path      Mupdates/s  speedup  checksum");
    for (int k = STIFF_BE; k <= STIFF_BDF2; ++k)
        report(k, 1);
    for (int k = STIFF_BE; k <= RK4_MARGIN; ++k)
        report(k, LONG_RUN);
    return 0;
}
