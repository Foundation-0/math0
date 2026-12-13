#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Throughput counts bytes read from the caller's input once per transform.
 * Allocate, build the plan, and verify results outside the timed region. */
enum { N = 24, K = 16, WIDTH = 65536, SAMPLES = 5 };
static uint8_t input[N * WIDTH];
static uint8_t reference[(N - K) * WIDTH];
static uint8_t output[(N - K) * WIDTH];

typedef int (*operation)(const rs_plan *, int, size_t, const uint8_t *, uint8_t *);

static void check(int ok)
{
    if (!ok) {
        fputs("benchmark failed: check CPU clock, plan, or kernel agreement\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static double measure(const rs_plan *plan, operation op, int isa, size_t bytes)
{
    check(!op(plan, isa, WIDTH, input, output));
    check(!memcmp(reference, output, sizeof(output)));
    double rates[SAMPLES];
    for (int trial = 0; trial < SAMPLES; ++trial) {
        clock_t start = clock(), stop;
        check(start != (clock_t)-1);
        size_t count = 0;
        double seconds;
        do {
            check(!op(plan, isa, WIDTH, input, output));
            ++count;
            stop = clock();
            check(stop != (clock_t)-1 && stop >= start);
            seconds = ((double)stop - (double)start) / CLOCKS_PER_SEC;
        } while (seconds < 0.05);
        check(!memcmp(reference, output, sizeof(output)));
        double rate = ((double)bytes / 1048576.0) * (double)count / seconds;
        int pos = trial;
        while (pos > 0 && rate < rates[pos - 1]) {
            rates[pos] = rates[pos - 1];
            --pos;
        }
        rates[pos] = rate;
    }
    return rates[SAMPLES / 2];
}

static void report(const rs_plan *plan, operation op, const char *name, size_t bytes)
{
    static const char *const labels[] = {"scalar", "AVX2", "AVX512F"};
    check(!op(plan, RS_SCALAR, WIDTH, input, reference));
    double baseline = 0;
    for (int isa = RS_SCALAR; isa <= RS_AVX512F; ++isa) {
        if (!rs_available(isa)) {
            printf("%-8s %-7s unavailable\n", name, labels[isa]);
            continue;
        }
        double rate = measure(plan, op, isa, bytes);
        if (isa == RS_SCALAR)
            baseline = rate;
        printf("%-8s %-7s %8.1f MiB/s %6.2fx\n", name, labels[isa], rate, rate / baseline);
    }
}

int main(void)
{
    rs_plan *plan = rs_create(N, K);
    check(plan != NULL);
    uint32_t state = 1;
    for (size_t i = 0; i < sizeof(input); ++i) {
        state = state * 1664525u + 1013904223u;
        input[i] = (uint8_t)(state >> 24);
    }
    printf("RS[%d,%d], %d bytes/shard, median of %d CPU-time samples, input rate\n",
           N, K, WIDTH, SAMPLES);
    report(plan, rs_encode, "encode", K * WIDTH);
    report(plan, rs_syndrome, "syndrome", N * WIDTH);
    rs_free(plan);
    return 0;
}
