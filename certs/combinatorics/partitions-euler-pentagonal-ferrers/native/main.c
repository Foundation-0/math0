#define _POSIX_C_SOURCE 200809L
#include "engine.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static FILE *report;

void require(int ok, const char *what)
{
    if (!ok) {
        fprintf(stderr, "verification failed: %s\n", what);
        exit(EXIT_FAILURE);
    }
}

double now_seconds(void)
{
    struct timespec ts;
    require(clock_gettime(CLOCK_MONOTONIC, &ts) == 0, "monotonic clock");
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

const char *backend_name(enum backend mode)
{
    const char *const names[] = {"scalar", "avx2", "avx512f"};
    return names[mode];
}

void report_coefficient(unsigned n, unsigned modulus, uint64_t coefficient)
{
    if (report)
        fprintf(report, "p %u %u %" PRIu64 "\n", n, modulus, coefficient);
}

void report_histogram(unsigned n, unsigned modulus, unsigned bucket,
                      int32_t rank_count, int32_t crank_count)
{
    if (report)
        fprintf(report, "h %u %u %u %" PRId32 " %" PRId32 "\n",
                n, modulus, bucket, rank_count, crank_count);
}

int main(int argc, char **argv)
{
    const int benchmark = argc == 2 && strcmp(argv[1], "--bench") == 0;
    if (argc == 3 && strcmp(argv[1], "--report") == 0) {
        report = fopen(argv[2], "wb");
        require(report != NULL, "cannot open report");
    } else {
        require(argc == 1 || benchmark, "usage: verify [--bench | --report FILE]");
    }

#if defined(__x86_64__) || defined(__i386__)
    /* The compiler's CPUID helpers account for OS vector state support. */
    __builtin_cpu_init();
    const int available[] = {
        1, __builtin_cpu_supports("avx2") && __builtin_cpu_supports("popcnt"),
        __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("popcnt")
    };
#else
    const int available[] = {1, 0, 0};
#endif
    for (enum backend mode = SCALAR; mode <= AVX512; ++mode) {
        if (!available[mode]) {
            if (report) fprintf(report, "skip %s\n", backend_name(mode));
            printf("skip %s (unsupported)\n", backend_name(mode));
            continue;
        }
        if (report) fprintf(report, "backend %s\n", backend_name(mode));
        series_check(mode, benchmark);
        ferrers_check(mode, benchmark);
    }
    if (report)
        require(!ferror(report) && fclose(report) == 0, "cannot save report");
    return EXIT_SUCCESS;
}
