#include "kernel.h"
#include <stdio.h>
#include <stdlib.h>

static void require(int ok, int line)
{
    if (!ok) {
        fprintf(stderr, "native check failed at line %d\n", line);
        exit(EXIT_FAILURE);
    }
}
#define CHECK(expr) require((expr), __LINE__)

static void exercise(int isa, size_t n)
{
    enum { T = 5 };
    int64_t *step = calloc(n * T, sizeof *step);
    int64_t *atom = calloc(n * T, sizeof *atom);
    int64_t *drift = calloc(n * T, sizeof *drift);
    int64_t *end = calloc(n, sizeof *end), *peak = calloc(n, sizeof *peak);
    struct mc_stats result;
    CHECK(step && atom && drift && end && peak);
    CHECK(mc_paths(isa, n, 0, -9, -9, NULL, end, peak, &result) == MC_OK);
    CHECK(result.hits == n && result.sum == -9 * (int64_t)n);
    CHECK(mc_drift(isa, n, 0, NULL, NULL, NULL) == MC_OK);
    CHECK(mc_drift(isa, n, T, step, atom, drift) == MC_OK);

    for (size_t i = 0; i < n; ++i) {
        int64_t x = (int64_t)i * 2 - (int64_t)n + 1;
        step[i] = x;
        step[n+i] = drift[n+i] = -x;
        for (size_t t = 1; t < T; ++t)
            atom[t*n+i] = (int64_t)i;
    }
    CHECK(mc_paths(isa, n, T, 10, 11, step, end, peak, &result) == MC_OK);
    CHECK(result.hits == n/2 && result.sum == 10 * (int64_t)n);
    for (size_t i = 0; i < n; ++i)
        CHECK(end[i] == 10 && peak[i] == (step[i] > 0 ? 10 + step[i] : 10));
    CHECK(mc_drift(isa, n, T, step, atom, drift) == MC_OK);
    ++drift[2*n-1];
    CHECK(mc_drift(isa, n, T, step, atom, drift) == MC_CONDITIONAL);
    --drift[2*n-1];
    if (n > 1) {
        for (size_t i = 0; i < n; ++i) {
            drift[i] = 1;
            CHECK(mc_drift(isa, n, T, step, atom, drift) == MC_UNPREDICTABLE);
            drift[i] = 0;
        }
        atom[n+1] = 0;
        CHECK(mc_drift(isa, n, T, step, atom, drift) == MC_FILTRATION);
    }
    for (size_t i = 0; i < n; ++i) {
        step[i] = INT64_MIN;
        step[n+i] = -1;
        CHECK(mc_paths(isa, n, 2, 0, 0, step, end, peak, &result) == MC_OVERFLOW);
        step[i] = INT64_MAX;
        step[n+i] = 1;
        CHECK(mc_paths(isa, n, 2, 0, 0, step, end, peak, &result) == MC_OVERFLOW);
        step[i] = step[n+i] = 0;
    }
    free(peak);
    free(end);
    free(drift);
    free(atom);
    free(step);
}

int main(void)
{
    int64_t end, peak;
    struct mc_stats result;
    CHECK(mc_paths(-1, 1, 0, 0, 0, NULL, &end, &peak, &result) == MC_UNSUPPORTED);
    CHECK(mc_paths(MC_AUTO, 1, SIZE_MAX, 0, 0, NULL, &end, &peak, &result) == MC_ARGUMENT);
    CHECK(mc_drift(MC_AUTO, SIZE_MAX, 0, NULL, NULL, NULL) == MC_ARGUMENT);
    for (int isa = MC_AUTO; isa <= MC_AVX512F; ++isa) {
        if (mc_available(isa)) {
            for (size_t n = 1; n <= 33; ++n)
                exercise(isa, n);
        }
    }
    puts("native checks passed");
    return EXIT_SUCCESS;
}
