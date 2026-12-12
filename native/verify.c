#include "checks.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void execute(const struct engine *e, struct test *t)
{
    if (t->polys)
        e->evaluate(t->polys, t->result);
    else
        e->dot(&t->dots, t->result);
}

static int equal(const struct test *t, const int64_t *reference)
{
    return memcmp(t->result, reference, t->count * sizeof(int64_t)) == 0;
}

static int mutations(const struct engine *e, struct test *t)
{
    int count = 0;
    for (int g = 0; g < t->groups; ++g) {
        for (int lane = 0; lane < LANES; ++lane) {
            const struct fault *f = &t->faults[g][lane];
            require(f->target != NULL, "missing mutation target");
            memcpy(t->result, t->expected, t->count * sizeof(int64_t));
            ++*f->target;
            execute(e, t);
            require(!equal(t, t->expected), "undetected input fault");
            require(t->result[f->word] == t->expected[f->word] + f->delta,
                    "unexpected mutation response");
            --*f->target;
            ++count;
        }
    }
    if (t->polys) {
        for (int k = 7; k <= 41; k += 34) {
            /* Phi_105 occurs only for n = 105, where |x| <= 1. */
            int64_t *c = &t->polys->phi[105].coeff[k];
            memcpy(t->result, t->expected, t->count * sizeof(int64_t));
            ++*c;
            require(!factorization_ok(t->polys, 105), "undetected coefficient fault");
            execute(e, t);
            require(!equal(t, t->expected), "undetected Horner fault");
            --*c;
            ++count;
        }
    }
    execute(e, t);
    require(equal(t, t->expected), "baseline after mutation");
    return count;
}

enum { SAMPLES = 7 };

static double measure(const struct engine *e, struct test *t, int loops)
{
    clock_t start = clock();
    for (int j = 0; j < loops; ++j)
        execute(e, t);
    clock_t end = clock();
    require(start != (clock_t)-1 && end >= start, "process clock");
    require(equal(t, t->baseline), "benchmark result");
    return (double)(end - start) / CLOCKS_PER_SEC;
}

static int compare_time(const void *l, const void *r)
{
    double a = *(const double *)l, b = *(const double *)r;
    return (a > b) - (a < b);
}

/* Rotate engine order across samples. Calibration and all verification
   stay outside the measurements. */
static void benchmark(struct engine engines[3], int n, struct test *t)
{
    double times[3][SAMPLES];
    int loops[3];
    for (int i = 0; i < n; ++i) {
        loops[i] = 1;
        while (measure(&engines[i], t, loops[i]) < 0.012) {
            require(loops[i] < (1 << 26), "timer resolution");
            loops[i] *= 2;
        }
    }
    for (int r = 0; r < SAMPLES; ++r) {
        for (int j = 0; j < n; ++j) {
            int i = (r + j) % n;
            times[i][r] = measure(&engines[i], t, loops[i]) / loops[i];
        }
    }
    for (int i = 0; i < n; ++i) {
        qsort(times[i], SAMPLES, sizeof(double), compare_time);
        double seconds = times[i][SAMPLES / 2];
        require(seconds > 0, "zero duration");
        printf("%-12s %-8s median_us=%.3f speedup=%.3fx loops=%d samples=%d\n",
               t->name, engines[i].name, seconds * 1e6,
               times[0][SAMPLES / 2] / seconds, loops[i], SAMPLES);
    }
}

int main(int argc, char **argv)
{
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench") != 0)) {
        fprintf(stderr, "usage: %s [--bench]\n", argv[0]);
        return EXIT_FAILURE;
    }
    struct engine engines[3];
    int n = available(engines);
    struct test tests[] = {
        {.name = "convolution"}, {.name = "Horner"}, {.name = "Ramanujan"}
    };
    setup(&tests[0], &tests[1], &tests[2]);
    for (int i = 0; i < n; ++i) {
        int killed = 0, words = 0;
        for (size_t j = 0; j < sizeof(tests) / sizeof(*tests); ++j) {
            struct test *t = &tests[j];
            /* Poison every output so omissions cannot reuse earlier results. */
            for (int k = 0; k < t->count; ++k)
                t->result[k] = ~t->expected[k];
            execute(&engines[i], t);
            require(equal(t, t->expected), t->name);
            if (i == 0)
                memcpy(t->baseline, t->result, t->count * sizeof(int64_t));
            require(equal(t, t->baseline), "bitwise scalar comparison");
            words += t->count;
            killed += mutations(&engines[i], t);
        }
        printf("%-8s words=%d differing_bits=0 mutations_rejected=%d PASS\n",
               engines[i].name, words, killed);
    }
    for (size_t j = 0; j < sizeof(tests) / sizeof(*tests); ++j) {
        struct test *t = &tests[j];
        if (argc == 2)
            benchmark(engines, n, t);
        free(t->dots.terms);
        free(t->dots.offset);
        free(t->result);
        free(t->baseline);
        free(t->expected);
    }
    return EXIT_SUCCESS;
}
