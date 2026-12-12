#include "engine.h"

#include <stdio.h>
#include <time.h>

enum { MATRIX, BELL, SHAPE, GROUPS, TRIALS = 7 };
static volatile uint64_t sink;

/* A sweep uses the same inputs, ordering and output space for each path.
   Only kernel work and the common loop overhead are inside the timer. */
static clock_t measure(const Corpus *d, const Kernels *k, size_t group, size_t repeat)
{
    static uint64_t out[MAX_WORDS];
    clock_t begin = clock();
    for (size_t r = 0; r < repeat; ++r) {
        if (group == MATRIX) {
            for (size_t i = 0; i < PAIRS; ++i) {
                const Pair *p = &d->pairs[i];
                k->triangle(p->n, p->stride, p->left, p->right, out);
                k->triangle(p->n, p->stride, p->right, p->left, out);
            }
        } else if (group == BELL) {
            k->touchard(TOUCHARD, d->lhs, d->b0, d->b1, d->p, out);
        } else {
            k->harper(HARPER, d->left, d->centre, d->right, out);
        }
    }
    clock_t end = clock();
    sink ^= out[0];
    if (begin == (clock_t)-1 || end == (clock_t)-1 || end < begin)
        fail("CPU clock unavailable");
    return end - begin;
}

static clock_t median(clock_t times[TRIALS])
{
    for (size_t i = 1; i < TRIALS; ++i) {
        clock_t t = times[i];
        size_t j = i;
        while (j && times[j - 1] > t) {
            times[j] = times[j - 1];
            --j;
        }
        times[j] = t;
    }
    return times[TRIALS / 2];
}

void benchmark(const Corpus *data)
{
    const char *const labels[] = {"Triangular", "Touchard", "Harper"};
    puts("CPU time per sweep, median of 7 trials, one thread");
    for (size_t g = 0; g < GROUPS; ++g) {
        size_t repeats[PATHS];
        clock_t times[PATHS][TRIALS];
        /* Warm each path and double until it takes at least 20 ms. */
        for (size_t k = 0; k < PATHS; ++k) {
            repeats[k] = 1;
            while (measure(data, paths[k], g, repeats[k]) < CLOCKS_PER_SEC / 50) {
                if (repeats[k] >= (1u << 25))
                    fail("insufficient timer resolution");
                repeats[k] *= 2;
            }
        }
        for (size_t trial = 0; trial < TRIALS; ++trial)
            for (size_t j = 0; j < PATHS; ++j) {
                size_t k = (trial + j) % PATHS;
                times[k][trial] = measure(data, paths[k], g, repeats[k]);
            }
        double base = 0;
        for (size_t k = 0; k < PATHS; ++k) {
            clock_t ticks = median(times[k]);
            if (ticks <= 0)
                fail("zero benchmark median");
            double us = 1e6 * (double)ticks / CLOCKS_PER_SEC / (double)repeats[k];
            if (k == 0)
                base = us;
            printf("%-11s %-8s %10.3f us  %5.2fx  (%zu sweeps/trial)\n",
                   labels[g], names[k], us, base / us, repeats[k]);
        }
    }
}
