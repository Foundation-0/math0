#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <string.h>

/* CPU time, one thread. Each round rotates which path runs first.
   Work is identical across paths, with all setup outside timed regions. */
enum { ROWS = 8193, ORDER = 24, SAMPLES = 7, TASKS = 5 };
static Sites left[ROWS], right[ROWS], words[ROWS];
static Product outputs[ROWS];
static uint8_t identity[ROWS];
static const int64_t *table, *large_table;
static int64_t flags[ROWS];
static int64_t triples[MAX_ORDER*MAX_ORDER*MAX_ORDER], errors[MAX_EQUATIONS];

static void setup(void) {
    for (int i = 0; i < ROWS; ++i) {
        int value = i;
        for (int j = 0; j < WIDTH; ++j) {
            left[i].v[j] = (uint8_t)((i+j)%8);
            right[i].v[j] = (uint8_t)((8+i/8-j)%8);
            words[i].v[j] = (uint8_t)(value%4);
            value /= 4;
        }
    }
}

static void validate(size_t count, const Engine *engines, const Equations *eq) {
    static Product products[ROWS];
    static uint8_t inverse[ROWS];
    static int64_t fixed[ROWS];
    static const int64_t zero[MAX_EQUATIONS] = {0};
    engines[0].compose(ROWS, left, right, products, inverse);
    engines[0].fixed(ROWS, words, right[0], fixed);
    for (size_t j = 0; j < count; ++j) {
        engines[j].compose(ROWS, left, right, outputs, identity);
        engines[j].fixed(ROWS, words, right[0], flags);
        /* Both tables were already checked during replay. */
        engines[j].associate(MAX_ORDER, large_table, triples);
        for (size_t i = 0; i < MAX_ORDER*MAX_ORDER*MAX_ORDER; ++i)
            if (triples[i]) {
                fputs("large benchmark validation failed\n", stderr);
                exit(EXIT_FAILURE);
            }
        engines[j].residuals(eq, errors);
        if (memcmp(products, outputs, sizeof(outputs)) ||
            memcmp(inverse, identity, sizeof(identity)) ||
            memcmp(fixed, flags, sizeof(flags)) ||
            memcmp(zero, errors, eq->count*sizeof(*errors))) {
            fputs("benchmark validation failed\n", stderr);
            exit(EXIT_FAILURE);
        }
    }
}

static double timed(int task, const Engine *engine, const Equations *eq) {
    const int runs[TASKS] = {256, 256, 256, 4, 8192};
    int iterations = runs[task];
    clock_t start = clock();
    for (int i = 0; i < iterations; ++i) {
        switch (task) {
        case 0:
            engine->compose(ROWS, left, right, outputs, identity);
            break;
        case 1:
            engine->fixed(ROWS, words, right[0], flags);
            break;
        case 2:
            engine->associate(ORDER, table, triples);
            break;
        case 3:
            engine->associate(MAX_ORDER, large_table, triples);
            break;
        case 4:
            engine->residuals(eq, errors);
            break;
        }
    }
    clock_t end = clock();
    if (start == (clock_t)-1 || end <= start) {
        fputs("insufficient clock resolution\n", stderr);
        exit(EXIT_FAILURE);
    }
    return (double)(end-start) * (1e6/CLOCKS_PER_SEC) / iterations;
}

static double median(double *v) {
    for (int i = 1; i < SAMPLES; ++i)
        for (int j = i; j > 0 && v[j-1] > v[j]; --j) {
            double t = v[j-1];
            v[j-1] = v[j];
            v[j] = t;
        }
    return v[SAMPLES/2];
}

void benchmark(size_t count, const Engine *engines, const Equations *eq,
               const int64_t *small, const int64_t *large) {
    table = small;
    large_table = large;
    const char *labels[TASKS] = {"compose_inverse","fixed","associate_24","associate_120","equations"};
    setup();
    validate(count, engines, eq);
    printf("benchmark median CPU us/batch, samples=%d rows=%d orders=%d,%d equations=%zu\n",
           SAMPLES, ROWS, ORDER, MAX_ORDER, eq->count);
    for (int t = 0; t < TASKS; ++t) {
        double samples[MAX_ENGINES][SAMPLES];
        for (size_t j = 0; j < count; ++j)
            (void)timed(t, engines+j, eq);
        for (int s = 0; s < SAMPLES; ++s)
            for (size_t j = 0; j < count; ++j) {
                size_t path = (j+s)%count;
                samples[path][s] = timed(t, engines+path, eq);
            }
        double scalar = median(samples[0]);
        printf("%s scalar=%.4f", labels[t], scalar);
        for (size_t j = 1; j < count; ++j) {
            double result = median(samples[j]);
            printf(" %s=%.4f (%.2fx)", engines[j].name, result, scalar/result);
        }
        putchar('\n');
    }
}
