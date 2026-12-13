#include "test.h"

#include <inttypes.h>
#include <string.h>
#include <time.h>

enum { BATCHES = 64, TRIALS = 7, GRAPH_N = 17, SET_N = 34 };
static Batch graphs[BATCHES][GRAPH_N], sets[BATCHES];

static int order(const void *a, const void *b)
{
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static uint64_t measure(const Kernel *path, int graph, unsigned rounds)
{
    Cliques cliques = {0}, reference_graph = {0};
    Patterns patterns = {0}, reference_set = {0};
    clock_t start = clock();
    if (graph) {
        for (unsigned r = 0; r < rounds; ++r)
            for (unsigned b = 0; b < BATCHES; ++b)
                path->graph(GRAPH_N, graphs[b], &cliques);
    } else {
        for (unsigned r = 0; r < rounds; ++r)
            for (unsigned b = 0; b < BATCHES; ++b)
                path->set(SET_N, &sets[b], &patterns);
    }
    clock_t stop = clock();
    if (start == (clock_t)-1 || stop == (clock_t)-1 || stop <= start) {
        fputs("CPU clock unavailable or too coarse\n", stderr);
        exit(EXIT_FAILURE);
    }

    /* Consume the last batch and check it outside the timed region. */
    if (graph)
        scalar.graph(GRAPH_N, graphs[BATCHES - 1], &reference_graph);
    else
        scalar.set(SET_N, &sets[BATCHES - 1], &reference_set);
    if (memcmp(&cliques, &reference_graph, sizeof(cliques)) ||
        memcmp(&patterns, &reference_set, sizeof(patterns))) {
        fputs("Benchmark result mismatch\n", stderr);
        exit(EXIT_FAILURE);
    }
    return (uint64_t)(stop - start);
}

static void benchmark(int graph, unsigned rounds)
{
    uint64_t ticks[PATHS][TRIALS];
    for (unsigned p = 0; p < PATHS; ++p)
        (void)measure(paths[p], graph, rounds / 8);
    for (unsigned t = 0; t < TRIALS; ++t) {
        for (unsigned k = 0; k < PATHS; ++k) {
            unsigned p = (k + t) % PATHS;
            ticks[p][t] = measure(paths[p], graph, rounds);
        }
    }

    unsigned items = rounds * BATCHES * LANES;
    printf("%s, %u single-colour inputs per trial\n", graph ? "K17" : "Sets n=34", items);
    for (unsigned p = 0; p < PATHS; ++p) {
        qsort(ticks[p], TRIALS, sizeof(uint64_t), order);
        uint64_t median = ticks[p][TRIALS / 2];
        uint64_t scale = (uint64_t)CLOCKS_PER_SEC * items;
        uint64_t ps = (UINT64_C(1000000000000) * median + scale / 2) / scale;
        uint64_t ratio = (100 * ticks[0][TRIALS / 2] + median / 2) / median;
        printf("  %-7s %4" PRIu64 ".%03" PRIu64 " ns/input  %" PRIu64 ".%02" PRIu64 "x\n",
               paths[p]->name, ps / 1000, ps % 1000, ratio / 100, ratio % 100);
    }
}

int main(void)
{
    require_cpu();
    for (unsigned b = 0; b < BATCHES; ++b) {
        random_graph(GRAPH_N, graphs[b]);
        for (unsigned l = 0; l < LANES; ++l)
            sets[b].bits[l] = sample() & (bit(SET_N) - 1);
    }
    puts("Seven-trial CPU medians, one thread, speed relative to scalar");
    benchmark(1, 128);
    benchmark(0, 4096);
    return 0;
}
