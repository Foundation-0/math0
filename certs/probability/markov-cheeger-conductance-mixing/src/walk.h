#ifndef WALK_H
#define WALK_H

#include <stddef.h>
#include <stdint.h>

enum { MAX_N = 16, FIELDS = 10, GRAPHS = 32 };

typedef struct {
    int n, total, numerator, denominator, second;
    int grid, low, high;
    int degree[MAX_N], neighbour[MAX_N][MAX_N];
} Graph;

/* The ten output columns have stride count. Each lane is a subset mask. */
typedef void Kernel(const Graph *graph, const int32_t *masks, size_t count,
                    int32_t *out);

enum { DRIFT_WORDS = 39 };
typedef void Drift(float *out);
extern Drift drift;

enum Engine { SCALAR, AVX2, AVX512F, ENGINES };
typedef struct {
    enum Engine engine;
    const char *name;
    Kernel *run;
} Method;

extern Kernel scalar, avx2, avx512f;
extern const Method methods[ENGINES];
int supported(enum Engine engine);
Graph graph_at(int index);

#endif
