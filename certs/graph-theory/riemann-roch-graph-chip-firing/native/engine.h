#ifndef CHIP_FIRING_ENGINE_H
#define CHIP_FIRING_ENGINE_H

#include <stdint.h>

enum { MAX_N = 64, MAX_M = 1024, CAPACITY = 256, LIMIT = 100000 };

typedef struct {
    int n, m, q;
    int u[MAX_M], v[MAX_M];  /* Each undirected edge occurs once. */
} Graph;

typedef struct {
    int32_t d[MAX_N][CAPACITY], f[MAX_N][CAPACITY];
} Input;

typedef struct {
    int32_t e[MAX_N][CAPACITY], round[MAX_N][CAPACITY];
    int32_t before[CAPACITY], after[CAPACITY];
    int32_t effective[CAPACITY], reduced[CAPACITY];
} Output;

/* One graph per batch, one (divisor, script) pair per lane. The caller
   provides disjoint storage, a connected loopless graph within the bounds
   above and 1..CAPACITY lanes with |d|, |f| <= LIMIT. Only active cells
   are written. If e is negative away from q, only the root is marked.
   Otherwise the round is the simultaneous burning time, or -1 if unburnt. */
typedef void Engine(const Graph *, const Input *, Output *, int lanes);
Engine scalar, avx2, avx512f;

#endif
