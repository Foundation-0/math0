#ifndef KERNELS_H
#define KERNELS_H

#include <stdint.h>

enum { LANES = 8, MAX_VERTICES = 17, MAX_VALUE = 64 };
typedef struct { uint64_t bits[LANES]; } Batch;

/* A lane holds one colour. Graphs are symmetric, with zero diagonal and
   vertices 0..n-1. A set has bit x-1 for x. Bits outside the domain are zero.
   The caller supplies 1 <= n <= MAX_VERTICES or MAX_VALUE respectively. */
typedef struct {
    /* One row for each increasing pair or triple drawn from 0..n-2,
       in lexicographic order. A set bit completes the clique above its prefix. */
    Batch tri[120];     /* choose(16, 2) */
    Batch quad[560];    /* choose(16, 3) */
} Cliques;

typedef struct {
    /* AP row d-1 contains starting points for common difference d.
       Sum row x-1 contains y >= x with x, y, x+y all in the set. */
    Batch ap3[31], ap4[21], sum[32];
} Patterns;

typedef struct {
    const char *name;
    void (*graph)(unsigned n, const Batch *adj, Cliques *out);
    void (*set)(unsigned n, const Batch *members, Patterns *out);
} Kernel;

extern const Kernel scalar, avx2, avx512f;

#endif
