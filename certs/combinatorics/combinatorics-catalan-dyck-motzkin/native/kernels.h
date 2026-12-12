#ifndef KERNELS_H
#define KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum { STEPS = 18, MASKS = 1 << STEPS, TERMS = 32, PAD = TERMS - 1 };

/* Step zero is the least significant bit. A set bit means up.
   The empty prefix counts towards the minimum. */
typedef struct {
    int64_t low[MASKS];
    int64_t height[MASKS];
    int64_t peaks[MASKS];
    int64_t below[MASKS];
} Paths;

/* Catalan numbers start at PAD. The preceding zeros give C[j] = 0
   for j < 0 when several convolution lengths share a vector. */
typedef struct {
    int64_t cat[PAD + TERMS];
    int64_t choose[TERMS / 2][TERMS];  /* [k][n] = binom(n, 2k) */
} Inputs;

typedef struct {
    int64_t segner[TERMS];   /* C[n+1] */
    int64_t motzkin[TERMS];  /* M[n] */
} Sums;

/* Internal, bounded kernels. Path batches have count <= MASKS and
   length <= STEPS. Sequence batches cover n in [0, count), count <= TERMS.
   Operands are the nonnegative tables above. All sums fit in int64_t. */
typedef struct {
    const char *name;
    void (*paths)(const uint64_t *words, size_t count, unsigned length, Paths *out);
    void (*sums)(const Inputs *in, size_t count, Sums *out);
} Engine;

enum { MAX_ENGINES = 3 };
const Engine *dispatch(void);
size_t available(const Engine *engines[MAX_ENGINES]);

#endif
