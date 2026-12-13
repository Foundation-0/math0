#ifndef RINGS_H
#define RINGS_H

#include <stddef.h>
#include <stdint.h>

enum rings_isa { RINGS_SCALAR, RINGS_AVX2, RINGS_AVX512F };
enum rings_status {
    RINGS_OK = 0, RINGS_INVALID = -1, RINGS_RANGE = -2,
    RINGS_CAPACITY = -3, RINGS_UNSUPPORTED = -4
};

/* Returns one for an available implementation, zero otherwise.
   Other functions return a rings_status. Ignore output on error unless
   specified below. Caller-owned input and output arrays must be disjoint. */
int rings_supported(int isa);

/* Discriminant must fit int64_t. Reduction requires positive definiteness.
   Result [A,B,C,r,s,t,u] means f(rx+sy,tx+uy) = Ax²+Bxy+Cy², ru-st=1. */
int rings_disc(int64_t a, int64_t b, int64_t c, int64_t *out);
int rings_reduce(int64_t a, int64_t b, int64_t c, int64_t out[7]);
int rings_discs(int isa, const int32_t *triples, int64_t *discs, size_t n);
int rings_reductions(int isa, const int32_t *triples, int64_t *results, size_t n);

/* Negative discriminants in [-10000,-3], congruent to 0 or 1 mod 4.
   Reduced primitive triples in lexicographic order. Pass NULL,0 for a
   count alone. On RINGS_CAPACITY the count gives the required capacity
   in triples. The batch function counts the same classes. */
int rings_forms(int32_t delta, int64_t *triples, size_t capacity, size_t *count);
int rings_classes(int isa, const int32_t *deltas, uint32_t *counts, size_t n);

/* Output is one iff x²+5y² equals the target (0 through 10000). */
int rings_norms(int isa, const uint32_t *targets, uint32_t *represented, size_t n);

/* x²-dy² must fit int64_t. Requires d>0 and x,y>=0. */
int rings_pell(int64_t d, int64_t x, int64_t y, int64_t *residual);

#endif
