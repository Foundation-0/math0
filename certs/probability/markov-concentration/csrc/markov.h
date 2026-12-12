#ifndef MARKOV_H
#define MARKOV_H

#include <stddef.h>
#include <stdint.h>

#define MC_SCALE INT32_C(1073741824)
#define MC_MAX_STATES 4096

enum mc_isa { MC_SCALAR, MC_AVX2, MC_AVX512F };
struct mc_cut {
    int64_t flow;  /* Q60 stationary flow leaving the set */
    int64_t mass;  /* Q30 stationary mass of the set */
};

int mc_supported(int isa);

/*
 * Return 1 on success, 0 for an unsupported ISA or invalid input.
 * Callers provide disjoint, correctly sized buffers. Discard output on error.
 * n is in [1, MC_MAX_STATES]. The n-by-n matrix p is row major.
 * Each vector and each row encodes a distribution with sum MC_SCALE.
 */
int mc_step(int isa, size_t n, const int32_t *p, const int32_t *v, int64_t *out);
int mc_l1(int isa, size_t n, const int32_t *v, const int32_t *w, int64_t *out);

/* Optional mass-preserving projection of a Q60 step result back to Q30. */
int mc_project(size_t n, const int64_t *raw, int32_t *out);

/*
 * n is in [2,64]. pi must be positive and stationary for p.
 * masks and out each have count elements. Bit i denotes state i.
 * Each set is nonempty and proper. Conductance is flow/(mass*MC_SCALE).
 */
int mc_scan(int isa, size_t n, const int32_t *p, const int32_t *pi,
            size_t count, const uint64_t *masks, struct mc_cut *out);

#endif
