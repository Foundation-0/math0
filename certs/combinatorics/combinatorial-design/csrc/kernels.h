#ifndef DESIGN_KERNELS_H
#define DESIGN_KERNELS_H

#include <stdint.h>

enum cd_isa { CD_SCALAR, CD_AVX2, CD_AVX512F };
enum cd_kind { CD_HADAMARD, CD_SYMMETRIC, CD_SKEW, CD_INCIDENCE, CD_SRG };
enum cd_status { CD_UNAVAILABLE = -2, CD_ARGUMENT = -1, CD_INVALID = 0, CD_OK = 1 };
enum { CD_MAX_DIM = 128, CD_MAX_COUNT = 1048576 };

/* Returns 1 if this build and processor support the requested implementation. */
int cd_available(int isa);

/*
 * Callers supply disjoint row-major buffers of the indicated lengths.
 * Each dimension is in [1, CD_MAX_DIM]. Only incidence can be rectangular.
 * For Hadamard and conference, pass a=b=c=0. Output is M^T M.
 * For incidence, pass r, lambda, k. Output is M M^T.
 * For SRG, pass k, lambda, mu. Output is M^2.
 * Output has rows*rows entries and is guaranteed only on CD_OK.
 */
int cd_verify(int isa, int kind, int rows, int cols, int a, int b, int c,
              const int64_t *matrix, int64_t *gram);

/* Repeat an entire verification count times. Stop on the first failure. */
int cd_verify_repeat(int isa, int kind, int rows, int cols, int a, int b, int c,
                     const int64_t *matrix, int64_t *gram, int count);

/*
 * Compute Hx independently for count contiguous vectors of length n.
 * n is 12, 20 or 24. Each coordinate has magnitude at most INT64_MAX/n.
 * x and y are disjoint or identical. Both have count*n entries.
 * Both batch functions require 1 <= count <= CD_MAX_COUNT.
 */
int cd_paley(int isa, int n, int count, const int64_t *x, int64_t *y);

#endif
