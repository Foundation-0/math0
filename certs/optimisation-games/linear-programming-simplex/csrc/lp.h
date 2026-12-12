#ifndef LP_H
#define LP_H

#include <stddef.h>
#include <stdint.h>

enum lp_isa { LP_AUTO = 0, LP_SCALAR, LP_AVX2, LP_AVX512F };
enum lp_status {
    LP_OK = 0,
    LP_INVALID,
    LP_UNSUPPORTED,
    LP_OVERFLOW,
    LP_INEXACT,
    LP_MISMATCH
};

/* Auto selects the widest available backend. Explicit requests never execute
   instructions unsupported by the processor or operating system. */
int lp_supported(int isa);

/* All extents and the common fixed-point scale must be positive. The caller
   supplies contiguous buffers of the stated sizes. Outputs must be disjoint
   from each other and all inputs. Discard outputs on any error. Products,
   partial sums and pivot numerators must all fit signed 64 bits. */

/* A is m by n, row-major. b, y, p have m entries and c, x, q have n.
   For encoded inputs S times the real values, the residuals have scale S^2.
   Accumulate each dot in index order from zero, then subtract. */
int lp_residuals(int isa, size_t m, size_t n, int64_t scale,
                 const int64_t *a, const int64_t *b, const int64_t *c,
                 const int64_t *x, const int64_t *y, int64_t *p, int64_t *q);

/* Exact raw sum of u[i] * v[i] in index order. No rounding or rescaling. */
int lp_dot(int isa, size_t n, const int64_t *u, const int64_t *v, int64_t *out);

/* Also require x, y, p, q >= 0, y.p = 0 and x.q = 0. The dots have scale S^3. */
int lp_verify_optimal(int isa, size_t m, size_t n, int64_t scale,
                      const int64_t *a, const int64_t *b, const int64_t *c,
                      const int64_t *x, const int64_t *y, int64_t *p, int64_t *q);

/* Require y >= 0, q = A^T y >= 0 and b.y < 0. Both products have scale S^2. */
int lp_verify_farkas(int isa, size_t m, size_t n, int64_t scale, const int64_t *a,
                     const int64_t *b, const int64_t *y, int64_t *q);

/* x0 and d have n entries. Require both >= 0, p = S*b - A*x0 >= 0,
   ad = A*d <= 0 and c.d > 0. Both outputs have m entries at scale S^2. */
int lp_verify_unbounded(int isa, size_t m, size_t n, int64_t scale,
                        const int64_t *a, const int64_t *b, const int64_t *c,
                        const int64_t *x0, const int64_t *d, int64_t *p, int64_t *ad);

/* One nonpivot row of length n, including the right-hand side if present.
   k is zero-based. Both pivot[k] and prev must be nonzero.
   out[j] = (pivot[k] * row[j] - row[k] * pivot[j]) / prev, exactly. */
int lp_pivot(int isa, size_t n, size_t k, int64_t prev, const int64_t *row,
             const int64_t *pivot, int64_t *out);

/* Check an entire claimed row, including the eliminated entry. */
int lp_verify_pivot(int isa, size_t n, size_t k, int64_t prev, const int64_t *row,
                    const int64_t *pivot, const int64_t *claim);

#endif
