#ifndef OP_KERNELS_H
#define OP_KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum op_isa { OP_SCALAR, OP_AVX2, OP_AVX512F, OP_AUTO };
enum op_family { OP_CHEBYSHEV_T, OP_LEGENDRE, OP_HERMITE_H };
enum op_status { OP_OK, OP_INVALID, OP_UNSUPPORTED, OP_OVERFLOW };

/* Returns 1 for a usable implementation. Auto selects the widest usable ISA. */
int op_supported(int isa);

/*
 * All routines require non-null pointers and disjoint input/output storage.
 * Arrays need only natural alignment. On error no output elements change.
 * OP_OVERFLOW means a conservative intermediate bound exceeds INT64_MAX.
 *
 * For each of count points, evaluate sum_{k=0}^degree coeff[k] F_k(x),
 * where F_k(x) is q^k times T_k(x/q), k! P_k(x/q) or H_k(x/q).
 * q must be a power of two in [1,32768], and degree must be in [0,64].
 * A common binary point on the coefficients carries through to the result.
 */
int op_clenshaw(int isa, int family, int q, int degree, const int32_t *coeff,
                const int32_t *x, size_t count, int64_t *out);

/*
 * Discrete Chebyshev transform on j=0,...,nodes-1 (uniform Hahn measure).
 * Input and output matrices are row-major, with count independent columns.
 * out[k,i] = sum_j t_k(j) samples[j,i] where t_0=1, t_{-1}=0 and
 * t_{k+1}=(2k+1)(2j+1-nodes)t_k - k^2(nodes^2-k^2)t_{k-1}.
 * These are unnormalized projections, 0 <= degree < nodes <= 64.
 */
int op_transform(int isa, int nodes, int degree, const int32_t *samples,
                 size_t count, int64_t *out);

#endif
