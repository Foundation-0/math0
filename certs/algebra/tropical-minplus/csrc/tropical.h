#ifndef TROPICAL_H
#define TROPICAL_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum trop_isa { TROP_SCALAR, TROP_AVX2, TROP_AVX512F, TROP_AUTO };
enum trop_mode { TROP_MIN, TROP_MAX };
enum trop_status { TROP_OK, TROP_INVALID, TROP_UNSUPPORTED, TROP_CYCLE };

/* Returns 1 if the requested implementation is available, 0 otherwise.
 * TROP_AUTO selects the widest supported implementation. */
int trop_supported(int isa);

/* Dense row-major matrices, positive dimensions, no padding. In TROP_MIN
 * the largest signed integer represents +infinity. In TROP_MAX the smallest
 * represents -infinity. The sentinel absorbs addition. A sum of two finite
 * entries saturates to the nearest finite value before reduction.
 *
 * Return codes are given by enum trop_status. Unsupported ISA requests and
 * invalid arguments leave out untouched. Callers must supply valid buffers
 * of the declared dimensions.
 *
 * GEMM computes out[m,n] = a[m,k] times b[k,n]. The output storage must be
 * disjoint from both inputs. The two inputs may share storage. */
int trop_gemm32(int isa, int maximize, size_t m, size_t n, size_t k,
                const int32_t *a, const int32_t *b, int32_t *out);
int trop_gemm64(int isa, int maximize, size_t m, size_t n, size_t k,
                const int64_t *a, const int64_t *b, int64_t *out);

/* Star computes the Floyd-Warshall recurrence on I plus a[n,n] with pivots
 * in increasing order. In-place operation is supported. An improving
 * diagonal returns TROP_CYCLE and leaves a partial result in out.
 *
 * Saturation can break associativity. Exact graph distances and cycle
 * detection require finite intermediate path sums to remain in range. */
int trop_star32(int isa, int maximize, size_t n, const int32_t *a, int32_t *out);
int trop_star64(int isa, int maximize, size_t n, const int64_t *a, int64_t *out);

#ifdef __cplusplus
}
#endif

#endif
