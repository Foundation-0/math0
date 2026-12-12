#ifndef NUMBER_GEOMETRY_GRAM_H
#define NUMBER_GEOMETRY_GRAM_H

#include <stddef.h>
#include <stdint.h>

enum gram_mode { GRAM_SCALAR, GRAM_AVX2, GRAM_AVX512F, GRAM_AUTO };
enum gram_status {
    GRAM_OK, GRAM_INVALID, GRAM_RANGE, GRAM_UNSUPPORTED, GRAM_FULL, GRAM_MISMATCH
};

int gram_available(int mode);

/* All functions use a symmetric row-major n x n matrix, 1 <= n <= 8.
 * Supply distinct buffers of the declared lengths. Discard outputs on error.
 * Batch coordinates have stride count, so coordinate i of vector j lives at
 * z[i*count+j]. q has count elements. GRAM_RANGE reports a failed bound.
 * With M = max(1,max |z|), each absolute row sum times M must fit signed
 * 32 bits, and sum |g_ij| times M^2 must fit signed 64 bits. M <= INT32_MAX.
 */
int gram_eval(int mode, size_t n, const int64_t *g, size_t count,
              const int64_t *z, int64_t *q);

/* The remaining functions require a positive definite matrix. Fraction-free
 * elimination admits entries through 2^20 in absolute value at every step.
 * Enumeration visits q <= limit including zero, for 0 <= limit <= 4096.
 * Output is row-major with capacity for cap vectors and no padding.
 */
int gram_enumerate(size_t n, const int64_t *g, int64_t limit,
                   size_t cap, int64_t *rows, size_t *count);

/* Check a nonempty, strictly lexicographically sorted row-major list.
 * mask == 0 selects a full shell, with minimal=1 to exclude shorter nonzero
 * vectors and relevant=0. A nonzero mask selects a shortest parity class
 * (bit i for coordinate i), requiring minimal=1 and its relevance claim.
 */
int gram_verify(int mode, size_t n, const int64_t *g, int64_t target,
                unsigned mask, int minimal, int relevant,
                size_t count, const int64_t *rows);

/* Screen rational targets a/h in basis coordinates by nearest planes.
 * a and z use batch layout. h must be positive. Numerators, h and residual
 * coordinates h*z-a have magnitude <= INT32_MAX. q stores q(h*z-a) and
 * hit[j] is 1 iff q[j] <= threshold. Half ties round toward +infinity.
 */
int gram_babai(int mode, size_t n, const int64_t *g, size_t count,
               const int64_t *a, int64_t h, int64_t threshold,
               int64_t *z, int64_t *q, uint8_t *hit);

#endif
