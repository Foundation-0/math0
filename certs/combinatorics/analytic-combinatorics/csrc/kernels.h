#ifndef AC_KERNELS_H
#define AC_KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum ac_isa { AC_SCALAR = 0, AC_AVX2 = 1, AC_AVX512F = 2 };
enum ac_status { AC_OK = 0, AC_INVALID = -1, AC_UNSUPPORTED = -2 };
enum { AC_PRIMES = 8, AC_LIMBS = 4, AC_MAX_COUNT = 65536 };

/* Reports availability in this build on the current CPU. No fallback to a
 * different path is implicit. Define AC_SCALAR_ONLY to omit vector code. */
int ac_supported(int isa);

/* Lanes are numbered from zero. An invalid lane returns zero. */
uint32_t ac_prime(unsigned lane);

/* count includes degree zero and must be in [1, AC_MAX_COUNT]. Each
 * residue array contains count * AC_PRIMES elements. For coefficient n,
 * slot n * AC_PRIMES + lane holds its least nonnegative residue modulo
 * ac_prime(lane). Only natural alignment is required.
 *
 * All pointers must be non-null. Output must be disjoint from the input
 * arrays, which may overlap each other. On a nonzero return the output
 * is unchanged. The caller is responsible for buffer sizes. */

/* Compute p(0) through p(count - 1) using generalized pentagonal numbers. */
int ac_partitions(int isa, size_t count, uint32_t *out);

/* Compute the product of two series modulo x^count in all eight rings. */
int ac_convolve(int isa, size_t count, const uint32_t *a,
                const uint32_t *b, uint32_t *out);

/* Reconstruct the unique integer in [0, product of primes) per coefficient.
 * Each coefficient uses AC_LIMBS consecutive uint64_t words, low word first.
 * Recovery as a full integer requires a separate bound on the coefficient. */
int ac_reconstruct(size_t count, const uint32_t *residues, uint64_t *out);

#endif
