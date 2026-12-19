#ifndef ENGINE_H
#define ENGINE_H

#include <stddef.h>
#include <stdint.h>

/* All n are odd, 3 <= n <= UINT64_MAX. Arrays have count elements.
   flip is negative iff the original a and n are both 3 modulo 4.
   strong is 1 for passes (including trivial bases), 0 for witnesses. */
typedef void jacobi_batch(const int64_t *a, const uint64_t *n,
                          int64_t *j, int64_t *flip, size_t count);
typedef void power_batch(const uint64_t *a, const uint64_t *n,
                         uint64_t *euler, uint64_t *strong, size_t count);

jacobi_batch jacobi_scalar, jacobi_avx2, jacobi_avx512;
power_batch power_scalar, power_avx2, power_avx512;

#endif
