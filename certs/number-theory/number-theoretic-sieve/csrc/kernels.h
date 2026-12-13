#ifndef NT_KERNELS_H
#define NT_KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum nt_isa { NT_AUTO = -1, NT_SCALAR = 0, NT_AVX2 = 1, NT_AVX512F = 2 };
enum nt_result { NT_OK = 0, NT_INVALID = -1, NT_UNSUPPORTED = -2, NT_NO_MEMORY = -3 };

/* Explicitly requested paths never silently fall back. */
int nt_supported(int isa);

/* All output buffers must be disjoint. Supply n/8 + 1 bytes for bits
   (low bit first, zero padding), n + 1 elements for mu and phi. Tables
   include 0, with mu[0] = phi[0] = 0. Sums include n. */
int nt_sieve(int isa, uint32_t n, uint8_t *bits, int8_t *mu, uint32_t *phi,
             uint64_t *pi, int64_t *mertens, uint64_t *totient_sum);

/* Use 7 or 12 bases. Supply count disjoint input and output elements.
   Writes 1 for primes and 0 for composites, 0 and 1. */
int nt_mr(int isa, int bases, const uint64_t *values, size_t count, uint8_t *out);

#endif
