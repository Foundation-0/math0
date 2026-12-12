#ifndef PRIMALITY_ENGINE_H
#define PRIMALITY_ENGINE_H

#include <stddef.h>
#include <stdint.h>

enum backend { SCALAR, AVX2, AVX512F };
int available(enum backend b);
enum backend fastest(void);

/* Each batch has count independent lanes. Select an available backend.
 * For modular operations, n is odd and >= 3. MR returns 1 for a strong
 * pass, 0 for rejection (including base % n == 0). */
void pow32(enum backend b, size_t count, const uint32_t *n, const uint32_t *base,
           const uint32_t *exp, uint32_t *out);
void pow64(enum backend b, size_t count, const uint64_t *n, const uint64_t *base,
           const uint64_t *exp, uint64_t *out);
void mr32(enum backend b, size_t count, const uint32_t *n, const uint32_t *base,
          uint32_t *out);
void mr64(enum backend b, size_t count, const uint64_t *n, const uint64_t *base,
          uint64_t *out);

/* Flags are 0 or 1. All unsigned input triples/pairs are defined.
 * n >= 3, F*R == n-1, F*F > n, gcd(F,R) == 1 */
void pock64(enum backend b, size_t count, const uint64_t *n, const uint64_t *f,
            const uint64_t *r, uint64_t *out);
/* n >= 3, 2 <= q < n, q divides n, and (q-1) divides (n-1).
 * The caller checks primality, parity, distinctness and completeness. */
void korselt64(enum backend b, size_t count, const uint64_t *n, const uint64_t *q,
               uint64_t *out);

#endif
