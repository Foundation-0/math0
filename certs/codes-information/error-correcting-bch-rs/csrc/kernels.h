#ifndef RS_KERNELS_H
#define RS_KERNELS_H

#include <stddef.h>
#include <stdint.h>

/* An immutable plan for unweighted evaluations at 3^i in GF(256), modulus
 * 0x11b. The first k points carry the systematic data. rs_create returns
 * NULL for invalid dimensions (require 1 <= k < n <= 255) or allocation
 * failure. A plan may be reused until rs_free. */
typedef struct rs_plan rs_plan;
rs_plan *rs_create(unsigned n, unsigned k);
void rs_free(rs_plan *p);

enum rs_isa { RS_SCALAR, RS_AVX2, RS_AVX512F, RS_AUTO };
int rs_available(int isa);  /* 1 when usable, 0 otherwise */

/* Shards are contiguous with width > 0 bytes each. Each byte offset is
 * an independent codeword. Supply disjoint inputs and outputs of the sizes
 * below. No alignment is required. Return 0 on success or -1 for invalid
 * parameters or an unavailable ISA. RS_AUTO permits a scalar fallback.
 *
 * rs_encode reads k data shards and writes n-k parity shards only.
 * rs_syndrome reads n shards and writes n-k shards, in increasing order
 * of the exponent in the dual Vandermonde matrix (starting at zero). */
int rs_encode(const rs_plan *p, int isa, size_t width, const uint8_t *data,
              uint8_t *parity);
int rs_syndrome(const rs_plan *p, int isa, size_t width, const uint8_t *word,
                uint8_t *syndromes);

#endif
