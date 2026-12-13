#ifndef CHAOS_KERNELS_H
#define CHAOS_KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum chaos_isa {
    CHAOS_AUTO = 0, CHAOS_SCALAR = 1, CHAOS_AVX2 = 2, CHAOS_AVX512F = 3
};
enum chaos_map { CHAOS_DOUBLING = 0, CHAOS_TENT = 1 };
enum chaos_status { CHAOS_OK = 0, CHAOS_INVALID = -1, CHAOS_UNSUPPORTED = -2 };

/* Resolve AUTO to the widest available path. Explicit requests never fall back.
   Returns a concrete positive ISA or a negative status. */
int chaos_select(int isa);

/* Advance count independent states in place. Both count and q must be positive.
   Callers supply disjoint buffers of the indicated lengths. On error the
   buffers are unchanged. Zero steps validates the input without advancing. */

/* Each of x and y holds count residues in [0,q). */
int chaos_cat(int isa, uint32_t q, size_t count, size_t steps,
              uint32_t *x, uint32_t *y);

/* p holds count numerators in [0,q) for doubling or [0,q] for the tent.
   symbols[t * count + i] is 1 iff 2*p[i] >= q BEFORE step t, else 0.
   Allocate steps * count bytes for symbols. It can be NULL for zero steps. */
int chaos_shift(int isa, int map, uint32_t q, size_t count, size_t steps,
                uint32_t *p, uint8_t *symbols);

#endif
