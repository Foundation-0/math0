#ifndef MATROID_H
#define MATROID_H

#include <stddef.h>
#include <stdint.h>

enum mg_isa { MG_AUTO = -1, MG_SCALAR = 0, MG_AVX2 = 1, MG_AVX512F = 2 };
enum mg_status { MG_OK = 0, MG_INVALID = -1, MG_UNAVAILABLE = -2 };

/* A nonzero return means the ISA is usable here. Auto is always usable.
   mg_best returns the concrete ISA that auto selects. */
int mg_supported(int isa);
int mg_best(void);

/* Maximum-weight bases for a batch of instances with common priorities.
   Inputs are element-major, entry e*batch+i for element e of instance i.
   weights[0..n) are signed. Equal weights prefer lower element indices.
   Outputs ranks[0..batch) and bases[0..batch) must be disjoint from each
   other and from all inputs. Bit e of bases[i] indicates membership.
   Rank n means the whole ground set is independent.

   n <= 32 and batch <= SIZE_MAX / (32 * sizeof(uint32_t)).
   Empty buffers may be NULL. A zero batch needs no buffers. No output
   is written on a reported error. Callers must allocate buffers of
   the specified lengths.

   Each column is a vector of 32 binary coordinates, packed low bit first. */
int mg_linear(int isa, size_t batch, uint32_t n, const uint32_t *columns,
              const int32_t *weights, uint32_t *ranks, uint32_t *bases);

/* Undirected multigraph on 1..32 vertices numbered from 0.
   Self-loops and parallel edges are allowed. */
int mg_graphic(int isa, size_t batch, uint32_t n, uint32_t vertices,
               const uint32_t *u, const uint32_t *v, const int32_t *weights,
               uint32_t *ranks, uint32_t *bases);

#endif
