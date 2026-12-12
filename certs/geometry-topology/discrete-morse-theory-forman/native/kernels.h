#ifndef FORMAN_KERNELS_H
#define FORMAN_KERNELS_H

#include <stddef.h>
#include <stdint.h>

/* A batch is stored by column. Each lane is one independent check.
 * All pointers must be disjoint, with 0 <= begin <= end <= CAPACITY.
 * The batch size also exercises both vector remainders. */
enum { VERTICES = 13, TERMS = 4, COLUMNS = VERTICES, CAPACITY = 4099 };
typedef struct {
    uint32_t column[COLUMNS][CAPACITY];
} Batch;

/* The caller expands the complex into rows.
 * SQUARE: two rows of four signed incidences, grouped in columns 0..3
 * and 4..7. Pad unused entries with zero. Output is the composition
 * coefficient modulo 2^32. Zero certifies integer vanishing.
 * STAR: one multiplicity (0, 1 or 2) per vertex toggle, populated at
 * both endpoints of every pair. Output tests disjointness at this cell.
 * STEP: x, b, y, mate[x] are masks in [0,8191]. The fifth column is
 * present[b]. Output tests the move from x up to b and down to y.
 * Boolean outputs are UINT32_MAX on success, zero on rejection. */
enum Kernel { SQUARE, STAR, STEP, KERNELS };
typedef void KernelFn(const Batch *, uint32_t *, size_t begin, size_t end);
typedef struct {
    const char *name;
    KernelFn *run[KERNELS];
} Backend;

extern const Backend scalar, avx2, avx512f;
extern const Backend broken_scalar, broken_avx2, broken_avx512f;

#endif
