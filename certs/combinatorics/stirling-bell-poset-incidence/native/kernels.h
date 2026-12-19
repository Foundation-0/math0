#ifndef KERNELS_H
#define KERNELS_H

#include <stddef.h>
#include <stdint.h>

#define MODULUS ((UINT64_C(1) << 61) - 1)

/* The output buffer must be disjoint from the inputs. No vector alignment
   is required. All lengths and strides are measured in uint64_t words. */
typedef struct {
    /* Lower triangular matrices of canonical residues modulo MODULUS.
       Each row has stride = n rounded up to eight. All unused cells,
       including those above the diagonal, contain zero. */
    void (*triangle)(size_t n, size_t stride, const uint64_t *a,
                     const uint64_t *b, uint64_t *out);

    /* Both batch sizes are multiples of eight. Touchard returns
       (lhs - b0 - b1) modulo p from canonical residues, 2 <= p <= MODULUS. */
    void (*touchard)(size_t count, const uint64_t *lhs, const uint64_t *b0,
                     const uint64_t *b1, const uint64_t *p, uint64_t *out);

    /* Each input has three planes of count base-2^30 digits, least
       significant plane first. Output one if centre^2 > left*right. */
    void (*harper)(size_t count, const uint64_t *left, const uint64_t *centre,
                   const uint64_t *right, uint64_t *out);
} Kernels;

extern const Kernels scalar, avx2, avx512;

#endif
