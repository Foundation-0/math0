#ifndef REDUCE_H
#define REDUCE_H

#include <stddef.h>
#include <stdint.h>

/* The cap bounds each dense buffer by 128 MiB. */
#define F2_MAX_CELLS 32768

enum f2_isa { F2_SCALAR, F2_AVX2, F2_AVX512F };
enum f2_status {
    F2_OK, F2_ARGUMENT, F2_MEMORY, F2_ISA, F2_ORDER, F2_GRADING,
    F2_SQUARE, F2_BASIS, F2_PRODUCT, F2_LOW, F2_DUPLICATE
};

int f2_available(int isa);
const char *f2_message(int status);

/*
 * Use distinct contiguous buffers. Each matrix has n columns, each of
 * ceil(n/64) native uint64_t words with row i in bit i%64 of word i/64.
 * High padding bits must vanish. degree and low have n entries each.
 * A low of -1 denotes a zero column. Outputs are valid only on F2_OK.
 */
int f2_reduce(size_t n, const uint32_t *degree, const uint64_t *boundary,
              uint64_t *reduced, int32_t *low, int isa, int clearing);

/* Verify a supplied certificate independently of the reducer. */
int f2_verify(size_t n, const uint32_t *degree, const uint64_t *boundary,
              const uint64_t *basis, const uint64_t *reduced, const int32_t *low);

/*
 * Write intervals to two distinct n-entry buffers in increasing birth order.
 * Return their number through count. An essential interval has death -1.
 */
int f2_pairing(size_t n, const int32_t *low, int32_t *births, int32_t *deaths,
               size_t *count);

#endif
