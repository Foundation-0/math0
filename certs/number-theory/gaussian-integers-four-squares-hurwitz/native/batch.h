#ifndef BATCH_H
#define BATCH_H

#include <stddef.h>
#include <stdint.h>

/* Eight signed input columns in [-64,64], sixteen output columns.
   Stride in elements, n <= stride. Input and output must be disjoint. */
typedef void kernel(const int32_t *in, int32_t *out, size_t stride, size_t n);
kernel scalar;
kernel avx2;
kernel avx512f;

#endif
