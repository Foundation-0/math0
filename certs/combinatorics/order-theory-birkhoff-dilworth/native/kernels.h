#ifndef KERNELS_H
#define KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum task {
    CLOSURE, ANTICHAIN, CHAIN, PARTITION, DISTRIBUTIVE, IDEAL, LYM, TASKS
};

/* Each job has at most 64 vertices. Columns in sets and output buffers
   are padded to eight words. A partition has n rows of count columns.
   For other tasks count is the number of input sets or output masks. */
typedef struct {
    size_t n, count;
    uint64_t rows[64], *sets;
    /* Zero-padded, 64 entries per row. Every vertex index fits in six bits. */
    uint8_t *meet, *join;
    int64_t scale;
} Batch;

typedef void (*Kernel)(const Batch *, uint64_t *);

typedef struct {
    const char *name;
    Kernel run[TASKS];
} Engine;

static inline uint64_t bit(size_t i) { return UINT64_C(1) << i; }

extern const Engine scalar;
size_t engines(const Engine **selected);

#endif
