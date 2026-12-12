#ifndef KERNEL_H
#define KERNEL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Each entry is a contiguous vector of w independent instances, w % 8 == 0.
   Callers prove that every absolute product sum fits in INT64_MAX. */
typedef struct {
    size_t m, k, n, w;
    int64_t *a, *b, *out;
    bool narrow;
} Product;

typedef struct {
    const char *name;
    void (*multiply)(const Product *);
} Engine;

/* Ascending capability, scalar first. */
size_t engines(Engine available[3]);

#endif
