#ifndef KERNEL_H
#define KERNEL_H

#include <stddef.h>
#include <stdint.h>

enum { CAPACITY = 128 * 13, MAX_ENGINES = 3, BIBO = 1, FVT = 2 };
typedef int64_t Column[CAPACITY];

typedef struct {
    Column x, q, a, b, c, u, v, w;
    Column scale, ra, rb, rc;
    Column n0, n1, d0, d1, d2;
} Grid;

typedef struct { Column partial, product; } Residuals;

typedef struct { Column b, c, d, e; } Quartics;
typedef struct { Column delta2, delta3, flags; } Decisions;

typedef struct {
    const char *name;
    void (*cross)(const Grid *, Residuals *, size_t);
    void (*poles)(const Quartics *, Decisions *, size_t);
} Engine;

size_t detect_engines(Engine engines[MAX_ENGINES]);

#endif
