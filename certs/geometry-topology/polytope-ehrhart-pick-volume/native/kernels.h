#ifndef KERNELS_H
#define KERNELS_H

#include "types.h"
#include <stddef.h>

/* Every input lane is initialized, including padding after the last point. */
enum { LANES = 512, LIMIT = 1 << 20, MAX_T = 64 };

typedef struct { int64_t x[LANES], y[LANES], z[LANES]; } Points;
typedef struct { uint8_t closed, interior; } Masks;
typedef struct { int64_t closed, interior; } Counts;
typedef struct { int64_t area2[LANES], interior[LANES], boundary[LANES]; } Areas;
typedef struct {
    int64_t t[LANES], closed[LANES], interior[LANES];
    int64_t c6[4][LANES], h[4][LANES];
} Terms;
typedef struct { int64_t even[LANES], odd[LANES], hstar[LANES]; } Residuals;

typedef struct {
    const char *name;
    Counts (*classify)(const Solid *, const Points *, size_t, Masks *);
    void (*pick)(const Areas *, size_t, int64_t *);
    void (*ehrhart)(const Terms *, size_t, Residuals *);
} Kernels;

/* Ordered from the portable reference to the fastest supported width. */
size_t detect(const Kernels *available[3]);

#endif
