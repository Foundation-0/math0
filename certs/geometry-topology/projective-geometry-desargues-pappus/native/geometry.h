#ifndef GEOMETRY_H
#define GEOMETRY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { LANES = 64, BOUND = 18, DET_BOUND = 1000000 };
enum { DESARGUES, PAPPUS, PASCAL, BRIANCHON, FAMILIES };
typedef int64_t Column[LANES];
typedef struct { Column x, y, z; } Triple;

typedef struct {
    Triple det[3];
    Triple hex[FAMILIES][6];
    Triple point[4], row[3];
} Batch;

typedef struct { Column residual, zero; } Test;
typedef struct {
    Triple side[6], meet[3];
    Test test;
} HexResult;

typedef struct {
    Triple product;
    Test det;
    HexResult hex[FAMILIES];
    Triple image[4];
    Column num, den, hnum, hden;
    Test ratio;
} Results;

typedef struct {
    const char *name;
    void (*run)(const Batch *, Results *);
} Engine;

/* Call kernels only after range checking the whole batch. */
void scalar(const Batch *input, Results *out);
size_t available(Engine engines[3]);

typedef struct { int64_t x, y, z; } Vec;
static inline Vec get(const Triple *p, size_t i)
{
    return (Vec){p->x[i], p->y[i], p->z[i]};
}

static inline void put(Triple *p, size_t i, Vec v)
{
    p->x[i] = v.x;
    p->y[i] = v.y;
    p->z[i] = v.z;
}

#endif
