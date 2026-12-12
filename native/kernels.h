#ifndef KERNELS_H
#define KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum { CAPACITY = 5056, MAX_ENGINES = 3 };
enum { DET_OK = 1, LEFT_OK = 2, RIGHT_OK = 4, FAREY_OK = 7 };

typedef struct {
    /* k is the next digit, (p,q) and (r,s) are the preceding columns. */
    int64_t k[CAPACITY], p[CAPACITY], q[CAPACITY], r[CAPACITY], s[CAPACITY], sign[CAPACITY];
    /* The endpoints are a/b and c/d. */
    int64_t a[CAPACITY], b[CAPACITY], c[CAPACITY], d[CAPACITY];
} Batch;

typedef struct {
    int64_t u[CAPACITY], v[CAPACITY], det[CAPACITY], flags[CAPACITY];
} Result;

/* Internal kernels require preflighted rows and a disjoint output. */
typedef void (*Kernel)(const Batch *, Result *, size_t);
typedef struct {
    const char *name;
    Kernel step;
    Kernel farey;
} Engine;

size_t detect_engines(Engine engines[MAX_ENGINES]);

#endif
