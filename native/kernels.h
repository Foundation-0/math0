#ifndef KERNELS_H
#define KERNELS_H

#include <stdint.h>

enum { TERMS = 21, POINTS = 4096 };
typedef int64_t word;

/* Terms are in descending order. Each row of the grid has been scaled:
   s[j][i] = D^i * coefficient of x^(degree[j]-i). */
typedef struct {
    int length, degree[TERMS];
    word s[TERMS][TERMS], x[POINTS];
} Grid;

typedef struct {
    word h[TERMS][POINTS], v[POINTS];
} Samples;

/* One polynomial and one rational test point per column. */
typedef struct {
    int degree;
    word c[TERMS][POINTS], x[POINTS], d[POINTS];
} Batch;

typedef struct {
    word positive[POINTS], negative[POINTS], inside[POINTS];
} Counts;

/* Callers check the arithmetic domain first and pad to eight lanes. */
typedef struct {
    const char *name;
    void (*horner)(const Grid *, Samples *, int);
    void (*bounds)(const Batch *, Counts *, int);
} Engine;

enum { ENGINES = 3 };
int dispatch(Engine engines[ENGINES]);

#endif
