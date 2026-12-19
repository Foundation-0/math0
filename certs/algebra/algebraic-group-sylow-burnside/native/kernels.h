#ifndef KERNELS_H
#define KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum { WIDTH = 8, MAX_ORDER = 120, MAX_EQUATIONS = 8192, MAX_ENGINES = 3 };

/* Permutations are padded with fixed sites, colours with zero bytes. */
typedef struct { uint8_t v[WIDTH]; } Sites;
typedef struct { int32_t v[WIDTH]; } Product;

/* One lane verifies x*y + z == expected. All factors are in [0,120]. */
typedef struct {
    size_t count;
    int64_t x[MAX_EQUATIONS], y[MAX_EQUATIONS];
    int64_t z[MAX_EQUATIONS], expected[MAX_EQUATIONS];
} Equations;

typedef struct {
    const char *name;
    void (*compose)(size_t, const Sites *, const Sites *, Product *, uint8_t *);
    void (*fixed)(size_t, const Sites *, Sites, int64_t *);
    void (*associate)(size_t, const int64_t *, int64_t *);
    void (*residuals)(const Equations *, int64_t *);
} Engine;

size_t detect(Engine engines[MAX_ENGINES]);
void benchmark(size_t count, const Engine *engines, const Equations *eq,
               const int64_t *small, const int64_t *large);

#endif
