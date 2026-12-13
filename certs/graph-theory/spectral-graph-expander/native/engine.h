#ifndef ENGINE_H
#define ENGINE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { MAX_N = 512, MAX_D = 128, MAX_ENGINES = 3 };

struct graph {
    size_t n, d;
    uint16_t col[MAX_N * MAX_D];
    size_t off[MAX_N + 1];
    unsigned char adj[MAX_N * MAX_N];
};

/* Vertex-major arrays, width independent columns. Buffers must be disjoint.
   The caller proves all products and partial sums fit in int64_t. */
struct engine {
    const char *name;
    void (*apply)(const struct graph *g, bool csr, bool lazy, size_t width,
                  const int64_t *x, int64_t *out);
    void (*moments)(size_t n, size_t width, const int64_t *x, const int64_t *ax,
                    int64_t *rayleigh, int64_t *norm);
    void (*cuts)(size_t n, size_t width, const int64_t *s, const int64_t *at,
                 int64_t *out);
};

size_t dispatch(const struct engine **engines);
int benchmark(const struct engine **engines, size_t count);
void circulant(struct graph *g, size_t n, size_t degree);

#endif
