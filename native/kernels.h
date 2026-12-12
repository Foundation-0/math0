#ifndef KERNELS_H
#define KERNELS_H

#include <stdint.h>

/* n counts words for the bit kernels and vertex coordinates for compose.
   compose takes three oriented edge columns with entries in {-1, 0, 1}. */
struct engine {
    const char *name;
    void (*add)(uint64_t *dst, const uint64_t *src, int n);
    int (*low)(const uint64_t *col, int n);
    void (*compose)(int64_t *out, const int64_t *bc, const int64_t *ac,
                    const int64_t *ab, int n);
};

enum { MAX_ENGINES = 3 };
int select_engines(const struct engine *out[MAX_ENGINES]);

#endif
