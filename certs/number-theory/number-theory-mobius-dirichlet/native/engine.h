#ifndef ENGINE_H
#define ENGINE_H
#include <stdint.h>

enum { LANES = 8, PHI_MAX = 120, X_MAX = 128 };

struct term {
    int64_t left[LANES], right[LANES];
};

/* Eight independent inner products per block, with zero padding at the end
   of short rows. The offset table has a sentinel at index blocks. */
struct packed {
    int blocks;
    int *offset;
    struct term *terms;
};

struct polynomial {
    int degree;
    int64_t coeff[PHI_MAX + 1];
};

struct factors {
    int count, index[PHI_MAX];
};

struct batch {
    int n;
    int64_t x[LANES];
};

struct horner {
    struct polynomial phi[PHI_MAX + 1];
    struct factors factors[PHI_MAX + 1];
    int batches;
    struct batch input[PHI_MAX * (2 * X_MAX / LANES + 1)];
};

struct engine {
    const char *name;
    void (*dot)(const struct packed *, int64_t *);
    void (*evaluate)(const struct horner *, int64_t *);
};

int available(struct engine engines[3]);

#endif
