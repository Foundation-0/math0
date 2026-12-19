#ifndef NATIVE_H
#define NATIVE_H

#include <stddef.h>
#include <stdint.h>

/* Each column in a batch is one independent polynomial or vector. */
enum { LANES = 16, DEG = 10, ORDER = 1024, DIM = 32 };

typedef struct {
    uint32_t p, n, q, code, coeff[DEG];
    uint32_t inverse[ORDER], trace[ORDER], norm[ORDER];
} Field;

typedef struct { uint32_t c[DEG][LANES]; } Elements;
typedef struct { uint32_t c[DIM][LANES]; } Vectors;
typedef struct { uint32_t c[DIM][DIM]; } Matrix;

typedef struct {
    const char *name;
    void (*binary32)(const Field *, size_t, const uint32_t *, const uint32_t *, uint32_t *);
    void (*binary64)(const Field *, size_t, const uint64_t *, const uint64_t *, uint64_t *);
    void (*conjugates)(const Field *, const Elements *, Elements *, Elements *);
    void (*matvec)(uint32_t, uint32_t, const Matrix *, const Vectors *, Vectors *);
} Engine;

/* Preferred implementation first, then every available fallback. */
size_t dispatch(const Engine *engines[3]);

void benchmark(const Engine *engines[], size_t count, const Field *binary,
               const Field *odd, uint32_t p, uint32_t d, const Matrix *a);

#endif
