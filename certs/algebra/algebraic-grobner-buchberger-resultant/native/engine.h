#ifndef CERT_ENGINE_H
#define CERT_ENGINE_H

#include <stddef.h>
#include <stdint.h>

/* Each row is one field. Consecutive columns are independent lanes. */
enum { UN = 128, MN = 2000 };
enum { DET, DISC, U0, V0 = U0 + 3, GRID = V0 + 4, U_FIELDS = GRID + 7 };
enum { AX, AY, AZ, BX, BY, BZ, A, B, X, Y, Z, M_INPUTS };
enum { LEX, GRLEX, GREVLEX, DIVIDES, SPOLY, COFACTORS, UNIT, M_FIELDS };

typedef struct { int64_t f[5][UN]; } UniInput;
typedef struct { int64_t value[U_FIELDS][UN]; } UniOutput;
typedef struct { int64_t field[M_INPUTS][MN]; } MultiInput;
typedef struct { int64_t value[M_FIELDS][MN]; } MultiOutput;

/* Test hooks deliberately break the computations before verification. */
typedef enum {
    VALID, BAD_DERIVATIVE, BAD_DET, BAD_DISC, BAD_U, BAD_V, BAD_GRID,
    BAD_LEX, BAD_GRLEX, BAD_GREVLEX, BAD_DIVIDES, BAD_S, BAD_Q, BAD_UNIT
} Fault;

typedef struct {
    const char *name;
    size_t width;
    void (*uni)(int d, size_t start, size_t end, const UniInput *, UniOutput *, Fault);
    void (*multi)(size_t start, size_t end, const MultiInput *, MultiOutput *, Fault);
} Engine;

size_t available(const Engine *engines[3]);
void univariate(const Engine *, int d, size_t count, const UniInput *, UniOutput *, Fault);
void multivariate(const Engine *, size_t count, const MultiInput *, MultiOutput *, Fault);

#endif
