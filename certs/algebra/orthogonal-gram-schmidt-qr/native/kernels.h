#ifndef QR_KERNELS_H
#define QR_KERNELS_H

#include <stddef.h>
#include <stdint.h>

/* The final index spans independent problems. Pad the stride for 64-byte rows. */
enum { DIM = 8, COLS = 3, COUNT = 4099, STRIDE = (COUNT + 7) & ~7 };
enum { VMAX = 127, XMAX = 8192, QMAX = 1 << 24 };

typedef struct {
    int64_t v[DIM][STRIDE];
    int64_t x[DIM][STRIDE];
    int64_t q[COLS][DIM][STRIDE];  /* columns, then coordinates */
} Inputs;

typedef struct {
    int64_t y[DIM][STRIDE];
    int64_t gram[COLS][COLS][STRIDE];
    int64_t projection[COLS][STRIDE];
} Outputs;

enum { REFLECT, GRAM, PROJECT, OPERATIONS };
typedef void (*Kernel)(const Inputs *, Outputs *, size_t);
typedef struct {
    const char *name;
    Kernel run[OPERATIONS];
} Backend;

enum { MAX_BACKENDS = 3 };
/* Returns the number available, ordered from scalar to the preferred backend. */
size_t dispatch(const Backend *active[MAX_BACKENDS]);

#endif
