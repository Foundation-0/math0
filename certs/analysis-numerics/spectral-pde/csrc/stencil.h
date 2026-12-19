#ifndef SPECTRAL_STENCIL_H
#define SPECTRAL_STENCIL_H

#include <stddef.h>
#include <stdint.h>

enum stencil_op { LAPLACE5, LAPLACE9, HELMHOLTZ, HEAT, ADVDIFF };
enum stencil_boundary { DIRICHLET, NEUMANN, PERIODIC };
enum stencil_path { AUTO, SCALAR, AVX2, AVX512F };
enum stencil_error { INVALID_ARGUMENT = -1, NO_SUCH_PATH = -2 };

/* Return 1 for compiled paths usable on this CPU, 0 otherwise. */
int stencil_supported(int path);

/*
 * Both buffers must hold rows * cols elements in row-major order and must
 * not overlap. Return the exact common denominator, or a negative error.
 * The value at each point is numerator[i] / denominator in input units.
 * The x and y coordinates increase with column and row respectively.
 */
int stencil_apply(size_t rows, size_t cols, int op, int boundary, int path,
                  const int32_t *restrict input, int64_t *restrict numerator);

#endif
