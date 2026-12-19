#ifndef DELAUNAY_PREDICATES_H
#define DELAUNAY_PREDICATES_H

#include <stddef.h>
#include <stdint.h>

#define DC_LIMIT 14000

enum dc_predicate { DC_ORIENT2D = 3, DC_INCIRCLE = 4 };
enum dc_backend { DC_AUTO, DC_SCALAR, DC_AVX2, DC_AVX512F };
enum dc_status { DC_OK = 0, DC_INVALID = -1, DC_UNSUPPORTED = -2, DC_RANGE = -3 };

/* Return the concrete backend, DC_UNSUPPORTED for an unavailable explicit
   request, or DC_INVALID for an unknown backend. */
int dc_resolve(int backend);

/* columns consists of consecutive arrays of n signed coordinates each:
   ax, ay, bx, by, cx, cy, then dx, dy only for DC_INCIRCLE.
   The input and signs[0..n) must not overlap. Null is allowed for n == 0.
   Each coordinate must lie in [-DC_LIMIT, DC_LIMIT]. On success signs
   contains -1, 0, +1, with +1 meaning CCW or inside for a CCW triangle.
   On any error discard the entire output, which may be partially written. */
int dc_batch(int predicate, int backend, size_t n,
             const int32_t *columns, int32_t *signs);

#endif
