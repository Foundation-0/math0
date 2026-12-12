#ifndef STIFF_H
#define STIFF_H

#include <stddef.h>
#include <stdint.h>

enum stiff_isa { STIFF_AUTO, STIFF_SCALAR, STIFF_AVX2, STIFF_AVX512F };
enum stiff_method { STIFF_BE, STIFF_CN, STIFF_RADAU2, STIFF_BDF2 };
enum stiff_margin_method {
    STIFF_E_BE, STIFF_E_CN, STIFF_E_RADAU2, STIFF_E_EULER, STIFF_E_RK4
};
enum stiff_status {
    STIFF_OK = 0, STIFF_INVALID = -1, STIFF_UNSUPPORTED = -2, STIFF_RANGE = -3
};

#define STIFF_LIMIT (INT64_C(1099511627775))
#define STIFF_X_MAX 32767
#define STIFF_Y_MAX 127

/* The default selects the widest supported implementation. */
int stiff_supported(int isa);

/*
 * Each buffer contains n int64_t values. Required buffers must be disjoint.
 * All checks precede writes. Count zero permits null buffers.
 * x = -z in [0, STIFF_X_MAX]. Input amplitudes in [-STIFF_LIMIT, STIFF_LIMIT].
 * For BDF2 prev holds the preceding state and advances with state. Both
 * outputs can reach twice the input bound. Other methods ignore prev.
 * A step truncates the rational result toward zero in fixed-point units.
 */
int stiff_step(int isa, int method, size_t n, uint32_t steps, const int64_t *x,
               int64_t *state, int64_t *prev);

/* abs(y) <= STIFF_Y_MAX. E scales are 1, 1, 36, 1 and 576 in enum order. */
int stiff_margin(int isa, int method, size_t n, const int64_t *y, int64_t *out);

/* Returns 1 for all nonnegative, 0 for a negative entry, -1 on invalid input. */
int stiff_nonnegative(size_t n, const int64_t *out);

#endif
