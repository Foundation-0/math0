#ifndef SDP_KERNELS_H
#define SDP_KERNELS_H

#include <stddef.h>
#include <stdint.h>

enum sdp_isa { SDP_SCALAR, SDP_AVX2, SDP_AVX512F, SDP_AUTO };
enum sdp_status {
    SDP_OK, SDP_BAD_ARGUMENT, SDP_UNAVAILABLE, SDP_RANGE, SDP_ASYMMETRIC, SDP_OVERFLOW
};

enum { SDP_ORDER = 10, SDP_LIMIT = 8192 };

/* A supported implementation can execute on this CPU and OS. */
int sdp_supported(int isa);

/*
 * Nonoverlapping buffers. Each plane holds count consecutive int64_t
 * values, one per item. Matrix planes follow row-major order.
 * Input  (4*n*n planes)      X, S, C (symmetric), T (any square matrix).
 * Output (2*n*n+2*n+3)      T X T^t, X S, <C,X>, then for X and S in turn
 *                            the n leading minors followed by a PSD flag.
 * Orders 1..SDP_ORDER, count > 0, entries in [-SDP_LIMIT, SDP_LIMIT].
 * Discard the entire output on any error, including intermediate overflow.
 */
int sdp_batch(int isa, unsigned n, size_t count,
              const int64_t *input, int64_t *output);
#endif
