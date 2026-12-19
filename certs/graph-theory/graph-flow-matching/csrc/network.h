#ifndef GF_NETWORK_H
#define GF_NETWORK_H

#include <stdint.h>

#define GF_MAX_N 2048

enum gf_mode { GF_AUTO, GF_SCALAR, GF_AVX2, GF_AVX512F };
enum gf_status { GF_OK, GF_ARGUMENT, GF_UNSUPPORTED, GF_BOUNDS, GF_OVERFLOW, GF_MEMORY };

struct gf_result {
    int64_t value;
    int64_t cut;
    int feasible;
};

int gf_available(int mode);

/*
 * All arrays must be non-overlapping and sized as below. A zero capacity
 * denotes an absent arc. Self-loops are allowed. The source side contains
 * source and excludes sink. Vertices have integer indices in [0, n).
 *
 * On success, net is outgoing minus incoming and reachable is the exact
 * residual closure of source. Each arc contributes forward capacity c-f
 * and reverse capacity f. Opposite arcs keep their own two channels.
 * A flow is feasible if conserved with nonnegative source value.
 * GF_OVERFLOW means a cut, incoming or outgoing sum exceeds INT64_MAX.
 * Discard all outputs on any error.
 */
int gf_evaluate(int mode, int n, int source, int sink,
                const int64_t *capacity, const int64_t *flow, /* n*n, row-major */
                const int64_t *side,                          /* n indicators 0/1 */
                int64_t *forward, int64_t *net,               /* n*n and n */
                uint64_t *reachable,                          /* ceil(n/64) words */
                struct gf_result *result);

#endif
