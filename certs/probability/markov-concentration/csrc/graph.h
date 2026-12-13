#ifndef MC_GRAPH_H
#define MC_GRAPH_H

#include <stdint.h>

#define MC_GRAPH_MAX 16
#define MC_GRAPH_LIMIT (INT64_C(1) << 50)

/*
 * One simple, connected, undirected graph. Neighbors of i are set bits
 * of adjacency[i]. Vertices are numbered 0 to n-1, with 2 <= n <= 16.
 * cut is the least bit mask minimizing conductance at volume <= |E|.
 *
 * All signed fields lie in [0, MC_GRAPH_LIMIT]. Except for scale itself,
 * these are numerators over the same positive denominator scale. Ground
 * voltage at v. Zero-initialize the structure, including unused rows.
 */
struct mc_graph_certificate {
    uint32_t n, u, v, cut;
    uint32_t adjacency[MC_GRAPH_MAX];
    int64_t scale, phi, resistance, commute, residual;
    int64_t pi[MC_GRAPH_MAX];
    int64_t p[MC_GRAPH_MAX][MC_GRAPH_MAX];
    int64_t hit_u[MC_GRAPH_MAX], hit_v[MC_GRAPH_MAX], voltage[MC_GRAPH_MAX];
};

/* Return 1 iff the walk, bottleneck and electrical witnesses all check. */
int mc_graph_verify(const struct mc_graph_certificate *certificate);

#endif
