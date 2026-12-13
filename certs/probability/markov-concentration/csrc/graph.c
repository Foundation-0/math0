#include "graph.h"

static int bounded(int64_t value) {
    return value >= 0 && value <= MC_GRAPH_LIMIT;
}

static unsigned count_bits(uint32_t bits) {
    unsigned n = 0;
    while (bits != 0) {
        bits &= bits - 1;
        ++n;
    }
    return n;
}

static uint32_t bit(unsigned i) {
    return UINT32_C(1) << i;
}

/* No product exceeds 240 * 2^50, since total degree is at most 16 * 15.
 * Validate the complete record before doing arithmetic with signed fields.
 */
static int shape(const struct mc_graph_certificate *c) {
    if (!c || c->n < 2 || c->n > MC_GRAPH_MAX || c->u >= c->n ||
        c->v >= c->n || c->u == c->v || c->cut == 0 || c->cut >= bit(c->n) - 1 ||
        !bounded(c->scale) || !c->scale || !bounded(c->phi) || !c->phi ||
        !bounded(c->resistance) || !bounded(c->commute) || c->residual != 0)
        return 0;
    for (unsigned i = 0; i < MC_GRAPH_MAX; ++i) {
        uint32_t row = c->adjacency[i];
        if (row >= bit(c->n) || (row & bit(i)) || !bounded(c->pi[i]) ||
            !bounded(c->hit_u[i]) || !bounded(c->hit_v[i]) || !bounded(c->voltage[i]))
            return 0;
        if (i < c->n) {
            if (!row)
                return 0;
        } else if (row || c->pi[i] || c->hit_u[i] || c->hit_v[i] || c->voltage[i]) {
            return 0;
        }
        for (unsigned j = 0; j < MC_GRAPH_MAX; ++j) {
            if (!!(row & bit(j)) != !!(c->adjacency[j] & bit(i)) ||
                !bounded(c->p[i][j]) || ((i >= c->n || j >= c->n) && c->p[i][j]))
                return 0;
        }
    }
    return 1;
}

static int minimum_cut(const struct mc_graph_certificate *c, unsigned total) {
    int attained = 0;
    for (uint32_t mask = 1; mask < bit(c->n); ++mask) {
        unsigned volume = 0, crossing = 0;
        for (unsigned i = 0; i < c->n; ++i) {
            if (mask & bit(i)) {
                volume += count_bits(c->adjacency[i]);
                crossing += count_bits(c->adjacency[i] & ~mask);
            }
        }
        if (2 * volume > total)
            continue;
        int64_t slack = crossing * c->scale - volume * c->phi;
        if (slack < 0 || (slack == 0 && mask < c->cut))
            return 0;
        if (mask == c->cut && slack == 0)
            attained = 1;
    }
    return attained;
}

int mc_graph_verify(const struct mc_graph_certificate *c) {
    if (!shape(c))
        return 0;
    unsigned total = 0;
    for (unsigned i = 0; i < c->n; ++i)
        total += count_bits(c->adjacency[i]);

    for (unsigned i = 0; i < c->n; ++i) {
        unsigned degree = count_bits(c->adjacency[i]);
        if (total * c->pi[i] != degree * c->scale)
            return 0;
        int64_t sum_u = 0, sum_v = 0, current = 0;
        for (unsigned j = 0; j < c->n; ++j) {
            int edge = (c->adjacency[i] & bit(j)) != 0;
            if (degree * c->p[i][j] != edge * c->scale)
                return 0;
            if (edge) {
                sum_u += c->hit_u[j];
                sum_v += c->hit_v[j];
                current += c->voltage[i] - c->voltage[j];
            }
        }
        int64_t step = degree * c->scale;
        if (degree * c->hit_u[i] != (i == c->u ? 0 : step + sum_u) ||
            degree * c->hit_v[i] != (i == c->v ? 0 : step + sum_v) ||
            current != ((i == c->u) - (i == c->v)) * c->scale)
            return 0;
    }
    return c->voltage[c->v] == 0 && c->voltage[c->u] == c->resistance &&
           c->commute == c->hit_v[c->u] + c->hit_u[c->v] &&
           c->commute == total * c->resistance && minimum_cut(c, total);
}
