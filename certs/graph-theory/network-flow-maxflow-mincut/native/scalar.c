#include "checks.h"

/* The reader bounds the sum of capacities by INT64_MAX. Ignore out-of-bounds
   flow terms after flagging them so every partial sum is representable. */
static void check_flow(const Flow *p, Result *out)
{
    for (size_t k = 0; k < LANES; ++k) {
        int64_t divergence[VERTICES] = {0};
        const uint64_t side = p->side.x[k], t = p->sink.x[k];
        const int64_t value = (int64_t)p->value.x[k];
        int64_t cut = 0;
        unsigned error = 0;
        if (!(side & 1) || (side >> t))
            error |= PARTITION;

        for (size_t i = 0; i < p->m; ++i) {
            const Edge *e = p->edges + i;
            uint64_t u = e->u.x[k], v = e->v.x[k];
            int64_t c = (int64_t)e->capacity.x[k], f = 0;
            if (e->flow.x[k] > (uint64_t)c)
                error |= BOUNDS;  /* also catches the sign bit */
            else
                f = (int64_t)e->flow.x[k];
            divergence[u] += f;
            divergence[v] -= f;
            if ((side >> u) & 1) {
                if (!((side >> v) & 1)) {
                    cut += c;
                    if (f != c)
                        error |= FORWARD;
                }
            } else if (((side >> v) & 1) && f != 0) {
                error |= BACKWARD;
            }
        }
        for (size_t v = 1; v < t; ++v)
            if (divergence[v] != 0)
                error |= INTERIOR;
        if (divergence[0] != value)
            error |= SOURCE;
        if (divergence[t] != -value)
            error |= SINK;
        if (cut != value)
            error |= CUT_VALUE;
        out->errors.x[k] = error;
        out->primal.x[k] = (uint64_t)divergence[0];
        out->dual.x[k] = (uint64_t)cut;
        out->witness.x[k] = (uint64_t)-divergence[t];
    }
}

static void check_matching(const Bipartite *p, Result *out)
{
    for (size_t k = 0; k < LANES; ++k) {
        uint64_t rights = 0, neighbors = 0;
        const uint64_t left = p->cover_l.x[k], right = p->cover_r.x[k];
        const uint64_t hall = p->hall.x[k], deficit = p->deficit.x[k];
        unsigned error = 0;
        for (size_t i = 0; i < p->left_size.x[k]; ++i) {
            uint64_t adj = p->rows[i].adjacent.x[k];
            uint64_t match = p->rows[i].matched.x[k];
            if (match & ~adj)
                error |= NONEDGE;
            if (match & (match - 1))
                error |= LEFT_REPEAT;
            if (rights & match)
                error |= RIGHT_REPEAT;
            rights |= match;
            if (!((left >> i) & 1) && (adj & ~right))
                error |= UNCOVERED;
            if ((hall >> i) & 1)
                neighbors |= adj;
        }
        uint64_t m = (uint64_t)__builtin_popcountll(rights);
        uint64_t cover = (uint64_t)(__builtin_popcountll(left) + __builtin_popcountll(right));
        uint64_t size = (uint64_t)__builtin_popcountll(neighbors);
        if (m != cover)
            error |= CARDINALITY;
        if (m + deficit != p->left_size.x[k])
            error |= DEFICIT;
        if (size + deficit != (uint64_t)__builtin_popcountll(hall))
            error |= HALL;
        out->errors.x[k] = error;
        out->primal.x[k] = m;
        out->dual.x[k] = cover;
        out->witness.x[k] = size;
    }
}

const Backend scalar = {"scalar", check_flow, check_matching};
