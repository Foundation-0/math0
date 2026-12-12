#include "engine.h"

void scalar(const Batch *g, Result *out)
{
    const unsigned n = g->n, size = 1u << n, full = size - 1;
    const int64_t factorial[] = {1, 1, 2, 6, 24, 120, 720};
    Answer *answer = &out->answer;
    for (unsigned k = 0; k < LANES; ++k) {
        const int64_t d = g->denominator[k];
        int feasible = 1;
        int balanced = g->weight[0][k] == 0 && g->weight[full][k] == 0;
        out->lhs[k] = 0;
        out->rhs[k] = d * g->v[full][k];
        for (unsigned i = 0; i < n; ++i) {
            out->incidence[i][k] = 0;
            answer->shapley[i][k] = 0;
        }
        for (unsigned s = 0; s < size; ++s) {
            int64_t e = g->v[s][k];
            const int64_t w = g->weight[s][k];
            out->lhs[k] += w * g->v[s][k];
            balanced &= w >= 0;
            const unsigned count = (unsigned)__builtin_popcount(s);
            for (unsigned i = 0; i < n; ++i) {
                if (s & (1u << i)) {
                    e -= g->x[i][k];
                    out->incidence[i][k] += w;
                } else {
                    /* Count orders in which s is exactly i's predecessor set. */
                    int64_t orders = factorial[count] * factorial[n - count - 1];
                    int64_t step = g->v[s | (1u << i)][k] - g->v[s][k];
                    answer->shapley[i][k] += orders * step;
                }
            }
            answer->excess[s][k] = e;
            feasible &= s == full ? e == 0 : e <= 0;
        }
        for (unsigned i = 0; i < n; ++i)
            balanced &= out->incidence[i][k] == d;
        answer->core[k] = feasible;
        answer->obstruction[k] = balanced && out->lhs[k] > out->rhs[k];
        answer->convex[k] = 1;
    }

    for (unsigned s = 0; s < size; ++s) {
        for (unsigned t = 0; t < size; ++t) {
            for (unsigned k = 0; k < LANES; ++k) {
                int64_t slack = g->v[s | t][k] + g->v[s & t][k]
                              - g->v[s][k] - g->v[t][k];
                out->slack[s * size + t][k] = slack;
                answer->convex[k] &= slack >= 0;
            }
        }
    }
}
