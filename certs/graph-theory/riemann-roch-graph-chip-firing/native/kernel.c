#include "engine.h"
#include "pack.h"

/* Every partial vertex sum has at most one net transfer per cut edge.
   The same bound covers a single vertex after any prefix of the edges. */
_Static_assert((MAX_N + 2 * MAX_M) * LIMIT <= INT32_MAX, "unsafe input bounds");
_Static_assert(CAPACITY % WIDTH == 0, "partial final vector needs storage");

void ENGINE(const Graph *g, const Input *in, Output *out, int lanes)
{
    const Pack zero = fill(0);
    for (int base = 0; base < lanes; base += WIDTH) {
        const int left = lanes - base;
        const Mask live = mask(left < WIDTH ? left : WIDTH);
        Pack e[MAX_N], f[MAX_N], burnt[MAX_N], when[MAX_N];
        Pack initial = zero, final = zero, admissible = active(live);

        for (int v = 0; v < g->n; ++v) {
            e[v] = read_pack(in->d[v] + base, live);
            f[v] = read_pack(in->f[v] + base, live);
            initial = add(initial, e[v]);
        }
        for (int j = 0; j < g->m; ++j) {
            const int u = g->u[j], v = g->v[j];
            const Pack delta = sub(f[u], f[v]);
            e[u] = sub(e[u], delta);
            e[v] = add(e[v], delta);
        }
        for (int v = 0; v < g->n; ++v) {
            final = add(final, e[v]);
            write_pack(out->e[v] + base, live, e[v]);
            if (v != g->q)
                admissible = both(admissible, less(fill(-1), e[v]));
            burnt[v] = fill(v == g->q);
            when[v] = fill(v == g->q ? 0 : -1);
        }
        const Pack effective = both(admissible, less(fill(-1), e[g->q]));
        write_pack(out->before + base, live, initial);
        write_pack(out->after + base, live, final);
        write_pack(out->effective + base, live, effective);

        /* Freeze the burnt set while counting edges. No vertex can
           propagate fire further in the round in which it catches. */
        for (int t = 1; t < g->n; ++t) {
            Pack count[MAX_N], changed = zero;
            for (int v = 0; v < g->n; ++v)
                count[v] = zero;
            for (int j = 0; j < g->m; ++j) {
                const int u = g->u[j], v = g->v[j];
                count[u] = add(count[u], burnt[v]);
                count[v] = add(count[v], burnt[u]);
            }
            for (int v = 0; v < g->n; ++v) {
                const Pack eligible = both(admissible, sub(fill(1), burnt[v]));
                const Pack hit = both(eligible, less(e[v], count[v]));
                when[v] = add(when[v], mul(fill(t + 1), hit));
                burnt[v] = either(burnt[v], hit);
                changed = either(changed, hit);
            }
            if (!any(changed))
                break;
        }
        Pack reduced = admissible;
        for (int v = 0; v < g->n; ++v) {
            write_pack(out->round[v] + base, live, when[v]);
            reduced = both(reduced, burnt[v]);
        }
        write_pack(out->reduced + base, live, reduced);
    }
}
