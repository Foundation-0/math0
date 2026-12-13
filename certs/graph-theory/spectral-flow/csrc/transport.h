#ifndef SPECTRAL_TRANSPORT_H
#define SPECTRAL_TRANSPORT_H

#include "core.h"

/* Rows and columns are serialized only on the positive supports. */
static Q tr_mass(const Graph *g, int center, int x, bool lazy) {
    if (lazy && x == center) return q(1, 2);
    return q(g->adj[center][x], (lazy ? 2 : 1) * g->deg[center]);
}

static Q tr_verify_lp(const Graph *g, int u, int v, bool lazy) {
    Q w = read_q();
    Q kappa = read_q();
    Q phi[MAXV], mu[MAXV], nu[MAXV], column[MAXV];
    Q dual = qi(0);
    for (int x = 0; x < g->n; ++x) {
        phi[x] = read_q();
        mu[x] = tr_mass(g, u, x, lazy);
        nu[x] = tr_mass(g, v, x, lazy);
        column[x] = qi(0);
        dual = add(dual, mul(sub(mu[x], nu[x]), phi[x]));
        /* Unit slopes on edges imply the metric condition along every path. */
        for (int y = 0; y < x; ++y) if (g->adj[x][y]) {
            Q rise = sub(phi[x], phi[y]);
            require(cmp(rise, qi(1)) <= 0 && cmp(rise, qi(-1)) >= 0, "edge slope");
        }
    }
    require(eq(phi[v], qi(0)), "potential gauge");
    if (lazy) require(eq(phi[u], qi(1)), "idleness extension");

    Q primal = qi(0);
    for (int x = 0; x < g->n; ++x) if (mu[x].n) {
        Q row = qi(0);
        for (int y = 0; y < g->n; ++y) if (nu[y].n) {
            Q p = read_q();
            require(p.n >= 0, "negative mass");
            if (!p.n) continue;
            Q distance = qi(g->dist[x][y]);
            require(eq(sub(phi[x], phi[y]), distance), "complementary slackness");
            primal = add(primal, mul(p, distance));
            row = add(row, p);
            column[y] = add(column[y], p);
        }
        require(eq(row, mu[x]), "row marginal");
    }
    for (int y = 0; y < g->n; ++y)
        require(eq(column[y], nu[y]), "column marginal");
    require(eq(w, primal) && eq(w, dual), "transport optimum");
    require(eq(kappa, sub(qi(1), w)), "Ollivier curvature");
    return kappa;
}

typedef struct { int forman; Q ordinary, scaled; } Curvature;

static Curvature verify_transport(const Graph *g, int nf, int faces[][3]) {
    int triangles[MAXV][MAXV] = {{0}};
    for (int f = 0; f < nf; ++f)
        for (int i = 0; i < 3; ++i)
            for (int j = i + 1; j < 3; ++j)
                ++triangles[faces[f][i]][faces[f][j]];

    Curvature minimum = {INT_MAX, qi(2), qi(2)};
    for (int u = 0; u < g->n; ++u) {
        for (int v = u + 1; v < g->n; ++v) if (g->adj[u][v]) {
            require(read_int() == u && read_int() == v, "edge order");
            int t = triangles[u][v];
            require(read_int() == t, "triangle count");
            int forman = 4 - g->deg[u] - g->deg[v] + 3*t;
            require(read_int() == forman, "augmented Forman curvature");

            Q ordinary = tr_verify_lp(g, u, v, false);
            Q scaled = mul(qi(2), tr_verify_lp(g, u, v, true));
            require(cmp(scaled, ordinary) >= 0, "idleness concavity");
            if (forman < minimum.forman) minimum.forman = forman;
            if (cmp(ordinary, minimum.ordinary) < 0) minimum.ordinary = ordinary;
            if (cmp(scaled, minimum.scaled) < 0) minimum.scaled = scaled;
        }
    }
    return minimum;
}
#endif
