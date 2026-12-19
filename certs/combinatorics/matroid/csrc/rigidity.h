/* Row witnesses over Q and low-degree interpolation for the generic hinge. */
#include <limits.h>
#include <string.h>

enum { RIG_M = 30, RIG_W = 40 };

typedef struct {
    const char *name;
    int d, n, m;
    int p[RIG_W];
    int bars[RIG_M][2];
} RigGraph;

typedef struct {
    int rank;
    unsigned rows;
    long long cols, det;
} RigMinor;

static int rig_card(unsigned x) {
    int c = 0;
    while (x) {
        x &= x - 1;
        ++c;
    }
    return c;
}

/* Bareiss elimination with columns scanned from left to right. Among eligible
 * pivot rows choose the first original index, counting row inversions. */
static RigMinor rig_profile(const int raw[][RIG_W], int m, int w, unsigned mask) {
    i128 a[RIG_M][RIG_W];
    i128 bound = 1;
    for (int i = 0; i < m; ++i) {
        i128 square = 0;
        for (int j = 0; j < w; ++j) {
            a[i][j] = raw[i][j];
            square += a[i][j] * a[i][j];
        }
        /* Hadamard bounds the square of every minor by this product. */
        if (square > 1) {
            require(square <= ((i128)1 << 92) / bound, "rigidity arithmetic bound");
            bound *= square;
        }
    }

    RigMinor out = {0, 0, 0, 1};
    i128 last = 1;
    int sign = 1;
    for (int j = 0; j < w; ++j) {
        int r = 0;
        while (r < m && (!(mask & (1u << r)) || !a[r][j])) ++r;
        if (r == m) continue;
        if (rig_card(out.rows >> (r + 1)) & 1) sign = -sign;
        out.rows |= 1u << r;
        out.cols |= 1LL << j;
        ++out.rank;
        mask ^= 1u << r;
        for (int i = 0; i < m; ++i) {
            if (!(mask & (1u << i))) continue;
            for (int k = j + 1; k < w; ++k) {
                i128 x = a[i][k] * a[r][j] - a[i][j] * a[r][k];
                require(x % last == 0, "nonintegral rigidity minor");
                a[i][k] = x / last;
            }
        }
        last = a[r][j];
    }
    require(last <= LLONG_MAX && last >= -LLONG_MAX, "rigidity output range");
    out.det = (long long)last * sign;
    return out;
}

static void rig_emit_minor(RigMinor w) {
    num(w.rank);
    num(w.rows);
    num(w.cols);
    num(w.det);
}

/* Seven velocities in vertex order, with the last supported only on the
 * second banana. At the shared pair the hinge velocity vanishes. */
static void rig_velocities(const int *p, int v[7][RIG_W]) {
    for (int i = 0; i < 24; i += 3) {
        int x = p[i], y = p[i + 1], z = p[i + 2];
        v[0][i] = v[1][i + 1] = v[2][i + 2] = 1;
        v[3][i + 1] = -z;
        v[3][i + 2] = y;
        v[4][i] = z;
        v[4][i + 2] = -x;
        v[5][i] = -y;
        v[5][i + 1] = x;
        if (i >= 15) {
            int u = p[3] - p[0], t = p[4] - p[1], w = p[5] - p[2];
            v[6][i] = t * (z - p[2]) - w * (y - p[1]);
            v[6][i + 1] = w * (x - p[0]) - u * (z - p[2]);
            v[6][i + 2] = u * (y - p[1]) - t * (x - p[0]);
        }
    }
}

static RigMinor rig_hinge(const RigGraph *g, int rank) {
    require(rank == 17, "placement misses the rigidity rank");
    /* The bar dot products have total degree at most three. Enumerate all
     * nonnegative integer nodes of weight <= 3. Index 24 absorbs slack. */
    int nodes = 0;
    for (int a = 0; a <= 24; ++a)
        for (int b = a; b <= 24; ++b)
            for (int c = b; c <= 24; ++c) {
                int p[25] = {0}, v[7][RIG_W] = {{0}};
                ++p[a];
                ++p[b];
                ++p[c];
                ++nodes;
                rig_velocities(p, v);
                for (int e = 0; e < g->m; ++e) {
                    int i = 3 * g->bars[e][0], j = 3 * g->bars[e][1];
                    for (int h = 0; h < 7; ++h) {
                        int dot = 0;
                        for (int k = 0; k < 3; ++k)
                            dot += (p[i+k] - p[j+k]) * (v[h][i+k] - v[h][j+k]);
                        require(!dot, "hinge polynomial interpolation failed");
                    }
                }
            }
    require(nodes == 2925, "incomplete interpolation");
    int v[7][RIG_W] = {{0}};
    rig_velocities(g->p, v);
    RigMinor kernel = rig_profile(v, 7, 24, 127);
    require(kernel.rank == 7, "dependent hinge motions");
    return kernel;
}

/* For each edge subset greedily pack bars subject to every vertex subset's
 * induced upper bound. Recompute matrix rank from scratch for that subset. */
static void rig_planar(const RigGraph *g, const int matrix[][RIG_W]) {
    unsigned inside[64] = {0};
    int limit[64];
    int total = 1 << g->n;
    for (int s = 0; s < total; ++s) {
        int size = rig_card((unsigned)s);
        limit[s] = size < 2 ? 0 : 2 * size - 3;
        for (int e = 0; e < g->m; ++e) {
            if ((s & (1 << g->bars[e][0])) && (s & (1 << g->bars[e][1])))
                inside[s] |= 1u << e;
        }
    }
    start("rig.%s.ranks", g->name);
    for (unsigned s = 0; s < (1u << g->m); ++s) {
        unsigned accepted = 0;
        for (unsigned rest = s; rest; rest &= rest - 1) {
            unsigned trial = accepted | (rest & (0u - rest));
            int t = 0;
            while (t < total && rig_card(trial & inside[t]) <= limit[t]) ++t;
            if (t == total) accepted = trial;
        }
        RigMinor w = rig_profile(matrix, g->m, 2 * g->n, s);
        require(w.rank == rig_card(accepted), "Laman rank mismatch");
        num(w.rank);
    }
    end();
}

static const RigGraph rig_banana = {
    .name = "banana", .d = 3, .n = 8, .m = 18,
    .p = {0,0,0, 1,0,0, 0,1,0, 0,0,1, 1,1,1, 0,-1,0, 0,0,-1, 1,-1,-1},
    .bars = {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4},
             {0,5},{0,6},{0,7},{1,5},{1,6},{1,7},{5,6},{5,7},{6,7}}
};

static RigMinor rig_bars(const RigGraph *g, int matrix[][RIG_W]) {
    int d = g->d;
    for (int e = 0; e < g->m; ++e) {
        int i = g->bars[e][0], j = g->bars[e][1];
        for (int k = 0; k < d; ++k) {
            matrix[e][i*d+k] = g->p[i*d+k] - g->p[j*d+k];
            matrix[e][j*d+k] = -matrix[e][i*d+k];
        }
    }
    return rig_profile(matrix, g->m, d * g->n, (1u << g->m) - 1u);
}

static void rig_check_hinge(const int *coords) {
    RigGraph test = rig_banana;
    for (int i = 0; i < 24; ++i) {
        require(-1 <= coords[i] && coords[i] <= 1, "invalid hinge coordinates");
        test.p[i] = coords[i];
    }
    int matrix[RIG_M][RIG_W] = {{0}};
    RigMinor bars = rig_bars(&test, matrix);
    rig_hinge(&test, bars.rank);
}

static void rig_graph(const RigGraph *g) {
    int d = g->d, n = g->n, m = g->m;
    int bound = d * n - d * (d + 1) / 2;
    int matrix[RIG_M][RIG_W] = {{0}};
    unsigned incidence[RIG_M] = {0};
    start("rig.%s.points", g->name);
    for (int i = 0; i < n * d; ++i) num(g->p[i]);
    end();
    start("rig.%s.edges", g->name);
    for (int e = 0; e < m; ++e) {
        int i = g->bars[e][0], j = g->bars[e][1];
        require(i >= 0 && i < n && j >= 0 && j < n && i != j, "invalid bar");
        incidence[e] = (1u << i) | (1u << j);
        for (int f = 0; f < e; ++f)
            require(incidence[f] != incidence[e], "repeated bar");
        num(i);
        num(j);
    }
    end();

    int tight[21] = {0}, tested = 0, bad = 0;
    for (unsigned s = 0; s < (1u << n); ++s) {
        int size = rig_card(s);
        if (size < 2) continue;
        ++tested;
        int cap = size == 2 ? 1 : (d == 2 ? 2 * size - 3 : 3 * size - 6);
        int bars = 0;
        for (int i = 0; i < m; ++i) bars += (s & incidence[i]) == incidence[i];
        bad += bars > cap;
        tight[size] += bars == cap;
    }
    start("rig.%s.counts", g->name);
    num(tested);
    num(bad);
    for (int k = 2; k <= n; ++k) num(tight[k]);
    end();

    RigMinor w = rig_bars(g, matrix);
    start("rig.%s.minor", g->name);
    rig_emit_minor(w);
    end();
    if (d == 2) {
        require(bad == (n == 4) && w.rank == (m < bound ? m : bound), "planar counts");
        if (m <= 9) rig_planar(g, matrix);
        else require(!bad && w.rank == m, "Desargues independence");
    } else if (strcmp(g->name, "braced") == 0) {
        require(!bad && w.rank == bound && m == bound, "single-bar control");
    } else {
        require(n == 8 && m == 18 && bound == m && !bad, "Maxwell counts");
        RigMinor kernel = rig_hinge(g, w.rank);
        start("rig.%s.motions", g->name);
        num(7 * g->m);
        rig_emit_minor(kernel);
        end();
    }
    start("rig.%s.result", g->name);
    num(d);
    num(n);
    num(m);
    num(bound);
    num(!bad && m == bound);
    num(w.rank);
    end();
}

static void rigidity_certify(void) {
    RigGraph plane = {
        .d = 2, .p = {0,0, 1,0, 0,1, 2,2, 3,1, 1,2}
    };
    for (int t = 0; t < 4; ++t) {
        const char *names[] = {"K3", "K4", "K33", "prism"};
        plane.name = names[t];
        plane.n = t < 2 ? 3 + t : 6;
        plane.m = 0;
        for (int i = 0; i < plane.n; ++i)
            for (int j = i + 1; j < plane.n; ++j) {
                if (t == 2 && i / 3 == j / 3) continue;
                if (t == 3 && i / 3 != j / 3) continue;
                plane.bars[plane.m][0] = i;
                plane.bars[plane.m++][1] = j;
            }
        if (t == 3)
            for (int i = 0; i < 3; ++i) {
                plane.bars[plane.m][0] = i;
                plane.bars[plane.m++][1] = i + 3;
            }
        rig_graph(&plane);
    }
    RigGraph des = {.name = "Desargues", .d = 2, .n = 20, .m = 30};
    for (int i = 0; i < 20; ++i) {
        des.p[2*i] = i / 4;
        des.p[2*i+1] = i % 4;
    }
    for (int i = 0; i < 10; ++i) {
        des.bars[i][0] = des.bars[10+i][0] = i;
        des.bars[i][1] = (i + 1) % 10;
        des.bars[10+i][1] = des.bars[20+i][0] = 10 + i;
        des.bars[20+i][1] = 10 + (i + 3) % 10;
    }
    rig_graph(&des);
    rig_graph(&rig_banana);
    RigGraph braced = rig_banana;
    braced.name = "braced";
    braced.bars[17][0] = 2;
    braced.bars[17][1] = 6;
    rig_graph(&braced);
}
