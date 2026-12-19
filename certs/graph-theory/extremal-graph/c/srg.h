#ifndef SRG_H
#define SRG_H

/* Counts and matrix indices are bounded by the fixed orders below.
   The largest entry of A^3 is at most 50^2. */
typedef struct {
    int n, d, lambda, mu;
} SrgParameters;

typedef struct {
    int a[50][50];
} SrgMatrix;

static i128 srg_quadratic(i128 c0, i128 c1, i128 c2, i128 d) {
    return add(c0, mul(d, add(c1, mul(c2, d))));
}

/* Enumerate integral multiplicities. The sign test undoes the squaring. */
static int srg_plus(int n, int d, int linear, int disc) {
    const i128 target = sub(neg(mul(2, d)), mul(linear, n - 1));
    int plus = -1;
    for (int m = 0; m < n; ++m) {
        const i128 difference = sub(m, n - 1 - m);
        if (mul(disc, mul(difference, difference)) != mul(target, target)) continue;
        if (mul(target, difference) < 0) continue;
        require(plus == -1, "ambiguous spectral count");
        plus = m;
    }
    require(plus >= 0, "nonintegral spectral count");
    return plus;
}

static void srg_moore(void) {
    start("moore-identity");
    i128 delta0 = field(-3);
    i128 delta1 = field(4);
    i128 trace0 = field(0);
    i128 trace1 = field(-2);
    i128 trace2 = field(1);
    i128 factor = field(16);
    i128 r0 = field(-15);
    i128 r1 = field(0);
    i128 r2 = field(0);
    finish();
    /* Both sides have degree at most two. Three values determine them. */
    for (int d = 0; d <= 2; ++d) {
        i128 delta = add(delta0, mul(d, delta1));
        i128 trace = srg_quadratic(trace0, trace1, trace2, d);
        require(delta == add(1, mul(4, d - 1)), "Moore discriminant");
        require(trace == sub(mul(d, d), mul(2, d)), "Moore trace");
        i128 remainder = sub(mul(factor, trace), mul(delta, sub(delta, 2)));
        require(remainder == srg_quadratic(r0, r1, r2, d), "Moore polynomial");
    }
    bool possible[58] = {false};
    possible[2] = true;  /* the unique positive trace zero */
    start("moore-divisors");
    const int bound = 15;
    field(neg(r0));
    for (int s = 1; s <= bound; ++s) {
        if (bound % s != 0) continue;
        field(s);
        int d = (s * s + 3) / 4;
        require(4 * d - 3 == s * s && d * (d - 2) % s == 0, "Moore divisor");
        require(d >= 1 && d <= 57 && !possible[d], "Moore degree range");
        possible[d] = true;
    }
    finish();
    for (int d = 1; d <= 57; ++d) {
        if (!possible[d]) continue;
        int n = d * d + 1, disc = 4 * d - 3;
        int plus = srg_plus(n, d, -1, disc);
        start("moore-degree");
        field(d);
        field(n);
        field(disc);
        field(plus);
        field(n - 1 - plus);
        finish();
    }
}

/* On the 27 lines, adjacency is orthogonality for diag(1,-1,...,-1).
   The coordinates are E_i, 2H - sum_{j!=i} E_j and H - E_i - E_j. */
static void srg_lines(SrgMatrix *graph) {
    int lines[27][7] = {{0}};
    int next = 12;
    for (int i = 0; i < 6; ++i) {
        lines[i][1 + i] = 1;
        lines[6 + i][0] = 2;
        for (int j = 0; j < 6; ++j) lines[6 + i][1 + j] = (j == i) ? 0 : -1;
        for (int j = i + 1; j < 6; ++j) {
            lines[next][0] = 1;
            lines[next][1 + i] = -1;
            lines[next][1 + j] = -1;
            ++next;
        }
    }
    for (int i = 0; i < 27; ++i) {
        for (int j = 0; j < 27; ++j) {
            int product = lines[i][0] * lines[j][0];
            for (int k = 1; k <= 6; ++k) product -= lines[i][k] * lines[j][k];
            graph->a[i][j] = product == 0;
        }
    }
}

static bool srg_adjacent(int n, int a, int b) {
    if (n == 16) {
        int x = a ^ b;
        return x == 7 || x == 11 || x == 13 || x == 14 || x == 15;
    }
    /* C5, Petersen, Hoffman–Singleton. Orient the mixed pair P to Q. */
    int split = n == 50 ? 25 : 5;
    int lo = a < b ? a : b, hi = a < b ? b : a;
    if (lo / 5 == hi / 5) {
        int gap = hi - lo;
        return lo < split ? gap == 1 || gap == 4 : gap == 2 || gap == 3;
    }
    if (lo >= split || hi < split) return false;
    return (hi - lo) % 5 == ((lo / 5) * ((hi - split) / 5)) % 5;
}

static void srg_read(SrgMatrix *graph, int n) {
    for (int i = 0; i < n; ++i) {
        uint64_t mask = 0;
        for (int j = 0; j < n; ++j) mask |= (uint64_t)graph->a[i][j] << j;
        uint64_t witness = (uint64_t)field(mask);
        for (int j = 0; j < n; ++j) graph->a[i][j] = (int)((witness >> j) & 1);
    }
    finish();
}

static int srg_dot(const SrgMatrix *g, int n, int i, int j) {
    int sum = 0;
    for (int k = 0; k < n; ++k) sum += g->a[i][k] * g->a[k][j];
    return sum;
}

static void srg_flips(SrgMatrix *g, int n, int d) {
    for (int b = 2; b >= 1; --b) {
        int insert = 1 - g->a[0][b];
        g->a[0][b] = g->a[b][0] = insert;
        int violations = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                int entry = srg_dot(g, n, i, j) + g->a[i][j] - (i == j ? d - 1 : 0);
                if (entry != 1) ++violations;
            }
        }
        int third = -1;
        for (int j = 0; j < n; ++j) {
            if (g->a[0][j] && g->a[j][b]) {
                require(third < 0, "multiple common neighbors after flip");
                third = j;
            }
        }
        require(insert == b - 1 && third == (insert ? 1 : -1), "flip triangle");
        require(violations == 4 * d + 4 * insert, "Moore flip failure count");
        start("srg-flip");
        field(n);
        field(0);
        field(b);
        field(insert);
        field(violations);
        field(third);
        finish();
        g->a[0][b] = g->a[b][0] = 1 - insert;
    }
}

static void srg_check(SrgParameters p) {
    const int n = p.n, d = p.d, u = p.lambda - p.mu, v = d - p.mu;
    SrgMatrix g = {0}, square = {0};
    if (n == 27) srg_lines(&g);
    else {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                g.a[i][j] = srg_adjacent(n, i, j);
    }
    start("srg-graph");
    field(n);
    field(d);
    srg_read(&g, n);
    int edges = 0;
    for (int i = 0; i < n; ++i) {
        int degree = 0;
        require(!g.a[i][i], "SRG loop");
        for (int j = 0; j < n; ++j) {
            require(g.a[i][j] == g.a[j][i], "SRG symmetry");
            degree += g.a[i][j];
            if (j > i) edges += g.a[i][j];
            square.a[i][j] = srg_dot(&g, n, i, j);
            int count = i == j ? d : g.a[i][j] ? p.lambda : p.mu;
            require(square.a[i][j] == count, "SRG common neighbors");
        }
        require(degree == d, "SRG degree");
    }
    require(2 * edges == n * d, "SRG edge count");
    const i128 poly[4] = {mul(d, v), sub(mul(d, u), v), neg(add(d, u)), 1};
    i128 traces[4] = {0};
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int cube = 0;
            for (int k = 0; k < n; ++k) cube += g.a[i][k] * square.a[k][j];
            int terms[4] = {i == j, g.a[i][j], square.a[i][j], cube};
            i128 residual = 0;
            for (int k = 0; k < 4; ++k) {
                residual = add(residual, mul(poly[k], terms[k]));
                if (i == j) traces[k] = add(traces[k], terms[k]);
            }
            require(residual == 0, "SRG cubic");
        }
    }
    require(traces[0] == n && traces[1] == 0 && traces[2] == n * d &&
            traces[3] == n * d * p.lambda, "SRG traces");
    const int disc = u * u + 4 * v;
    int plus = srg_plus(n, d, u, disc);
    require(plus > 0 && plus < n - 1 && d * d - u * d - v == p.mu * n, "SRG roots");
    start("srg-proof");
    field(n);
    field(d);
    field(p.lambda);
    field(p.mu);
    field(edges);
    field(n * n);
    field(u);
    field(disc);
    field(plus);
    field(n - 1 - plus);
    for (int k = 0; k < 4; ++k) field(traces[k]);
    for (int k = 0; k < 4; ++k) field(poly[k]);
    finish();
    if (!p.lambda && p.mu == 1) {
        require(n == d * d + 1, "Moore order");
        for (int i = 0; i < 5; ++i) require(g.a[i][(i + 1) % 5], "pentagon");
        if (n > 5) srg_flips(&g, n, d);
    }
}

static void srg_friendship(void) {
    start("friendship-identity");
    i128 n0 = field(1);
    i128 n1 = field(-1);
    i128 n2 = field(1);
    i128 u0 = field(-1);
    i128 u1 = field(1);
    i128 r0 = field(1);
    i128 r1 = field(0);
    i128 r2 = field(0);
    for (int d = 0; d <= 2; ++d) {
        i128 order = srg_quadratic(n0, n1, n2, d);
        i128 rad = add(u0, mul(u1, d));
        require(add(order, rad) == d * d, "friendship order");
        require(sub(mul(d, d), mul(rad, d + 1)) == srg_quadratic(r0, r1, r2, d),
                "friendship polynomial");
    }
    /* Commute on basis pairs of degrees (1,0) and (0,1). */
    for (int edge = 0; edge <= 1; ++edge) {
        for (int j = 0; j <= 1; ++j) {
            int left = (1 - j) + j * edge;
            int right = j + (1 - j) * edge;
            field(left - right);
            require(left - right == (edge ? 0 : 1 - 2 * j), "degree commutator");
        }
    }
    finish();
    const int sizes[] = {3, 5, 7, 9, 11, 13, 15, 49};
    for (size_t t = 0; t < sizeof sizes / sizeof *sizes; ++t) {
        int n = sizes[t];
        SrgMatrix g = {0};
        for (int i = 1; i < n; ++i) {
            g.a[0][i] = g.a[i][0] = 1;
            g.a[i][1 + ((i - 1) ^ 1)] = 1;
        }
        start("windmill");
        field(n);
        field((n - 1) / 2);
        field(3 * ((n - 1) / 2));
        srg_read(&g, n);
        for (int i = 0; i < n; ++i) {
            int degree = i ? 2 : n - 1;
            require(!g.a[i][i], "windmill loop");
            int matched = 0;
            for (int j = 0; j < n; ++j) {
                require(g.a[i][j] == g.a[j][i], "windmill symmetry");
                int common = srg_dot(&g, n, i, j);
                require(common == (i == j ? degree : 1), "friendship equation");
                if (g.a[i][j]) matched += common;
            }
            require(matched == degree && matched % 2 == 0, "windmill matching");
        }
    }
}

static void verify_srg(void) {
    const SrgParameters cases[] = {
        {5, 2, 0, 1}, {10, 3, 0, 1}, {50, 7, 0, 1}, {16, 5, 0, 2}, {27, 16, 10, 8}
    };
    srg_moore();
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) srg_check(cases[i]);
    srg_friendship();
}

#endif
