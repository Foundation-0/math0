#ifndef FLAGS_H
#define FLAGS_H

/* Every fraction is reduced and has a strictly positive denominator. */
typedef struct { i128 n, d; } fl_rat;
typedef fl_rat fl_mat[4][4];

static fl_rat fl_q(i128 n, i128 d) {
    require(d > 0, "flag denominator");
    i128 g = gcd128(n, d);
    return (fl_rat){n / g, d / g};
}

static fl_rat fl_add(fl_rat a, fl_rat b) {
    return fl_q(add(mul(a.n, b.d), mul(b.n, a.d)), mul(a.d, b.d));
}

static fl_rat fl_sub(fl_rat a, fl_rat b) {
    return fl_q(sub(mul(a.n, b.d), mul(b.n, a.d)), mul(a.d, b.d));
}

static fl_rat fl_mul(fl_rat a, fl_rat b) {
    return fl_q(mul(a.n, b.n), mul(a.d, b.d));
}

static fl_rat fl_output(fl_rat a) {
    i128 n = field(a.n);
    i128 d = field(a.d);
    return fl_q(n, d);
}

/* In-place Schur complements on a copy. Zero pivots require a zero column. */
static bool fl_ldl(int size, fl_mat gram, fl_rat diag[4]) {
    fl_mat s, l;
    for (int i = 0; i < size; ++i) {
        for (int j = 0; j < size; ++j) {
            if (fl_sub(gram[i][j], gram[j][i]).n) return false;
            s[i][j] = gram[i][j];
            l[i][j] = fl_q(i == j, 1);
        }
    }
    for (int k = 0; k < size; ++k) {
        fl_rat pivot = s[k][k];
        if (pivot.n < 0) return false;
        diag[k] = pivot;
        if (pivot.n == 0) {
            for (int i = k + 1; i < size; ++i)
                if (s[i][k].n) return false;
            continue;
        }
        for (int i = k + 1; i < size; ++i) {
            l[i][k] = fl_mul(s[i][k], fl_q(pivot.d, pivot.n));
            for (int j = k + 1; j < size; ++j)
                s[i][j] = fl_sub(s[i][j], fl_mul(l[i][k], s[k][j]));
        }
    }
    for (int i = 0; i < size; ++i) {
        for (int j = 0; j < size; ++j) {
            fl_rat entry = fl_q(0, 1);
            for (int k = 0; k < size; ++k)
                entry = fl_add(entry, fl_mul(diag[k], fl_mul(l[i][k], l[j][k])));
            if (fl_sub(entry, gram[i][j]).n) return false;
        }
    }
    return true;
}

static void fl_read(fl_mat grams[4]) {
    const int vector[4][4] = {{-1, 1}, {0, -1, 1, 0}, {-2, 1}, {0, -1, -1, 2}};
    const int denom[4] = {2, 1, 6, 4};
    fl_rat diagonal[4];
    for (int k = 0; k < 4; ++k) {
        int size = k % 2 ? 4 : 2;
        start("gram");
        field(k + 1);
        field(size);
        i128 d = field(denom[k]);
        for (int i = 0; i < size; ++i) {
            for (int j = 0; j < size; ++j)
                grams[k][i][j] = fl_q(field(vector[k][i] * vector[k][j]), d);
        }
        finish();
        require(fl_ldl(size, grams[k], diagonal), "non-PSD Gram matrix");
        start("ldl");
        field(k + 1);
        for (int i = 0; i < size; ++i) fl_output(diagonal[i]);
        finish();
    }
    const int controls[3][4] = {{1, 1, 0, 1}, {0, 1, 1, 0}, {1, 2, 2, 1}};
    for (int c = 0; c < 3; ++c) {
        fl_mat invalid;
        start("psd-control");
        field(c + 1);
        for (int k = 0; k < 4; ++k)
            invalid[k/2][k%2] = fl_q(field(controls[c][k]), 1);
        finish();
        require(!fl_ldl(2, invalid, diagonal), "Gram control accepted");
    }
}

/* Orbit-stabilizer count. Return zero if there is a smaller labelling. */
static int fl_orbit(int n, int mask, int a[4][4]) {
    int aut = 0;
    for (int code = 0; code < (1 << (2 * n)); ++code) {
        int used = 0, p[4];
        for (int i = 0; i < n; ++i) {
            p[i] = (code >> (2 * i)) & 3;
            used |= 1 << p[i];
        }
        if (used != (1 << n) - 1) continue;
        int label = 0, bit = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                label |= a[p[i]][p[j]] << bit++;
        if (label < mask) return 0;
        aut += label == mask;
    }
    int total = n == 3 ? 6 : 24;
    require(aut && total % aut == 0, "automorphism count");
    return total / aut;
}

/* Sum over unordered anchor pairs. Both pair Grams are invariant under
   swapping the two roots and under swapping the two extra vertices. */
static void fl_four(int a[4][4], fl_mat gram[4], fl_rat e, fl_rat d[4], int k4) {
    fl_rat zero = fl_q(0, 1), sixth = fl_q(1, 6);
    fl_rat g[2] = {zero, zero}, edge = zero;
    int matched = 0;
    for (int x = 0; x < 4; ++x) {
        for (int y = x + 1; y < 4; ++y) {
            int z = 0;
            while (z == x || z == y) ++z;
            int w = 6 - x - y - z;
            matched += a[x][y] * a[z][w];
            int i = 2 * a[x][z] + a[y][z], j = 2 * a[x][w] + a[y][w];
            int b = a[x][y];
            g[b] = fl_add(g[b], fl_mul(sixth, gram[1][i][j]));
            if (b) edge = fl_add(edge, fl_mul(sixth, gram[3][i][j]));
        }
    }
    fl_rat independent = fl_output(fl_q(matched, 6));
    fl_output(g[0]);
    fl_output(g[1]);
    fl_rat gs = fl_output(fl_mul(d[1], fl_q(1, 3)));
    fl_rat lhs = fl_sub(fl_add(e, d[3]), fl_add(independent, independent));
    fl_rat gr = fl_sub(lhs, fl_add(gs, fl_add(g[0], g[1])));
    require(gs.n >= 0 && gr.n == 0, "Goodman flag identity");
    fl_output(gr);

    /* Lift the vertex-rooted Gram to order four via the triple marginal. */
    fl_rat vertex = zero;
    for (int i = 0; i < 4; ++i) {
        fl_rat projected = zero;
        for (int j = 0; j < 3; ++j) {
            int first = j < i, second = (j + 1) % 3 < i;
            projected = fl_add(projected, gram[2][first][second]);
        }
        vertex = fl_add(vertex, fl_mul(fl_mul(projected, d[i]), fl_q(1, 3)));
    }
    fl_output(vertex);
    fl_output(edge);
    fl_rat target = fl_sub(fl_add(fl_q(2, 3), fl_q(3 * k4, 2)), e);
    fl_rat ts = fl_output(fl_sub(target, fl_add(vertex, edge)));
    fl_rat tr = fl_sub(target, fl_add(fl_add(vertex, edge), ts));
    require(ts.n >= 0 && tr.n == 0, "Turan flag identity");
    fl_output(tr);
}

static void fl_types(int n, fl_mat gram[4]) {
    int pairs = n * (n - 1) / 2, total = 0, types = 0;
    for (int mask = 0; mask < (1 << pairs); ++mask) {
        int a[4][4] = {{0}}, edges = 0, bit = 0;
        for (int x = 0; x < n; ++x) {
            for (int y = x + 1; y < n; ++y) {
                a[x][y] = a[y][x] = (mask >> bit++) & 1;
                edges += a[x][y];
            }
        }
        int orbit = fl_orbit(n, mask, a);
        if (!orbit) continue;
        ++types;
        total += orbit;
        int counts[4] = {0}, triples = 0;
        for (int x = 0; x < n; ++x)
            for (int y = x + 1; y < n; ++y)
                for (int z = y + 1; z < n; ++z) {
                    ++counts[a[x][y] + a[y][z] + a[z][x]];
                    ++triples;
                }
        start(n == 3 ? "flag3" : "flag4");
        field(mask);
        field(orbit);
        if (n == 4) field(edges == 6);
        fl_rat d[4], mass = fl_q(0, 1), projection = fl_q(0, 1);
        for (int i = 0; i < 4; ++i) {
            d[i] = fl_output(fl_q(counts[i], triples));
            mass = fl_add(mass, d[i]);
            projection = fl_add(projection, fl_mul(d[i], fl_q(i, 3)));
        }
        fl_rat e = fl_output(fl_q(edges, pairs));
        require(mass.n == mass.d && !fl_sub(e, projection).n, "flag edge density");
        if (n == 4) {
            fl_four(a, gram, e, d, edges == 6);
        } else {
            fl_rat square = fl_q(0, 1);
            for (int x = 0; x < 3; ++x) {
                int i = a[x][(x + 1) % 3], j = a[x][(x + 2) % 3];
                square = fl_add(square, fl_mul(fl_q(1, 3), gram[0][i][j]));
            }
            fl_output(square);
            fl_rat slack = fl_output(fl_mul(d[1], fl_q(1, 3)));
            fl_rat target = fl_add(fl_sub(fl_q(1, 2), e), d[3]);
            fl_rat residual = fl_output(fl_sub(target, fl_add(square, slack)));
            require(slack.n >= 0 && !residual.n, "Mantel flag identity");
        }
        finish();
    }
    require(types == (n == 3 ? 4 : 11) && total == (1 << pairs), "flag coverage");
}

static void fl_multipartite(int n, int r) {
    i128 edges = 0, wedges = 0, triangles = 0, size[5];
    for (int i = 0; i < r; ++i) {
        size[i] = n / r + (i < n % r);
        i128 deg = sub(n, size[i]);
        edges = add(edges, mul(size[i], deg));
        wedges = add(wedges, mul(size[i], mul(deg, deg)));
    }
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < i; ++j) {
            i128 other = sub(sub(n, size[i]), size[j]);
            triangles = add(triangles, mul(2, mul(mul(size[i], size[j]), other)));
        }
    }
    i128 single = mul(3, sub(add(triangles, mul(n, edges)), mul(2, wedges)));
    i128 variance = sub(mul(n, wedges), mul(edges, edges));
    require(single == 0 && variance >= 0, "multipartite counts");
    start("goodman");
    field(n);
    field(r);
    field(edges);
    field(wedges);
    field(triangles);
    field(single);
    field(variance);
    fl_rat e = fl_output(fl_q(edges, n * n));
    fl_rat t = fl_output(fl_q(triangles, n * n * n));
    fl_rat gap = fl_output(fl_sub(fl_add(t, e), fl_mul(fl_add(e, e), e)));
    require(!fl_sub(gap, fl_q(mul(2, variance), n * n * n * n)).n, "Goodman gap");
    require((gap.n == 0) == (n % r == 0) &&
            (gap.n || !fl_sub(e, fl_q(r - 1, r)).n), "Goodman equality");
    finish();
}

static void verify_flags(void) {
    fl_mat grams[4];
    fl_read(grams);
    fl_types(3, grams);
    fl_types(4, grams);
    for (int n = 6; n <= 15; ++n)
        for (int r = 2; r <= 5; ++r) fl_multipartite(n, r);
}

#endif
