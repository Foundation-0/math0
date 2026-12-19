/* Each player sees their own actions as rows. */
enum { G_SIZE = 32 };
typedef struct {
    int rows, cols;
    Q a[G_SIZE][G_SIZE];
} GPay;

static void g_scan_mix(Q *p, int n) {
    Q total = num(0);
    for (int i = 0; i < n; ++i) {
        p[i] = q();
        check(cmp(p[i], num(0)) >= 0, "negative probability");
        total = add(total, p[i]);
    }
    check(cmp(total, num(1)) == 0, "probability mass");
}

static int g_same(const Q *x, const Q *y, int n) {
    for (int i = 0; i < n; ++i)
        if (cmp(x[i], y[i])) return 0;
    return 1;
}

static void g_blotto(const GPay *a) {
    int troops[21][3], count = 0;
    check(a->rows == 21 && a->cols == 21, "Blotto dimensions");
    for (int left = 5; left >= 0; --left)
        for (int third = left; third >= 0; --third) {
            troops[count][0] = 5 - left;
            troops[count][1] = left - third;
            troops[count++][2] = third;
        }
    for (int i = 0; i < count; ++i)
        for (int j = 0; j < count; ++j) {
            int score = 0;
            for (int h = 0; h < 3; ++h) {
                int d = troops[i][h] - troops[j][h];
                score += d < 0 ? -1 : d > 0;
            }
            check(cmp(a->a[i][j], num(score)) == 0, "Blotto payoff");
        }
}

static void g_saddle(const GPay *a) {
    Q x[G_SIZE], y[G_SIZE], lower[G_SIZE];
    g_scan_mix(x, a->rows);
    g_scan_mix(y, a->cols);
    Q v = q();
    for (int j = 0; j < a->cols; ++j) lower[j] = num(0);
    for (int i = 0; i < a->rows; ++i) {
        Q upper = num(0);
        for (int j = 0; j < a->cols; ++j) {
            upper = add(upper, mul(a->a[i][j], y[j]));
            lower[j] = add(lower[j], mul(a->a[i][j], x[i]));
        }
        int delta = cmp(upper, v);
        check(delta <= 0, "row deviation");
        check(!delta || !cmp(x[i], num(0)), "row slack on support");
    }
    for (int j = 0; j < a->cols; ++j) {
        int delta = cmp(lower[j], v);
        check(delta >= 0, "column deviation");
        check(!delta || !cmp(y[j], num(0)), "column slack on support");
    }
}

static Q g_action(const GPay *p, int i, const Q *y) {
    Q value = num(0);
    for (int j = 0; j < p->cols; ++j)
        value = add(value, mul(y[j], p->a[i][j]));
    return value;
}

static Q g_utility(const GPay *p, const Q *x, const Q *y) {
    Q value = num(0), rewards[G_SIZE];
    for (int i = 0; i < p->rows; ++i) {
        rewards[i] = g_action(p, i, y);
        value = add(value, mul(x[i], rewards[i]));
    }
    for (int i = 0; i < p->rows; ++i) {
        int gap = cmp(rewards[i], value);
        check(gap <= 0, "profitable deviation");
        check(gap == 0 || !cmp(x[i], num(0)), "suboptimal support");
    }
    return value;
}

static Q g_nash(const GPay *a, const GPay *b, const Q *x, const Q *y) {
    return add(g_utility(a, x, y), g_utility(b, y, x));
}

static int g_support(const Q *x, int n) {
    int mask = 0;
    for (int i = 0; i < n; ++i)
        if (cmp(x[i], num(0))) mask |= 1 << i;
    return mask;
}

/* Polytopes of mixes that make the specified pure actions best replies.
   All constraints except unit mass are homogeneous. In dimension three
   the line through two independent active planes is their cross product. */
typedef struct {
    int covered, multiple;
    Q vertex[3];
} GFace;

static void g_intersect(const GPay *p, int best, const int *index, int k,
                        const Q *u, const Q *v, GFace *face) {
    Q ray[3];
    if (k == 3) {
        for (int j = 0; j < 3; ++j) {
            int s = (j + 1) % 3, t = (j + 2) % 3;
            ray[j] = sub(mul(u[s], v[t]), mul(u[t], v[s]));
        }
    } else if (k == 2) {
        ray[0] = u[1];
        ray[1] = sub(num(0), u[0]);
    } else {
        ray[0] = num(1);
    }
    Q total = num(0), x[3] = {num(0), num(0), num(0)};
    for (int j = 0; j < k; ++j) total = add(total, ray[j]);
    if (!cmp(total, num(0))) return;
    for (int j = 0; j < k; ++j) {
        x[index[j]] = divq(ray[j], total);
        if (cmp(x[index[j]], num(0)) < 0) return;
    }
    Q maximum = g_action(p, 0, x);
    for (int i = 1; i < p->rows; ++i) {
        Q value = g_action(p, i, x);
        if (cmp(value, maximum) > 0) maximum = value;
    }
    for (int i = 0; i < p->rows; ++i)
        if ((best & (1 << i)) && cmp(g_action(p, i, x), maximum)) return;
    if (face->covered && !g_same(x, face->vertex, p->cols)) face->multiple = 1;
    face->covered |= g_support(x, p->cols);
    memcpy(face->vertex, x, sizeof x);
}

static GFace g_face(const GPay *p, int best, int support) {
    int index[3], k = 0, anchor = 0;
    for (int j = 0; j < p->cols; ++j)
        if (support & (1 << j)) index[k++] = j;
    while (!(best & (1 << anchor))) ++anchor;
    Q planes[5][3];
    int count = 0;
    for (int j = 0; j < k; ++j) {
        for (int h = 0; h < k; ++h) planes[count][h] = num(h == j);
        ++count;
    }
    for (int i = 0; i < p->rows; ++i) {
        if (i == anchor) continue;
        for (int h = 0; h < k; ++h)
            planes[count][h] = sub(p->a[anchor][index[h]], p->a[i][index[h]]);
        ++count;
    }
    GFace face = {0};
    if (k == 1) g_intersect(p, best, index, k, NULL, NULL, &face);
    for (int i = 0; i < count; ++i) {
        if (k == 2) g_intersect(p, best, index, k, planes[i], NULL, &face);
        if (k == 3)
            for (int j = 0; j < i; ++j)
                g_intersect(p, best, index, k, planes[i], planes[j], &face);
    }
    return face;
}

static Q g_complete(const GPay *a, const GPay *b) {
    int ns = 1 << a->rows, nt = 1 << b->rows;
    int seen[8][8] = {{0}};
    int count = integer(1, (ns - 1) * (nt - 1));
    Q ceiling = num(0);
    for (int i = 0; i < count; ++i) {
        Q x[3], y[3];
        g_scan_mix(x, a->rows);
        g_scan_mix(y, b->rows);
        Q value = g_nash(a, b, x, y);
        if (!i || cmp(value, ceiling) > 0) ceiling = value;
        int s = g_support(x, a->rows), t = g_support(y, b->rows);
        check(!seen[s][t], "duplicate equilibrium support");
        seen[s][t] = 1;
    }
    for (int s = 1; s < ns; ++s)
        for (int t = 1; t < nt; ++t) {
            GFace x = g_face(b, t, s), y = g_face(a, s, t);
            int feasible = x.covered == s && y.covered == t;
            check(!feasible || (!x.multiple && !y.multiple), "infinite equilibrium set");
            check(feasible == seen[s][t], "incomplete Nash list");
        }
    return ceiling;
}

static Q g_correlated(const GPay *a, const GPay *b) {
    Q joint[G_SIZE * G_SIZE], welfare = num(0);
    g_scan_mix(joint, a->rows * b->rows);
    for (int side = 0; side < 2; ++side) {
        const GPay *p = side ? b : a;
        for (int i = 0; i < p->rows; ++i) {
            Q weights[G_SIZE];
            for (int j = 0; j < p->cols; ++j)
                weights[j] = joint[side ? j * p->rows + i : i * p->cols + j];
            Q follow = g_action(p, i, weights);
            for (int d = 0; d < p->rows; ++d)
                check(cmp(follow, g_action(p, d, weights)) >= 0, "disobedience");
            welfare = add(welfare, follow);
        }
    }
    check(!cmp(welfare, q()), "correlated welfare");
    return welfare;
}

static void g_farkas(const GPay *p) {
    int chosen = integer(1, (1 << p->rows) - 1);
    int support = integer(1, (1 << p->cols) - 1);
    int count = integer(1, p->rows * p->rows);
    Q coeff[3] = {num(0), num(0), num(0)};
    while (count--) {
        int i = integer(0, p->rows - 1);
        int d = integer(0, p->rows - 1);
        Q w = q();
        check((chosen & (1 << i)) && cmp(w, num(0)) > 0, "invalid Farkas term");
        for (int j = 0; j < p->cols; ++j)
            if (support & (1 << j))
                coeff[j] = add(coeff[j], mul(w, sub(p->a[i][j], p->a[d][j])));
    }
    for (int j = 0; j < p->cols; ++j)
        if (support & (1 << j))
            check(cmp(coeff[j], num(0)) < 0, "Farkas contradiction missing");
}

static void games(const char *kind) {
    GPay a, b;
    int bound = (IS("all-nash") || IS("ce") || IS("farkas")) ? 3 : G_SIZE;
    b.cols = a.rows = integer(1, bound);
    b.rows = a.cols = integer(1, bound);
    for (int i = 0; i < a.rows; ++i)
        for (int j = 0; j < a.cols; ++j)
            a.a[i][j] = q();
    if (IS("minimax") || IS("blotto")) {
        if (IS("blotto")) g_blotto(&a);
        g_saddle(&a);
        return;
    }
    for (int i = 0; i < a.rows; ++i)
        for (int j = 0; j < a.cols; ++j)
            b.a[j][i] = q();

    if (IS("nash") || IS("irrational")) {
        Q x[G_SIZE], z[G_SIZE], y[G_SIZE];
        g_scan_mix(x, a.rows);
        if (IS("irrational")) g_scan_mix(z, a.rows);
        g_scan_mix(y, b.rows);
        g_nash(&a, &b, x, y);
        if (IS("irrational")) {
            check(!g_same(x, z, a.rows), "constant segment");
            g_nash(&a, &b, z, y);
            g_correlated(&a, &b);
        }
    } else if (IS("all-nash") || IS("ce")) {
        Q max_ne = g_complete(&a, &b);
        if (IS("ce"))
            check(cmp(g_correlated(&a, &b), max_ne) > 0, "no strict welfare advantage");
    } else if (IS("dominance")) {
        for (int side = 0; side < 2; ++side) {
            const GPay *p = side ? &b : &a;
            int loser = integer(0, p->rows - 1);
            int winner = integer(0, p->rows - 1);
            for (int j = 0; j < p->cols; ++j)
                check(cmp(p->a[loser][j], p->a[winner][j]) < 0, "weak dominance");
        }
    } else if (IS("farkas")) {
        g_farkas(integer(0, 1) ? &b : &a);
    } else {
        check(0, "unknown game kind");
    }
}
