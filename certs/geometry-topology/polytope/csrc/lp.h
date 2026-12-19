/* Rebuild every complementary basis from its mask. Solve triangular systems
   over the integers instead of carrying a simplex dictionary between pivots. */
enum { LP_D = 6 };

typedef struct {
    int n;
    i128 a[LP_D][2 * LP_D], b[LP_D], c[2 * LP_D];
} lp_model;

typedef struct {
    int basis[LP_D];
    i128 x[LP_D], z[2 * LP_D], y[LP_D];
} lp_vertex;

static void lp_record(int d, const char *field, int step, int n, const i128 *values) {
    char key[64];
    int size = step < 0 ? snprintf(key, sizeof key, "lp.d%d.%s", d, field)
                        : snprintf(key, sizeof key, "lp.d%d.%s.%d", d, field, step);
    CHECK(size > 0 && size < (int)sizeof key);
    record(key, n, values);
}

static lp_model lp_build(int d) {
    lp_model p = {.n = d};
    i128 row[2 * LP_D + 1] = {0};
    for (int i = 0; i < d; ++i) {
        p.b[i] = 1 << (3 * i);
        p.c[i] = 1 << (d - i - 1);
        p.a[i][i] = p.a[i][i + d] = 1;
        for (int j = 0; j < i; ++j)
            p.a[i][j] = 2 << (i - j);
        memcpy(row, p.a[i], 2 * d * sizeof *row);
        row[2 * d] = p.b[i];
        lp_record(d, "row", i, 2 * d + 1, row);
    }
    memcpy(row, p.c, 2 * d * sizeof *row);
    row[2 * d] = p.b[d - 1];
    lp_record(d, "objective", -1, 2 * d + 1, row);
    return p;
}

static lp_vertex lp_at(const lp_model *p, int mask) {
    lp_vertex v = {0};
    int d = p->n;
    i128 scale = p->b[d - 1], value = 0;
    for (int i = 0; i < d; ++i) {
        i128 prev = i == 0 ? 0 : v.x[i - 1];
        CHECK(prev % 4 == 0);
        i128 lo = prev / 4, hi = scale - lo;
        bool upper = (mask >> i) & 1;
        v.x[i] = upper ? hi : lo;
        CHECK(0 <= lo && lo < hi && hi <= scale);
        v.basis[i] = upper ? i : d + i;
        i128 slack = (hi - lo) * p->b[i];
        CHECK(slack > 0 && slack % scale == 0);
        v.z[v.basis[i]] = slack / scale;
        i128 lhs = 0;
        for (int j = 0; j < 2 * d; ++j)
            lhs += p->a[i][j] * v.z[j];
        CHECK(lhs == p->b[i]);
        value += v.z[i] * p->c[i];
    }
    CHECK(value == v.x[d - 1]);
    return v;
}

/* B^T y = c_B. The basic column for row i is zero above i and one at i. */
static void lp_price(const lp_model *p, lp_vertex *v, i128 *reduced) {
    for (int i = p->n - 1; i >= 0; --i) {
        int col = v->basis[i];
        CHECK(p->a[i][col] == 1);
        v->y[i] = p->c[col];
        for (int k = i + 1; k < p->n; ++k)
            v->y[i] -= v->y[k] * p->a[k][col];
    }
    for (int j = 0; j < 2 * p->n; ++j) {
        reduced[j] = p->c[j];
        for (int i = 0; i < p->n; ++i)
            reduced[j] -= p->a[i][j] * v->y[i];
    }
}

/* Solve B w = A_j for each direction used in the ratio and pricing checks. */
static void lp_direction(const lp_model *p, const lp_vertex *v, int j, i128 *w) {
    for (int i = 0; i < p->n; ++i) {
        w[i] = p->a[i][j];
        for (int k = 0; k < i; ++k)
            w[i] -= p->a[i][v->basis[k]] * w[k];
    }
}

static int lp_verify_costs(const lp_model *p, const lp_vertex *v, const i128 *reduced) {
    int enter = -1;
    i128 best = 0;
    for (int j = 0; j < 2 * p->n; ++j) {
        i128 w[LP_D], gain = p->c[j];
        lp_direction(p, v, j, w);
        for (int i = 0; i < p->n; ++i)
            gain -= p->c[v->basis[i]] * w[i];
        CHECK(gain == reduced[j]);
        if (gain > best) {
            best = gain;
            enter = j;
        }
    }
    if (enter >= 0)
        for (int j = 0; j < 2 * p->n; ++j)
            CHECK(j == enter || reduced[j] < best);
    return enter;
}

static int lp_pivot(const lp_model *p, const lp_vertex *v, int mask, int enter,
                    i128 gain, int step) {
    int d = p->n, k = -1;
    i128 data[4 + LP_D], *w = data + 4;
    lp_direction(p, v, enter, w);
    /* Compare ratios by cross multiplication. Rule out even a two-way tie. */
    for (int i = 0; i < d; ++i)
        if (w[i] > 0 && (k < 0 || v->z[v->basis[i]] * w[k] < v->z[v->basis[k]] * w[i]))
            k = i;
    CHECK(k == enter % d && w[k] == 1 && v->z[enter] == 0);
    i128 theta = v->z[v->basis[k]];
    CHECK(theta > 0 && gain > 0);
    int next = mask ^ (1 << k);
    lp_vertex endpoint = lp_at(p, next);
    CHECK(endpoint.z[enter] == theta);
    for (int i = 0; i < d; ++i) {
        int col = v->basis[i];
        CHECK(i == k || v->z[col] > theta * w[i]);
        CHECK(endpoint.z[col] == v->z[col] - theta * w[i]);
    }
    CHECK(endpoint.x[d - 1] == v->x[d - 1] + theta * gain);
    data[0] = enter;
    data[1] = v->basis[k];
    data[2] = theta;
    data[3] = theta * gain;
    lp_record(d, step < 0 ? "jump" : "pivot", step, 4 + d, data);
    return next;
}

static void lp_dual(const lp_model *p, const lp_vertex *v) {
    int d = p->n;
    i128 data[2 * LP_D + 1], bound = 0;
    for (int i = 0; i < d; ++i) {
        CHECK(v->y[i] >= 0);
        data[i] = v->y[i];
        bound += v->y[i] * p->b[i];
    }
    for (int j = 0; j < 2 * d; ++j) {
        i128 slack = -p->c[j];
        for (int i = 0; i < d; ++i)
            slack += p->a[i][j] * v->y[i];
        CHECK(slack >= 0 && slack * v->z[j] == 0);
    }
    data[d] = bound;
    data[d + 1] = bound - v->x[d - 1];
    CHECK(data[d + 1] == 0 && bound == p->b[d - 1]);
    lp_record(d, "standard_dual", -1, d + 2, data);

    /* Sum original inequalities after clearing the coefficient 1/4.
       Positive lower-row weights cancel the previous variable recursively. */
    i128 denom = 1 << (2 * (d - 1));
    i128 sum[LP_D] = {0}, rhs = 0;
    for (int j = 0; j < 2 * d; ++j) {
        int i = j % d;
        i128 m = j < d - 1 ? 1 << (2 * j) : (j == 2 * d - 1 ? denom : 0);
        data[j] = m;
        CHECK(m >= 0);
        if (i > 0)
            sum[i - 1] += m;
        sum[i] += j < d ? -4 * m : 4 * m;
        if (j >= d)
            rhs += 4 * m;
    }
    for (int i = 0; i < d; ++i)
        CHECK(sum[i] == (i == d - 1 ? 4 * denom : 0));
    CHECK(rhs * p->b[d - 1] == 4 * denom * v->x[d - 1]);
    data[2 * d] = denom;
    lp_record(d, "dual", -1, 2 * d + 1, data);
}

static void lp_walk(int d) {
    lp_model p = lp_build(d);
    bool seen[1 << LP_D] = {false};
    int mask = 0, jump = -1;
    for (int step = 0; step < (1 << d); ++step) {
        CHECK(mask == (step ^ (step >> 1)) && !seen[mask]);
        seen[mask] = true;
        lp_vertex v = lp_at(&p, mask);
        i128 data[1 + 3 * LP_D] = {mask}, reduced[2 * LP_D];
        memcpy(data + 1, v.x, d * sizeof *data);
        memcpy(data + 1 + d, v.z, 2 * d * sizeof *data);
        lp_record(d, "vertex", step, 1 + 3 * d, data);
        lp_price(&p, &v, reduced);
        int enter = lp_verify_costs(&p, &v, reduced);
        lp_record(d, "reduced", step, 2 * d, reduced);
        if (enter < 0) {
            CHECK(step == (1 << d) - 1 && mask == jump && mask == 1 << (d - 1));
            for (int j = 0; j < (1 << d); ++j)
                CHECK(seen[j]);
            lp_dual(&p, &v);
            lp_record(d, "summary", -1, 5, (i128[]){step + 1, step, 1, 1, 4});
            return;
        }
        if (step == 0) {
            CHECK(enter != d - 1);
            jump = lp_pivot(&p, &v, mask, d - 1, reduced[d - 1], -1);
        }
        mask = lp_pivot(&p, &v, mask, enter, reduced[enter], step);
    }
    CHECK(false);
}

static void certify_lp(void) {
    for (int d = 3; d <= LP_D; ++d)
        lp_walk(d);
}
