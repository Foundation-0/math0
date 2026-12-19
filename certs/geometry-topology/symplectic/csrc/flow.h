#ifndef SYMPLECTIC_FLOW_H
#define SYMPLECTIC_FLOW_H

/* Exact step maps in (q_1,...,q_n,p_1,...,p_n) order, unit kinetic mass. */
enum { EULER, VERLET, MIDPOINT, COMPOSITION };

static Mat blocks(Mat top, Mat bottom)
{
    int n = top.n;
    Mat out = zero(2 * n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            out.a[i][j] = top.a[i][j];
            out.a[i + n][j + n] = bottom.a[i][j];
        }
    return out;
}

static Mat verlet_step(Mat k, Q h)
{
    int n = k.n;
    Mat kick = eye(2 * n), drift = eye(2 * n);
    Q half = mul(h, frac(-1, 2));
    for (int i = 0; i < n; ++i) {
        drift.a[i][n + i] = h;
        for (int j = 0; j < n; ++j)
            kick.a[n + i][j] = mul(half, k.a[i][j]);
    }
    return mm(kick, mm(drift, kick));
}

/* A symmetric composition of a symmetric second-order step has order
   at least four if the times sum to one and their cubes sum to zero.
   The nine stages here keep all entries rational. */
static Mat rational_composition(Mat k, Q h)
{
    Q small = frac(1, 6), center = frac(-1, 3);
    Q sum = integer(0), cubic = integer(0);
    Mat s = verlet_step(k, mul(h, small));
    Mat t = eye(s.n);
    for (int i = 0; i < 9; ++i) {
        Q w = i == 4 ? center : small;
        sum = add(sum, w);
        cubic = add(cubic, mul(w, mul(w, w)));
        t = mm(i == 4 ? verlet_step(k, mul(h, center)) : s, t);
    }
    check(eq(sum, integer(1)) && signq(cubic) == 0, "composition order");
    return t;
}

/* For a reversible block map [A B; C A] with commuting symmetric
   blocks, A^2-BC=I implies that diag(-C/h,B/h) is invariant. */
static Mat composition_shadow(Mat t, Q h)
{
    int n = t.n / 2;
    Mat d = zero(t.n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            d.a[i][j] = divq(neg(t.a[i + n][j]), h);
            d.a[i + n][j + n] = divq(t.a[i][j + n], h);
        }
    return d;
}

static Q flow_dot(const Q row[], const Q z[], int n)
{
    Q x = integer(0);
    for (int i = 0; i < n; ++i)
        if (signq(row[i]) != 0)
            x = add(x, mul(row[i], z[i]));
    return x;
}

static Q flow_energy(const Mat *d, const Q z[])
{
    Q e = integer(0);
    for (int i = 0; i < d->n; ++i)
        e = add(e, mul(z[i], flow_dot(d->a[i], z, d->n)));
    return mul(frac(1, 2), e);
}

/* Recompute each orbit point and its energy, including repeated visits. */
static void replay_flow(const Mat *t, const Mat *d, int steps, int method, Q jac)
{
    int n = t->n;
    Q z[MAXD] = {{0}}, next[MAXD], last[MAXD];
    int nonzero = 0;
    for (int i = 0; i < n; ++i) {
        z[i] = readq();
        nonzero |= signq(z[i]) != 0;
    }
    check(nonzero, "trivial orbit");
    for (int i = 0; i < n; ++i)
        last[i] = readq();
    Q e = flow_energy(d, z);
    expectq(e);
    for (int step = 0; step < steps; ++step) {
        for (int i = 0; i < n; ++i)
            next[i] = flow_dot(t->a[i], z, n);
        Q energy = flow_energy(d, next);
        if (method == EULER) {
            check(signq(sub(energy, e)) > 0, "Euler energy did not increase");
            if (n == 2)
                check(eq(energy, mul(jac, e)), "Euler energy factor");
        } else {
            check(eq(energy, e), "shadow energy drift");
        }
        e = energy;
        for (int i = 0; i < n; ++i)
            z[i] = next[i];
    }
    for (int i = 0; i < n; ++i)
        check(eq(z[i], last[i]), "final state");
    expectq(e);
}

static void flow_case(void)
{
    int method = number(EULER, COMPOSITION), n = number(1, MAXD / 2);
    Mat k = readmat(n);
    Q h = readq();
    check(spd(k) && signq(h) > 0, "stiffness or step");
    Mat m = blocks(k, eye(n)), d = m;
    Mat ident = eye(2 * n), t;
    Q h2 = mul(h, h);
    if (method == EULER) {
        t = madd(ident, mscale(h, mm(form(2 * n), m)));
    } else if (method == VERLET) {
        t = verlet_step(k, h);
        Mat stiffness = madd(k, mscale(mul(h2, frac(-1, 4)), mm(k, k)));
        d = blocks(stiffness, eye(n));
    } else if (method == MIDPOINT) {
        Mat b = mscale(mul(h, frac(1, 2)), mm(form(2 * n), m));
        Mat left = madd(ident, mscale(integer(-1), b));
        Mat right = madd(ident, b);
        t = mm(inverse(left), right);
        check(same(mm(left, t), right), "midpoint equation");
    } else {
        t = rational_composition(k, h);
        d = composition_shadow(t, h);
    }
    expectmat(t);
    Q jac = det(t), trace = integer(0);
    for (int i = 0; i < t.n; ++i)
        trace = add(trace, t.a[i][i]);
    expectq(jac);
    expectq(trace);
    int positive = method != EULER && spd(d);
    expectint(positive);
    expectmat(d);

    if (method == EULER) {
        Mat pullback = mm(trans(t), mm(d, t));
        Mat growth = mscale(h2, blocks(mm(k, k), k));
        check(eq(jac, det(madd(eye(n), mscale(h2, k)))) &&
              signq(sub(jac, integer(1))) > 0, "Euler volume");
        check(spd(growth) && same(pullback, madd(m, growth)), "Euler energy");
        check(!symplectic(t), "Euler form");
    } else {
        check(eq(jac, integer(1)) && symplectic(t), "step form or determinant");
        /* T^t D T = D iff T^t D = D T^{-1}. Use the latter form to
           bound intermediate denominators. T^{-1} = -J T^t J. */
        Mat j = form(t.n);
        Mat rev = mscale(integer(-1), mm(j, mm(trans(t), j)));
        check(same(d, trans(d)) && same(mm(trans(t), d), mm(d, rev)), "shadow form");
    }
    if (n == 1) {
        Q x = mul(h2, k.a[0][0]);
        int elliptic = signq(sub(integer(4), mul(trace, trace))) > 0;
        if (method == VERLET) {
            check(eq(trace, sub(integer(2), x)), "Verlet trace");
            check(positive == elliptic && elliptic == (signq(sub(integer(4), x)) > 0),
                  "Verlet threshold");
        } else if (method == MIDPOINT) {
            Q r = divq(sub(integer(4), x), add(integer(4), x));
            check(eq(trace, add(r, r)) && elliptic && positive, "midpoint stability");
        }
    }
    int steps = number(0, 100000);
    if (steps)
        replay_flow(&t, &d, steps, method, jac);
}

/* Standard three-stage Yoshida composition. Work in Q[c]/(c^3-2)
   with coordinates in the ordered basis (1,c,c^2). */
typedef struct { Q v[3]; } Cubic;
typedef struct { Cubic a[2][2]; } CubicMap;

static Cubic cubic_scalar(Q x)
{
    return (Cubic){{x, integer(0), integer(0)}};
}

static Cubic cubic_add(Cubic x, Cubic y)
{
    for (int i = 0; i < 3; ++i)
        x.v[i] = add(x.v[i], y.v[i]);
    return x;
}

static Cubic cubic_scale(Q x, Cubic y)
{
    for (int i = 0; i < 3; ++i)
        y.v[i] = mul(x, y.v[i]);
    return y;
}

static Cubic cubic_mul(Cubic x, Cubic y)
{
    Cubic z = cubic_scalar(integer(0));
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            int k = (i + j) % 3;
            Q v = mul(x.v[i], y.v[j]);
            z.v[k] = add(z.v[k], i + j < 3 ? v : add(v, v));
        }
    return z;
}

static int cubic_equal(Cubic x, Cubic y)
{
    for (int i = 0; i < 3; ++i)
        if (!eq(x.v[i], y.v[i]))
            return 0;
    return 1;
}

static CubicMap cubic_verlet(Cubic h, Q stiffness)
{
    Cubic one = cubic_scalar(integer(1)), kh = cubic_scale(stiffness, h);
    Cubic square = cubic_mul(kh, h);
    Cubic a = cubic_add(one, cubic_scale(frac(-1, 2), square));
    Cubic c = cubic_mul(kh, cubic_add(cubic_scale(frac(1, 4), square),
                                     cubic_scalar(integer(-1))));
    return (CubicMap){{{a, h}, {c, a}}};
}

static CubicMap cubic_mm(CubicMap x, CubicMap y)
{
    CubicMap z;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            z.a[i][j] = cubic_add(cubic_mul(x.a[i][0], y.a[0][j]),
                                  cubic_mul(x.a[i][1], y.a[1][j]));
    return z;
}

static void cubic_invariant(CubicMap t, CubicMap f)
{
    CubicMap tr = t;
    tr.a[0][1] = t.a[1][0];
    tr.a[1][0] = t.a[0][1];
    CubicMap got = cubic_mm(tr, cubic_mm(f, t));
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            check(cubic_equal(got.a[i][j], f.a[i][j]), "Yoshida invariant");
}

/* K = [[2,1],[1,2]] has orthogonal projectors P1 and P3 onto the
   difference and sum directions. Each physical block is x1 P1 + x3 P3.
   This simultaneous decomposition preserves products and transposes,
   so the two modal invariant checks suffice for the coupled map. */
static void expect_cubic_map(const CubicMap modes[2], int n)
{
    for (int i = 0; i < 2*n; ++i)
        for (int j = 0; j < 2*n; ++j) {
            Cubic x = modes[0].a[i/n][j/n];
            if (n == 2) {
                Cubic y = modes[1].a[i/n][j/n];
                if (i % n != j % n)
                    x = cubic_scale(integer(-1), x);
                x = cubic_scale(frac(1, 2), cubic_add(y, x));
            }
            for (int k = 0; k < 3; ++k)
                expectq(x.v[k]);
        }
}

static void yoshida_case(void)
{
    int n = number(1, 2);
    Q h = readq();
    check(signq(h) > 0, "Yoshida step");
    Cubic one = cubic_scalar(integer(1)), none = cubic_scalar(integer(0));
    Cubic a = {{frac(2, 3), frac(1, 3), frac(1, 6)}};
    Cubic b = cubic_mul(a, (Cubic){{integer(0), integer(-1), integer(0)}});
    check(cubic_equal(cubic_add(cubic_add(a, a), b), one), "Yoshida sum");
    Cubic a3 = cubic_mul(a, cubic_mul(a, a)), b3 = cubic_mul(b, cubic_mul(b, b));
    check(cubic_equal(cubic_add(cubic_add(a3, a3), b3), none), "Yoshida order");

    CubicMap steps[2] = {0}, shadows[2] = {0};
    for (int i = 0; i < n; ++i) {
        Q stiffness = integer(i == 0 ? 1 : 3);
        CubicMap outer = cubic_verlet(cubic_scale(h, a), stiffness);
        CubicMap inner = cubic_verlet(cubic_scale(h, b), stiffness);
        CubicMap t = cubic_mm(outer, cubic_mm(inner, outer));
        Cubic top = cubic_scale(divq(integer(-1), h), t.a[1][0]);
        Cubic bottom = cubic_scale(divq(integer(1), h), t.a[0][1]);
        CubicMap d = {{{top, none}, {none, bottom}}};
        Cubic ad = cubic_mul(t.a[0][0], t.a[1][1]);
        Cubic bc = cubic_mul(t.a[0][1], t.a[1][0]);
        check(cubic_equal(ad, cubic_add(one, bc)), "Yoshida determinant");
        cubic_invariant(t, (CubicMap){{{none, one}, {cubic_scalar(integer(-1)), none}}});
        cubic_invariant(t, d);
        steps[i] = t;
        shadows[i] = d;
    }
    expect_cubic_map(steps, n);
    expect_cubic_map(shadows, n);
}
#endif
