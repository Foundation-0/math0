/* Spectral and Gaussian certificate readers. The two decisions below share
   the covariance entries and scalar arithmetic only. */
#ifndef SYMPLECTIC_QUANTUM_H
#define SYMPLECTIC_QUANTUM_H

enum { MAX_MODES = MAXD / 2 };

typedef struct {
    int deg;  /* -1 for zero, otherwise c[deg] != 0 */
    Q c[MAX_MODES + 1];  /* ascending powers of y = lambda^2 */
} SpectrumPoly;

/* For V positive definite, the eigenvalues of iJV occur in opposite pairs.
   Each eigenvalue of -(JV)^2 therefore contributes twice to its power sum.
   Newton's recursion gives q(y) with det(lambda I - iJV) = q(lambda^2). */
static SpectrumPoly spectral_polynomial(Mat v)
{
    const int m = v.n / 2;
    Mat jv = mm(form(v.n), v);
    Mat x = mscale(integer(-1), mm(jv, jv));
    Mat power = x;
    Q sums[MAX_MODES + 1];
    SpectrumPoly q = {.deg = m};
    q.c[m] = integer(1);
    for (int k = 1; k <= m; ++k) {
        Q tr = integer(0);
        for (int i = 0; i < v.n; ++i)
            tr = add(tr, power.a[i][i]);
        sums[k] = divq(tr, integer(2));
        Q total = integer(0);
        for (int j = 1; j <= k; ++j)
            total = add(total, mul(q.c[m - k + j], sums[j]));
        q.c[m - k] = divq(neg(total), integer(k));
        if (k < m)
            power = mm(power, x);
    }
    return q;
}

static void expect_spectrum(SpectrumPoly q)
{
    for (int i = 2 * q.deg; i >= 0; --i)
        expectq(i % 2 ? integer(0) : q.c[i / 2]);
}

static SpectrumPoly derivative(SpectrumPoly p)
{
    SpectrumPoly d = {.deg = p.deg - 1};
    for (int i = 1; i <= p.deg; ++i)
        d.c[i - 1] = mul(p.c[i], integer(i));
    return d;
}

static SpectrumPoly negative_remainder(SpectrumPoly a, SpectrumPoly b)
{
    check(b.deg >= 0, "zero Sturm divisor");
    while (a.deg >= b.deg) {
        int offset = a.deg - b.deg;
        Q t = divq(a.c[a.deg], b.c[b.deg]);
        for (int j = 0; j < b.deg; ++j)
            a.c[j + offset] = sub(a.c[j + offset], mul(t, b.c[j]));
        /* The leading coefficient cancels by construction. */
        do {
            --a.deg;
        } while (a.deg >= 0 && !signq(a.c[a.deg]));
    }
    for (int i = 0; i <= a.deg; ++i)
        a.c[i] = neg(a.c[i]);
    return a;
}

static Q evaluate_poly(SpectrumPoly p, Q x)
{
    Q y = integer(0);
    for (int i = p.deg; i >= 0; --i)
        y = add(mul(y, x), p.c[i]);
    return y;
}

typedef struct {
    int size;
    SpectrumPoly p[MAX_MODES + 1];
} Sturm;

static Sturm sturm_chain(SpectrumPoly q)
{
    Sturm s = {.size = 2};
    s.p[0] = q;
    s.p[1] = derivative(q);
    while (s.p[s.size - 1].deg > 0) {
        SpectrumPoly next = negative_remainder(s.p[s.size - 2], s.p[s.size - 1]);
        if (next.deg < 0)
            break;
        check(s.size < MAX_MODES + 1, "Sturm degree");
        s.p[s.size++] = next;
    }
    return s;
}

/* side = +1 or -1 takes a one-sided limit, even for a root common to
   the whole chain. side = 0 denotes positive infinity. */
static int limit_sign(SpectrumPoly p, Q x, int side)
{
    if (!side)
        return signq(p.c[p.deg]);
    int direction = 1;
    while (p.deg >= 0) {
        int s = signq(evaluate_poly(p, x));
        if (s)
            return direction * s;
        direction *= side;
        p = derivative(p);
    }
    check(0, "zero polynomial in Sturm chain");
    return 0;
}

static int variations(const Sturm *s, Q y, int side)
{
    int count = 0, last = 0;
    for (int i = 0; i < s->size; ++i) {
        int sign = limit_sign(s->p[i], y, side);
        if (last && sign != last)
            ++count;
        last = sign;
    }
    return count;
}

static int open_count(const Sturm *s, Q lo, Q hi)
{
    /* Squaring is strictly increasing on the nonnegative half-line. */
    return variations(s, mul(lo, lo), 1) - variations(s, mul(hi, hi), -1);
}

static Mat read_covariance(void)
{
    int d = number(2, MAXD);
    check(d % 2 == 0, "mode dimension");
    Mat v = readmat(d);
    check(spd(v), "covariance must be symmetric positive definite");
    return v;
}

static void williamson_case(void)
{
    Mat v = read_covariance();
    SpectrumPoly q = spectral_polynomial(v);
    expect_spectrum(q);
    Sturm chain = sturm_chain(q);
    int count = variations(&chain, integer(0), 1) - variations(&chain, integer(0), 0);
    check(count >= 1 && count <= q.deg, "positive spectrum");
    expectint(count);

    Q previous = integer(0);
    for (int k = 0; k < count; ++k) {
        Q lo = readq();
        Q hi = readq();
        check(signq(sub(lo, previous)) >= 0 && signq(sub(hi, lo)) > 0,
              "ordered spectral intervals");
        check(signq(evaluate_poly(q, mul(lo, lo))) &&
              signq(evaluate_poly(q, mul(hi, hi))), "root at interval endpoint");
        check(open_count(&chain, lo, hi) == 1, "spectral isolation");
        previous = hi;
    }
    if (number(0, 1)) {
        Mat s = readmat(v.n);
        check(symplectic(s), "Williamson basis");
        Mat target = zero(v.n);
        for (int i = 0; i < q.deg; ++i) {
            Q nu = readq();
            check(signq(nu) > 0 && !signq(evaluate_poly(q, mul(nu, nu))),
                  "Williamson eigenvalue");
            target.a[i][i] = target.a[i + q.deg][i + q.deg] = nu;
        }
        check(same(mm(trans(s), mm(v, s)), target), "Williamson congruence");
    }
}

typedef struct { Q re, im; } GaussianQ;

/* Hermitian LDL* via successive Schur complements. The lower triangle
   suffices. A zero pivot is admissible iff its residual column vanishes,
   since any nonzero entry makes a 2 by 2 principal minor negative. */
static int heisenberg_psd(Mat v)
{
    GaussianQ a[MAXD][MAXD];
    for (int i = 0; i < v.n; ++i)
        for (int j = 0; j <= i; ++j) {
            a[i][j].re = v.a[i][j];
            a[i][j].im = i - j == v.n / 2 ? frac(-1, 2) : integer(0);
        }
    for (int k = 0; k < v.n; ++k) {
        Q pivot = a[k][k].re;
        check(!signq(a[k][k].im), "non-real Hermitian pivot");
        if (signq(pivot) < 0)
            return 0;
        if (!signq(pivot)) {
            for (int i = k + 1; i < v.n; ++i)
                if (signq(a[i][k].re) || signq(a[i][k].im))
                    return 0;
            continue;
        }
        for (int i = k + 1; i < v.n; ++i) {
            Q x = divq(a[i][k].re, pivot);
            Q y = divq(a[i][k].im, pivot);
            for (int j = k + 1; j <= i; ++j) {
                GaussianQ z = a[j][k];
                Q re = add(mul(x, z.re), mul(y, z.im));
                Q im = sub(mul(y, z.re), mul(x, z.im));
                a[i][j].re = sub(a[i][j].re, re);
                a[i][j].im = sub(a[i][j].im, im);
            }
        }
    }
    return 1;
}

static int check_uncertainty(Mat v)
{
    SpectrumPoly q = spectral_polynomial(v);
    expect_spectrum(q);
    Sturm chain = sturm_chain(q);
    int count = open_count(&chain, integer(0), frac(1, 2));
    int ok = heisenberg_psd(v);
    check(count >= 0 && count <= q.deg && ok == (count == 0),
          "uncertainty oracles disagree");
    expectint(count);
    expectint(ok);
    return ok;
}

static void check_squeeze(Mat v, Q a, Q b)
{
    if (!signq(a) && !signq(b))
        return;
    check(v.n == 4 && a.d == 1 && b.d == 1 &&
          signq(sub(a, b)) > 0 && signq(add(a, b)) > 0, "squeeze data");
    Q aa = mul(a, a), bb = mul(b, b);
    Q diff = sub(aa, bb);
    Q c = divq(add(aa, bb), mul(integer(2), diff));
    Q s = divq(mul(a, b), diff);
    Mat expected = mscale(c, eye(4));
    expected.a[0][1] = expected.a[1][0] = s;
    expected.a[2][3] = expected.a[3][2] = neg(s);
    check(same(v, expected), "squeezed covariance");
}

/* w = x + i y. The real quadratic form is x'Vx + y'Vy - x'Jy.
   Evaluate it directly without relying on either uncertainty test. */
static void check_negative_witness(Mat pt)
{
    Q x[4], y[4];
    for (int i = 0; i < 4; ++i) {
        x[i] = readq();
        y[i] = readq();
    }
    Q value = integer(0);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            Q weight = add(mul(x[i], x[j]), mul(y[i], y[j]));
            value = add(value, mul(pt.a[i][j], weight));
        }
    for (int i = 0; i < 2; ++i) {
        value = sub(value, mul(x[i], y[i + 2]));
        value = add(value, mul(y[i], x[i + 2]));
    }
    check(signq(value) < 0, "partial-transpose witness");
    expectq(value);
}

static void quantum_case(void)
{
    Mat v = read_covariance();
    Q a = readq();
    Q b = readq();
    check_squeeze(v, a, b);
    int ok = check_uncertainty(v);
    if (v.n == 4 && ok) {
        Mat pt = v;
        for (int i = 0; i < 3; ++i) {
            pt.a[3][i] = neg(v.a[3][i]);
            pt.a[i][3] = neg(v.a[i][3]);
        }
        check(spd(pt), "partial-transpose covariance");
        if (!check_uncertainty(pt))
            check_negative_witness(pt);
    }
}

#endif
