/* Reduced fractions with a symmetric 127-bit magnitude bound. Every
   intermediate must fit. Exclude INT128_MIN so negation is always safe. */
#ifndef SYMPLECTIC_EXACT_H
#define SYMPLECTIC_EXACT_H
typedef __int128 Wide;
typedef struct { Wide n, d; } Q;
static const Wide limit = (Wide)(((unsigned __int128)1 << 127) - 1);

static Wide product(Wide x, Wide y)
{
    Wide z;
    check(!__builtin_mul_overflow(x, y, &z) && z >= -limit, "product overflow");
    return z;
}

static Wide sum_checked(Wide x, Wide y)
{
    Wide z;
    check(!__builtin_add_overflow(x, y, &z) && z >= -limit, "sum overflow");
    return z;
}

static Wide gcdq(Wide x, Wide y)
{
    if (x < 0) x = -x;
    if (y < 0) y = -y;
    while (y) {
        Wide r = x % y;
        x = y;
        y = r;
    }
    return x;
}

static Q reduceq(Wide n, Wide d)
{
    check(d != 0, "division by zero");
    Wide g = gcdq(n, d);
    if (d < 0) g = -g;
    return (Q){n/g, d/g};
}

static Q integer(long long x) { return (Q){x, 1}; }
static Q frac(long long n, long long d) { return reduceq(n, d); }
static Q neg(Q x) { return (Q){-x.n, x.d}; }
static int eq(Q x, Q y) { return x.n == y.n && x.d == y.d; }
static int signq(Q x) { return (x.n > 0) - (x.n < 0); }

static Q add(Q x, Q y)
{
    if (!x.n) return y;
    if (!y.n) return x;
    Wide g = gcdq(x.d, y.d);
    Wide a = product(x.n, y.d/g), b = product(y.n, x.d/g);
    Wide t = sum_checked(a, b), f = gcdq(t, g);
    return (Q){t/f, product(x.d/f, y.d/g)};
}

static Q sub(Q x, Q y) { return add(x, neg(y)); }

static Q mul(Q x, Q y)
{
    if (!x.n || !y.n) return integer(0);
    Wide a = gcdq(x.n, y.d), b = gcdq(y.n, x.d);
    return (Q){product(x.n/a, y.n/b), product(x.d/b, y.d/a)};
}

static Q divq(Q x, Q y)
{
    check(y.n != 0, "zero divisor");
    return mul(x, y.n < 0 ? (Q){-y.d, -y.n} : (Q){y.d, y.n});
}

enum { MAXD = 8 };
typedef struct { int n; Q a[MAXD][MAXD]; } Mat;

static Mat zero(int n)
{
    Mat m = {.n = n};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) m.a[i][j] = integer(0);
    return m;
}

static Mat eye(int n)
{
    Mat m = zero(n);
    for (int i = 0; i < n; ++i) m.a[i][i] = integer(1);
    return m;
}

static Mat form(int n)
{
    check(!(n % 2), "expected even dimension");
    Mat m = zero(n);
    for (int i = 0; i < n / 2; ++i) {
        m.a[i][i+n/2] = integer(1);
        m.a[i+n/2][i] = integer(-1);
    }
    return m;
}

static Mat trans(Mat m)
{
    Mat t = zero(m.n);
    for (int i = 0; i < m.n; ++i)
        for (int j = 0; j < m.n; ++j) t.a[i][j] = m.a[j][i];
    return t;
}

static Mat mm(Mat a, Mat b)
{
    check(a.n == b.n, "product dimension");
    Mat r = zero(a.n);
    for (int i = 0; i < a.n; ++i)
        for (int j = 0; j < a.n; ++j)
            for (int k = 0; k < a.n; ++k)
                r.a[i][j] = add(r.a[i][j], mul(a.a[i][k], b.a[k][j]));
    return r;
}

static Mat mscale(Q x, Mat a)
{
    for (int i = 0; i < a.n; ++i)
        for (int j = 0; j < a.n; ++j) a.a[i][j] = mul(x, a.a[i][j]);
    return a;
}

static Mat madd(Mat a, Mat b)
{
    check(a.n == b.n, "sum dimension");
    for (int i = 0; i < a.n; ++i)
        for (int j = 0; j < a.n; ++j) a.a[i][j] = add(a.a[i][j], b.a[i][j]);
    return a;
}

static int same(Mat a, Mat b)
{
    if (a.n != b.n) return 0;
    for (int i = 0; i < a.n; ++i)
        for (int j = 0; j < a.n; ++j)
            if (!eq(a.a[i][j], b.a[i][j])) return 0;
    return 1;
}

static void swap_rows(Mat *m, int i, int j)
{
    for (int k = 0; k < m->n; ++k) {
        Q tmp = m->a[i][k];
        m->a[i][k] = m->a[j][k];
        m->a[j][k] = tmp;
    }
}

/* Bareiss condensation directly in Q. Each surviving entry is a minor. */
static Q det(Mat a)
{
    Q last = integer(1);
    int parity = 1;
    for (int k = 0; k < a.n - 1; ++k) {
        int p = k;
        while (p < a.n && !a.a[p][k].n) ++p;
        if (p == a.n) return integer(0);
        if (p != k) {
            swap_rows(&a, k, p);
            parity = -parity;
        }
        for (int i = k+1; i < a.n; ++i)
            for (int j = k+1; j < a.n; ++j) {
                Q x = mul(a.a[k][k], a.a[i][j]);
                Q y = mul(a.a[i][k], a.a[k][j]);
                a.a[i][j] = divq(sub(x, y), last);
            }
        last = a.a[k][k];
    }
    return mul(integer(parity), a.a[a.n-1][a.n-1]);
}

static Mat inverse(Mat a)
{
    Mat b = eye(a.n);
    for (int k = 0; k < a.n; ++k) {
        int p = k;
        while (p < a.n && !a.a[p][k].n) ++p;
        check(p < a.n, "singular inverse");
        swap_rows(&a, p, k);
        swap_rows(&b, p, k);
        Q pivot = a.a[k][k];
        for (int j = 0; j < a.n; ++j) {
            a.a[k][j] = divq(a.a[k][j], pivot);
            b.a[k][j] = divq(b.a[k][j], pivot);
        }
        for (int i = 0; i < a.n; ++i) {
            if (i == k) continue;
            Q t = a.a[i][k];
            for (int j = 0; j < a.n; ++j) {
                a.a[i][j] = sub(a.a[i][j], mul(t, a.a[k][j]));
                b.a[i][j] = sub(b.a[i][j], mul(t, b.a[k][j]));
            }
        }
    }
    return b;
}

static int spd(Mat a)
{
    if (!same(a, trans(a))) return 0;
    for (int k = 0; k < a.n; ++k) {
        Q pivot = a.a[k][k];
        if (signq(pivot) <= 0) return 0;
        for (int i = k+1; i < a.n; ++i) {
            Q factor = divq(a.a[i][k], pivot);
            for (int j = k+1; j < a.n; ++j)
                a.a[i][j] = sub(a.a[i][j], mul(factor, a.a[k][j]));
        }
    }
    return 1;
}

static int symplectic(Mat s)
{
    Mat j = form(s.n);
    return same(mm(mm(trans(s), j), s), j) && eq(det(s), integer(1));
}
#endif
