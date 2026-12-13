/*
 * Arithmetic in F_p[x]. Polynomials have canonical coefficients, low first.
 * Only products of two degree <= 5 polynomials need temporary space.
 * With p <= 251 every reduced multiply-add is <= 250*250 + 250.
 */
typedef struct { int c[11]; } fp_poly;

static int fp_degree(fp_poly a)
{
    for (int i = 10; i >= 0; --i)
        if (a.c[i]) return i;
    return -1;
}

static int fp_equal(fp_poly a, fp_poly b)
{
    for (int i = 0; i <= 10; ++i)
        if (a.c[i] != b.c[i]) return 0;
    return 1;
}

static fp_poly fp_product(fp_poly a, fp_poly b, int p)
{
    int m = fp_degree(a), n = fp_degree(b);
    require(m + n <= 10, "finite product too large");
    fp_poly z = {{0}};
    for (int i = 0; i <= m; ++i)
        for (int j = 0; j <= n; ++j)
            z.c[i+j] = (z.c[i+j] + a.c[i]*b.c[j]) % p;
    return z;
}

static fp_poly fp_monic(fp_poly a, int p)
{
    int n = fp_degree(a);
    require(n >= 0, "zero divisor");
    int inv = 1;
    while (inv < p && (inv*a.c[n]) % p != 1) ++inv;
    require(inv < p, "nonunit leading coefficient");
    for (int i = 0; i <= n; ++i)
        a.c[i] = (a.c[i]*inv) % p;
    return a;
}

/* Monic long division. Request the quotient only for an exact division. */
static fp_poly fp_division(fp_poly a, fp_poly b, int p, int quotient)
{
    int d = fp_degree(b);
    require(d >= 0 && b.c[d] == 1, "expected monic divisor");
    fp_poly q = {{0}};
    for (int i = fp_degree(a); i >= d; --i) {
        int t = a.c[i];
        q.c[i-d] = t;
        for (int j = 0; j <= d; ++j)
            a.c[i-d+j] = (a.c[i-d+j] + p - t*b.c[j] % p) % p;
    }
    if (quotient) require(fp_degree(a) < 0, "inexact finite division");
    return quotient ? q : a;
}

static fp_poly fp_gcd(fp_poly a, fp_poly b, int p)
{
    while (fp_degree(b) >= 0) {
        b = fp_monic(b, p);
        fp_poly r = fp_division(a, b, p, 0);
        a = b;
        b = r;
    }
    return fp_monic(a, p);
}

/* One Frobenius step, a -> a^p modulo the monic polynomial f. */
static fp_poly fp_frob(fp_poly a, fp_poly f, int p)
{
    fp_poly v = {{1}};
    for (int e = p; e; e >>= 1) {
        if (e & 1) v = fp_division(fp_product(v, a, p), f, p, 0);
        if (e > 1) a = fp_division(fp_product(a, a, p), f, p, 0);
    }
    return v;
}

static fp_poly fp_minus_x(fp_poly a, int p)
{
    a.c[1] = (a.c[1] + p - 1) % p;
    return a;
}

/* Rabin's criterion, including the terminal equality in degree one. */
static void fp_rabin(fp_poly g, int n, int p)
{
    fp_poly x = {{0, 1}}, start = fp_division(x, g, p, 0), u = start;
    for (int i = 1; i <= n; ++i) {
        u = fp_frob(u, g, p);
        int q = n / i;
        if (n % i == 0 && (q == 2 || q == 3 || q == 5))
            require(fp_degree(fp_gcd(g, fp_minus_x(u, p), p)) == 0,
                    "reducible finite factor");
    }
    require(fp_equal(u, start), "Rabin terminal equality failed");
}

static int fp_before(fp_poly a, fp_poly b)
{
    int m = fp_degree(a), n = fp_degree(b);
    if (m != n) return m < n;
    for (int i = 0; i < n; ++i)
        if (a.c[i] != b.c[i]) return a.c[i] < b.c[i];
    return 0;
}

static int verify_factors(const int *f, int degree, int p)
{
    require(degree >= 2 && degree <= 5 && p >= 2 && p <= 251, "finite bounds");
    fp_poly reduced = {{0}}, prev = {{0}}, blocks[6], one = {{1}};
    for (int i = 0; i <= degree; ++i) {
        reduced.c[i] = (f[i] % p + p) % p;
        blocks[i] = one;
    }
    require(reduced.c[degree] != 0, "degree loss");
    fp_poly product = {{reduced.c[degree]}};
    int count = bounded(1, degree), shape = 0, total = 0;
    for (int i = 0; i < count; ++i) {
        int d = bounded(1, degree);
        total += d;
        require(total <= degree, "factor degree overflow");
        fp_poly g = {{0}};
        for (int j = 0; j < d; ++j) g.c[j] = bounded(0, p-1);
        g.c[d] = bounded(1, 1);
        require(fp_before(prev, g), "repeated or unordered factors");
        fp_rabin(g, d, p);
        prev = g;
        shape = 10*shape + d;
        product = fp_product(product, g, p);
        blocks[d] = fp_product(blocks[d], g, p);
    }
    require(total == degree && fp_equal(product, reduced), "finite product mismatch");

    /* Distinct-degree factorization from f alone. After stripping the
       smaller degrees, gcd(x^(p^d)-x, rest) isolates degree exactly d. */
    fp_poly monic = fp_monic(reduced, p), rest = monic, u = {{0, 1}};
    for (int d = 1; d <= degree; ++d) {
        u = fp_frob(u, monic, p);
        fp_poly block = fp_gcd(rest, fp_minus_x(u, p), p);
        require(fp_equal(block, blocks[d]), "wrong distinct-degree block");
        rest = fp_division(rest, block, p, 1);
    }
    require(fp_equal(rest, one), "incomplete factorization");
    return shape;
}
