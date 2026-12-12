/* Cyclotomic identities. The verifier generates every operand from 1 <= n <= 30. */
typedef struct {
    int degree;
    i128 c[73];  /* sum of divisors <= 72 on this interval */
} gp_poly;

static gp_poly gp_divide(gp_poly a, const gp_poly *b)
{
    require(b->degree > 0 && b->degree <= a.degree && b->c[b->degree] == 1,
            "invalid cyclotomic divisor");
    gp_poly q = {.degree = a.degree - b->degree};
    for (int i = q.degree; i >= 0; --i) {
        q.c[i] = a.c[b->degree + i];
        for (int j = 0; j <= b->degree; ++j)
            a.c[i + j] -= q.c[i] * b->c[j];
    }
    for (int i = 0; i <= a.degree; ++i)
        require(a.c[i] == 0, "cyclotomic division remainder");
    return q;
}

static int gp_mu(int n)
{
    int sign = 1;
    for (int p = 2; p <= n; ++p) {
        if (n % p != 0)
            continue;
        n /= p;
        if (n % p == 0)
            return 0;
        sign = -sign;
    }
    return sign;
}

/* Multiply in place by x^d - 1, from high coefficients to low. */
static void gp_binomial(gp_poly *a, int d)
{
    a->degree += d;
    require(a->degree <= 72, "cyclotomic identity degree");
    for (int i = a->degree; i >= 0; --i)
        a->c[i] = (i >= d ? a->c[i - d] : 0) - a->c[i];
}

static void gp_cyclotomics(gp_poly *phi)
{
    for (int n = 1; n <= 30; ++n) {
        gp_poly f = {.degree = n, .c = {-1}};
        f.c[n] = 1;
        for (int d = 1; d < n; ++d)
            if (n % d == 0)
                f = gp_divide(f, &phi[d]);
        phi[n] = f;

        /* Clear all negative powers in the Moebius formula. */
        gp_poly lhs = f, rhs = {.degree = 0, .c = {1}};
        for (int d = 1; d <= n; ++d) {
            if (n % d != 0)
                continue;
            int mu = gp_mu(n / d);
            if (mu != 0)
                gp_binomial(mu < 0 ? &lhs : &rhs, d);
        }
        require(lhs.degree == rhs.degree, "Moebius degree");
        for (int k = 0; k <= lhs.degree; ++k)
            require(lhs.c[k] == rhs.c[k], "Moebius coefficient");
        expect("PHI");
        number(n);
        number(f.degree);
        for (int k = 0; k <= f.degree; ++k)
            number(f.c[k]);
        endrow();
    }
}

/* Check Eisenstein after x -> 1+x. This certifies the field basis below. */
static void gp_eisenstein(const gp_poly *phi17)
{
    require(phi17->degree == 16 && phi17->c[16] == 1, "Phi_17 degree");
    i128 shift[17] = {1};
    for (int i = 15; i >= 0; --i) {
        require(phi17->c[i] == 1, "Phi_17 geometric series");
        for (int k = 16 - i; k > 0; --k)
            shift[k] += shift[k - 1];
        shift[0] += phi17->c[i];
    }
    require(shift[16] == 1 && shift[0] % 289 != 0, "Phi_17 shift");
    for (int k = 0; k < 16; ++k)
        require(shift[k] % 17 == 0, "Phi_17 Eisenstein");
}

/* Use the integral basis z, z^2, ..., z^16. Index zero is unused.
   Multiplication reduces exponents mod 17, then uses 1 = -sum z^i. */
typedef struct { i128 c[17]; } gp_elem;

static gp_elem gp_mul(const gp_elem *a, const gp_elem *b)
{
    gp_elem result = {{0}};
    for (int i = 1; i <= 16; ++i) {
        if (a->c[i] == 0)
            continue;
        for (int k = 1; k <= 16; ++k)
            result.c[(i + k) % 17] += a->c[i] * b->c[k];
    }
    for (int i = 1; i <= 16; ++i)
        result.c[i] -= result.c[0];
    result.c[0] = 0;
    return result;
}

static i128 gp_integer(const gp_elem *a)
{
    for (int e = 2; e <= 16; ++e)
        require(a->c[e] == a->c[1], "non-rational norm polynomial coefficient");
    return -a->c[1];
}

/* Distinct images under z -> z^3 give the degree. Expand their linear
   factors in the field. All monomials are sums of products of at most
   16 periods of size at most 8, with at most 2^16 subsets. */
static void gp_minpoly(const gp_elem *eta, int d, const gp_poly *phi17)
{
    gp_elem poly[17] = {0};
    for (int e = 1; e <= 16; ++e)
        poly[0].c[e] = -1;
    for (int j = 0; j < d; ++j) {
        for (int k = j + 1; k >= 0; --k) {
            gp_elem prod = gp_mul(&eta[j], &poly[k]);
            for (int e = 1; e <= 16; ++e)
                poly[k].c[e] = (k ? poly[k - 1].c[e] : 0) - prod.c[e];
        }
    }
    expect("PERIOD");
    number(16 / d);
    number(d);
    for (int k = 0; k <= d; ++k) {
        i128 c = gp_integer(&poly[k]);
        if (d == 16)
            require(c == phi17->c[k], "singleton period polynomial");
        number(c);
    }
    endrow();
}

/* The parent periods sum to -1. Eliminate the last one to express the
   product in the basis 1, parent[0], ..., parent[d/2 - 2]. */
static void gp_split(const gp_elem *eta, const gp_elem *parent, int d, int j)
{
    int m = d / 2;
    gp_elem prod = gp_mul(&eta[j], &eta[j + m]);
    i128 coeff[8] = {0};
    for (int e = 1; e <= 16; ++e) {
        require(eta[j].c[e] + eta[j + m].c[e] == parent[j].c[e],
                "period sum");
        for (int k = 0; k < m; ++k)
            if (parent[k].c[e])
                coeff[k] = prod.c[e];
    }
    for (int e = 1; e <= 16; ++e) {
        i128 v = coeff[m - 1];
        for (int k = 0; k < m - 1; ++k)
            v += (coeff[k] - coeff[m - 1]) * parent[k].c[e];
        require(v == prod.c[e], "product outside parent field");
    }
    if (m == 1)
        require(-coeff[0] == -4, "first quadratic product");
    if (d == 16)
        require(gp_integer(&prod) == 1, "inverse pair product");
    expect("SPLIT");
    number(16 / d);
    number(j);
    number(-coeff[m - 1]);
    for (int k = 0; k < m - 1; ++k)
        number(coeff[k] - coeff[m - 1]);
    endrow();
}

static void verify_periods(void)
{
    gp_poly phi[31] = {0};
    gp_cyclotomics(phi);
    gp_eisenstein(&phi[17]);

    /* The two buffers alternate as previous and current level. */
    gp_elem layers[2][16] = {0};
    gp_elem *parent = layers[0], *eta = layers[1];
    for (int e = 1; e <= 16; ++e)
        parent[0].c[e] = 1;  /* parent at depth zero is -1 */
    for (int d = 2; d <= 16; d *= 2) {
        memset(eta, 0, sizeof layers[0]);
        int e = 1;
        for (int k = 0; k < 16; ++k) {
            eta[k % d].c[e] = 1;
            e = 3 * e % 17;
        }
        require(e == 1, "period orbit closure");
        for (e = 1; e <= 16; ++e) {
            int count = 0;
            for (int j = 0; j < d; ++j) {
                count += (eta[j].c[e] == 1);
                require(eta[j].c[e] == eta[(j + 1) % d].c[3 * e % 17],
                        "period conjugacy");
                if (d <= 8)
                    require(eta[j].c[e] == eta[j].c[17 - e], "real period");
            }
            require(count == 1, "period supports must partition the basis");
        }
        if (d == 8)
            require(eta[0].c[1] == 1 && eta[0].c[16] == 1, "real generator");
        gp_minpoly(eta, d, &phi[17]);
        for (int j = 0; j < d / 2; ++j)
            gp_split(eta, parent, d, j);
        gp_elem *old = parent;
        parent = eta;
        eta = old;
    }
}
