/*
 * Independent bounded-rational checker. Each input line is one proof
 * projection, as described in docs/checks.md. Reject overflow and malformed
 * encodings before any signed operation could exceed its range.
 */
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_N = 9, MAX_LINE = 32768 };
typedef struct { int64_t n, d; } Q;
typedef struct { Q re, im; } Z;
static size_t line_number;
static char *cursor;
static const Q zero = {0, 1}, one = {1, 1};

static void check(bool ok, const char *reason)
{
    if (!ok) {
        fprintf(stderr, "proof %zu: %s\n", line_number, reason);
        exit(EXIT_FAILURE);
    }
}

static int64_t magnitude(int64_t a)
{
    /* INT64_MIN is outside the supported range. */
    return a < 0 ? -a : a;
}

static int64_t gcd(int64_t a, int64_t b)
{
    while (b != 0) {
        int64_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static int64_t product(int64_t a, int64_t b)
{
    check(a == 0 || magnitude(b) <= INT64_MAX / magnitude(a), "product overflow");
    return a * b;
}

static Q integer(int64_t a)
{
    return (Q){a, 1};
}

static Q add(Q a, Q b)
{
    int64_t g = gcd(a.d, b.d);
    int64_t x = product(a.n, b.d / g), y = product(b.n, a.d / g);
    check(y < 0 ? x >= -INT64_MAX - y : x <= INT64_MAX - y, "sum overflow");
    int64_t t = gcd(magnitude(x + y), g);
    return (Q){(x + y) / t, product(a.d / t, b.d / g)};
}

static Q neg(Q a)
{
    return (Q){-a.n, a.d};
}

static Q sub(Q a, Q b)
{
    return add(a, neg(b));
}

static Q mul(Q a, Q b)
{
    int64_t s = gcd(magnitude(a.n), b.d), t = gcd(magnitude(b.n), a.d);
    return (Q){product(a.n / s, b.n / t), product(a.d / t, b.d / s)};
}

static bool eq(Q a, Q b)
{
    return a.n == b.n && a.d == b.d;
}

static int64_t natural(void)
{
    int64_t x = 0;
    char *begin = cursor;
    while (*cursor >= '0' && *cursor <= '9') {
        int digit = *cursor++ - '0';
        check(x <= (INT64_MAX - digit) / 10, "integer overflow");
        x = 10 * x + digit;
    }
    check(cursor > begin && (cursor == begin + 1 || *begin != '0'), "bad integer");
    return x;
}

static Q read_q(void)
{
    check(*cursor == ' ', "missing field");
    ++cursor;
    bool minus = *cursor == '-';
    if (minus) ++cursor;
    int64_t n = natural(), d = 1;
    if (*cursor == '/') {
        ++cursor;
        d = natural();
        check(d > 1 && gcd(n, d) == 1, "unreduced rational");
    }
    check(!minus || n, "negative zero");
    return (Q){minus ? -n : n, d};
}

static int field(int lo, int hi)
{
    Q a = read_q();
    check(a.d == 1 && a.n >= lo && a.n <= hi, "field out of range");
    return (int)a.n;
}

typedef Q Matrix[MAX_N][MAX_N];

static void read_matrix(Matrix a, int n)
{
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            a[i][j] = read_q();
}

/* Class 1: strict row sums. 2: weak. 3: constant nullspace. 4: violation. */
static void space(void)
{
    int n = field(1, MAX_N), kind = field(1, 4);
    Matrix a, b;
    read_matrix(a, n);
    bool positive_offdiag = false, strict = true, grounded = false;
    for (int i = 0; i < n; ++i) {
        Q sum = zero;
        for (int j = 0; j < n; ++j) {
            sum = add(sum, a[i][j]);
            positive_offdiag |= i != j && a[i][j].n > 0;
            if (kind != 4) check(eq(a[i][j], a[j][i]), "asymmetry");
        }
        check(eq(sum, read_q()), "row sum");
        if (kind != 4) check(sum.n >= 0, "negative row sum");
        strict &= sum.n > 0;
        grounded |= sum.n > 0;
    }
    check(positive_offdiag == (kind == 4), "off-diagonal sign");
    if (kind != 4) {
        check(kind == (strict ? 1 : grounded ? 2 : 3), "grounding");
        /* Expand minors along their last row. A bit mask selects the
         * columns paired with the first popcount(mask) rows. This also
         * avoids growth from multiplying two rational Schur entries. */
        Q minor[1 << MAX_N];
        minor[0] = one;
        for (unsigned mask = 1; mask < (1u << n); ++mask) {
            int rows = 0;
            for (unsigned bits = mask; bits; bits &= bits - 1) ++rows;
            Q d = zero;
            bool negative = (rows % 2 == 0);
            for (int j = 0; j < n; ++j) {
                unsigned bit = 1u << j;
                if (!(bit & mask)) continue;
                Q term = mul(a[rows - 1][j], minor[mask ^ bit]);
                d = negative ? sub(d, term) : add(d, term);
                negative = !negative;
            }
            minor[mask] = d;
            if (mask == (1u << rows) - 1) {
                Q p = read_q();
                check(eq(d, mul(p, minor[mask >> 1])), "pivot mismatch");
                check((rows == n && kind == 3) ? p.n == 0 : p.n > 0, "pivot sign");
            }
        }
    }
    if (kind == 3) return;
    read_matrix(b, n);
    bool negative = false;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            Q sum = zero;
            for (int k = 0; k < n; ++k) sum = add(sum, mul(a[i][k], b[k][j]));
            check(eq(sum, integer(i == j)), "inverse");
            negative |= b[i][j].n < 0;
        }
    check(negative == (kind == 4), "inverse sign");
}

/* Both sides have degree at most two. Three exact values determine them. */
static void stability(void)
{
    int scheme = field(1, 5);
    Q c = read_q(), c2 = mul(c, c);
    int stable = field(0, 1);
    Q p[3];
    for (int j = 0; j < 3; ++j) p[j] = read_q();
    Q a = read_q();
    Q b = read_q();
    check(stable == (a.n >= 0 && b.n >= 0), "SOS sign");
    if (scheme <= 2) check(c.n >= 0, "negative diffusion");
    for (int i = 0; i <= 2; ++i) {
        Q s = i == 1 ? (Q){1, 2} : integer(i / 2);
        Q f = mul(s, sub(one, s)), real, imag2 = zero;
        if (scheme <= 2) {
            real = sub(one, mul(integer(4 * scheme), mul(c, s)));
        } else if (scheme <= 4) {
            Q speed = scheme == 3 ? (Q){magnitude(c.n), c.d} : one;
            real = sub(one, mul(integer(2), mul(speed, s)));
            imag2 = mul(integer(4), mul(c2, f));
        } else {
            real = sub(one, mul(integer(2), mul(c2, s)));
        }
        Q gap = sub(one, add(mul(real, real), imag2));
        check(eq(gap, add(p[0], mul(s, add(p[1], mul(s, p[2]))))), "polynomial");
        check(eq(gap, add(mul(a, f), mul(b, mul(s, s)))), "SOS identity");
    }
}

static void fourier(void)
{
    int k = field(1, 128);
    Q dt = read_q();
    int stable = field(0, 1);
    check(dt.n > 0, "time step");
    bool bounded = true;
    for (int implicit = 0; implicit < 2; ++implicit)
        for (int j = -k; j <= k; ++j) {
            Q gain = read_q(), rate = mul(dt, integer(j * j));
            if (implicit) {
                check(eq(mul(add(integer(2), rate), gain), sub(integer(2), rate)),
                      "implicit gain");
                check(magnitude(gain.n) <= gain.d, "implicit contraction");
            } else {
                check(eq(gain, sub(one, rate)), "explicit gain");
                bounded &= magnitude(gain.n) <= gain.d;
            }
        }
    check(bounded == stable, "Fourier verdict");
}

static Z zadd(Z a, Z b)
{
    return (Z){add(a.re, b.re), add(a.im, b.im)};
}

static Z zmul(Z a, Z b)
{
    return (Z){sub(mul(a.re, b.re), mul(a.im, b.im)),
               add(mul(a.re, b.im), mul(a.im, b.re))};
}

static Z conj_z(Z a)
{
    return (Z){a.re, neg(a.im)};
}

static bool zeq(Z a, Z b)
{
    return eq(a.re, b.re) && eq(a.im, b.im);
}

static void cayley(void)
{
    int n = field(1, MAX_N), unitary = field(0, 1);
    Q dt = read_q();
    check(dt.n > 0, "time step");
    Z t = {zero, mul(dt, (Q){1, 2})}, z[MAX_N][MAX_N], u[MAX_N][MAX_N];
    for (int m = 0; m < 2; ++m)
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                Q re = read_q();
                (m ? u : z)[i][j] = (Z){re, read_q()};
            }
    bool solves = true, isometry = true;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            check(zeq(z[i][j], conj_z(z[j][i])), "Hermiticity");
            Z gram = {zero, zero}, h = z[i][j], delta = {integer(i == j), zero};
            for (int k = 0; k < n; ++k) {
                gram = zadd(gram, zmul(conj_z(u[k][i]), u[k][j]));
                h = zadd(h, zmul(z[i][k], u[k][j]));
            }
            check(eq(gram.re, read_q()) && eq(gram.im, read_q()), "Gram entry");
            isometry &= zeq(gram, delta);
            solves &= zeq(u[i][j], zadd(delta, zmul(t, h)));
        }
    check(solves == unitary && isometry == unitary, "Cayley classification");
}

static void mechanics(void)
{
    int n = field(1, MAX_N / 2), euler = field(0, 1);
    Q dt = read_q(), dt2 = mul(dt, dt);
    check(dt.n > 0, "time step");
    Matrix k, m, g;
    read_matrix(k, n);
    read_matrix(m, 2 * n);
    read_matrix(g, 2 * n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            Q id = integer(i == j), a = id, b = k[i][j];
            check(eq(k[i][j], k[j][i]), "stiffness");
            if (!euler) {
                Q w = mul(dt2, (Q){1, 4});
                a = sub(a, mul(add(w, w), k[i][j]));
                for (int t = 0; t < n; ++t)
                    b = sub(b, mul(w, mul(k[i][t], k[t][j])));
            }
            check(eq(m[i][j], a) && eq(m[i+n][j+n], a) &&
                  eq(m[i][j+n], mul(dt, id)) && eq(m[i+n][j], neg(mul(dt, b))), "map");
            check(eq(g[i][j], b) && eq(g[i+n][j+n], id) &&
                  !g[i][j+n].n && !g[i+n][j].n, "metric");
        }
    /* Strict diagonal dominance suffices for these symmetric metrics. */
    for (int i = 0; i < 2*n; ++i) {
        Q margin = g[i][i];
        for (int j = 0; j < 2*n; ++j)
            if (j != i)
                margin = sub(margin, (Q){magnitude(g[i][j].n), g[i][j].d});
        check(margin.n > 0, "metric positivity");
    }
    /* Euler control uses the unit oscillator. */
    if (euler) check(n == 1 && eq(k[0][0], one), "Euler problem");
    Q scale = euler ? add(one, dt2) : one;
    for (int i = 0; i < 2*n; ++i)
        for (int j = 0; j < 2*n; ++j) {
            Q energy = zero, area = zero;
            for (int r = 0; r < 2*n; ++r)
                for (int s = 0; s < 2*n; ++s)
                    energy = add(energy, mul(m[r][i], mul(g[r][s], m[s][j])));
            for (int r = 0; r < n; ++r)
                area = add(area, sub(mul(m[r][i], m[r+n][j]), mul(m[r+n][i], m[r][j])));
            check(eq(energy, mul(scale, g[i][j])), "energy");
            check(eq(area, mul(scale, integer((j == i+n) - (i == j+n)))), "symplectic form");
        }
}

int main(void)
{
    char line[MAX_LINE];
    int c;
    while ((c = getchar()) != EOF) {
        ++line_number;
        size_t n = 0;
        for (; c != '\n'; c = getchar()) {
            check(c >= 32 && c <= 126 && n < sizeof line - 1, "invalid line");
            line[n++] = (char)c;
        }
        check(n > 0, "empty line");
        line[n] = '\0';
        cursor = line + 1;
        switch (line[0]) {
            case 'F': fourier(); break;
            case 'S': space(); break;
            case 'T': stability(); break;
            case 'C': cayley(); break;
            case 'M': mechanics(); break;
            default: check(false, "unknown tag");
        }
        check(*cursor == '\0', "extra field");
    }
    check(line_number && !ferror(stdin), "empty or unreadable input");
    printf("C proofs verified: %zu\n", line_number);
    return EXIT_SUCCESS;
}
