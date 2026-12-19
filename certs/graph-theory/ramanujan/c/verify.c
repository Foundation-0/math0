/* Read one graph certificate from standard input. No third-party libraries. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static _Noreturn void die(void)
{
    fputs("rejected\n", stderr);
    exit(1);
}

#include "polynomial.h"

static void literal(const char *s)
{
    for (; *s; ++s)
        if (getchar() != *s)
            die();
}

/* Every field starts with exactly one space. Never cast before checking
 * range. Accept only canonical decimal spellings and LF line endings. */
static Z number(void)
{
    literal(" ");
    int c = getchar();
    int negative = c == '-';
    if (negative)
        c = getchar();
    if (c < '0' || c > '9' || (negative && c == '0'))
        die();
    Z value = 0;
    do {
        value = add(mul(value, 10), c - '0');
        c = getchar();
        if (!value && '0' <= c && c <= '9')
            die();
    } while ('0' <= c && c <= '9');
    if ((c != ' ' && c != '\n') || ungetc(c, stdin) == EOF)
        die();
    return negative ? neg(value) : value;
}

static int integer(int lo, int hi)
{
    Z value = number();
    if (value < lo || value > hi)
        die();
    return (int)value;
}

static void expect(Z x)
{
    if (number() != x)
        die();
}

#include "signing.h"

enum { N = 180, D = 32, M = N * D / 2 };

typedef struct {
    int n, d, m;
    int u[M], v[M];
    int adjacent[N][N];
} Graph;

typedef struct {
    int degree, mult;
    Z p[POLY_MAX + 1];
} Factor;

static int graph(Graph *g)
{
    literal("graph");
    g->n = integer(3, N);
    g->d = integer(2, D);
    g->m = integer(1, M);
    int signing = integer(0, 1);
    if (2*g->m != g->n*g->d || g->d >= g->n)
        die();
    literal("\nedges");
    int degree[N] = {0};
    for (int e = 0; e < g->m; ++e) {
        int i = g->u[e] = integer(0, g->n-1);
        int j = g->v[e] = integer(i+1, g->n-1);
        if (e && (i < g->u[e-1] || (i == g->u[e-1] && j <= g->v[e-1])))
            die();
        g->adjacent[i][j] = g->adjacent[j][i] = 1;
        ++degree[i];
        ++degree[j];
    }
    for (int i = 0; i < g->n; ++i)
        if (degree[i] != g->d)
            die();
    return signing;
}

/* Signed union-find without path compression. Each parent relation
 * eliminates a variable in x_i + x_j = 0. An inconsistent cycle sets
 * the root to zero over Q. Keep the least vertex as representative. */
static int root(const int *parent, const int *relative, int i, int *sign)
{
    *sign = 1;
    while (parent[i] != i) {
        *sign *= relative[i];
        i = parent[i];
    }
    return i;
}

static int incidence(const Graph *g, int *components)
{
    int parent[N], relative[N] = {0}, fixed[N] = {0};
    for (int i = 0; i < g->n; ++i)
        parent[i] = i;
    *components = g->n;
    for (int e = 0; e < g->m; ++e) {
        int s, t;
        int a = root(parent, relative, g->u[e], &s);
        int b = root(parent, relative, g->v[e], &t);
        if (a == b) {
            fixed[a] |= s == t;
        } else {
            int small = a < b ? a : b, large = a < b ? b : a;
            parent[large] = small;
            relative[large] = -s*t;
            fixed[small] |= fixed[large];
            --*components;
        }
    }
    int nullity = 0;
    for (int i = 0; i < g->n; ++i)
        nullity += parent[i] == i && !fixed[i];
    literal("\nincidence");
    expect(*components);
    expect(nullity);
    expect(g->n - nullity);
    for (int i = 0; i < g->n; ++i) {
        if (parent[i] != i || fixed[i])
            continue;
        literal("\nkernel");
        for (int j = 0; j < g->n; ++j) {
            int s;
            int r = root(parent, relative, j, &s);
            expect(r == i ? s : 0);
        }
    }
    return nullity;
}

/* A squarefree reduction at a single prime proves squarefreeness over Q.
 * Reject if this sufficient test is inconclusive. All products of two
 * residues and their differences fit in signed long long. */
static void squarefree(const Z *p, int n)
{
    const long long prime = 1000000007;
    long long r[2][N+1] = {{0}};
    for (int i = 0; i <= n; ++i) {
        r[0][i] = (long long)(p[n-i] % prime);
        if (i)
            r[1][i-1] = i*r[0][i] % prime;
    }
    int a = n, b = n-1;
    long long *x = r[0], *y = r[1];
    while (b > 0) {
        while (a >= b) {
            long long top = x[a];
            for (int i = 0; i <= a; ++i) {
                long long term = i < a-b ? 0 : y[i-(a-b)] * top;
                x[i] = (x[i] * y[b] - term) % prime;
            }
            while (a >= 0 && !x[a])
                --a;
        }
        long long *tmp = x;
        x = y;
        y = tmp;
        int k = b;
        b = a;
        a = k;
    }
    if (b != 0)
        die();
}

/* Verify a proposed characteristic polynomial without ever storing its
 * potentially huge expanded coefficients. R is the product of each distinct
 * factor once. Check R(A)=0 on every standard basis vector. Match the first
 * deg(R) moments, including the order, to fix every multiplicity by the
 * Vandermonde system on the distinct roots of R. */
static void characteristic(const Graph *g, const Factor *f, int count)
{
    Z radical[N+1] = {1}, expected[N+1] = {0}, actual[N+1] = {0};
    int s = 0;
    for (int k = 0; k < count; ++k) {
        int t = f[k].degree;
        if (s+t > g->n)
            die();
        for (int i = s; i >= 0; --i)
            for (int j = 1; j <= t; ++j)
                radical[i+j] = add(radical[i+j], mul(radical[i], f[k].p[j]));
        s += t;
    }
    squarefree(radical, s);
    for (int k = 0; k < count; ++k) {
        int t = f[k].degree;
        Z moments[N+1] = {0};
        moments[0] = t;
        for (int j = 1; j < s; ++j) {
            Z total = 0;
            for (int h = 1; h <= t && h <= j; ++h)
                total = sub(total, mul(f[k].p[h], h == j ? j : moments[j-h]));
            moments[j] = total;
        }
        for (int j = 0; j < s; ++j)
            expected[j] = add(expected[j], mul(moments[j], f[k].mult));
    }
    for (int start = 0; start < g->n; ++start) {
        Z power[N] = {0}, value[N] = {0};
        power[start] = 1;
        for (int k = 0; k <= s; ++k) {
            for (int i = 0; i < g->n; ++i)
                value[i] = add(value[i], mul(radical[s-k], power[i]));
            if (k == s)
                break;
            actual[k] = add(actual[k], power[start]);
            Z next[N] = {0};
            for (int e = 0; e < g->m; ++e) {
                int i = g->u[e], j = g->v[e];
                next[i] = add(next[i], power[j]);
                next[j] = add(next[j], power[i]);
            }
            memcpy(power, next, sizeof power);
        }
        for (int i = 0; i < g->n; ++i)
            if (value[i])
                die();
    }
    for (int k = 0; k < s; ++k)
        if (actual[k] != expected[k])
            die();
}

/* For a squarefree real-rooted polynomial the successive derivatives
 * form a Sturm chain by strict Rolle interlacing. This avoids huge
 * Euclidean remainders on the high-degree near-boundary examples. */
static Bounds derivative_bounds(const Z *p, int n, int d)
{
    SturmPoly a = {.degree = n};
    for (int i = 0; i <= n; ++i)
        a.c[i] = p[n-i];
    int last[2] = {0}, changes[2] = {0};
    Bounds result = {0};
    while (a.degree >= 0) {
        for (int j = 0; j < 2; ++j) {
            int *hit = j ? &result.right : &result.left;
            int sign = poly_outside(a, 4*(d-1), 2*j-1, a.degree == n ? hit : NULL);
            if (last[j] && last[j] != sign)
                ++changes[j];
            last[j] = sign;
        }
        poly_differentiate(&a);
    }
    result.below = n - changes[0];
    result.above = changes[1];
    return result;
}

/* Horner evaluation of u^n p(1/u + (d-1)u). */
static void bass(const Z *p, int n, int d)
{
    Z c[2*POLY_MAX + 1] = {1};
    for (int i = 1; i <= n; ++i) {
        for (int j = 2*i; j >= 2; --j)
            c[j] = add(c[j], mul(d-1, c[j-2]));
        c[i] = add(c[i], p[i]);
    }
    literal("\nbass");
    for (int i = 0; i <= 2*n; ++i)
        expect(c[i]);
}

/* All roots are real. The signs of p and its derivatives at the cut
 * must alternate strictly when every root is to its right. */
static void above_cut(const Factor *f, int num, int den)
{
    SturmPoly a = {.degree = f->degree};
    for (int i = 0; i <= f->degree; ++i)
        a.c[i] = f->p[f->degree-i];
    while (a.degree >= 0) {
        Z value = a.c[a.degree], scale = 1;
        for (int i = a.degree-1; i >= 0; --i) {
            scale = mul(scale, den);
            value = add(mul(value, num), mul(scale, a.c[i]));
        }
        if (poly_sign(value) != (a.degree % 2 ? -1 : 1))
            die();
        poly_differentiate(&a);
    }
}

static int record(Graph *g, const Graph *base, int mask)
{
    int signing = graph(g);
    if (base) {
        if (signing || g->n != 2*base->n || g->d != base->d)
            die();
        for (int e = 0; e < base->m; ++e) {
            for (int sheet = 0; sheet < 2; ++sheet) {
                int i = base->u[e] + sheet*base->n;
                int j = base->v[e] + (sheet ^ ((mask >> e) & 1))*base->n;
                if (!g->adjacent[i][j])
                    die();
            }
        }
    }
    int components;
    int b = incidence(g, &components);
    Factor factors[N] = {{0}};
    int count = 0;
    factors[count++] = (Factor){1, components, {1, -g->d}};
    if (b)
        factors[count++] = (Factor){1, b, {1, g->d}};
    literal("\nblocks");
    int blocks = integer(0, g->n-count);
    int remaining = g->n - components - b;
    int last_mult = 0, ram = 1, rh = 1, gap = g->d == 2 || !b;
    for (int k = 0; k < blocks; ++k) {
        literal("\nfactor");
        Factor *f = &factors[count++];
        f->mult = last_mult = integer(last_mult+1, remaining);
        int n = f->degree = integer(1, POLY_MAX);
        remaining -= f->mult*n;
        if (remaining < 0)
            die();
        expect(1);
        f->p[0] = 1;
        for (int j = 1; j <= n; ++j)
            f->p[j] = number();
        /* Real-rootedness and simplicity are discharged by characteristic()
         * before acceptance. No submitted numerical bounds are trusted. */
        Bounds r = n > 14 ? derivative_bounds(f->p, n, g->d) : bounds(f->p, n, g->d);
        literal("\nsturm");
        expect(r.below);
        expect(r.left);
        expect(r.right);
        expect(r.above);
        bass(f->p, n, g->d);
        literal("\njury");
        int stable = jury(f->p, n, g->d);
        expect(stable);
        if (stable != (!r.below && !r.above))
            die();
        rh &= stable;
        ram &= !r.below && !r.above;
        gap &= !r.below;
    }
    if (remaining)
        die();
    characteristic(g, factors, count);
    literal("\nverdict");
    expect(g->m - g->n);
    expect(ram);
    expect(rh);
    expect(!b);
    expect(gap);
    literal("\n");
    if (g->d >= 3 && gap) {
        int num = (g->d-2)*(g->d-2), den = 2*g->d;
        literal("floor");
        expect(num);
        expect(den);
        for (int i = 0; i < count; ++i)
            above_cut(&factors[i], num-g->d*den, den);
        expect(0);
        literal("\n");
    }
    if (base && !ram)
        die();
    if (!signing)
        return -1;
    if (components != 1 || !ram)
        die();
    literal("signing");
    int chosen = check_signing(g->n, g->d, g->m, g->u, g->v);
    literal("\n");
    return chosen;
}

int main(void)
{
    static Graph g, lifted;
    int mask = record(&g, NULL, 0);
    if (mask >= 0)
        record(&lifted, &g, mask);
    if (getchar() != EOF || ferror(stdin))
        die();
    puts("verified");
    return 0;
}
