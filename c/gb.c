/* A direct checker for standard representations in Q[x_1,...,x_n].
   No multivariate division or Buchberger completion is needed here. */
#include "core.h"

enum { GB_LIMIT = 64 };

/* Reconstruct the input ideal independently of the serialized proof. */
static int inputs(const char *name, Poly **f, int *expected_grevlex)
{
    *expected_grevlex = 0;
    if (!strcmp(name, "twisted_lex") || !strcmp(name, "twisted_grevlex")) {
        check(n == 3, "wrong twisted cubic ring");
        *expected_grevlex = !strcmp(name, "twisted_grevlex");
        f[0] = sub(var(1), power(var(0), 2));
        f[1] = sub(var(2), power(var(0), 3));
        return 2;
    }
    if (!strcmp(name, "cyclic3")) {
        check(n == 3, "wrong cyclic ring");
        Poly *x = var(0), *y = var(1), *z = var(2);
        f[0] = add(x, add(y, z));
        f[1] = add(mul(x, y), mul(z, add(x, y)));
        f[2] = sub(mul(mul(x, y), z), one());
        return 3;
    }
    if (!strcmp(name, "katsura3")) {
        check(n == 4, "wrong Katsura ring");
        *expected_grevlex = 1;
        Poly *a = var(0), *b = var(1), *c = var(2), *d = var(3);
        Poly *two = constant(2);
        f[0] = sub(add(a, mul(two, add(b, add(c, d)))), one());
        f[1] = sub(add(mul(a, a), mul(two, add(mul(b, b),
                                              add(mul(c, c), mul(d, d))))), a);
        f[2] = sub(mul(two, add(mul(a, b), add(mul(b, c), mul(c, d)))), b);
        f[3] = sub(add(mul(b, b), mul(two, add(mul(a, c), mul(b, d)))), c);
        return 4;
    }
    if (!strcmp(name, "circle_ellipse")) {
        check(n == 2, "wrong conic ring");
        Poly *x = var(0), *yy = power(var(1), 2);
        f[0] = sub(add(mul(x, x), yy), constant(5));
        f[1] = sub(add(power(sub(x, one()), 2), mul(constant(4), yy)), constant(9));
        return 2;
    }
    check(!strcmp(name, "steiner") && n == 6, "unknown Groebner case");
    Poly *u = var(0), *v = var(1), *w = var(2);
    f[0] = sub(var(3), mul(u, v));
    f[1] = sub(var(4), mul(v, w));
    f[2] = sub(var(5), mul(w, u));
    f[3] = sub(add(mul(u, u), add(mul(v, v), mul(w, w))), one());
    return 4;
}

static void identity(Poly *target, Poly **family, int count, char **coeff,
                     const int *bound, int strict, int grevlex)
{
    Poly *sum = zero();
    for (int i = 0; i < count; i++) {
        Poly *term = mul(family[i], poly(coeff[i]));
        if (bound && term->len) {
            int order = cmp(lt(term, grevlex)->e, bound, grevlex);
            if (strict)
                check(order < 0, "S-pair product reaches LCM");
            else
                check(order <= 0, "reverse product exceeds target");
        }
        sum = add(sum, term);
    }
    check(eq(sum, target), "invalid Groebner identity");
}

void verify_gb(const char *name)
{
    check(prime == 0, "Groebner proof requires rationals");
    Poly *f[GB_LIMIT], *g[GB_LIMIT];
    Term *lead[GB_LIMIT];
    int custom = !strncmp(name, "custom_", 7) && name[7];
    int expected_order = 0;
    const char *order = next("order", 1)[0];
    int grevlex = !strcmp(order, "grevlex");
    check(grevlex || !strcmp(order, "lex"), "unknown term order");
    char **sizes = next("sizes", 2);
    int t = nat(sizes[1], GB_LIMIT);
    int m = nat(sizes[0], GB_LIMIT);
    check(m > 0 && t > 0, "empty generator or basis list");
    if (!custom)
        check(inputs(name, f, &expected_order) == m, "wrong Groebner sizes");
    for (int i = 0; i < m; i++) {
        Poly *generator = poly(next("f", 1)[0]);
        check(generator->len > 0, "zero original generator");
        if (custom)
            f[i] = generator;
        else
            check(eq(f[i], generator), "wrong Groebner system");
    }
    for (int i = 0; i < t; i++) {
        g[i] = poly(next("g", 1)[0]);
        check(g[i]->len > 0, "zero basis element");
        lead[i] = lt(g[i], grevlex);
        check(req(lead[i]->c, rat(1, 1)), "basis not monic");
    }
    for (int i = 0; i < t; i++) {
        for (int j = 0; j < t; j++) {
            if (i == j)
                continue;
            for (int k = 0; k < g[i]->len; k++)
                check(!divides(lead[j]->e, g[i]->t[k].e), "basis not reduced");
        }
        identity(g[i], f, m, next("forward", m), NULL, 0, grevlex);
    }
    for (int i = 0; i < m; i++)
        identity(f[i], g, t, next("backward", t), lt(f[i], grevlex)->e, 0, grevlex);

    for (int i = 0; i < t; i++) {
        for (int j = i + 1; j < t; j++) {
            void *scratch = mark();
            char **row = next("pair", t + 2);
            check(nat(row[0], t-1) == i && nat(row[1], t-1) == j, "wrong S-pair");
            int lcm[MAXV] = {0}, a[MAXV] = {0}, b[MAXV] = {0};
            for (int k = 0; k < n; k++) {
                int x = lead[i]->e[k], y = lead[j]->e[k];
                lcm[k] = x > y ? x : y;
                a[k] = lcm[k] - x;
                b[k] = lcm[k] - y;
            }
            Poly *s = sub(mul(mono(rat(1, 1), a), g[i]),
                          mul(mono(rat(1, 1), b), g[j]));
            identity(s, g, t, row + 2, lcm, 1, grevlex);
            release(scratch);
        }
    }
    if (!custom)
        check(grevlex == expected_order, "unexpected benchmark order");
}
