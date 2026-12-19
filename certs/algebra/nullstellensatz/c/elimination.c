#include "core.h"

/* The largest fixture is the quartic and its derivative. */
enum { LIMIT = 7 };
typedef struct { Poly *entry[LIMIT][LIMIT]; } Matrix;

static Poly *bareiss(Matrix a, int size)
{
    Poly *previous = one();
    int sign = 1;
    for (int k = 0; k < size - 1; ++k) {
        if (!a.entry[k][k]->len) {
            int r = k + 1;
            while (r < size && !a.entry[r][k]->len) ++r;
            if (r == size) return zero();
            for (int j = k; j < size; ++j) {
                Poly *swap = a.entry[r][j];
                a.entry[r][j] = a.entry[k][j];
                a.entry[k][j] = swap;
            }
            sign = -sign;
        }
        Poly *pivot = a.entry[k][k];
        for (int i = k + 1; i < size; ++i)
            for (int j = k + 1; j < size; ++j) {
                Poly *u = mul(pivot, a.entry[i][j]);
                Poly *v = mul(a.entry[k][j], a.entry[i][k]);
                a.entry[i][j] = exact_div(sub(u, v), previous);
            }
        previous = pivot;
    }
    return scale(a.entry[size-1][size-1], rat(sign, 1));
}

static int xdegree(Poly *f)
{
    return f->len ? f->t[0].e[0] : -1;
}

/* Insert the coefficient of x^j at column deg(f) - j of a row,
   offset by the row's shift. */
static void insert_rows(Matrix *a, Poly *f, int start, int count)
{
    for (int i = 0; i < f->len; ++i) {
        Term term = f->t[i];
        int column = xdegree(f) - term.e[0];
        term.e[0] = 0;
        Poly *c = mono(term.c, term.e);
        for (int shift = 0; shift < count; ++shift) {
            Poly **p = &a->entry[start + shift][column + shift];
            *p = add(*p, c);
        }
    }
}

/* Singular matrices admit multiple Bézout identities. Pin down exactly
   the row of signed minors for the constant column. */
static void singular_witness(Matrix *a, int size, int split, Poly *u, Poly *v)
{
    Poly *left = zero(), *right = zero();
    for (int k = 0; k < size; ++k) {
        Matrix minor = {0};
        for (int i = 0; i < size - 1; ++i)
            for (int j = 0; j < size - 1; ++j)
                minor.entry[i][j] = a->entry[i + (i >= k)][j];
        Poly *c = bareiss(minor, size-1);
        if ((k + size - 1) % 2) c = sub(zero(), c);
        if (k < split)
            left = add(left, mul(c, power(var(0), split - 1 - k)));
        else
            right = add(right, mul(c, power(var(0), size - 1 - k)));
    }
    check(eq(left, u) && eq(right, v), "singular adjugate");
}

static Poly *times_int(int a, Poly *p)
{
    return scale(p, rat(a, 1));
}

static void check_inputs(const char *name, Poly *f, Poly *g)
{
    Poly *x = var(0), *x2 = power(x, 2);
    Poly *first = NULL, *second = NULL;
    if (!strcmp(name, "coprime")) {
        check(n == 1, "coprime arity");
        first = add(x2, one());
        second = add(sub(x2, times_int(2, x)), constant(2));
    } else if (!strcmp(name, "common_root")) {
        check(n == 1, "common root arity");
        first = sub(x2, one());
        second = add(sub(x2, times_int(3, x)), constant(2));
    } else if (!strcmp(name, "cubic")) {
        check(n == 3, "cubic arity");
        Poly *p = var(1), *q = var(2);
        first = add(add(power(x, 3), mul(p, x)), q);
        second = add(times_int(3, x2), p);
    } else if (!strcmp(name, "quartic")) {
        check(n == 4, "quartic arity");
        Poly *p = var(1), *q = var(2), *r = var(3);
        first = add(add(power(x, 4), mul(p, x2)), add(mul(q, x), r));
        second = add(add(times_int(4, power(x, 3)), times_int(2, mul(p, x))), q);
    } else if (!strcmp(name, "circle_hyperbola") || !strcmp(name, "tangent")) {
        check(n == 2, "circle arity");
        int tangent = !strcmp(name, "tangent");
        first = sub(add(x2, power(var(1), 2)), constant(tangent ? 1 : 25));
        second = tangent ? sub(x, one()) : sub(mul(x, var(1)), constant(12));
    } else if (!strcmp(name, "cancel_zero") || !strcmp(name, "cancel_sign")) {
        check(n == 1, "cancellation arity");
        int singular = !strcmp(name, "cancel_zero");
        second = sub(x, constant(singular ? 67108865 : 268435466));
        Poly *other = sub(x, constant(singular ? 67108862 : 268435467));
        first = add(mul(second, other), constant(singular ? 0 : 2));
    } else {
        check(0, "unknown resultant");
        return;
    }
    check(eq(f, first) && eq(g, second), "resultant inputs");
}

static Poly *discriminant(void)
{
    Poly *p = var(1), *q = var(2), *p3 = power(p, 3), *q2 = power(q, 2);
    if (n == 3) return sub(times_int(-4, p3), times_int(27, q2));
    Poly *r = var(3);
    Poly *u = sub(times_int(256, power(r, 3)), times_int(128, power(mul(p, r), 2)));
    Poly *v = sub(times_int(144, mul(mul(p, r), q2)), times_int(27, power(q, 4)));
    Poly *w = mul(p3, sub(times_int(16, mul(p, r)), times_int(4, q2)));
    return add(add(u, v), w);
}

static void check_resultant(const char *name)
{
    char **inputs = next("inputs", 2);
    Poly *f = poly(inputs[0]), *g = poly(inputs[1]);
    int custom = !strncmp(name, "custom_", 7) && name[7];
    if (!custom) check_inputs(name, f, g);
    int m = xdegree(f), d = xdegree(g), size = m + d;
    check(m > 0 && d > 0 && size <= LIMIT, "Sylvester dimensions");
    Matrix matrix = {0};
    for (int i = 0; i < size; ++i)
        for (int j = 0; j < size; ++j)
            matrix.entry[i][j] = zero();
    insert_rows(&matrix, f, 0, d);
    insert_rows(&matrix, g, d, m);
    Poly *result = poly(next("result", 1)[0]);
    check(eq(result, bareiss(matrix, size)), "Sylvester determinant");
    char **pair = next("bezout", 2);
    Poly *a = poly(pair[0]), *b = poly(pair[1]);
    check(xdegree(a) < d && xdegree(b) < m, "Bezout bounds");
    check(eq(add(mul(a, f), mul(b, g)), result), "Bezout identity");
    if (!result->len) singular_witness(&matrix, size, d, a, b);
    if (custom) return;

    if (n >= 3) {
        Poly *delta = poly(next("disc", 1)[0]);
        Poly *signed_result = m == 3 ? sub(zero(), result) : result;
        check(eq(delta, signed_result) && eq(delta, discriminant()), "discriminant");
    } else if (!strcmp(name, "common_root") || !strcmp(name, "cancel_zero")) {
        Rat root = rational(next("root", 1)[0]);
        int expected = !strcmp(name, "common_root") ? 1 : 67108865;
        check(!result->len && req(root, rat(expected, 1)), "common root");
        Poly *linear = sub(var(0), scale(one(), root));
        exact_div(f, linear);
        exact_div(g, linear);
    } else if (n == 2) {
        Poly *x2 = power(var(1), 2);
        Poly *factors = !strcmp(name, "tangent") ? x2 :
                        mul(sub(x2, constant(9)), sub(x2, constant(16)));
        check(eq(result, factors), "circle eliminant");
    } else {
        int expected = !strcmp(name, "coprime") ? 5 : 2;
        check(eq(result, constant(expected)), "nonzero resultant");
    }
}

static Poly *homogenize(Poly *f)
{
    int d = degree(f);
    Poly *out = zero();
    for (int i = 0; i < f->len; ++i) {
        Term t = f->t[i];
        t.e[2] = d - t.e[0] - t.e[1];
        out = add(out, mono(t.c, t.e));
    }
    return out;
}

/* [S:T] -> [ST:S^2:T^2] on the smooth conic YZ = X^2. */
static Poly *pullback(Poly *f)
{
    Poly *out = zero();
    for (int i = 0; i < f->len; ++i) {
        int *e = f->t[i].e;
        int powers[MAXV] = {e[0] + 2*e[1], e[0] + 2*e[2]};
        out = add(out, mono(f->t[i].c, powers));
    }
    return out;
}

static void check_projective(const char *name)
{
    check(n == 3, "projective arity");
    char **inputs = next("affine", 2);
    Poly *f = poly(inputs[0]), *g = poly(inputs[1]);
    Poly *x = var(0), *y = var(1), *x2 = power(x, 2);
    check(eq(f, sub(y, x2)), "parabola");
    if (!strcmp(name, "proj_infinity")) {
        check(eq(g, add(sub(y, times_int(2, x2)), x)), "second parabola");
    } else {
        int secant = !strcmp(name, "proj_secant");
        check(secant || !strcmp(name, "proj_tangent"), "projective case");
        Poly *circle = sub(add(x2, power(y, 2)), times_int(secant ? 6 : 3, y));
        check(eq(g, add(circle, constant(secant ? 4 : 1))), "second conic");
    }
    char **homogeneous = next("homogeneous", 2);
    Poly *first = poly(homogeneous[0]), *second = poly(homogeneous[1]);
    check(eq(first, homogenize(f)) && eq(second, homogenize(g)), "homogenization");
    Poly *h = poly(next("pullback", 1)[0]);
    check(!pullback(first)->len && h->len && eq(h, pullback(second)), "conic restriction");

    int total = degree(first)*degree(second);
    int points = nat(next("points", 1)[0], total);
    Poly *factors = scale(one(), h->t[0].c);
    Rat previous = rat(0, 1);
    int infinity = 0;
    for (int i = 0; i < points; ++i) {
        char **pt = next("point", 4);
        Rat px = rational(pt[0]), py = rational(pt[1]), pz = rational(pt[2]);
        int m = nat(pt[3], total);
        check(m > 0 && !infinity, "point order or multiplicity");
        Poly *linear;
        if (pz.num) {
            check(req(pz, rat(1, 1)) && req(py, rmul(px, px)), "affine conic point");
            check(i == 0 || rsub(px, previous).num > 0, "duplicate or unsorted point");
            previous = px;
            linear = sub(x, scale(y, px));
        } else {
            check(!px.num && req(py, rat(1, 1)), "point at infinity");
            infinity = 1;
            linear = y;
        }
        factors = mul(factors, power(linear, m));
        total -= m;
    }
    check(total == 0 && eq(factors, h), "intersection multiplicities");
}

void verify_elimination(const char *kind, const char *name)
{
    check(prime == 0, "elimination field");
    if (!strcmp(kind, "res")) check_resultant(name);
    else {
        check(!strcmp(kind, "projective"), "unknown elimination kind");
        check_projective(name);
    }
}
