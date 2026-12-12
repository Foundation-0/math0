/* Molien identities by clearing denominators in a quadratic integer ring. */
#include "verify.h"

#include <stdlib.h>

enum { S3, S4, D8, B3, I5, A4, C4, TETRA, MODELS };
enum { CAP = 40, MAX_DEN = 8, MAX_GROUP = 48, MAX_WIDTH = 5 };
typedef struct {
    int order, rank, reflections, primary[3], secondary;
} Model;

static const Model models[MODELS] = {
    { 6, 2, 3, {2, 3}, 0}, {24, 3, 6, {2, 3, 4}, 0},
    { 8, 2, 4, {2, 4}, 0}, {48, 3, 9, {2, 4, 6}, 0},
    {10, 2, 5, {2, 5}, 0}, {12, 3, 0, {2, 3, 4}, 6},
    { 4, 2, 0, {2, 4}, 4}, {24, 2, 0, {6, 8}, 12}
};

typedef struct { wide a, b; } Pair;
typedef struct { Pair c[CAP + 1]; int degree; } Poly;

static Pair plus(Pair x, Pair y)
{
    return (Pair){add(x.a, y.a), add(x.b, y.b)};
}

static Pair scale(Pair x, wide k)
{
    return (Pair){mul(x.a, k), mul(x.b, k)};
}

/* tau^2 = 1 + tau for planar I2(5), i^2 = -1 for the binary forms. */
static Pair product(Pair x, Pair y, int gaussian)
{
    wide ac = mul(x.a, y.a), bd = mul(x.b, y.b);
    wide cross = add(mul(x.a, y.b), mul(x.b, y.a));
    if (gaussian) return (Pair){sub(ac, bd), cross};
    return (Pair){add(ac, bd), add(cross, bd)};
}

static Poly factor(int degree, wide coefficient)
{
    Poly p = {0};
    check(degree > 0 && degree <= CAP, "Molien factor degree");
    p.c[0].a = 1;
    p.c[degree].a = coefficient;
    p.degree = degree;
    return p;
}

static void accumulate(Poly *p, const Poly *q, wide k)
{
    for (int i = 0; i <= q->degree; ++i)
        p->c[i] = plus(p->c[i], scale(q->c[i], k));
    if (p->degree < q->degree) p->degree = q->degree;
}

static Poly times(const Poly *p, const Poly *q, int gaussian)
{
    Poly r = {0};
    r.degree = p->degree + q->degree;
    check(r.degree <= CAP, "polynomial capacity");
    for (int i = 0; i <= p->degree; ++i)
        for (int j = 0; j <= q->degree; ++j)
            r.c[i+j] = plus(r.c[i+j], product(p->c[i], q->c[j], gaussian));
    return r;
}

static int equal(const Poly *p, const Poly *q)
{
    for (int i = 0; i <= p->degree || i <= q->degree; ++i)
        if (p->c[i].a != q->c[i].a || p->c[i].b != q->c[i].b) return 0;
    return 1;
}

static const Poly one = {.c = {{1, 0}}};
typedef struct { Poly den; int count; } Bucket;
typedef struct { Bucket data[MAX_DEN]; int used; } Histogram;

static int compare(const void *x, const void *y)
{
    const Bucket *p = x, *q = y;
    for (int i = 0; i <= p->den.degree; ++i) {
        Pair a = p->den.c[i], b = q->den.c[i];
        if (a.a != b.a) return a.a > b.a ? 1 : -1;
        if (a.b != b.b) return a.b > b.b ? 1 : -1;
    }
    return 0;
}

static void record(Histogram *h, const Poly *den)
{
    for (int i = 0; i < h->used; ++i) {
        if (equal(&h->data[i].den, den)) {
            ++h->data[i].count;
            return;
        }
    }
    check(h->used < MAX_DEN, "determinant count");
    h->data[h->used++] = (Bucket){*den, 1};
}

/* Signed permutations store a signed, one-based image for each input. */
typedef struct { int image[MAX_WIDTH]; } Perm;
typedef struct {
    int size, width;
    Perm element[MAX_GROUP];
    int reflection[MAX_GROUP];
} Action;

static void include(Action *g, Perm p, int reflection)
{
    check(g->size < MAX_GROUP, "action size");
    g->element[g->size] = p;
    g->reflection[g->size++] = reflection;
}

/* Images of the six pairs in the alternating product. Each elementary
   symmetric function is fixed by every permutation of the four labels. */
static void vandermonde(Perm p, int cycles)
{
    int sign = 1;
    unsigned seen = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j) {
            int a = p.image[i] - 1, b = p.image[j] - 1;
            if (a > b) {
                int swap = a;
                a = b;
                b = swap;
                sign = -sign;
            }
            unsigned bit = 1u << (4*a + b);
            check(a < b && !(seen & bit), "Vandermonde factors");
            seen |= bit;
        }
    check(sign == (cycles % 2 ? -1 : 1), "alternating action");
}

static wide square(wide x)
{
    return mul(x, x);
}

/* Newton sums on the hyperplane, followed by the discriminant of the
   depressed quartic with these four roots. */
static void quartic(const wide x[4], wide e[3], wide *delta)
{
    wide p2 = 0, p3 = 0, p4 = 0;
    *delta = 1;
    for (int i = 0; i < 4; ++i) {
        wide s = square(x[i]);
        p2 = add(p2, s);
        p3 = add(p3, mul(x[i], s));
        p4 = add(p4, square(s));
        for (int j = i + 1; j < 4; ++j)
            *delta = mul(*delta, sub(x[i], x[j]));
    }
    e[0] = exact(p2, -2);
    e[1] = exact(p3, 3);
    e[2] = exact(sub(exact(square(p2), 2), p4), 4);
    wide a = e[0], a2 = square(a), b2 = square(e[1]), c = e[2];
    wide cubic = mul(256, mul(square(c), c));
    wide quad = mul(128, mul(a2, square(c)));
    wide linear = mul(c, add(mul(144, mul(a, b2)), mul(16, square(a2))));
    wide constant = mul(b2, add(mul(27, b2), mul(4, mul(a, a2))));
    check(add(sub(cubic, quad), sub(linear, constant)) == square(*delta),
          "quartic discriminant");
}

static void alternating(void)
{
    /* Total degree 12. A 13 by 13 grid with x1 = 1 suffices by homogeneity. */
    wide e[3], delta;
    for (int i = -6; i <= 6; ++i)
        for (int j = -6; j <= 6; ++j)
            quartic((wide[]){1, i, j, -1-i-j}, e, &delta);

    const wide x[] = {1, 2, 3, -6};
    quartic(x, e, &delta);
    wide jac = 0, m[3][3];
    for (int i = 0; i < 3; ++i) {
        m[0][i] = sub(x[3], x[i]);
        m[1][i] = sub(square(x[i]), square(x[3]));
        wide diff = sub(mul(square(x[3]), x[3]), mul(square(x[i]), x[i]));
        m[2][i] = add(diff, mul(e[0], m[0][i]));
    }
    for (int i = 0; i < 3; ++i) {
        int j = (i+1) % 3, k = (i+2) % 3;
        wide minor = sub(mul(m[1][j], m[2][k]), mul(m[1][k], m[2][j]));
        jac = add(jac, mul(m[0][i], minor));
    }
    check(jac && add(delta, jac) == 0, "primary Jacobian");
    begin("MALT");
    expect(A4);
    for (int i = 0; i < 4; ++i) expect(x[i]);
    for (int i = 0; i < 3; ++i) expect(e[i]);
    expect(delta);
    expect(jac);
    end();
}

/* det(I-tg) on a signed cycle of length k is 1 - sign(cycle) t^k.
   Passing to the simplex removes one trivial constituent. */
static void permutation(int id, Action *g, Histogram *h, Perm p)
{
    int visited[MAX_WIDTH] = {0}, cycles = 0, fixed = 0;
    Poly den = one;
    for (int i = 0; i < g->width; ++i) {
        if (visited[i]) continue;
        int length = 0, sign = 1;
        for (int j = i; !visited[j]; j = abs(p.image[j]) - 1) {
            visited[j] = 1;
            if (p.image[j] < 0) sign = -sign;
            ++length;
        }
        Poly part = factor(length, -sign);
        den = times(&den, &part, 0);
        fixed += sign > 0;
        ++cycles;
    }
    if (id == A4) {
        vandermonde(p, cycles);
        if ((g->width - cycles) % 2) return;
    }
    if (id == C4 && den.c[2].a != 1) return; /* rotations of the square */
    if (id == S3 || id == S4 || id == A4) {
        for (int i = 1; i <= den.degree; ++i)
            den.c[i] = plus(den.c[i], den.c[i-1]);
        check(den.c[den.degree].a == 0, "simplex trivial constituent");
        --den.degree;
        --fixed;
    }
    include(g, p, fixed == models[id].rank - 1);
    record(h, &den);
}

static void enumerate(int id, Action *g, Histogram *h, Perm p, int n, unsigned used)
{
    if (n == g->width || n == MAX_WIDTH) {
        check(n == g->width, "permutation width");
        permutation(id, g, h, p);
        return;
    }
    for (int i = 0; i < g->width; ++i) {
        unsigned bit = 1u << i;
        if (used & bit) continue;
        p.image[n] = i + 1;
        enumerate(id, g, h, p, n+1, used | bit);
        if (id == D8 || id == B3 || id == C4) {
            p.image[n] = -(i + 1);
            enumerate(id, g, h, p, n+1, used | bit);
        }
    }
}

/* Faithful action on five vertices. The planar rotation traces satisfy
   s(k+1) = (tau - 1)s(k) - s(k-1) by Cayley-Hamilton. */
static void pentagon(Action *g, Histogram *h)
{
    Pair s = {2, 0}, next = {-1, 1}, trace = next;
    g->width = 5;
    for (int k = 0; k < 5; ++k) {
        Perm rotate, flip;
        for (int i = 0; i < 5; ++i) {
            rotate.image[i] = (k + i) % 5 + 1;
            flip.image[i] = (k + 5 - i) % 5 + 1;
        }
        Poly r = factor(2, 1), f = factor(2, -1);
        r.c[1] = scale(s, -1);
        include(g, rotate, 0);
        include(g, flip, 1);
        record(h, &r);
        record(h, &f);
        Pair t = plus(product(trace, next, 0), scale(s, -1));
        s = next;
        next = t;
    }
    check(s.a == 2 && !s.b && next.a == -1 && next.b == 1, "pentagon traces");
}

static int locate(const Action *g, Perm p)
{
    for (int i = 0; i < g->size; ++i) {
        int j = 0;
        while (j < g->width && p.image[j] == g->element[i].image[j]) ++j;
        if (j == g->width) return i;
    }
    check(0, "permutation closure");
    return 0;
}

static int reflection_subgroup(const Action *g)
{
    Perm unit = {{1, 2, 3, 4, 5}};
    int queue[MAX_GROUP] = {0}, seen[MAX_GROUP] = {0}, count = 1;
    queue[0] = locate(g, unit);
    seen[queue[0]] = 1;
    for (int i = 0; i < count; ++i) {
        for (int j = 0; j < g->size; ++j) {
            if (!g->reflection[j]) continue;
            Perm p = {{0}};
            for (int k = 0; k < g->width; ++k) {
                int a = g->element[queue[i]].image[k];
                int b = g->element[j].image[abs(a)-1];
                p.image[k] = a < 0 ? -b : b;
            }
            int idx = locate(g, p);
            if (!seen[idx]) {
                seen[idx] = 1;
                queue[count++] = idx;
            }
        }
    }
    return count;
}

/* Enumerate all norm-one Hurwitz units in doubled coordinates. */
typedef struct { wide v[4]; } Unit;

static wide norm(Unit q)
{
    wide result = 0;
    for (int i = 0; i < 4; ++i) result = add(result, mul(q.v[i], q.v[i]));
    return result;
}

static Unit hamilton(Unit p, Unit q)
{
    const wide *x = p.v, *y = q.v;
    wide real = mul(x[0], y[0]);
    Unit z;
    for (int i = 1; i <= 3; ++i) {
        int j = i % 3 + 1, k = j % 3 + 1;
        real = sub(real, mul(x[i], y[i]));
        wide cross = sub(mul(x[j], y[k]), mul(x[k], y[j]));
        z.v[i] = exact(add(cross, add(mul(x[0], y[i]), mul(x[i], y[0]))), 2);
    }
    z.v[0] = exact(real, 2);
    return z;
}

static void tetrahedral(Histogram *h, Unit units[24])
{
    int count = 0;
    for (int i = 0; i < 625; ++i) {
        int code = i;
        Unit q;
        for (int j = 0; j < 4; ++j) {
            q.v[j] = code % 5 - 2;
            code /= 5;
        }
        if (norm(q) != 4) continue;
        check(count < 24, "Hurwitz unit capacity");
        units[count++] = q;
        /* det = norm, tr = twice the real part. No nonidentity element
           has eigenvalue 1, hence no pseudoreflection. */
        Poly den = factor(2, 1);
        den.c[1].a = sub(0, q.v[0]);
        check(q.v[0] < 2 || (q.v[0] == 2 && !q.v[1] && !q.v[2] && !q.v[3]),
              "binary fixed space");
        record(h, &den);
    }
    check(count == 24, "Hurwitz unit count");
    for (int i = 0; i < count; ++i)
        for (int j = 0; j < count; ++j)
            check(norm(hamilton(units[i], units[j])) == 4, "Hurwitz closure");
}

/* Substitute the doubled Gaussian matrix in a homogeneous form, encoded
   in ascending powers of y with x suppressed. Compare every coefficient. */
static void invariant(const Poly *form, Unit q)
{
    Poly x = {.degree = 1}, y = {.degree = 1};
    x.c[0] = (Pair){q.v[0], q.v[1]};
    x.c[1] = (Pair){q.v[2], q.v[3]};
    y.c[0] = (Pair){sub(0, q.v[2]), q.v[3]};
    y.c[1] = (Pair){q.v[0], sub(0, q.v[1])};
    Poly image = {0}, power = one, expected = {0};
    wide multiplier = 1;
    for (int i = 0; i <= form->degree; ++i) {
        if (i) {
            image = times(&image, &x, 1);
            power = times(&power, &y, 1);
            multiplier = mul(multiplier, 2);
        }
        accumulate(&image, &power, form->c[i].a);
    }
    accumulate(&expected, form, multiplier);
    check(equal(&image, &expected), "binary form invariance");
}

static void binary_forms(const Unit units[24])
{
    Poly f = {.degree = 6}, h = factor(8, 1), t = factor(12, 1);
    f.c[1].a = 1;
    f.c[5].a = -1;
    h.c[4].a = 14;
    t.c[4].a = t.c[8].a = -33;
    const Poly *forms[] = {&f, &h, &t};
    for (int j = 0; j < 3; ++j) {
        const Poly *form = forms[j];
        for (int i = 0; i < 24; ++i) invariant(form, units[i]);
        begin("MFORM");
        expect(TETRA);
        expect(form->degree);
        for (int i = 0; i <= form->degree; ++i) expect(form->c[i].a);
        end();
    }
    wide jac = sub(mul(mul(6, f.c[0].a), h.c[1].a),
                   mul(mul(8, h.c[0].a), f.c[1].a));
    check(jac && !f.c[0].a && t.c[0].a, "binary generator independence");
    Poly f2 = times(&f, &f, 0), f4 = times(&f2, &f2, 0);
    Poly h2 = times(&h, &h, 0), h3 = times(&h2, &h, 0);
    Poly t2 = times(&t, &t, 0);
    accumulate(&t2, &f4, 108);
    check(equal(&t2, &h3), "binary degree-24 relation");
}

static void series(int id, Histogram *h)
{
    const Model *m = &models[id];
    Poly den = one, num = {0};
    qsort(h->data, h->used, sizeof(Bucket), compare);
    for (int i = 0; i < h->used; ++i) {
        const Bucket *b = &h->data[i];
        check(b->den.degree == m->rank, "Molien determinant degree");
        begin("MDET");
        expect(id);
        expect(b->count);
        for (int j = 0; j <= b->den.degree; ++j) {
            expect(b->den.c[j].a);
            expect(b->den.c[j].b);
        }
        end();
        /* Add count / D to num / den before dividing by group order. */
        num = times(&num, &b->den, 0);
        accumulate(&num, &den, b->count);
        den = times(&den, &b->den, 0);
    }
    Poly left = num;
    for (int i = 0; i < m->rank; ++i) {
        Poly f = factor(m->primary[i], -1);
        left = times(&left, &f, 0);
    }
    Poly secondary = m->secondary ? factor(m->secondary, 1) : one;
    Poly rhs = times(&den, &secondary, 0), right = {0};
    accumulate(&right, &rhs, m->order);
    check(equal(&left, &right), "Molien rational equality");

    /* Long division of the actual group sum at zero. */
    check(den.c[0].a == 1 && !den.c[0].b, "Molien unit denominator");
    begin("MSERIES");
    expect(id);
    for (int i = 0; i <= 16; ++i) {
        Pair term = num.c[i];
        check(!term.b && term.a >= 0, "Molien nonnegative integer");
        expect(exact(term.a, m->order));
        for (int j = 1; j <= den.degree && i+j <= 16; ++j)
            num.c[i+j] = plus(num.c[i+j], scale(den.c[j], sub(0, term.a)));
    }
    end();
}

void molien(void)
{
    for (int id = 0; id < MODELS; ++id) {
        const Model *m = &models[id];
        Histogram h = {0};
        Unit units[24];
        int generated = 1, reflections = 0;
        if (id == TETRA) {
            tetrahedral(&h, units);
        } else {
            Action g = {0};
            if (id == I5) {
                pentagon(&g, &h);
            } else {
                g.width = m->rank + (id == S3 || id == S4 || id == A4);
                enumerate(id, &g, &h, (Perm){{0}}, 0, 0);
            }
            check(g.size == m->order, "permutation order");
            for (int i = 0; i < g.size; ++i) reflections += g.reflection[i];
            generated = reflection_subgroup(&g);
        }
        check(reflections == m->reflections, "reflection count");
        check(generated == (m->secondary ? 1 : m->order), "reflection subgroup");
        begin("MGROUP");
        expect(id);
        expect(m->order);
        expect(m->rank);
        expect(reflections);
        expect(generated);
        for (int i = 0; i < m->rank; ++i) expect(m->primary[i]);
        expect(m->secondary ? 2 : 1);
        expect(0);
        if (m->secondary) expect(m->secondary);
        end();
        series(id, &h);
        if (id == A4) alternating();
        if (id == TETRA) binary_forms(units);
    }
}
