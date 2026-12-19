/* Quadratic reciprocity on the original model, a group law on a short model. */
enum { F_LIMIT = 200, F_STEP = 16 };

static int f_mod(i128 a, int p)
{
    int r = (int)(a % p);
    return r < 0 ? r+p : r;
}

static int f_prime(int p)
{
    for (int i = 2; i*i <= p; ++i)
        if (p % i == 0) return 0;
    return p >= 2;
}

static int f_symbol(int a, int p)
{
    int sign = 1;
    while (a) {
        while (a % 2 == 0) {
            if (p%8 == 3 || p%8 == 5) sign = -sign;
            a /= 2;
        }
        if (a%4 == 3 && p%4 == 3) sign = -sign;
        int t = p%a;
        p = a;
        a = t;
    }
    return p == 1 ? sign : 0;
}

static int f_character_count(Model a, int p)
{
    int count = 1;
    for (int x = 0; x < p; ++x) {
        i128 b = a.a1*x+a.a3;
        i128 rhs = ((x+a.a2)*x+a.a4)*x+a.a6;
        int r = f_mod(b*b+4*rhs, p);
        count += 1 + f_symbol(r, p);
    }
    return count;
}

typedef struct { int x, y; } FPoint;
typedef struct { int p, A, upper, inv[F_LIMIT]; } FGroup;
typedef struct { FPoint original, short_point; int order; } FGenerator;
static const FPoint f_zero = {-1, -1};

static int f_same(FPoint u, FPoint v)
{
    return u.x == v.x && u.y == v.y;
}

/* X = 36x + 3b2, Y = 108(2y+a1*x+a3); Y^2 = X^3-27c4*X-54c6. */
static FPoint f_short(Model a, Inv b, int p, int x, int y)
{
    return (FPoint){f_mod(36*x + 3*b.b2, p), f_mod(108*(2*y+a.a1*x+a.a3), p)};
}

static FPoint f_add(const FGroup *g, FPoint u, FPoint v)
{
    if (u.x < 0) return v;
    if (v.x < 0) return u;
    int p = g->p, m;
    if (u.x != v.x) {
        m = (u.y-v.y)*g->inv[(u.x-v.x+p)%p] % p;
    } else {
        if (u.y != v.y || !u.y) return f_zero;
        m = (3*u.x*u.x + g->A)*g->inv[(2*u.y)%p] % p;
    }
    int x = (m*m-u.x-v.x+2*p)%p;
    int y = ((m*(u.x-x)-u.y)%p+p)%p;
    return (FPoint){x, y};
}

static FPoint f_mul(const FGroup *g, int k, FPoint R)
{
    FPoint sum = f_zero;
    for (; k > 0; k /= 2) {
        if (k%2) sum = f_add(g, sum, R);
        R = f_add(g, R, R);
    }
    return sum;
}

static int f_order(const FGroup *g, FPoint R)
{
    /* Search [i*m]R = -[j]R with 1 <= j <= m, i starting at zero. */
    int m = 1;
    while (m*m < g->upper) ++m;
    check(m <= F_STEP, "baby table limit");
    FPoint negatives[F_STEP], stride = f_zero;
    for (int j = 0; j < m; ++j) {
        stride = f_add(g, stride, R);
        if (stride.x < 0) return j+1;
        negatives[j] = (FPoint){stride.x, (g->p-stride.y)%g->p};
    }
    FPoint giant = stride;
    for (int i = 1; i < m; ++i) {
        for (int j = 0; j < m; ++j)
            if (f_same(giant, negatives[j])) return i*m+j+1;
        giant = f_add(g, giant, stride);
    }
    check(0, "order search failed");
    return 0;
}

static void f_exact_order(const FGroup *g, FGenerator P)
{
    int k = P.order;
    check(f_mul(g, k, P.short_point).x < 0, "generator annihilator");
    for (int ell = 2; ell <= k; ++ell)
        if (k%ell == 0 && f_prime(ell))
            check(f_mul(g, k/ell, P.short_point).x >= 0, "generator quotient");
}

static int f_disjoint(const FGroup *g, FGenerator P, FGenerator Q)
{
    for (int q = 2; q <= Q.order; ++q) {
        if (Q.order%q || !f_prime(q)) continue;
        FPoint B = f_mul(g, Q.order/q, Q.short_point);
        for (int j = 1; j < q; ++j) {
            FPoint A = f_mul(g, (P.order/q)*j, P.short_point);
            if (f_same(A, B)) return 0;
        }
    }
    return 1;
}

static int f_on(Model a, int p, FPoint R)
{
    if (R.x < 0) return f_same(R, f_zero);
    int x = R.x, y = R.y;
    return (y*(y+a.a1*x+a.a3) - ((x+a.a2)*x+a.a4)*x-a.a6)%p == 0;
}

static int f_spans(const FGroup *g, FGenerator P, FGenerator Q, FPoint T)
{
    FPoint row = f_zero;
    for (int i = 0; i < P.order; ++i) {
        FPoint cell = row;
        for (int j = 0; j < Q.order; ++j) {
            if (f_same(cell, T)) return 1;
            cell = f_add(g, cell, Q.short_point);
        }
        row = f_add(g, row, P.short_point);
    }
    return 0;
}

static int f_basis(Model a, Inv b, int p, FGenerator *P, FGenerator *Q)
{
    FGroup g = {.p=p, .A=f_mod(-27*b.c4, p)};
    int B = f_mod(-54*b.c6, p);
    int radius = 0;
    while ((radius+1)*(radius+1) <= 4*p) ++radius;
    g.upper = p+1+radius;
    g.inv[1] = 1;
    for (int i = 2; i < p; ++i) g.inv[i] = p - (p/i)*g.inv[p%i]%p;

    /* For each x, inverse points have the same order and span. */
    *P = *Q = (FGenerator){f_zero, f_zero, 1};
    FGenerator choices[F_LIMIT];
    int used = 0;
    for (int x = 0; x < p && 2*P->order <= g.upper; ++x) {
        for (int y = 0; y < p; ++y) {
            FPoint t = f_short(a, b, p, x, y);
            if ((t.y*t.y - (t.x*t.x + g.A)*t.x - B)%p) continue;
            FGenerator w = {{x, y}, t, f_order(&g, t)};
            choices[used++] = w;
            if (w.order > P->order) *P = w;
            break;
        }
    }
    check(used > 0, "missing affine point");
    if (2*P->order <= g.upper) {
        for (int i = 0; i < used; ++i) {
            FGenerator w = choices[i];
            if (w.order > Q->order && P->order%w.order == 0 && f_disjoint(&g, *P, w))
                *Q = w;
        }
    }
    int n = P->order, d = Q->order;
    check(n%d == 0 && (p-1)%d == 0, "invariant factors");
    check(f_on(a, p, P->original) && f_on(a, p, Q->original), "generator off curve");
    f_exact_order(&g, *P);
    f_exact_order(&g, *Q);
    check(f_disjoint(&g, *P, *Q), "generator independence");
    int size = n*d;
    check(size <= g.upper, "subgroup bound");
    check(f_mul(&g, size, P->short_point).x < 0 &&
          f_mul(&g, size, Q->short_point).x < 0, "group annihilator");
    if (2*size <= g.upper) {
        /* Prove coverage directly when Hasse permits a multiple. */
        for (int x = 0; x < p; ++x)
            for (int y = 0; y < p; ++y)
                if (f_on(a, p, (FPoint){x, y}))
                    check(f_spans(&g, *P, *Q, f_short(a, b, p, x, y)), "missing point");
    }
    return size;
}

static void f_cm(Model a, Inv b, int p, int trace, int *u, int *v)
{
    if (!b.c6) check((trace == 0) == (p%4 == 3), "Gaussian inert primes");
    if (!b.c4) check((trace == 0) == (p%3 == 2), "Eisenstein inert primes");
    *u = *v = 0;
    if (!trace || a.a1 || a.a2 || a.a3) return;
    int gaussian = a.a4 == -1 && a.a6 == 0;
    int eisenstein = a.a4 == 0 && a.a6 == 1;
    if (!gaussian && !eisenstein) return;
    int D = gaussian ? 1 : 3;
    check(trace%2 == 0, "CM parity");
    int x = trace/2, y;
    for (y = 1; y*y <= p; ++y)
        if (x*x + D*y*y == p) break;
    check(y*y <= p, "CM norm");
    if (gaussian) {
        check(x%2 && f_mod(x+y, 4) == 1, "Gaussian sign");
    } else {
        check(f_mod(x, 3) == 1, "Eisenstein sign");
    }
    *u = x;
    *v = y;
}

static void finite_rows(void)
{
    for (size_t i = 0; i < LENGTH(curves); ++i) {
        Model a = curves[i].a;
        Inv b = invariants(a);
        for (int p = 5; p < F_LIMIT; ++p) {
            if (!f_prime(p) || b.delta%p == 0) continue;
            FGenerator P, Q;
            int size = f_basis(a, b, p, &P, &Q);
            int count = f_character_count(a, p);
            check(count == size, "independent orders");
            int trace = p+1-size;
            check(trace*trace <= 4*p, "Hasse bound");
            int ss = trace%p == 0, anomalous = trace == 1;
            check(ss == (trace == 0), "supersingular trace");
            check(anomalous == (count == p), "anomalous prime");
            int u, v;
            f_cm(a, b, p, trace, &u, &v);
            emit("finite %s %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
                 curves[i].name, p, size, trace, ss, anomalous, Q.order, P.order,
                 P.original.x, P.original.y, Q.original.x, Q.original.y, u, v);
        }
    }
}
