/* Local reduction on the fixed catalogue. All modular roots in this
   implementation are found by enumeration, including in characteristics 2,3. */
typedef struct {
    const char *symbol;
    const char *splitting;
    int cp, m;
} T_Fiber;

static Model t_shift(Model a, i64 r, i64 s, i64 t)
{
    /* Translate x, then y, then shear in the new coordinates. */
    a.a6 += r*a.a4 + r*r*a.a2 + r*r*r;
    a.a4 += 2*r*a.a2 + 3*r*r;
    a.a2 += 3*r;
    a.a3 += r*a.a1;

    a.a6 -= t*(a.a3+t);
    a.a4 -= t*a.a1;
    a.a3 += 2*t;

    a.a4 -= s*a.a3;
    a.a2 -= s*(a.a1+s);
    a.a1 += 2*s;
    return a;
}

static Model t_center(Model a, int p)
{
    for (i64 x = 0; x < p; ++x) {
        /* Solve F_y=0 for y when 2 is invertible. */
        i64 y0 = (p/2)*(a.a1*x+a.a3) % p;
        if (p == 2) y0 = 0;
        for (i64 y = y0; y <= y0+(p == 2); ++y) {
            if ((3*x*x+2*a.a2*x+a.a4-a.a1*y) % p) continue;
            Model b = t_shift(a, x, 0, y);
            if (!(b.a3 % p) && !(b.a4 % p) && !(b.a6 % p))
                return b;
        }
    }
    check(0, "singular point absent");
    return a;
}

/* For the relevant quadratics over F_p, exactly one root means it
   occurs with multiplicity two. This also works for inseparable cases. */
static int t_roots(int p, i64 A, i64 B, i64 C, i64 *root)
{
    int count = 0;
    check(A % p != 0, "quadratic degree");
    for (i64 i = 0; i < p; ++i) {
        if ((A*i*i + B*i + C) % p == 0) {
            *root = i;
            ++count;
        }
    }
    return count;
}

static const char *t_split(int roots)
{
    check(roots == 0 || roots == 2, "quadratic multiplicity");
    return roots == 2 ? "split" : "nonsplit";
}

static T_Fiber t_double(Model a, int p, int v, char *symbol)
{
    /* A cycle tests two charts of the resolution, one in y, one in x. */
    i64 q = (i64)p*p, r = 0;
    for (int n = 1; n+6 <= v; n += 2) {
        int ny = t_roots(p, 1, a.a3/q, -a.a6/q/q, &r);
        if (ny != 1) {
            snprintf(symbol, 24, "I%d*", n);
            return (T_Fiber){symbol, t_split(ny), 2+ny, n+5};
        }
        a = t_shift(a, 0, 0, q*r);
        int nx = t_roots(p, a.a2/p, a.a4/q/p, a.a6/q/q/p, &r);
        if (nx != 1) {
            snprintf(symbol, 24, "I%d*", n+1);
            return (T_Fiber){symbol, t_split(nx), 2+nx, n+6};
        }
        a = t_shift(a, q*r, 0, 0);
        q *= p;
    }
    check(0, "starred multiplicative discriminant bound");
    return (T_Fiber){0};
}

static T_Fiber t_classify(Model model, int p, int *v, char *symbol)
{
    if (!*v) return (T_Fiber){"I0", "-", 1, 1};
    Model a = t_center(model, p);
    i64 slope = 0, lift = 0;
    int roots = t_roots(p, 1, a.a1, -a.a2, &slope);
    if (roots != 1) {
        snprintf(symbol, 24, "I%d", *v);
        int cp = roots == 2 ? *v : 2 - (*v & 1);
        return (T_Fiber){symbol, t_split(roots), cp, *v};
    }

    i64 p2 = (i64)p*p, p3 = p2*p, p4 = p3*p;
    if (a.a6 % p2) return (T_Fiber){"II", "-", 1, 1};
    if (invariants(a).b8 % p3) return (T_Fiber){"III", "-", 2, 2};
    roots = t_roots(p, 1, a.a3/p, -a.a6/p2, &lift);
    if (roots != 1) return (T_Fiber){"IV", t_split(roots), 1+roots, 3};

    a = t_shift(a, 0, slope, p*lift);
    check(a.a1%p == 0 && a.a2%p == 0 && a.a3%p2 == 0 &&
          a.a4%p2 == 0 && a.a6%p3 == 0, "cubic normalization");
    /* Translating x by p*i maps a root i to the origin of the cubic.
       The translated linear and quadratic terms detect its multiplicity. */
    int count = 0;
    Model b = {0};
    for (i64 i = 0; i < p; ++i) {
        Model candidate = t_shift(a, p*i, 0, 0);
        if (candidate.a6 % p4) continue;
        if (candidate.a4 % p3) {
            ++count;
            continue;
        }
        if (candidate.a2 % p2)
            return t_double(candidate, p, *v, symbol);
        b = candidate;
        count = -1;
        break;
    }

    if (count >= 0) {
        const char *description[] = {"roots0", "roots1", NULL, "roots3"};
        check(count == 0 || count == 1 || count == 3, "cubic roots");
        return (T_Fiber){"I0*", description[count], count+1, 5};
    }
    int dual = t_roots(p, 1, b.a3/p2, -b.a6/p4, &lift);
    if (dual != 1) return (T_Fiber){"IV*", t_split(dual), dual+1, 7};
    b = t_shift(b, 0, 0, p2*lift);
    if (b.a4 % p4) return (T_Fiber){"III*", "-", 2, 8};
    if (b.a6 % (p3*p3)) return (T_Fiber){"II*", "-", 1, 9};

    check(*v >= 12 && b.a1%p == 0 && b.a2%p2 == 0 && b.a3%p3 == 0,
          "nonintegral scale");
    Model small = {b.a1/p, b.a2/p2, b.a3/p3, b.a4/p4, b.a6/(p3*p3)};
    i128 p6 = p3*p3;
    check(invariants(small).delta * p6*p6 == invariants(model).delta,
          "scale discriminant");
    *v -= 12;
    return t_classify(small, p, v, symbol);
}

static int t_row(const char *name, Model a, int p, int minimal)
{
    i128 d = invariants(a).delta;
    check(d != 0, "singular model");
    int v = 0;
    while (d % p == 0) {
        ++v;
        d /= p;
    }
    int initial = v;
    char symbol[24];
    T_Fiber fiber = t_classify(a, p, &v, symbol);
    int f = v + 1 - fiber.m;
    check(f >= 0 && (!minimal || v == initial), "conductor or minimality");
    emit("tate %s %d %lld %lld %lld %lld %lld %s %s %d %d %d %d %d\n",
         name, p, (long long)a.a1, (long long)a.a2, (long long)a.a3,
         (long long)a.a4, (long long)a.a6, fiber.symbol, fiber.splitting,
         initial, v, fiber.cp, fiber.m, f);
    return f;
}

static void tate_rows(void)
{
    for (size_t i = 0; i < LENGTH(curves); ++i) {
        Model a = curves[i].a;
        const char *name = curves[i].name;
        i128 d = invariants(a).delta;
        if (d < 0) d = -d;
        check(d > 0, "singular catalogue model");
        i64 conductor = 1;
        for (int p = 2; d > 1; ++p) {
            if (d % p) continue;
            while (!(d % p)) d /= p;
            int f = t_row(name, a, p, 1);
            for (int j = 0; j < f; ++j) conductor *= p;
        }
        int expected = 0;
        for (size_t j = 0; name[j] >= '0' && name[j] <= '9'; ++j)
            expected = 10*expected + name[j]-'0';
        check(conductor == expected, "catalogue conductor");
    }
    /* The first two CM equations already appear under their curve names. */
    for (size_t i=2; i<LENGTH(cm_models); ++i) {
        Model a={0,0,0,cm_models[i].a,cm_models[i].b};
        char name[24];
        snprintf(name,sizeof(name),"cm-%d",cm_models[i].d);
        i128 rest=magnitude(invariants(a).delta);
        for (int p=2; rest>1; ++p) {
            if (rest%p) continue;
            do { rest/=p; } while (rest%p==0);
            t_row(name,a,p,1);
        }
    }
    static const struct { const char *name; Model a; } examples[] = {
        {"smooth",   {0, 0, 0, -1, 0}},
        {"node-a",   {0, 1, 0, 0, 25}},
        {"node-b",   {0, 2, 0, 0, 25}},
        {"cusp",     {0, 0, 0, 0, 5}},
        {"tangent",  {0, 0, 0, 5, 0}},
        {"triple-a", {0, 0, 0, 0, 25}},
        {"triple-b", {0, 0, 0, 0, 50}},
        {"cubic-a",  {0, 0, 0, 25, 125}},
        {"cubic-b",  {0, 0, 0, -50, 0}},
        {"cubic-c",  {0, 0, 0, -25, 0}},
        {"fork-a",   {0, 20, 0, 125, 875}},
        {"fork-b",   {0, 5, 0, 0, 6250}},
        {"fork-c",   {0, 5, 0, 0, 31250}},
        {"fork-d",   {0, 5, 0, 0, 78125}},
        {"dual-a",   {0, 0, 0, 0, 625}},
        {"dual-b",   {0, 0, 0, 0, 1250}},
        {"dual-c",   {0, 0, 0, 125, 0}},
        {"dual-d",   {0, 0, 0, 0, 3125}},
        {"scaled",   {6, -3, 8, -637, -1258}}
    };
    for (size_t i = 0; i < LENGTH(examples); ++i)
        t_row(examples[i].name, examples[i].a, 5, 0);
}
