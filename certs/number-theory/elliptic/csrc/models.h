/* Long integral equations. The discriminant here comes from c4 and c6. */
typedef struct { i64 a1, a2, a3, a4, a6; } Model;
typedef struct { i128 b2, b4, b6, b8, c4, c6, delta; } Inv;
static const struct { const char *name; Model a; } curves[] = {
    {"11a1",   {0,-1,1,-10,-20}},
    {"32a1",   {0,0,0,4,0}},
    {"32a2",   {0,0,0,-1,0}},
    {"27a1",   {0,0,1,0,-7}},
    {"36a1",   {0,0,0,0,1}},
    {"37a1",   {0,0,1,-1,0}},
    {"389a1",  {0,1,1,-2,0}},
    {"5077a1", {0,0,1,-7,6}}
};

static Inv invariants(Model a)
{
    i128 u = a.a1, v = a.a3;
    i128 h = u*u + 4*a.a2, k = v*u + 2*a.a4, m = v*v + 4*(i128)a.a6;
    i128 b8 = (h*m - k*k)/4;
    check(4*b8 == h*m - k*k, "non-integral b8");
    i128 s = h*h - 24*k;
    i128 t = (36*k - h*h)*h - 216*m;
    i128 disc = (s*s*s - t*t)/1728;
    check(disc && disc*1728 == s*s*s - t*t, "discriminant");
    check(disc == h*(9*k*m - h*b8) - 8*k*k*k - 27*m*m, "b invariant identity");
    return (Inv){h, k, m, b8, s, t, disc};
}

static i128 magnitude(i128 a) { return a < 0 ? -a : a; }

static i128 common(i128 a, i128 b)
{
    while (b) {
        i128 r = a % b;
        a = b;
        b = r;
    }
    return magnitude(a);
}

static void models_rows(void)
{
    for (size_t i=0; i<LENGTH(curves); ++i) {
        Model a = curves[i].a;
        Inv w = invariants(a);
        i128 n = w.c4*w.c4*w.c4;
        i128 g = common(n,w.delta) * (w.delta < 0 ? -1 : 1);
        i128 data[] = {a.a1,a.a2,a.a3,a.a4,a.a6,w.b2,w.b4,w.b6,w.b8,w.c4,w.c6,
                       w.delta,n/g,w.delta/g};
        emit("model %s",curves[i].name);
        for (size_t j=0; j<LENGTH(data); ++j) {
            check(magnitude(data[j]) <= INT64_MAX, "model range");
            emit(" %" PRId64, (i64)data[j]);
        }
        emit("\n");
    }
}
