/* A second realization of each Platonic type, over Z[phi]. A value is
   a + b phi with phi^2 = 1 + phi, using the positive root. */
typedef struct { i128 a, b; } geo_phi;

static bool geo_nonnegative(geo_phi z) {
    /* Twice the value is r + b sqrt(5). Square only across unlike signs. */
    i128 r = 2*z.a + z.b;
    if (r >= 0) return z.b >= 0 || r*r >= 5*z.b*z.b;
    return z.b > 0 && r*r <= 5*z.b*z.b;
}

static geo_phi geo_coord(const geo_poly *p, int i, int j) {
    i128 x = p->v[i].c[j];
    i128 s = x < 0 ? -1 : 1;
    if (p->spec->kind == GEO_SIMPLEX) {
        int u = i & 2 ? 1 : -1, v = i & 1 ? 1 : -1;
        return (geo_phi){j == 0 ? u : j == 1 ? v : u*v, 0};
    }
    if (s*x == 2 || s*x == 6) return (geo_phi){0, s};
    if (s*x == 3) return (geo_phi){-s, s};
    if (s*x == 4) return (geo_phi){s, 0};
    CHECK(s*x <= 1);
    return (geo_phi){x, 0};
}

static geo_phi geo_inner(const geo_poly *p, int i, const geo_poly *q, int j) {
    geo_phi z = {0,0};
    for (int k = 0; k < 3; ++k) {
        geo_phi x = geo_coord(p, i, k), y = geo_coord(q, j, k);
        z.a += x.a*y.a + x.b*y.b;
        z.b += x.a*y.b + x.b*y.a + x.b*y.b;
    }
    return z;
}

static void geo_regular(const geo_poly *p, const i128 *edges) {
    const enum geo_kind k = p->spec->kind;
    geo_phi radius = {3,0}, length = {4,0};
    geo_spec dual = {"dual", GEO_SIMPLEX, 3, {p->na}};
    switch (k) {
        case GEO_SIMPLEX: length.a = 8; break;
        case GEO_CUBE: dual.kind = GEO_CROSS; break;
        case GEO_CROSS: dual.kind = GEO_CUBE; radius.a = 1; length.a = 2; break;
        case GEO_ICO: dual.kind = GEO_DODECA; radius = (geo_phi){2,1}; break;
        case GEO_DODECA: dual.kind = GEO_ICO; length = (geo_phi){8,-4}; break;
        default: CHECK(false);
    }
    for (int i = 0; i < p->nv; ++i) {
        geo_phi r = geo_inner(p, i, p, i);
        CHECK(r.a == radius.a && r.b == radius.b);
        for (int j = i+1; j < p->nv; ++j) {
            geo_phi dot = geo_inner(p, i, p, j);
            geo_phi gap = {2*(r.a-dot.a) - length.a, 2*(r.b-dot.b) - length.b};
            unsigned pair = (1u << i) | (1u << j);
            bool edge = false;
            for (int e = 0; e < p->spec->f[1]; ++e) edge |= edges[e] == pair;
            CHECK(geo_nonnegative(gap) && edge == (!gap.a && !gap.b));
        }
    }

    /* Each dual vertex supplies a supporting inequality. The simplex
       uses the negative vertex opposite the facet as its normal. */
    geo_poly q = {.spec = &dual};
    geo_realize(&q);
    unsigned matched = 0;
    int sign = k == GEO_SIMPLEX ? -1 : 1;
    for (int j = 0; j < q.nv; ++j) {
        unsigned mask = 0;
        for (int i = 0; i < p->nv; ++i) {
            geo_phi dot = geo_inner(p, i, &q, j);
            geo_phi gap = {1 - sign*dot.a, (k == GEO_ICO || k == GEO_DODECA) - sign*dot.b};
            CHECK(geo_nonnegative(gap));
            if (!gap.a && !gap.b) mask |= 1u << i;
        }
        int f = 0;
        while (f < p->na && p->a[f].mask != mask) ++f;
        CHECK(f < p->na);
        matched |= 1u << f;
    }
    CHECK(matched == (1u << p->na)-1);
    geo_emit(p, "regular", -1, 4, (i128[]){radius.a, radius.b, length.a, length.b});
}
