/* Integer realizations. Bit i of a mask always refers to index i after
   lexicographic sorting. The two incidence maps run in opposite directions. */
enum { GEO_D = 4, GEO_N = 24 };
_Static_assert(UINT_MAX >= 33554431u, "face masks need at least 25 bits");
enum geo_kind { GEO_SIMPLEX, GEO_CUBE, GEO_CROSS, GEO_ICO, GEO_DODECA,
                GEO_PYRAMID, GEO_CELL24, GEO_CYCLIC };
typedef struct {
    const char *name;
    enum geo_kind kind;
    int d, f[GEO_D];
} geo_spec;

typedef struct {
    i128 c[GEO_D + 1];  /* last used entry for a facet is its offset */
    unsigned mask;
} geo_row;

typedef struct {
    const geo_spec *spec;
    geo_row v[GEO_N], a[GEO_N];
    int nv, na;
} geo_poly;

static int geo_compare(const void *lhs, const void *rhs) {
    const geo_row *l = lhs, *r = rhs;
    for (int j = 0; j <= GEO_D; ++j)
        if (l->c[j] != r->c[j]) return l->c[j] < r->c[j] ? -1 : 1;
    return 0;
}

static int geo_weight(unsigned m) {
    int size = 0;
    while (m) {
        ++size;
        m &= m - 1;
    }
    return size;
}

static void geo_vertex(geo_poly *p, int x, int y, int z, int w) {
    CHECK(p->nv < GEO_N);
    p->v[p->nv++] = (geo_row){{x,y,z,w}, 0};
}

static void geo_realize(geo_poly *p) {
    const int d = p->spec->d;
    const enum geo_kind k = p->spec->kind;
    if (k == GEO_SIMPLEX || k == GEO_CROSS) {
        if (k == GEO_SIMPLEX) geo_vertex(p, 0,0,0,0);
        for (int i = 0; i < d; ++i) {
            for (int sign = 1; sign >= (k == GEO_SIMPLEX ? 1 : -1); sign -= 2) {
                geo_vertex(p, 0,0,0,0);
                p->v[p->nv-1].c[i] = sign;
            }
        }
    } else if (k == GEO_CUBE || k == GEO_PYRAMID) {
        int base = k == GEO_CUBE ? d : 2;
        for (int i = 0; i < (1 << base); ++i) {
            geo_vertex(p, 0,0,0,0);
            for (int j = 0; j < base; ++j)
                p->v[p->nv-1].c[j] = (i & (1 << j)) ? 1 : -1;
        }
        if (k == GEO_PYRAMID) geo_vertex(p, 0,0,1,0);
    } else if (k == GEO_CELL24) {
        for (int i = 0; i < 4; ++i) for (int j = i+1; j < 4; ++j)
            for (int x = -1; x <= 1; x += 2) for (int y = -1; y <= 1; y += 2) {
                geo_vertex(p, 0,0,0,0);
                p->v[p->nv-1].c[i] = x;
                p->v[p->nv-1].c[j] = y;
            }
    } else if (k == GEO_CYCLIC) {
        for (int t = 1; t <= p->spec->f[0]; ++t)
            geo_vertex(p, t,t*t,t*t*t,t*t*t*t);
    } else {
        CHECK(k == GEO_ICO || k == GEO_DODECA);
        for (int i = -1; i <= 1; i += 2) for (int j = -1; j <= 1; j += 2) {
            const int x = k == GEO_ICO ? i : 6*i, y = k == GEO_ICO ? 2*j : 3*j;
            geo_vertex(p, x,y,0,0);
            geo_vertex(p, 0,x,y,0);
            geo_vertex(p, y,0,x,0);
            if (k == GEO_DODECA) {
                geo_vertex(p, 4*i,4*j,-4,0);
                geo_vertex(p, 4*i,4*j,4,0);
            }
        }
    }
    CHECK(p->nv == p->spec->f[0]);
    qsort(p->v, p->nv, sizeof(geo_row), geo_compare);
    for (int i = 0; i < p->nv; ++i) {
        if (i) CHECK(geo_compare(p->v+i-1, p->v+i) < 0);
        for (int j = 0; j < d; ++j)
            CHECK(-4096 <= p->v[i].c[j] && p->v[i].c[j] <= 4096);
    }
}

/* Laplace expansion in two-row minors. A four-column determinant
   always uses all columns, so the six complementary pairs are fixed. */
static i128 geo_minor(const i128 a[][GEO_D], int i, int j) {
    return a[0][i] * a[1][j] - a[1][i] * a[0][j];
}

static i128 geo_det(const i128 a[][GEO_D], int n, unsigned cols) {
    if (n == 4) {
        return geo_minor(a,0,1) * geo_minor(a+2,2,3)
             - geo_minor(a,0,2) * geo_minor(a+2,1,3)
             + geo_minor(a,0,3) * geo_minor(a+2,1,2)
             + geo_minor(a,1,2) * geo_minor(a+2,0,3)
             - geo_minor(a,1,3) * geo_minor(a+2,0,2)
             + geo_minor(a,2,3) * geo_minor(a+2,0,1);
    }
    int c[GEO_D] = {0}, k = 0;
    for (int i = 0; i < GEO_D; ++i) if (cols & (1u << i)) c[k++] = i;
    if (n == 1) return a[0][c[0]];
    if (n == 2) return geo_minor(a,c[0],c[1]);
    return a[2][c[0]] * geo_minor(a,c[1],c[2])
         - a[2][c[1]] * geo_minor(a,c[0],c[2])
         + a[2][c[2]] * geo_minor(a,c[0],c[1]);
}

/* A rank test by adjoining rows and looking for a nonzero minor. */
static int geo_dimension(const geo_poly *p, unsigned mask) {
    int d = p->spec->d, first = -1, rank = 0;
    i128 a[GEO_D][GEO_D];
    for (int i = 0; i < p->nv && rank < d; ++i) if (mask & (1u << i)) {
        if (first < 0) {
            first = i;
            continue;
        }
        for (int j = 0; j < d; ++j) a[rank][j] = p->v[i].c[j] - p->v[first].c[j];
        for (unsigned cols = 1; cols < (1u << d); ++cols)
            if (geo_weight(cols) == rank+1 && geo_det(a, rank+1, cols)) {
                ++rank;
                break;
            }
    }
    CHECK(first >= 0);
    return rank;
}

static bool geo_next(int *s, int k, int n) {
    int i = k - 1;
    while (i >= 0 && s[i] == n-k+i) --i;
    if (i < 0) return false;
    ++s[i];
    while (++i < k) s[i] = s[i-1]+1;
    return true;
}

static i128 geo_dot(const i128 *a, const i128 *v, int d) {
    i128 z = 0;
    for (int j = 0; j < d; ++j) z += a[j] * v[j];
    return z;
}

static bool geo_normal(const i128 a[][GEO_D], int d, i128 *u) {
    bool nonzero = false;
    for (int j = 0; j < d; ++j) {
        u[j] = geo_det(a, d-1, ((1u << d)-1) ^ (1u << j)) * (j % 2 ? -1 : 1);
        if (u[j]) nonzero = true;
    }
    return nonzero;
}

static void geo_primitive(geo_row *plane, int d) {
    i128 g = 0;
    for (int j = 0; j <= d; ++j) {
        i128 q = plane->c[j] < 0 ? -plane->c[j] : plane->c[j];
        while (q) {
            i128 r = g % q;
            g = q;
            q = r;
        }
    }
    CHECK(g > 0);
    for (int j = 0; j <= d; ++j) {
        plane->c[j] /= g;
        CHECK(-10000 <= plane->c[j] && plane->c[j] <= 10000);
    }
}

/* V to H. Every supporting hyperplane of facet dimension is spanned
   by some affinely independent d-tuple. */
static void geo_facets(geo_poly *p) {
    const int d = p->spec->d;
    int s[GEO_D] = {0,1,2,3};
    do {
        i128 a[GEO_D][GEO_D];
        geo_row plane = {0};
        i128 *c = plane.c;
        for (int i = 0; i < d-1; ++i) for (int j = 0; j < d; ++j)
            a[i][j] = p->v[s[i+1]].c[j] - p->v[s[0]].c[j];
        if (!geo_normal(a, d, c)) continue;
        c[d] = geo_dot(c, p->v[s[0]].c, d);
        bool pos = false, neg = false;
        for (int i = 0; i < p->nv && !(pos && neg); ++i) {
            i128 delta = geo_dot(c, p->v[i].c, d) - c[d];
            pos |= delta > 0;
            neg |= delta < 0;
            if (!delta) plane.mask |= 1u << i;
        }
        if (pos && neg) continue;
        CHECK(pos || neg);
        if (pos) for (int j = 0; j <= d; ++j) c[j] = -c[j];
        geo_primitive(&plane, d);
        int idx = 0;
        while (idx < p->na && p->a[idx].mask != plane.mask) ++idx;
        if (idx == p->na) {
            CHECK(p->na < GEO_N);
            p->a[p->na++] = plane;
        } else CHECK(!geo_compare(&plane, &p->a[idx]));
    } while (geo_next(s, d, p->nv));

    CHECK(p->na == p->spec->f[d-1]);
    qsort(p->a, p->na, sizeof(geo_row), geo_compare);
    for (int j = 0; j < p->na; ++j) {
        const geo_row *facet = &p->a[j];
        CHECK(geo_dimension(p, facet->mask) == d-1);
        for (int i = 0; i < p->nv; ++i) {
            i128 slack = facet->c[d] - geo_dot(facet->c, p->v[i].c, d);
            CHECK(slack >= 0 && (slack == 0) == !!(facet->mask & (1u << i)));
            if (!slack) p->v[i].mask |= 1u << j;
        }
    }
}

/* H to V. A feasible nonsingular active basis certifies tight rank d.
   Keep a positive common denominator until the comparison with V. */
static void geo_vertices(const geo_poly *p) {
    const int d = p->spec->d;
    const unsigned cols = (1u << d)-1;
    unsigned recovered = 0;
    int s[GEO_D] = {0,1,2,3};
    i128 a[GEO_D][GEO_D];
    do {
        for (int i = 0; i < d; ++i) for (int j = 0; j < d; ++j)
            a[i][j] = p->a[s[i]].c[j];
        i128 x[GEO_D], den = geo_det(a, d, cols);
        if (!den) continue;
        for (int j = 0; j < d; ++j) {
            for (int i = 0; i < d; ++i) a[i][j] = p->a[s[i]].c[d];
            x[j] = geo_det(a, d, cols) * (den < 0 ? -1 : 1);
            for (int i = 0; i < d; ++i) a[i][j] = p->a[s[i]].c[j];
        }
        if (den < 0) den = -den;
        unsigned active = 0;
        bool feasible = true;
        for (int i = 0; i < p->na; ++i) {
            i128 slack = den * p->a[i].c[d] - geo_dot(p->a[i].c, x, d);
            if (slack < 0) {
                feasible = false;
                break;
            }
            if (!slack) active |= 1u << i;
        }
        if (!feasible) continue;
        for (int j = 0; j < d; ++j) CHECK(active & (1u << s[j]));
        int k = 0;
        while (k < p->nv && p->v[k].mask != active) ++k;
        CHECK(k < p->nv);
        for (int j = 0; j < d; ++j) CHECK(den * p->v[k].c[j] == x[j]);
        recovered |= 1u << k;
    } while (geo_next(s, d, p->na));
    CHECK(recovered == (1u << p->nv)-1);

    /* A has full column rank, so its recession cone is pointed. Any
       nonzero cone would have a ray tight on d-1 independent rows. */
    for (int j = 0; j < d-1; ++j) s[j] = j;
    do {
        i128 u[GEO_D];
        for (int i = 0; i < d-1; ++i) for (int j = 0; j < d; ++j)
            a[i][j] = p->a[s[i]].c[j];
        if (!geo_normal(a, d, u)) continue;
        bool pos = false, neg = false;
        for (int i = 0; i < p->na; ++i) {
            i128 delta = geo_dot(p->a[i].c, u, d);
            pos |= delta > 0;
            neg |= delta < 0;
        }
        CHECK(pos && neg);
    } while (geo_next(s, d-1, p->na));
}

/* Homogeneous vertex rank d-1 is affine dimension d-2. The two
   containing facets must have independent normals. */
static void geo_ridge(const geo_poly *p, unsigned m) {
    int d = p->spec->d;
    const i128 *a = NULL, *b = NULL;
    for (int j = 0; j < p->na; ++j) if ((p->a[j].mask & m) == m) {
        CHECK(!b);
        if (!a) a = p->a[j].c;
        else b = p->a[j].c;
    }
    CHECK(a && b);
    bool independent = false;
    for (int i = 0; i < d; ++i) for (int j = i+1; j < d; ++j)
        independent |= a[i]*b[j] != a[j]*b[i];
    CHECK(independent);
}

static void geo_cyclic(const geo_poly *p, const i128 *f, const i128 *edges) {
    const int n = p->nv;
    CHECK(f[1] == n*(n-1)/2 && f[3] == n*(n-3)/2);
    /* Gale evenness: all omitted indices see the same parity of the
       number of selected indices to their left. Test both directions. */
    for (unsigned m = 1; m < (1u << n); ++m) if (geo_weight(m) == 4) {
        int parity = 0, first = -1;
        bool even = true, facet = false;
        for (int i = 0; i < n; ++i) {
            if (m & (1u << i)) parity ^= 1;
            else if (first < 0) first = parity;
            else if (parity != first) even = false;
        }
        for (int j = 0; j < p->na; ++j) facet |= m == p->a[j].mask;
        CHECK(even == facet);
    }
    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
        unsigned pair = (1u << i) | (1u << j);
        bool found = false;
        for (int k = 0; k < f[1]; ++k) found |= edges[k] == pair;
        CHECK(found);
    }
}

static int geo_mask_compare(const void *lhs, const void *rhs) {
    unsigned l = *(const unsigned *)lhs, r = *(const unsigned *)rhs;
    return (l > r) - (l < r);
}

static void geo_emit(const geo_poly *p, const char *tag, int index,
                     int n, const i128 *data) {
    char key[64];
    int len = index < 0
        ? snprintf(key, sizeof key, "geo.%s.%s", p->spec->name, tag)
        : snprintf(key, sizeof key, "geo.%s.%s.%d", p->spec->name, tag, index);
    CHECK(len > 0 && (size_t)len < sizeof key);
    record(key, n, data);
}

#include "regular.h"

static void geo_faces(const geo_poly *p) {
    const int d = p->spec->d;
    const unsigned full = (1u << p->nv)-1;
    CHECK(geo_dimension(p, full) == d);
    /* All faces are intersections of facets. Close under meeting one
       more facet, omitting the empty face. */
    unsigned faces[256] = {full};
    int count = 1;
    for (int i = 0; i < count; ++i) for (int j = 0; j < p->na; ++j) {
        unsigned mask = faces[i] & p->a[j].mask;
        if (!mask) continue;
        int k = 0;
        while (k < count && faces[k] != mask) ++k;
        if (k == count) {
            CHECK(count < 256);
            faces[count++] = mask;
        }
    }
    CHECK(count > 1);
    qsort(faces+1, count-1, sizeof(unsigned), geo_mask_compare);
    i128 f[GEO_D] = {0}, groups[GEO_D][128];
    bool simplicial = true;
    for (int i = 1; i < count; ++i) {
        int k = geo_dimension(p, faces[i]);
        CHECK(k >= 0 && k < d && f[k] < 128);
        groups[k][(int)f[k]] = faces[i];
        ++f[k];
        if (k == d-2) geo_ridge(p, faces[i]);
        if (k == d-1 && geo_weight(faces[i]) != d) simplicial = false;
    }
    i128 euler = 0;
    for (int k = 0; k < d; ++k) {
        CHECK(f[k] == p->spec->f[k]);
        euler += k % 2 ? -f[k] : f[k];
    }
    CHECK(euler == (d % 2 ? 2 : 0));
    if (p->spec->kind == GEO_CYCLIC) geo_cyclic(p, f, groups[1]);

    /* Horner evaluation in (x-1), keeping coefficients in descending
       order. Slot zero is a flag, not a coefficient. */
    i128 h[GEO_D+2] = {simplicial, 1};
    for (int k = 0; k < d; ++k) {
        for (int j = k+1; j > 0; --j) h[j+1] -= h[j];
        h[k+2] += f[k];
    }
    if (simplicial) {
        for (int k = 0; k <= d; ++k) CHECK(h[k+1] == h[d-k+1]);
    }
    if (p->spec->kind == GEO_PYRAMID) CHECK(!simplicial && h[2] != h[3]);

    geo_emit(p, "f", -1, d, f);
    geo_emit(p, "h", -1, d+2, h);
    for (int side = 0; side <= 1; ++side) {
        const geo_row *rows = side ? p->a : p->v;
        for (int i = 0; i < (side ? p->na : p->nv); ++i) {
            i128 data[GEO_D+2];
            for (int j = 0; j < d+side; ++j) data[j] = rows[i].c[j];
            data[d+side] = rows[i].mask;
            geo_emit(p, side ? "a" : "v", i, d+side+1, data);
        }
    }
    for (int k = 0; k < d; ++k) geo_emit(p, "faces", k, (int)f[k], groups[k]);
    if (d == 3 && p->spec->kind != GEO_PYRAMID) geo_regular(p, groups[1]);
}

static void certify_geometry(void) {
    static const geo_spec cases[] = {
        {"triangle",    GEO_SIMPLEX, 2, {3,3}},
        {"square",      GEO_CUBE,    2, {4,4}},
        {"tetrahedron", GEO_SIMPLEX, 3, {4,6,4}},
        {"cube",        GEO_CUBE,    3, {8,12,6}},
        {"octahedron",  GEO_CROSS,   3, {6,12,8}},
        {"icosahedron", GEO_ICO,     3, {12,30,20}},
        {"dodecahedron",GEO_DODECA,  3, {20,30,12}},
        {"pyramid",     GEO_PYRAMID, 3, {5,8,5}},
        {"simplex4",    GEO_SIMPLEX, 4, {5,10,10,5}},
        {"cube4",       GEO_CUBE,    4, {16,32,24,8}},
        {"cross4",      GEO_CROSS,   4, {8,24,32,16}},
        {"cell24",      GEO_CELL24,  4, {24,96,96,24}},
        {"cyclic6",     GEO_CYCLIC,  4, {6,15,18,9}},
        {"cyclic7",     GEO_CYCLIC,  4, {7,21,28,14}},
        {"cyclic8",     GEO_CYCLIC,  4, {8,28,40,20}},
    };
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) {
        geo_poly p = {.spec = cases+i};
        geo_realize(&p);
        geo_facets(&p);
        geo_vertices(&p);
        geo_faces(&p);
    }
}
