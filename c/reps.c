#include "check.h"

/* Dynkin coordinates throughout. Entry zero in each family is the tensor unit. */
enum { NSPEC = 6, MAX_WEIGHTS = 3875 };
typedef struct {
    int dim, label[R];
    bool table;
} Spec;
typedef struct {
    const char *name;
    Spec spec[NSPEC];
} Family;
static const Family families[] = {
    {"A4", {{1,{0},false}, {5,{1},true}, {24,{1,0,0,1},true}}},
    {"B3", {{1,{0},false}, {7,{1},true}, {21,{0,1},true}}},
    {"C3", {{1,{0},false}, {6,{1},true}, {21,{2},true}}},
    {"D4", {{1,{0},false}, {8,{1},true}, {28,{0,1},true}}},
    {"G2", {{1,{0},false}, {7,{1},true}, {14,{0,1},true},
            {27,{2},true}, {64,{1,1},true}, {77,{0,2},false}}},
    {"F4", {{1,{0},false}, {26,{0,0,0,1},true}, {52,{1},true},
            {273,{0,0,1},false}, {324,{0,0,0,2},false}, {1274,{0,1},false}}},
    {"E6", {{1,{0},false}, {27,{1},true}, {27,{0,0,0,0,0,1},false},
            {78,{0,1},true}, {351,{0,0,1},false}, {650,{1,0,0,0,0,1},false}}},
    {"E7", {{1,{0},false}, {56,{0,0,0,0,0,0,1},true}, {133,{1},true},
            {912,{0,1},false}, {1463,{0,0,0,0,0,0,2},false}, {1539,{0,0,0,0,0,1},false}}},
    {"E8", {{1,{0},false}, {248,{0,0,0,0,0,0,0,1},true}, {3875,{1},true},
            {27000,{0,0,0,0,0,0,0,2},false}, {30380,{0,0,0,0,0,0,1},false},
            {147250,{0,1},false}}}
};

typedef struct {
    int label[R], weighted[R];  /* A alpha and D alpha */
    Z norm, rho;
} Root;

static void to_labels(const System *s, const int *x, int *out) {
    for (int i = 0; i < s->n; ++i) {
        Z sum = 0;
        for (int j = 0; j < s->n; ++j) sum = add(sum, mul(s->a[i][j], x[j]));
        out[i] = narrow(sum);
    }
}

static Z dot_root(const System *s, const int *v, const Root *a) {
    Z sum = 0;
    for (int i = 0; i < s->n; ++i) sum = add(sum, mul(v[i], a->weighted[i]));
    return sum;
}

static void prepare_roots(const System *s, Root *roots) {
    int count = 0;
    for (int i = 0; i < s->nr; ++i) {
        const int *x = s->roots[i];
        int j = 0;
        while (j < s->n && x[j] == 0) ++j;
        check(j < s->n, "zero root");
        if (x[j] < 0) continue;
        check(count < NROOT / 2, "too many positive roots");
        Root *a = &roots[count++];
        to_labels(s, x, a->label);
        a->rho = 0;
        for (j = 0; j < s->n; ++j) {
            a->weighted[j] = narrow(mul(x[j], s->d[j]));
            a->rho = add(a->rho, a->weighted[j]);
        }
        a->norm = dot_root(s, a->label, a);
        check(a->rho > 0 && a->norm > 0, "positive root metric");
    }
    check(count * 2 == s->nr, "positive roots");
}

static Z gcd(Z x, Z y) {
    while (y) {
        Z r = x % y;
        x = y;
        y = r;
    }
    return x;
}

/* Coroot normalizers cancel in each factor. Reduce after each multiplication
   so the unreduced product of 120 heights need never fit a machine integer. */
static Z dimension(const System *s, const Root *roots, const int *v) {
    Z num = 1, den = 1;
    for (int i = 0; i < s->nr / 2; ++i) {
        Z rho = roots[i].rho;
        num = mul(num, add(rho, dot_root(s, v, &roots[i])));
        den = mul(den, rho);
        Z g = gcd(num, den);
        num /= g;
        den /= g;
    }
    check(den == 1 && num > 0, "nonintegral dimension");
    return num;
}

/* Scale all inner products on weights by det(A), retaining integral values.
   Long roots have squared length 2 max(d_i) before this scaling. */
typedef struct {
    Z simple[R], norm, casimir;
} Metric;

static Metric metric(const System *s, const int *v) {
    Metric out = {0};
    for (int i = 0; i < s->n; ++i) {
        for (int j = 0; j < s->n; ++j)
            out.simple[i] = add(out.simple[i], mul(s->adj[i][j], v[j]));
        Z w = mul(out.simple[i], s->d[i]);
        out.norm = add(out.norm, mul(w, v[i]));
        out.casimir = add(out.casimir, mul(w, add(v[i], 2)));
    }
    return out;
}

typedef struct {
    int v[R], m;
} Weight;
typedef struct {
    int count;
    Weight rows[MAX_WEIGHTS];
} Table;

static int compare(const System *s, const int *x, const int *y) {
    for (int i = 0; i < s->n; ++i) {
        if (x[i] < y[i]) return -1;
        if (x[i] > y[i]) return 1;
    }
    return 0;
}

static int multiplicity(const System *s, const Table *t, const int *v) {
    int lo = 0, hi = t->count;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        int cmp = compare(s, t->rows[mid].v, v);
        if (!cmp) return t->rows[mid].m;
        if (cmp < 0) lo = mid + 1;
        else hi = mid;
    }
    return 0;
}

/* Shift v down by k alpha_i, in place if needed. */
static void lower(const System *s, const int *v, int i, int k, int *out) {
    for (int j = 0; j < s->n; ++j) out[j] = narrow(sub(v[j], mul(k, s->a[j][i])));
}

static bool strings(const System *s, const Table *t, const Weight *w, bool highest) {
    bool dominant = true, has_parent = false;
    int tmp[R];
    for (int i = 0; i < s->n; ++i) {
        int label = w->v[i];
        lower(s, w->v, i, label, tmp);
        check(multiplicity(s, t, tmp) == w->m, "Weyl multiplicity");
        if (label < 0) dominant = false;
        for (int k = 1; k < label; ++k) {
            lower(s, w->v, i, k, tmp);
            check(multiplicity(s, t, tmp) > 0, "simple string gap");
        }
        lower(s, w->v, i, -1, tmp);
        if (multiplicity(s, t, tmp)) has_parent = true;
    }
    /* A non-dominant weight already has a higher simple reflection.
       A dominant weight below the top must admit a simple raising step. */
    check(highest || !dominant || has_parent, "isolated dominant weight");
    return dominant;
}

static void freudenthal(const System *s, const Root *roots, const Table *t,
                        const Weight *w, Z room, Z gap) {
    check(gap > 0, "nonpositive Freudenthal denominator");
    Z sum = 0;
    for (int i = 0; i < s->nr / 2; ++i) {
        const Root *a = &roots[i];
        Z inner = dot_root(s, w->v, a);
        /* Include every k with ||mu+k alpha||^2 <= ||lambda||^2.
           The quadratic sublevel interval contains zero. */
        for (Z k = 1; ; k = add(k, 1)) {
            Z shifted = add(inner, mul(k, a->norm));
            if (mul(s->det, mul(k, add(inner, shifted))) > room) break;
            int tmp[R];
            for (int j = 0; j < s->n; ++j)
                tmp[j] = narrow(add(w->v[j], mul(k, a->label[j])));
            sum = add(sum, mul(shifted, multiplicity(s, t, tmp)));
        }
    }
    Z rhs = mul(mul(2, s->det), sum);
    check(rhs > 0 && rhs % gap == 0 && rhs / gap == w->m, "Freudenthal recurrence");
}

static void verify_table(const System *s, const Root *roots, const Spec *rep,
                         int index, Table *t) {
    token("TABLE");
    want(index);
    check(rep->dim <= MAX_WEIGHTS, "table capacity");
    t->count = take(1, rep->dim);
    endline();
    Z total = 0;
    for (int i = 0; i < t->count; ++i) {
        token("WEIGHT");
        Weight *w = &t->rows[i];
        for (int j = 0; j < s->n; ++j) w->v[j] = take(-8, 8);
        w->m = take(1, rep->dim);
        endline();
        if (i) check(compare(s, t->rows[i-1].v, w->v) < 0, "weight order");
        total = add(total, w->m);
    }
    check(total == rep->dim, "weight sum");
    check(multiplicity(s, t, rep->label) == 1, "highest multiplicity");
    Metric top = metric(s, rep->label);
    int dominant_count = 0, outer = 0;
    for (int i = 0; i < t->count; ++i) {
        const Weight *w = &t->rows[i];
        Metric u = metric(s, w->v);
        for (int j = 0; j < s->n; ++j) {
            Z depth = sub(top.simple[j], u.simple[j]);
            check(depth >= 0 && depth % s->det == 0, "root cone");
        }
        bool highest = !compare(s, w->v, rep->label);
        if (strings(s, t, w, highest)) ++dominant_count;
        Z room = sub(top.norm, u.norm);
        check(room >= 0, "weight norm");
        if (!room) {
            check(w->m == 1, "extremal multiplicity");
            ++outer;
        }
        if (!highest) freudenthal(s, roots, t, w, room, sub(top.casimir, u.casimir));
    }

    bool special = !strcmp(s->name, "E8") && rep->dim == 3875;
    if (special || rep->dim == s->nr + s->n) {
        int v[R] = {0};
        check(multiplicity(s, t, v) == (special ? 35 : s->n), "zero weight");
        for (int i = 0; i < s->nr; ++i) {
            to_labels(s, s->roots[i], v);
            check(multiplicity(s, t, v) == (special ? 7 : 1), "root weight");
        }
        /* Weyl closure and a unique dominant element per orbit identify
           the three strata as zero, the roots, and the highest orbit. */
        if (special)
            check(dominant_count == 3 && outer == 2160 && t->count == 2401,
                  "E8 orbit sizes");
    }
}

/* For an alternating sum use the open chamber and drop singular terms.
   For ordinary weight multiplicities retain the walls. */
static int chamber(const System *s, int *v, bool open) {
    int sign = 1;
    for (int step = 0; ; ++step) {
        int i = 0;
        while (i < s->n && v[i] >= (open ? 1 : 0)) ++i;
        if (i == s->n) break;
        if (!v[i]) return 0;
        check(step < s->nr / 2, "Weyl fold length");
        lower(s, v, i, v[i], v);
        sign = -sign;
    }
    return sign;
}

enum { TERMS = 5 };

/* The first five E8 labels include the unit. The sixth, omega_2, has
   squared length eight but is absent from the tensor product. */
static int e8_index(const System *s, const Spec *reps, const int *v) {
    for (int i = 0; i < TERMS; ++i)
        if (!compare(s, reps[i].label, v)) return i;
    return TERMS;
}

static void e8_dominant(const System *s, const Root *roots, const Spec *reps,
                        const Table *first) {
    Z product[TERMS] = {0};
    for (int a = 0; a < first->count; ++a) {
        for (int b = 0; b < first->count; ++b) {
            const Weight *u = &first->rows[a], *w = &first->rows[b];
            int v[R], i = 0;
            for (; i < s->n; ++i) {
                v[i] = narrow(add(u->v[i], w->v[i]));
                if (v[i] < 0) break;
            }
            if (i != s->n) continue;
            int p = e8_index(s, reps, v);
            check(p < TERMS, "unexpected dominant product weight");
            product[p] = add(product[p], mul(u->m, w->m));
        }
    }

    /* Collect the Freudenthal numerator by Weyl orbit. With mu dominant,
       mu+k alpha always has strictly larger norm. Thus the same triangular
       matrix works for all five highest weights. */
    const int order[TERMS] = {3, 4, 2, 1, 0};
    Metric m[TERMS];
    for (int i = 0; i < TERMS; ++i) m[i] = metric(s, reps[i].label);
    for (int i = 1; i < TERMS; ++i)
        check(m[order[i-1]].norm > m[order[i]].norm, "E8 norm order");
    Z limit = m[order[0]].norm;
    Z coeff[TERMS][TERMS] = {{0}}, mult[TERMS][TERMS] = {{0}};
    for (int i = 0; i < TERMS; ++i) {
        const int *mu = reps[i].label;
        for (int a = 0; a < s->nr / 2; ++a) {
            Z inner = dot_root(s, mu, &roots[a]);
            for (Z k = 1; ; k = add(k, 1)) {
                Z shifted = add(inner, mul(k, roots[a].norm));
                Z norm = add(m[i].norm, mul(s->det, mul(k, add(inner, shifted))));
                if (norm > limit) break;
                int v[R];
                for (int j = 0; j < s->n; ++j)
                    v[j] = narrow(add(mu[j], mul(k, roots[a].label[j])));
                chamber(s, v, false);
                int p = e8_index(s, reps, v);
                if (p == TERMS) {
                    /* At the highest norm only its own orbit contributes. */
                    check(norm == limit, "unresolved dominant weight");
                    continue;
                }
                check(m[p].norm == norm && norm > m[i].norm, "Freudenthal order");
                coeff[i][p] = add(coeff[i][p], mul(mul(2, s->det), shifted));
            }
        }
    }
    for (int j = 0; j < TERMS; ++j) {
        mult[j][j] = 1;
        for (int step = 0; step < TERMS; ++step) {
            int i = order[step];
            if (m[i].norm >= m[j].norm) continue;
            bool below = true;
            for (int a = 0; a < s->n; ++a)
                if (m[i].simple[a] > m[j].simple[a]) below = false;
            if (!below) continue;
            Z gap = sub(m[j].casimir, m[i].casimir), sum = 0;
            for (int p = 0; p < TERMS; ++p)
                sum = add(sum, mul(coeff[i][p], mult[p][j]));
            check(gap > 0 && sum > 0 && sum % gap == 0, "dominant Freudenthal");
            mult[i][j] = sum / gap;
        }
    }
    for (int i = 0; i < TERMS; ++i) {
        token("DOMINANT");
        want(i);
        want(product[i]);
        Z total = 0;
        for (int j = 0; j < TERMS; ++j) {
            want(mult[i][j]);
            total = add(total, mult[i][j]);
        }
        endline();
        check(product[i] == total, "dominant character product");
    }
}

static void tensor(const System *s, const Spec *reps, const Table *first) {
    const int rhs = !strcmp(s->name, "E6") ? 2 : 1;
    Z coeff[NSPEC] = {0};
    for (int i = 0; i < first->count; ++i) {
        const Weight *w = &first->rows[i];
        int v[R];
        for (int j = 0; j < s->n; ++j)
            v[j] = narrow(add(add(w->v[j], reps[rhs].label[j]), 1));
        int sign = chamber(s, v, true);
        if (!sign) continue;
        for (int j = 0; j < s->n; ++j) --v[j];
        int j = 0;
        while (j < NSPEC && compare(s, reps[j].label, v)) ++j;
        check(j < NSPEC, "unlisted tensor term");
        coeff[j] = add(coeff[j], mul(sign, w->m));
    }
    token("TENSOR");
    want(1);
    want(rhs);
    int count = 0;
    for (int j = 0; j < NSPEC; ++j) if (coeff[j]) ++count;
    want(count);
    Z dim = 0, trace = 0;
    for (int j = 0; j < NSPEC; ++j) if (coeff[j]) {
        check(coeff[j] > 0, "negative tensor coefficient");
        want(j);
        want(coeff[j]);
        Z size = mul(coeff[j], reps[j].dim);
        dim = add(dim, size);
        trace = add(trace, mul(size, metric(s, reps[j].label).casimir));
    }
    endline();
    check(dim == mul(reps[1].dim, reps[rhs].dim), "tensor dimension");
    Z sum = add(metric(s, reps[1].label).casimir, metric(s, reps[rhs].label).casimir);
    check(trace == mul(dim, sum), "tensor Casimir trace");
    if (!strcmp(s->name, "E8"))
        for (int j = 0; j < NSPEC; ++j)
            check(coeff[j] == (j < TERMS), "E8 summands");
}

void representations(const System *s) {
    const Spec *reps = NULL;
    for (size_t i = 0; i < sizeof families / sizeof *families; ++i)
        if (!strcmp(s->name, families[i].name)) reps = families[i].spec;
    check(reps && s->det > 0, "representation family");
    Root roots[NROOT / 2];
    prepare_roots(s, roots);
    int longest = 0;
    for (int i = 0; i < s->n; ++i) if (s->d[i] > longest) longest = s->d[i];
    Z scale = mul(s->det, longest);
    check(scale > 0, "Casimir scale");

    for (int i = 1; i < NSPEC && reps[i].dim; ++i) {
        const Spec *rep = &reps[i];
        token("DIM");
        check(dimension(s, roots, rep->label) == rep->dim, "Weyl dimension");
        want(rep->dim);
        for (int j = 0; j < s->n; ++j) want(rep->label[j]);
        Z cas = metric(s, rep->label).casimir;
        if (rep->dim == s->nr + s->n)
            check(cas == mul(scale, mul(2, s->dual)), "adjoint Casimir");
        Z g = gcd(cas, scale);
        want(cas / g);
        want(scale / g);
        endline();
    }
    /* Weyl factors are nondecreasing in every dominant coordinate. */
    if (!strcmp(s->name, "E8")) {
        for (int i = 0; i < s->n; ++i) {
            int unit[R] = {0};
            unit[i] = 1;
            check(dimension(s, roots, unit) >= 248, "E8 minimum dimension");
        }
    }
    Table first, other;
    for (int i = 1; i < NSPEC; ++i)
        if (reps[i].table) verify_table(s, roots, &reps[i], i, i == 1 ? &first : &other);
    if (reps[5].dim) tensor(s, reps, &first);
    if (!strcmp(s->name, "E8")) e8_dominant(s, roots, reps, &first);
}
