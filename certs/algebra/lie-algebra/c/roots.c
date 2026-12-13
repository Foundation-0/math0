#include "check.h"

/* Rows of A are indexed by simple coroots. All type names and ranks come
   from the fixed verification schedule, never from input dimensions. */
static bool named(const System *s, const char *name) {
    return strcmp(s->name, name) == 0;
}

static void edge(System *s, int i, int j) {
    s->a[i][j] = s->a[j][i] = -1;
}

static void diagram(System *s) {
    int n = s->n;
    memset(s->a, 0, sizeof s->a);
    memset(s->adj, 0, sizeof s->adj);
    for (int i = 0; i < n; ++i) {
        s->a[i][i] = 2;
        s->d[i] = 1;
    }
    if (named(s, "AffA2")) {
        edge(s, 0, 1);
        edge(s, 1, 2);
        edge(s, 0, 2);
        s->det = 0;
    } else if (named(s, "AffE8") || named(s, "E10")) {
        for (int i = 1; i <= n - 3; ++i) edge(s, i - 1, i);
        edge(s, n - 3, n - 1);
        edge(s, n - 4, n - 2);
        s->det = n == 9 ? 0 : -1;
    } else if (s->name[0] == 'E') {
        edge(s, 0, 2);
        edge(s, 1, 3);
        for (int i = 3; i < n; ++i) edge(s, i - 1, i);
        s->det = 9 - n;
    } else {
        for (int i = 1; i < n; ++i) edge(s, i - 1, i);
        switch (s->name[0]) {
        case 'A':
            s->det = n + 1;
            break;
        case 'B':
            s->det = 2;
            for (int i = 0; i < n - 1; ++i) s->d[i] = 2;
            s->a[n - 1][n - 2] = -2;
            break;
        case 'C':
            s->det = 2;
            s->d[n - 1] = 2;
            s->a[n - 2][n - 1] = -2;
            break;
        case 'D':
            s->det = 4;
            s->a[n - 2][n - 1] = s->a[n - 1][n - 2] = 0;
            edge(s, n - 3, n - 1);
            break;
        case 'F':
            s->det = 1;
            s->d[0] = s->d[1] = 2;
            s->a[2][1] = -2;
            break;
        case 'G':
            s->det = 1;
            s->d[1] = 3;
            s->a[0][1] = -3;
            break;
        default:
            fail("unknown diagram");
        }
    }
}

static Z exact_divide(Z z, Z d) {
    check(d > 0 && z % d == 0, "inexact division");
    return z / d;
}

/* Fraction-free elimination with positive proper leading minors. The last
   LDL pivot is the ratio of the two final leading determinants. */
static void bareiss(Z b[R][R], int n, Z minors[R]) {
    Z previous = 1;
    for (int k = 0; k < n; ++k) {
        Z last = b[k][k];
        minors[k] = last;
        if (k == n - 1) break;
        check(last > 0, "nonpositive proper leading minor");
        for (int i = k + 1; i < n; ++i)
            for (int j = k + 1; j < n; ++j)
                b[i][j] = exact_divide(sub(mul(last, b[i][j]),
                                           mul(b[i][k], b[k][j])), previous);
        previous = last;
    }
}

static Z inertia(const System *s) {
    Z b[R][R], scale = 1, minors[R] = {0};
    int n = s->n;
    for (int i = 0; i < n; ++i) {
        check(s->d[i] > 0, "nonpositive scale");
        scale = mul(scale, s->d[i]);
        for (int j = 0; j < n; ++j) {
            b[i][j] = mul(s->d[i], s->a[i][j]);
            check(b[i][j] == mul(s->d[j], s->a[j][i]), "symmetrizer");
        }
    }
    bareiss(b, n, minors);
    token("MINORS");
    for (int k = 0; k < n; ++k) want(minors[k]);
    endline();
    check(minors[n - 1] == mul(s->det, scale), "Cartan determinant");
    return n > 1 ? minors[n - 2] : 1;
}

/* E10 is symmetric. Deleting the extension gives the affine subdiagram,
   and deleting any other vertex gives a positive definite submatrix. */
static void deletions(const System *s) {
    int n = s->n - 1;
    token("DELETIONS");
    for (int vertex = 0; vertex < s->n; ++vertex) {
        Z b[R][R], minors[R] = {0};
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                b[i][j] = s->a[i + (i >= vertex)][j + (j >= vertex)];
        bareiss(b, n, minors);
        Z det = minors[n - 1];
        check(vertex == 0 ? det == 0 : det > 0, "E10 deletion inertia");
        want(det);
    }
    endline();
}

void classification(System *s) {
    int n = s->n;
    diagram(s);
    token("TYPE");
    token(s->name);
    want(n);
    want(s->det);
    endline();
    token("CARTAN");
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) want(s->a[i][j]);
    endline();
    token("SCALE");
    for (int i = 0; i < n; ++i) want(s->d[i]);
    endline();
    Z previous = inertia(s);
    if (s->det > 0) {
        token("ADJ");
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) s->adj[i][j] = take(-1024, 1024);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                Z sum = 0;
                for (int k = 0; k < n; ++k)
                    sum = add(sum, mul(s->a[i][k], s->adj[k][j]));
                check(sum == (i == j ? s->det : 0), "inverse Cartan");
            }
    } else if (s->det == 0) {
        /* The nullspace is one-dimensional by the preceding minor test. */
        int delta[R] = {0};
        token("NULL");
        for (int i = 0; i < n; ++i) delta[i] = take(1, 16);
        check(delta[0] == 1, "primitive affine marks");
        for (int i = 0; i < n; ++i) {
            Z sum = 0;
            for (int j = 0; j < n; ++j)
                sum = add(sum, mul(s->a[i][j], delta[j]));
            check(sum == 0, "affine kernel");
        }
    } else {
        token("PIVOT");
        check(s->det == -1 && previous == 4, "hyperbolic inertia");
        want(-1);
        want(previous);
    }
    endline();
    if (named(s, "E10")) deletions(s);
}

static int gcd(int a, int b) {
    while (b != 0) {
        int r = a % b;
        a = b;
        b = r;
    }
    return a;
}

/* Root rows have zero padding up to R. */
static int compare_root(const void *left, const void *right) {
    const int *x = left, *y = right;
    for (int i = 0; i < R; ++i)
        if (x[i] != y[i]) return x[i] > y[i] ? 1 : -1;
    return 0;
}

static bool has(const System *s, const int v[R]) {
    return bsearch(v, s->roots, s->nr, sizeof s->roots[0], compare_root) != NULL;
}

static int height(const int v[R]) {
    int h = 0;
    for (int i = 0; i < R; ++i) h += v[i];
    return h;
}

typedef struct {
    const char *name;
    int roots, h, dual, short_count, ratio;
} Profile;

static const Profile *profile(System *s) {
    static const Profile table[] = {
        {"A4", 20, 5, 5, 20, 1}, {"B3", 18, 6, 5, 6, 2},
        {"C3", 18, 6, 4, 12, 2}, {"D4", 24, 6, 6, 24, 1},
        {"G2", 12, 6, 4, 6, 3}, {"F4", 48, 12, 9, 24, 2},
        {"E6", 72, 12, 12, 72, 1}, {"E7", 126, 18, 18, 126, 1},
        {"E8", 240, 30, 30, 240, 1}
    };
    for (size_t i = 0; i < sizeof table / sizeof *table; ++i) {
        if (named(s, table[i].name)) {
            s->nr = table[i].roots;
            s->h = table[i].h;
            s->dual = table[i].dual;
            return &table[i];
        }
    }
    fail("unknown root profile");
}

/* Each leaf permutation of D4 extends to a lattice isometry. The center
   is the unique vertex of degree three, so these exhaust the diagram group. */
static void triality(const System *s) {
    int count = 0;
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            for (int c = 0; c < 4; ++c) {
                if (a == 1 || b == 1 || c == 1 || a == b || b == c || a == c) continue;
                int p[] = {a, 1, b, c};
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        check(s->a[p[i]][p[j]] == s->a[i][j], "triality diagram");
                for (int k = 0; k < s->nr; ++k) {
                    int v[R] = {0};
                    for (int i = 0; i < 4; ++i) v[p[i]] = s->roots[k][i];
                    check(has(s, v), "triality roots");
                }
                ++count;
            }
    token("TRIALITY");
    check(count == 6, "triality order");
    want(count);
    endline();
}

/* S^7 linear programming bound via the positive definite zonal kernels
   P_k(t), P_k(1)=1. Q_k=231 P_k has integer coefficients through degree 6.
   80(t+1)(2t+1)^2 t^2(2t-1) is nonpositive for -1 <= t <= 1/2. */
static void kissing(const System *s) {
    const int coeff[] = {6, 48, 150, 312, 399, 360, 165};
    const int polynomial[] = {0, 0, -1, -3, 2, 12, 8};
    Z q[7][7] = {{231}, {0, 231}};
    for (int k = 1; k < 6; ++k)
        for (int j = 0; j <= k + 1; ++j) {
            Z t = j == 0 ? 0 : q[k][j - 1];
            q[k + 1][j] = exact_divide(sub(mul(2*k + 6, t), mul(k, q[k - 1][j])), k + 6);
        }
    Z at_one = 0;
    for (int j = 0; j <= 6; ++j) {
        Z column = 0;
        for (int k = 0; k <= 6; ++k)
            column = add(column, mul(coeff[k], q[k][j]));
        check(column == mul(231 * 80, polynomial[j]), "Gegenbauer expansion");
        check(coeff[j] > 0, "Gegenbauer positivity");
        at_one = add(at_one, coeff[j]);
    }
    check(mul(s->nr, coeff[0]) == at_one, "kissing bound");
    token("KISSING");
    want(s->nr);
    endline();
}

/* Bounds checked on input give |height|<=80. Labels are Av, and B=DA
   gives the Euclidean form with shortest roots of squared length two. */
static void root_system(System *s, const Profile *spec) {
    int n = s->n, short_count = 0, positives = 0;
    int theta[R] = {0}, label[NROOT][R], norm[NROOT];
    Z killing[R][R] = {{0}};
    memset(s->roots, 0, sizeof s->roots);
    for (int k = 0; k < s->nr; ++k) {
        int *v = s->roots[k];
        token("ROOT");
        int common = 0;
        for (int i = 0; i < n; ++i) {
            v[i] = take(-8, 8);
            common = gcd(common, abs(v[i]));
            if (v[i] > theta[i]) theta[i] = v[i];
        }
        check(common == 1, "nonprimitive or zero root");
        check(k == 0 || compare_root(s->roots[k - 1], v) < 0, "root ordering");
        int ht = height(v);
        positives += ht > 0;
        Z square = 0;
        for (int i = 0; i < n; ++i) {
            check(ht != 0 && ht * v[i] >= 0, "mixed signs");
            Z x = 0;
            for (int j = 0; j < n; ++j) x = add(x, mul(s->a[i][j], v[j]));
            label[k][i] = narrow(x);
            square = add(square, mul(mul(v[i], s->d[i]), x));
        }
        check(square == 2 || square == 2 * spec->ratio, "root length");
        norm[k] = narrow(square);
        short_count += square == 2;
        want(square);
        for (int i = 0; i < n; ++i)
            want(exact_divide(mul(mul(2, s->d[i]), v[i]), square));
        endline();
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                killing[i][j] = add(killing[i][j], mul(label[k][i], label[k][j]));
    }
    check(positives * 2 == s->nr && short_count == spec->short_count, "root census");
    for (int i = 0; i < n; ++i) {
        int simple[R] = {0};
        simple[i] = 1;
        check(has(s, simple), "missing simple root");
    }
    for (int k = 0; k < s->nr; ++k) {
        const int *v = s->roots[k];
        int ht = height(v);
        bool descends = ht <= 1;
        for (int i = 0; i < n; ++i) {
            int image[R];
            memcpy(image, v, sizeof image);
            image[i] = narrow(sub(v[i], label[k][i]));
            check(has(s, image), "simple reflection");
            if (label[k][i] > 0 && label[k][i] < ht) descends = true;
        }
        /* This rules out extra positive orbits. Reflection in v itself
           below supplies the negative of every listed root. */
        check(descends, "no descent to simple roots");
        for (int l = 0; l < s->nr; ++l) {
            const int *u = s->roots[l];
            Z inner = 0;
            for (int i = 0; i < n; ++i)
                inner = add(inner, mul(mul(u[i], s->d[i]), label[k][i]));
            if (s->nr == 240 && k != l) check(inner <= 1, "E8 separation");
            Z pairing = exact_divide(mul(2, inner), norm[l]);
            if (pairing == 0) continue;
            int image[R] = {0};
            for (int i = 0; i < n; ++i)
                image[i] = narrow(sub(v[i], mul(pairing, u[i])));
            check(has(s, image), "root reflection");
        }
    }
    token("HIGHEST");
    check(has(s, theta) && height(theta) == s->h - 1, "highest root");
    Z dual_height = 0, square = 0;
    for (int i = 0; i < n; ++i) {
        want(theta[i]);
        Z v = mul(theta[i], s->d[i]);
        dual_height = add(dual_height, v);
        for (int j = 0; j < n; ++j)
            square = add(square, mul(mul(v, s->a[i][j]), theta[j]));
    }
    check(square == 2 * spec->ratio, "highest length");
    check(dual_height == (s->dual - 1) * spec->ratio, "dual marks");
    endline();
    token("KILLING");
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            /* Long-root normalization divides B by the length ratio. */
            check(mul(killing[i][j], s->d[j]) ==
                  mul(2 * s->dual * spec->ratio, s->a[i][j]), "Killing form");
            want(killing[i][j]);
        }
    endline();
    if (named(s, "D4")) triality(s);
    if (named(s, "E8")) kissing(s);
}

typedef struct { Z x[R][R]; } Matrix;

static Matrix identity(int n) {
    Matrix m = {0};
    for (int i = 0; i < n; ++i) m.x[i][i] = 1;
    return m;
}

static bool is_identity(const Matrix *m, int n) {
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (m->x[i][j] != (i == j)) return false;
    return true;
}

/* Right multiplication by I - e_i A[i,:]. */
static void reflect(const System *s, Matrix *m, int i) {
    for (int j = 0; j < s->n; ++j) {
        Z column = m->x[j][i];
        for (int k = 0; k < s->n; ++k)
            m->x[j][k] = sub(m->x[j][k], mul(column, s->a[i][k]));
    }
}

static void braids(const System *s) {
    int n = s->n;
    token("BRAID");
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            static const int order[] = {2, 3, 4, 6, 1};
            int product = s->a[i][j] * s->a[j][i];
            check(product >= 0 && product <= 4, "braid index");
            int m = order[product];
            want(m);
            Matrix w = identity(n);
            for (int k = 1; k <= m; ++k) {
                reflect(s, &w, i);
                reflect(s, &w, j);
                check(is_identity(&w, n) == (k == m), "braid order");
            }
        }
    endline();
}

enum { HMAX = 30, WEYL_RANK = 8 };

static int popcount(unsigned x) {
    int count = 0;
    while (x) {
        x &= x - 1;
        ++count;
    }
    return count;
}

/* Expand det(xI-c) by subsets of columns. Row i is appended to a minor
   on the first i rows, with sign from previously chosen columns above j. */
static void characteristic(const System *s, const Matrix *c) {
    Z p[1 << WEYL_RANK][WEYL_RANK + 1] = {{1}};
    int n = s->n;
    check(n > 0 && n <= WEYL_RANK, "Weyl rank");
    unsigned all = (1u << n) - 1;
    for (unsigned mask = 0; mask < all; ++mask) {
        int i = popcount(mask);
        for (int j = 0; j < n; ++j) {
            unsigned bit = 1u << j;
            if (mask & bit) continue;
            Z *next = p[mask | bit];
            int sign = popcount(mask >> (j + 1)) % 2 ? -1 : 1;
            for (int k = 0; k <= i; ++k) {
                Z term = mul(sign, p[mask][k]);
                next[k] = sub(next[k], mul(term, c->x[i][j]));
                if (i == j) next[k + 1] = add(next[k + 1], term);
            }
        }
    }
    token("POLY");
    for (int k = 0; k <= n; ++k) {
        static const int phi30[] = {1, 1, 0, -1, -1, -1, 0, 1, 1};
        if (named(s, "E8")) check(p[all][k] == phi30[k], "Phi_30");
        want(p[all][k]);
    }
    endline();
}

/* Fourier inversion on the cyclic group. Rationality gives the same
   multiplicity to all primitive d-th eigenvalues. Their k-th powers sum
   to the integer r[d][k], since summing over all orders dividing d gives
   d if d divides k and zero otherwise. */
static void exponents(const System *s, const Z trace[HMAX]) {
    Z r[HMAX + 1][HMAX] = {{0}};
    int multiplicity[HMAX + 1] = {0};
    int h = s->h;
    for (int d = 1; d <= h; ++d) {
        if (h % d != 0) continue;
        Z total = 0;
        for (int k = 0; k < h; ++k) {
            Z z = k % d == 0 ? d : 0;
            for (int q = 1; q < d; ++q)
                if (d % q == 0) z = sub(z, r[q][k]);
            r[d][k] = z;
            total = add(total, mul(z, trace[k]));
        }
        Z m = exact_divide(total, mul(h, r[d][0]));
        check(m >= 0 && m <= s->n, "eigenvalue multiplicity");
        multiplicity[d] = narrow(m);
    }
    token("EXPONENTS");
    int terms = 0, sum = 0;
    for (int e = 1; e < h; ++e)
        for (int k = 0; k < multiplicity[h / gcd(e, h)]; ++k) {
            want(e);
            ++terms;
            sum += e;
        }
    check(terms == s->n && sum * 2 == s->nr, "Coxeter spectrum");
    endline();
}

static void coxeter(const System *s) {
    int n = s->n;
    Matrix w = identity(n);
    Z trace[HMAX] = {0};
    check(s->h > 0 && s->h <= HMAX, "Coxeter bound");
    for (int k = 0; k < s->h; ++k) {
        for (int i = 0; i < n; ++i) trace[k] = add(trace[k], w.x[i][i]);
        for (int i = 0; i < n; ++i) reflect(s, &w, i);
        if (k == 0) {
            token("COXETER");
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) want(w.x[i][j]);
            endline();
            characteristic(s, &w);
        }
        check(is_identity(&w, n) == (k + 1 == s->h), "Coxeter order");
    }
    exponents(s, trace);
}

static void longest(const System *s) {
    Matrix w = identity(s->n);
    int n = s->n;
    token("WORD");
    for (int step = 0; step < s->nr / 2; ++step) {
        int index = -1;
        for (int i = 0; i < n; ++i) {
            Z ht = 0;
            for (int j = 0; j < n; ++j) ht = add(ht, w.x[j][i]);
            if (ht > 0) {
                index = i;
                break;
            }
        }
        check(index >= 0, "word ended early");
        want(index + 1);
        reflect(s, &w, index);
    }
    endline();
    token("OPPOSITION");
    for (int i = 0; i < n; ++i) {
        static const int e6[] = {5, 1, 4, 3, 2, 0};
        int dest = i;
        if (named(s, "A4")) dest = n - 1 - i;
        if (named(s, "E6")) dest = e6[i];
        for (int j = 0; j < n; ++j)
            check(w.x[j][i] == (j == dest ? -1 : 0), "longest simple image");
        want(dest + 1);
    }
    endline();
    /* Each positive root is inverted, so the word above is reduced. */
    for (int k = 0; k < s->nr; ++k) {
        if (height(s->roots[k]) < 0) continue;
        int image[R] = {0};
        for (int i = 0; i < n; ++i) {
            Z sum = 0;
            for (int j = 0; j < n; ++j)
                sum = add(sum, mul(w.x[i][j], s->roots[k][j]));
            image[i] = narrow(sum);
        }
        check(has(s, image) && height(image) < 0, "inversion set");
    }
}

void geometry(System *s) {
    const Profile *spec = profile(s);
    token("SYSTEM");
    want(s->nr);
    want(s->h);
    want(s->dual);
    endline();
    root_system(s, spec);
    braids(s);
    coxeter(s);
    longest(s);
}
