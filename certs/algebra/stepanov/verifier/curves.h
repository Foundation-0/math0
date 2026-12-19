/* Curve checks. All field elements are base-p digit vectors. */
#include <limits.h>
#include <string.h>

enum {
    CF_Q = 257, CF_D = 7, CF_M = 64, CF_H = 5, CF_POLE = 4096,
    CF_LEFT = 1024, CF_RIGHT = CF_POLE + 64
};
_Static_assert(INT_MAX >= 2147483647, "requires 32-bit int or wider");
typedef int CfElem;
static int cf_q, cf_p;
static CfElem cf_add[CF_Q][CF_Q], cf_mul[CF_Q][CF_Q], cf_inv[CF_Q], cf_neg[CF_Q];

static CfElem cf_pow(CfElem a, int n) {
    CfElem result = 1;
    while (n > 0) {
        if (n & 1) result = cf_mul[result][a];
        a = cf_mul[a][a];
        n /= 2;
    }
    return result;
}

static CfElem cf_trace(CfElem a) {
    CfElem result = 0;
    for (int power = 1; power < cf_q; power *= cf_p) {
        result = cf_add[result][a];
        a = cf_pow(a, cf_p);
    }
    return result;
}

static void cf_field(const Node *root) {
    cf_p = number(get(root, "p"), 2, CF_Q);
    for (int t = 2; t*t <= cf_p; ++t) require(cf_p % t != 0, "composite p");
    const Node *mod = get(root, "modulus");
    int r = len(mod);
    require(1 <= r && r <= 8, "extension degree");
    int red[8];
    cf_q = 1;
    for (int i = 0; i < r; ++i) {
        red[i] = number(at(mod, i), 0, cf_p - 1);
        cf_q *= cf_p;
        require(cf_q <= CF_Q, "field size");
    }
    require(r != 1 || red[0] == 0, "prime field encoding");

    /* Multiply digit polynomials, then reduce from the leading term
       by T^r = sum_i red[i] T^i. Each digit operation is <= 257^2. */
    for (int a = 0; a < cf_q; ++a) {
        cf_inv[a] = 0;
        for (int b = 0; b < cf_q; ++b) {
            int digits[15] = {0};
            int sum = 0;
            for (int i = 0, place = 1; i < r; ++i, place *= cf_p) {
                int ai = a / place % cf_p;
                sum += place * ((ai + b / place) % cf_p);
                for (int j = 0, v = b; j < r; ++j, v /= cf_p)
                    digits[i+j] = (digits[i+j] + ai * (v % cf_p)) % cf_p;
            }
            for (int i = 2*r - 2; i >= r; --i) {
                for (int j = 0; j < r; ++j) {
                    int k = i - r + j;
                    digits[k] = (digits[k] + digits[i]*red[j]) % cf_p;
                }
            }
            int product = 0;
            for (int i = r - 1; i >= 0; --i) product = cf_p*product + digits[i];
            cf_add[a][b] = sum;
            cf_mul[a][b] = product;
            if (sum == 0) cf_neg[a] = b;
            if (product == 1) cf_inv[a] = b;
        }
        require(a == 0 || cf_inv[a] != 0, "reducible modulus");
    }
}

typedef struct {
    int h, d, m, base;
    bool quad;
    CfElem c, f[CF_D + 1];
} CfCurve;

static int cf_poly_degree(const CfElem *a, int top) {
    while (top >= 0 && a[top] == 0) --top;
    return top;
}

static void cf_squarefree(const CfCurve *curve) {
    CfElem a[CF_D + 1], b[CF_D + 1] = {0};
    memcpy(a, curve->f, sizeof a);
    int n = curve->d;
    for (int i = 1; i <= n; ++i) b[i-1] = cf_mul[i % cf_p][a[i]];
    int k = cf_poly_degree(b, n-1);
    while (k >= 0) {
        while (n >= k) {
            CfElem factor = cf_neg[cf_mul[a[n]][cf_inv[b[k]]]];
            for (int j = 0; j <= k; ++j)
                a[n-k+j] = cf_add[a[n-k+j]][cf_mul[factor][b[j]]];
            n = cf_poly_degree(a, n-1);
        }
        CfElem tmp[CF_D + 1];
        memcpy(tmp, a, sizeof a);
        memcpy(a, b, sizeof a);
        memcpy(b, tmp, sizeof b);
        int old_k = k;
        k = n;
        n = old_k;
    }
    require(n == 0, "repeated factor");
}

typedef struct {
    int i, j, u, v;
    CfElem coeff;
} CfTerm;

typedef struct {
    CfTerm t[CF_POLE + 1];
    int count, max_i, max_y, pole;
} CfBasis;

static void cf_basis(CfBasis *basis, const CfCurve *curve, const Node *tw) {
    const Node *terms = get(tw, "terms");
    basis->count = len(terms);
    require(basis->count >= 1 && basis->count <= CF_POLE + 1, "term count");
    basis->pole = -1;
    basis->max_i = basis->max_y = 0;
    int h = curve->h, d = curve->d, total = 0;
    for (int k = 0; k < basis->count; ++k) {
        const Node *row = at(terms, k);
        require(len(row) == 5, "term shape");
        CfTerm *t = &basis->t[k];
        t->i = number(at(row, 0), 0, cf_q - 1);
        t->j = number(at(row, 1), 0, h - 1);
        t->u = number(at(row, 2), 0, CF_POLE);
        t->v = number(at(row, 3), 0, h - 1);
        t->coeff = number(at(row, 4), 1, cf_q - 1);
        int low = h*t->i + d*t->j;
        int y = t->j + cf_q*t->v;
        int pole = low + cf_q*(h*t->u + d*t->v);
        int degree = t->i + cf_q*t->u + y;
        if (degree > total) total = degree;
        require(low < cf_q && pole > basis->pole && pole <= CF_POLE,
                "invalid or non-increasing pole weight");
        basis->pole = pole;
        if (t->i > basis->max_i) basis->max_i = t->i;
        if (y > basis->max_y) basis->max_y = y;
    }
    require(basis->t[basis->count - 1].coeff == 1, "normalization");
    number(get(tw, "total"), total, total);
    require(number(get(tw, "pole"), 0, CF_POLE) == basis->pole, "pole");
}

/* Laurent polynomials. In a norm matrix entry the y exponent is at
   most (h-1)(q+2). Each denominator factor costs h in that exponent.
   As q <= 125 for h=5, the negative support fits in CF_LEFT even after
   h products. Check every write, including determinant intermediates. */
typedef struct {
    int lo, hi;
    CfElem a[CF_LEFT + CF_RIGHT + 1];
} CfPoly;

static void cf_clear(CfPoly *a) {
    memset(a, 0, sizeof *a);
    a->lo = CF_RIGHT + 1;
    a->hi = -CF_LEFT - 1;
}

static void cf_acc(CfPoly *a, int i, CfElem v) {
    if (v == 0) return;
    require(i >= -CF_LEFT && i <= CF_RIGHT, "Laurent support overflow");
    if (i < a->lo) a->lo = i;
    if (i > a->hi) a->hi = i;
    a->a[i + CF_LEFT] = cf_add[a->a[i + CF_LEFT]][v];
}

static void cf_shift_add(CfPoly *out, const CfPoly *a, int shift, CfElem c) {
    if (c != 0) {
        for (int i = a->lo; i <= a->hi; ++i)
            cf_acc(out, i + shift, cf_mul[a->a[i + CF_LEFT]][c]);
    }
}

static void cf_product(CfPoly *out, const CfPoly *a, const CfPoly *b) {
    cf_clear(out);
    for (int i = a->lo; i <= a->hi; ++i)
        cf_shift_add(out, b, i, a->a[i + CF_LEFT]);
}

/* Multiply by y in the free Laurent module on 1,...,y^(h-1).
   The inputs and outputs may coincide. */
static void cf_times_y(CfPoly *out, const CfPoly *in, const CfPoly *rhs,
                       const CfCurve *curve) {
    int h = curve->h;
    CfPoly last = in[h-1];
    for (int j = h-1; j >= 1; --j) out[j] = in[j-1];
    if (!curve->quad) cf_shift_add(&out[1], &last, 0, 1);
    cf_product(&out[0], rhs, &last);
}

static int cf_norm(CfPoly *norm, const CfCurve *curve, const CfBasis *basis,
                   const Node *tw) {
    int h = curve->h;
    CfPoly rhs, col[CF_H][CF_H], power[CF_H];
    cf_clear(&rhs);
    cf_acc(&rhs, -1, curve->c);
    for (int i = 0; i <= curve->d; ++i) cf_acc(&rhs, i, curve->f[i]);
    for (int j = 0; j < h; ++j) {
        cf_clear(&power[j]);
        cf_clear(&col[0][j]);
    }
    cf_acc(&power[0], 0, 1);
    for (int b = 0; b <= basis->max_y; ++b) {
        if (b != 0) cf_times_y(power, power, &rhs, curve);
        for (int k = 0; k < basis->count; ++k) {
            const CfTerm *t = &basis->t[k];
            if (t->j + cf_q*t->v != b) continue;
            for (int j = 0; j < h; ++j)
                cf_shift_add(&col[0][j], &power[j], t->i + cf_q*t->u, t->coeff);
        }
    }
    /* The norm is the determinant of multiplication by Phi. */
    for (int j = 1; j < h; ++j) cf_times_y(col[j], col[j-1], &rhs, curve);
    /* minor[mask] uses the selected rows and the initial |mask| columns.
       Laplace expansion along the last column needs no field divisions. */
    static CfPoly minor[1 << CF_H];
    cf_clear(&minor[0]);
    cf_acc(&minor[0], 0, 1);
    for (int mask = 1; mask < (1 << h); ++mask) {
        int count = 0;
        for (int i = 0; i < h; ++i) count += (mask >> i) & 1;
        cf_clear(&minor[mask]);
        int sign = 1;
        for (int i = h-1; i >= 0; --i) {
            if (!(mask & (1 << i))) continue;
            CfPoly term;
            cf_product(&term, &col[count-1][i], &minor[mask ^ (1 << i)]);
            cf_shift_add(&minor[mask], &term, 0, sign);
            sign = cf_neg[sign];
        }
    }
    *norm = minor[(1 << h) - 1];
    while (norm->lo <= norm->hi && !norm->a[norm->lo + CF_LEFT]) ++norm->lo;
    while (norm->hi >= norm->lo && !norm->a[norm->hi + CF_LEFT]) --norm->hi;
    require(norm->lo <= norm->hi && norm->hi == basis->pole, "norm leading term");
    if (curve->c == 0) {
        require(norm->lo >= 0, "negative polynomial exponent");
        norm->lo = 0;
    }
    int degree = norm->hi - norm->lo;
    require(number(get(tw, "order"), -CF_LEFT, CF_POLE) == norm->lo, "norm order");
    require(number(get(tw, "degree"), 0, CF_POLE + CF_LEFT) == degree, "degree");
    const Node *values = get(tw, "norm");
    require(len(values) == degree + 1, "norm shape");
    for (int k = 0; k <= degree; ++k)
        require(number(at(values, k), 0, cf_q - 1) == norm->a[k + norm->lo + CF_LEFT],
                "norm coefficient");
    return degree;
}

typedef CfElem CfJet[CF_M];

static CfElem cf_dot(const CfJet a, const CfJet b, int k) {
    CfElem sum = 0;
    for (int j = 0; j <= k; ++j) sum = cf_add[sum][cf_mul[a[j]][b[k-j]]];
    return sum;
}

/* Work in F_q[T]/T^m. At a branch of the double cover the parameter
   must be y. Otherwise take x+T and solve for the coefficients of y. */
static void cf_jets(const CfCurve *curve, const CfBasis *basis, CfElem x, CfElem y) {
    CfJet xp[CF_Q] = {{0}}, yp[CF_H] = {{0}};
    int m = curve->m, d = curve->d, h = curve->h;
    int top = basis->max_i > d ? basis->max_i : d;
    xp[0][0] = yp[0][0] = 1;
    for (int i = 1; i <= top; ++i) xp[i][0] = cf_mul[xp[i-1][0]][x];
    yp[1][0] = y;
    if (curve->quad && y == 0) {
        yp[1][1] = 1;
        CfElem derivative[CF_Q], slope = 0;
        for (int i = 1; i <= top; ++i) {
            derivative[i] = cf_mul[i % cf_p][xp[i-1][0]];
            if (i <= d) slope = cf_add[slope][cf_mul[curve->f[i]][derivative[i]]];
        }
        require(slope != 0, "singular branch");
        for (int k = 1; k < m; ++k) {
            /* Compute with unknown [T^k]x set to zero. The missing
               contribution to [T^k]F is exactly slope times that digit. */
            CfElem rhs = k == 2;
            for (int i = 2; i <= top; ++i) {
                xp[i][k] = cf_dot(xp[i-1], xp[1], k);
                if (i <= d) rhs = cf_add[rhs][cf_neg[cf_mul[xp[i][k]][curve->f[i]]]];
            }
            CfElem digit_x = cf_mul[rhs][cf_inv[slope]];
            for (int i = 1; i <= top; ++i)
                xp[i][k] = cf_add[xp[i][k]][cf_mul[derivative[i]][digit_x]];
        }
    } else {
        CfElem reciprocal = curve->c ? cf_mul[curve->c][cf_inv[x]] : 0;
        for (int k = 1; k < m; ++k) {
            if (curve->c) reciprocal = cf_neg[cf_mul[reciprocal][cf_inv[x]]];
            CfElem rhs = reciprocal;
            for (int i = 1; i <= top; ++i) {
                xp[i][k] = cf_add[cf_mul[x][xp[i-1][k]]][xp[i-1][k-1]];
                if (i <= d) rhs = cf_add[rhs][cf_mul[curve->f[i]][xp[i][k]]];
            }
            if (curve->quad) {
                CfElem rem = cf_add[rhs][cf_neg[cf_dot(yp[1], yp[1], k)]];
                yp[1][k] = cf_mul[rem][cf_inv[cf_add[y][y]]];
            } else {
                CfElem frob = k % cf_p == 0 ? cf_pow(yp[1][k/cf_p], cf_p) : 0;
                yp[1][k] = cf_add[frob][cf_neg[rhs]];
            }
        }
    }
    for (int j = 2; j < h; ++j)
        for (int k = 0; k < m; ++k) yp[j][k] = cf_dot(yp[j-1], yp[1], k);

    /* A q-th power is constant modulo T^m because m <= q. */
    CfElem low[CF_Q][CF_H] = {{0}};
    for (int k = 0; k < basis->count; ++k) {
        const CfTerm *t = &basis->t[k];
        CfElem high = cf_mul[cf_pow(x, t->u)][cf_pow(y, t->v)];
        CfElem *a = &low[t->i][t->j];
        *a = cf_add[*a][cf_mul[high][t->coeff]];
    }
    CfJet row[CF_H] = {{0}};
    for (int k = 0; k < m; ++k) {
        CfElem total = 0;
        for (int j = 0; j < h; ++j) {
            for (int i = 0; i <= basis->max_i; ++i)
                row[j][k] = cf_add[row[j][k]][cf_mul[low[i][j]][xp[i][k]]];
            total = cf_add[total][cf_dot(row[j], yp[j], k)];
        }
        require(total == 0, "local Hasse coefficient");
    }
}

static int cf_count(const CfCurve *curve, const CfBasis *basis, const CfPoly *norm) {
    CfElem quotient[CF_POLE + CF_LEFT + 1];
    int degree = norm->hi - norm->lo;
    for (int i = 0; i <= degree; ++i) quotient[i] = norm->a[i + norm->lo + CF_LEFT];
    int count = curve->base;
    for (int x = curve->c != 0; x < cf_q; ++x) {
        CfElem rhs = 0;
        for (int i = curve->d; i >= 0; --i)
            rhs = cf_add[curve->f[i]][cf_mul[x][rhs]];
        if (curve->c) rhs = cf_add[rhs][cf_mul[curve->c][cf_inv[x]]];
        for (int y = 0; y < cf_q; ++y) {
            CfElem lhs = cf_pow(y, curve->h);
            if (!curve->quad) lhs = cf_add[lhs][cf_neg[y]];
            if (lhs != rhs) continue;
            ++count;
            cf_jets(curve, basis, x, y);
            /* Also verify the norm budget directly. Repeated division
               consumes m factors for each point, including shared x. */
            for (int j = 0; j < curve->m; ++j) {
                require(degree > 0, "exhausted norm");
                CfElem carry = quotient[degree];
                for (int i = degree - 1; i >= 0; --i) {
                    CfElem next = cf_add[quotient[i]][cf_mul[x][carry]];
                    quotient[i] = carry;
                    carry = next;
                }
                require(carry == 0, "norm multiplicity");
                --degree;
            }
        }
    }
    return count;
}

static int cf_squared(int a) { return a*a; }

/* For p=5 use (a + b sqrt(5))/2. For p=2 or 3 use the integer a. */
typedef struct { int a, b; } CfSquare;

static CfSquare cf_magnitude(int h, const int *bins) {
    int corr[3] = {0};
    for (int j = 0; j <= h/2; ++j)
        for (int i = 0; i < h; ++i)
            corr[j] += bins[i]*bins[(i+j) % h];
    if (h == 5)
        return (CfSquare){2*corr[0] - corr[1] - corr[2], corr[1] - corr[2]};
    return (CfSquare){corr[0] - corr[1], 0};
}

static bool cf_larger(CfSquare x, CfSquare y) {
    /* Each correlation is <= q^2, so these squares fit comfortably. */
    __int128 a = (__int128)x.a - y.a, b = (__int128)x.b - y.b;
    if (b == 0) return a > 0;
    if (b > 0) return a >= 0 || 5*b*b > a*a;
    return a > 0 && a*a > 5*b*b;
}

static void cf_additive(const Node *pair, int h, int domain, const int *a,
                        const int *lo, const int *hi) {
    /* A convex quadratic attains a maximum at a vertex. With one
       sum constraint at most one coordinate can be interior there. */
    CfSquare actual = cf_magnitude(h, a), maximum = {0, 0};
    bool found = false;
    for (int free_i = 0; free_i < h; ++free_i) {
        for (int mask = 0; mask < (1 << (h-1)); ++mask) {
            int vertex[CF_H], rest = domain, bits = mask;
            for (int j = 0; j < h; ++j) {
                if (j == free_i) continue;
                vertex[j] = bits & 1 ? hi[j] : lo[j];
                rest -= vertex[j];
                bits >>= 1;
            }
            if (rest < lo[free_i] || rest > hi[free_i]) continue;
            vertex[free_i] = rest;
            CfSquare candidate = cf_magnitude(h, vertex);
            if (!found || cf_larger(candidate, maximum)) maximum = candidate;
            found = true;
        }
    }
    require(found && !cf_larger(actual, maximum), "additive interval");
    require(len(pair) == (h == 5 ? 4 : 2), "additive shape");
    require(number(at(pair, 0), 0, 2*CF_Q*CF_Q) == actual.a, "additive square");
    require(number(at(pair, h == 5 ? 2 : 1), 0, 2*CF_Q*CF_Q) == maximum.a, "additive bound");
    if (h == 5) {
        require(number(at(pair, 1), -CF_Q*CF_Q, CF_Q*CF_Q) == actual.b, "additive radical");
        require(number(at(pair, 3), -CF_Q*CF_Q, CF_Q*CF_Q) == maximum.b, "bound radical");
    }
}

static void verify_curve(const Node *root) {
    keys(root, "kind family p modulus f c m genus base twists additive2");
    require(equals(get(root, "kind"), "curve"), "curve type");
    cf_field(root);
    CfCurve curve = {0};
    curve.quad = equals(get(root, "family"), "quad");
    require(curve.quad || equals(get(root, "family"), "as"), "curve family");
    require(curve.quad ? cf_p > 2 : cf_p <= 5, "curve characteristic");
    int h = curve.h = curve.quad ? 2 : cf_p;
    curve.c = number(get(root, "c"), 0, cf_q - 1);
    curve.m = number(get(root, "m"), 1, CF_M);
    require(curve.m <= cf_q, "multiplicity above q");
    const Node *f = get(root, "f");
    int d = curve.d = len(f) - 1;
    require(1 <= d && d <= CF_D && d % h != 0, "polynomial degree");
    require(!curve.quad || (d >= 3 && !curve.c), "quadratic cover shape");
    require(!curve.c || d == 1, "two-pole shape");
    for (int j = 0; j <= d; ++j) curve.f[j] = number(at(f, j), 0, cf_q-1);
    require(curve.f[d] != 0, "leading coefficient");
    if (curve.quad) cf_squarefree(&curve);
    int genus = curve.c ? h - 1 : (h - 1)*(d - 1)/2;
    int base = curve.base = curve.c ? 2 : 1;
    require(number(get(root, "genus"), 0, 12) == genus, "genus");
    require(number(get(root, "base"), 1, 2) == base, "points over poles");
    int radius = 0;
    while (cf_squared(radius + 1) <= 4*genus*genus*cf_q) ++radius;
    int weil = cf_q + 1 + radius;
    const Node *twists = get(root, "twists");
    require(len(twists) == h, "twist count");
    int domain = cf_q - (curve.c != 0);
    int sum = h*(domain + base), remaining = sum;
    int actual[CF_H], upper[CF_H];
    for (int i = 0; i < h; ++i) {
        const Node *tw = at(twists, i);
        keys(tw, "factor shift terms total pole order norm degree actual upper lower weil gap delta");
        CfElem factor = number(get(tw, "factor"), 1, cf_q-1);
        CfElem shift = number(get(tw, "shift"), 0, cf_q-1);
        CfCurve twist = curve;
        if (curve.quad) {
            require(shift == 0, "quadratic shift");
            require(i == 0 ? factor == 1 : cf_pow(factor, (cf_q-1)/2) == cf_neg[1],
                    "quadratic twist");
            for (int j = 0; j <= d; ++j) twist.f[j] = cf_mul[factor][curve.f[j]];
        } else {
            require(factor == 1 && (i ? cf_trace(shift) == i : shift == 0), "trace twist");
            twist.f[0] = cf_add[curve.f[0]][shift];
        }
        CfBasis basis;
        CfPoly norm;
        cf_basis(&basis, &curve, tw);
        int degree = cf_norm(&norm, &twist, &basis, tw);
        actual[i] = cf_count(&twist, &basis, &norm);
        upper[i] = base + degree / curve.m;
        require(number(get(tw, "actual"), base, sum) == actual[i], "point count");
        require(number(get(tw, "upper"), base, 8192) == upper[i], "upper bound");
        require(number(get(tw, "gap"), 0, 8192) == upper[i] - actual[i], "upper gap");
        require(number(get(tw, "weil"), 1, 1024) == weil, "Weil benchmark");
        require(number(get(tw, "delta"), -1024, 8192) == upper[i] - weil, "Weil gap");
        remaining -= actual[i];
    }
    require(remaining == 0, "twists do not partition fibers");
    int lo[CF_H], hi[CF_H], bins[CF_H];
    if (!curve.quad) {
        for (int i = 0; i < h; ++i) {
            bins[i] = (actual[i] - base) / h;
            require((actual[i] - base) % h == 0, "trace fiber");
            hi[i] = (upper[i] - base) / h;
            if (hi[i] > domain) hi[i] = domain;
        }
    }
    for (int i = 0; i < h; ++i) {
        int lower;
        if (curve.quad) {
            lower = sum - upper[1-i];
        } else {
            lo[i] = domain;
            for (int j = 0; j < h; ++j) if (j != i) lo[i] -= hi[j];
            if (lo[i] < 0) lo[i] = 0;
            require(lo[i] <= bins[i] && bins[i] <= hi[i], "trace intervals");
            lower = base + h*lo[i];
        }
        require(number(get(at(twists, i), "lower"), -8192, sum) == lower, "lower bound");
        require(lower <= actual[i], "lower gap");
    }
    const Node *pair = get(root, "additive2");
    if (curve.quad) require(len(pair) == 0, "unexpected additive data");
    else cf_additive(pair, h, domain, bins, lo, hi);
}
