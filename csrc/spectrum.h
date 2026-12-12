#ifndef SPECTRAL_SPECTRUM_H
#define SPECTRAL_SPECTRUM_H

/* Independent integer cut scan in numeric order. A positive half-volume
   subset can tie its complement. The least bit mask breaks all ties. */
static Q sp_cut(const Graph *g) {
    int mask = 0, volume = 0, boundary = 1, admitted = 0, ties = 0;
    for (int s = 1; s < (1 << g->n); ++s) {
        int vol = 0, cut = 0;
        for (int i = 0; i < g->n; ++i) if (s & (1 << i)) {
            vol += g->deg[i];
            for (int j = 0; j < g->n; ++j)
                if (!(s & (1 << j))) cut += g->adj[i][j];
        }
        if (vol > g->m) continue;
        ++admitted;
        int diff = cut * volume - boundary * vol;
        if (diff < 0) {
            mask = s;
            volume = vol;
            boundary = cut;
            ties = 1;
        } else if (!diff) {
            ++ties;
        }
    }
    require(volume > 0 && boundary > 0, "expected a connected graph");
    require(read_int() == mask && read_int() == volume && read_int() == boundary &&
            read_int() == admitted && read_int() == ties, "optimal cut witness");
    Q h = q(boundary, volume);
    require(eq(h, read_q()), "conductance");
    return h;
}

/* All field operations below involve residues modulo p <= 1000000009.
   Products of two residues, even with one more addition, fit int64_t. */
static int64_t sp_inverse(int64_t a, int64_t p) {
    int64_t result = 1;
    for (int64_t e = p-2; e; e >>= 1) {
        if (e & 1) result = result * a % p;
        a = a * a % p;
    }
    return result;
}

static int64_t sp_det(const Graph *g, int x, int64_t p) {
    int64_t a[MAXV][MAXV];
    for (int i = 0; i < g->n; ++i) {
        for (int j = 0; j < g->n; ++j)
            a[i][j] = i == j ? (p + (x-1)*g->deg[i]) % p : g->adj[i][j];
    }
    int64_t det = 1;
    for (int i = 0; i < g->n; ++i) {
        int r = i;
        while (r < g->n && !a[r][i]) ++r;
        if (r == g->n) return 0;
        if (r != i) {
            for (int j = i; j < g->n; ++j) {
                int64_t t = a[i][j];
                a[i][j] = a[r][j];
                a[r][j] = t;
            }
            det = p - det;
        }
        det = det * a[i][i] % p;
        int64_t inv = sp_inverse(a[i][i], p);
        for (r = i+1; r < g->n; ++r) {
            int64_t f = a[r][i] * inv % p;
            for (int j = i+1; j < g->n; ++j)
                a[r][j] = (p + a[r][j] - f * a[i][j] % p) % p;
        }
    }
    return det;
}

/* The sum of absolute coefficients of det(xD-D+A) is at most the
   product of row sums of entry l1 norms, i.e. product_i(3 deg(i)).
   Equal values at n+1 points force equality of coefficients in each
   field. The product of primes exceeds twice the common bound. */
static void sp_check_det(const Graph *g, const I *coeff) {
    I bound = 1;
    for (int i = 0; i < g->n; ++i) bound = checked_mul(bound, 3*g->deg[i]);
    for (int i = 0; i <= g->n; ++i)
        require(coeff[i] >= -bound && coeff[i] <= bound, "coefficient bound");
    static const int64_t primes[] = {998244353, 1000000007, 1000000009};
    I product = 1;
    for (int k = 0; k < 3; ++k) {
        int64_t p = primes[k];
        require(p > g->n && gcd_i(product, p) == 1, "field modulus");
        for (int64_t i = 2; i*i <= p; ++i) require(p % i != 0, "composite modulus");
        product = checked_mul(product, p);
        for (int x = 0; x <= g->n; ++x) {
            int64_t v = 0;
            for (int j = g->n; j >= 0; --j)
                v = (p + v*x + (int64_t)(coeff[j] % p)) % p;
            require(v == sp_det(g, x, p), "determinant mismatch");
        }
    }
    require(product > checked_mul(bound, 2), "insufficient modulus product");
}

typedef struct {
    int deg; /* -1 for zero */
    I c[MAXV+1];
} SpPoly;

typedef struct {
    int size;
    SpPoly terms[MAXV+1];
} SpChain;

/* Clear denominators and content with positive multipliers. For a Sturm
   chain, flipping the sign here would corrupt the variation counts. */
static SpPoly sp_primitive(Q *a, int d) {
    while (d >= 0 && !a[d].n) --d;
    SpPoly result = {.deg = d};
    I den = 1, common = 0;
    for (int i = 0; i <= d; ++i)
        den = checked_mul(den / gcd_i(den, a[i].d), a[i].d);
    for (int i = 0; i <= d; ++i) {
        result.c[i] = checked_mul(a[i].n, den / a[i].d);
        common = gcd_i(common, result.c[i]);
    }
    for (int i = 0; i <= d; ++i) result.c[i] /= common;
    return result;
}

/* Compute either a negative remainder or an exact square-free quotient. */
static SpPoly sp_division(SpPoly a, SpPoly b, int quotient) {
    require(a.deg >= b.deg && b.deg >= 0, "polynomial division");
    Q rem[MAXV+1], div[MAXV+1];
    for (int i = 0; i <= a.deg; ++i) rem[i] = qi(a.c[i]);
    for (int k = a.deg - b.deg; k >= 0; --k) {
        div[k] = divide(rem[k+b.deg], qi(b.c[b.deg]));
        for (int j = 0; j <= b.deg; ++j)
            rem[k+j] = sub(rem[k+j], mul(div[k], qi(b.c[j])));
    }
    if (quotient) {
        for (int j = 0; j < b.deg; ++j) require(!rem[j].n, "inexact quotient");
        return sp_primitive(div, a.deg - b.deg);
    }
    for (int j = 0; j < b.deg; ++j) rem[j] = neg(rem[j]);
    return sp_primitive(rem, b.deg-1);
}

static void sp_chain(SpChain *s, SpPoly p) {
    require(p.deg > 0 && p.deg < MAXV, "Sturm polynomial degree");
    s->terms[0] = p;
    Q derivative[MAXV+1];
    for (int i = 1; i <= p.deg; ++i)
        derivative[i-1] = qi(checked_mul(i, p.c[i]));
    s->terms[1] = sp_primitive(derivative, p.deg-1);
    s->size = 2;
    while (s->terms[s->size-1].deg > 0) {
        SpPoly r = sp_division(s->terms[s->size-2], s->terms[s->size-1], 0);
        if (r.deg < 0) break;
        s->terms[s->size++] = r;
    }
}

static int sp_sign(const SpPoly *p, Q x) {
    x = sub(x, qi(1));
    Q value = qi(0);
    for (int k = p->deg; k >= 0; --k)
        value = add(mul(value, x), qi(p->c[k]));
    return (value.n > 0) - (value.n < 0);
}

static int sp_variations(const SpChain *s, Q x) {
    int last = 0, changes = 0;
    for (int i = 0; i < s->size; ++i) {
        int sign = sp_sign(&s->terms[i], x);
        if (sign) {
            changes += sign * last < 0;
            last = sign;
        }
    }
    return changes;
}

typedef struct { Q h, lo, hi; } Gap;

static Gap verify_spectrum(const Graph *g, Q kappa) {
    Q h = sp_cut(g);
    I coeff[MAXV+1];
    for (int i = 0; i <= g->n; ++i) coeff[i] = read_i();
    sp_check_det(g, coeff);
    require(coeff[0] == 0 && coeff[1] != 0, "expected simple zero");
    /* Translate x = 1+y to center the spectrum in [-1,1]. The triangular
       binomial transform limits coefficient growth in Euclidean division. */
    for (int k = g->n-1; k >= 1; --k)
        for (int i = k; i < g->n; ++i)
            coeff[i] = checked_add(coeff[i], coeff[i+1]);
    Q reduced[MAXV+1];
    for (int i = 0; i < g->n; ++i) reduced[i] = qi(coeff[i+1]);
    SpPoly p = sp_primitive(reduced, g->n-1);
    SpChain chain;
    sp_chain(&chain, p);
    SpPoly gcd = chain.terms[chain.size-1];
    if (gcd.deg > 0) {
        p = sp_division(p, gcd, 1);
        sp_chain(&chain, p);
    }
    require(chain.terms[chain.size-1].deg == 0, "nontrivial polynomial gcd");

    Q lo = read_q();
    Q hi = read_q();
    require(lo.d <= 1024 && hi.d <= 1024 && lo.n > 0 &&
            cmp(lo, hi) <= 0 && cmp(hi, qi(2)) <= 0 &&
            cmp(sub(hi, lo), q(1, 1024)) <= 0, "gap bracket");
    Q lower = mul(q(1,2), mul(h,h)), upper = mul(qi(2), h);
    Q curvature = kappa.n > 0 ? kappa : qi(0);
    Q points[] = {qi(0), lo, hi, lower, upper, curvature};
    int v[6];
    for (int i = 0; i < 6; ++i) {
        v[i] = sp_variations(&chain, points[i]);
        require(v[i] == read_int(), "Sturm variations");
    }

    /* A square-free root at an endpoint is included in (0,x]. */
    require(v[0]-v[1] == (sp_sign(&p, lo) == 0) && v[0]-v[2] == 1,
            "first positive root");
    require(v[0]-v[3] == (sp_sign(&p, lower) == 0) && v[0]-v[4] >= 1,
            "Cheeger inequalities");
    require(v[0]-v[5] == (sp_sign(&p, curvature) == 0), "curvature gap inequality");
    return (Gap){h, lo, hi};
}
#endif
