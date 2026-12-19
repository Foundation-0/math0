#ifndef ITC_CONES_H
#define ITC_CONES_H
#include "exact.h"

/* Masks have bits A=1,...,E=16. Ignore H(empty) in coefficient arrays. */
typedef struct { int i, j, k; } CoRule;

static int co_rules(int n, CoRule rules[85]) {
    int full = (1 << n) - 1, m = 0;
    for (int i = 1; i <= full; i *= 2)
        rules[m++] = (CoRule){i, i, full - i};
    for (int i = 1; i <= full; i *= 2)
        for (int j = 2*i; j <= full; j *= 2)
            for (int k = 0; k <= full; k++)
                if (!(k & (i|j))) rules[m++] = (CoRule){i, j, k};
    return m;
}

static Q co_eval(const Q *h, CoRule e) {
    return sub(add(h[e.i|e.k], h[e.j|e.k]), add(h[e.i|e.j|e.k], h[e.k]));
}

static void co_zero(Q *p) {
    for (int i = 0; i < 32; i++) p[i] = z(0);
}

static void co_cmi(Q *p, int i, int j, int k, Q weight) {
    p[i|k] = add(p[i|k], weight);
    p[j|k] = add(p[j|k], weight);
    p[i|j|k] = sub(p[i|j|k], weight);
    if (k) p[k] = sub(p[k], weight);
}

static void co_target(Q *p, bool copy) {
    co_zero(p);
    if (copy) {
        co_cmi(p, 1, 2, 0, z(1));
        co_cmi(p, 1, 12, 0, z(1));
        co_cmi(p, 4, 8, 1, z(3));
        co_cmi(p, 4, 8, 2, z(1));
        co_cmi(p, 4, 8, 0, z(-2));
    } else {
        co_cmi(p, 1, 2, 4, z(1));
        co_cmi(p, 1, 2, 8, z(1));
        co_cmi(p, 4, 8, 0, z(1));
        co_cmi(p, 1, 2, 0, z(-1));
    }
}

static Q co_score(const Q *h, bool copy) {
    Q p[32], s = z(0);
    co_target(p, copy);
    for (int i = 1; i <= 15; i++) s = add(s, mul(h[i],p[i]));
    return s;
}

static int co_popcount(int mask) {
    int count = 0;
    for (; mask; mask &= mask-1) count++;
    return count;
}

static void co_vector(const Q *v, int len) {
    CHECK(len >= 2);
    int n = integer(v[0], 2, 4), mode = integer(v[1], 0, 3);
    int full = (1 << n) - 1;
    CoRule rules[85];
    int m = co_rules(n, rules);
    CHECK(len == 2 + full + m + (mode == 3));
    Q h[16];
    h[0] = z(0);
    for (int i = 1; i <= full; i++) h[i] = v[1+i];
    for (int a = 0; a < m; a++) {
        Q s = co_eval(h, rules[a]);
        CHECK(eq(s, v[2+full+a]));
        if (a == n && mode == 1) {
            CHECK(eq(s, q(-1, 10000000)));
        } else if (a == 0 && mode == 2) {
            CHECK(eq(s, z(-1)));
        } else {
            CHECK(s.n >= 0);
        }
    }
    if (mode == 3) {
        CHECK(n == 4);
        for (int i = 1; i <= 15; i++) {
            int bits = co_popcount(i);
            int rank = (i == 3 || bits >= 3) ? 4 : bits + 1;
            CHECK(eq(h[i], z(rank)));
        }
        Q gap = co_score(h, true);
        CHECK(eq(gap, z(-1)) && eq(v[len-1], gap));
    }
}

/* Expand a dual vector into entropy coordinates, including all lifted masks. */
static void co_combine(Q *sum, const CoRule *rules, int m, const Q *weights) {
    co_zero(sum);
    for (int t = 0; t < m; t++) {
        CHECK(weights[t].n >= 0);
        CoRule e = rules[t];
        co_cmi(sum, e.i, e.j, e.k, weights[t]);
    }
}

static void co_cover(const Q *v, int len) {
    CHECK(len >= 4);
    int n = integer(v[0], 2, 4), form = integer(v[1], 0, 4);
    int k = integer(v[2], 1, 64), r = integer(v[3], 1, 64);
    int full = (1 << n)-1;
    CoRule rules[85];
    int m = co_rules(n, rules);
    CHECK(len == 4+r+full+m);
    int sets[64], counts[4] = {0};
    for (int t = 0; t < r; t++) {
        sets[t] = integer(v[4+t], 1, full);
        for (int i = 0; i < n; i++) counts[i] += (sets[t] >> i) & 1;
    }
    for (int i = 0; i < n; i++) CHECK(counts[i] == k);
    if (form == 0) CHECK(r == 1 && sets[0] == full);
    if (form == 1) CHECK(r == 2 && sets[0] == 1 && sets[1] == full-1);
    if (form == 2 || form == 4) {
        CHECK(r == n);
        for (int i = 0; i < n; i++) CHECK(sets[i] == full - (1 << i));
    }
    Q target[32], sum[32];
    co_zero(target);
    if (form == 0) {
        target[full] = z(1);
        int prev = 0;
        for (int i = 0; i < n; i++) {
            int next = prev | (1 << i);
            target[next] = sub(target[next], z(1));
            if (prev) target[prev] = add(target[prev], z(1));
            prev = next;
        }
    } else {
        int scale = (form == 2) ? k : 1;
        target[full] = q(-k, scale);
        for (int t = 0; t < r; t++)
            target[sets[t]] = add(target[sets[t]], q(1, scale));
    }
    co_combine(sum, rules, m, v+4+r+full);
    Q iid = z(0);
    for (int i = 1; i <= full; i++) {
        CHECK(eq(target[i], v[3+r+i]) && eq(target[i], sum[i]));
        iid = add(iid, mul(target[i], z(co_popcount(i))));
    }
    CHECK(iid.n == 0);
}

static void co_lift(const Q *v, int len, bool copy) {
    CHECK(len == 100 + (copy ? 5 : 3));
    Q target[32], sum[32];
    co_target(target, copy);
    for (int i = 1; i <= 15; i++) CHECK(eq(target[i], v[i-1]));
    CoRule rules[85];
    int m = co_rules(5, rules);
    CHECK(m == 85);
    co_combine(sum, rules, m, v+15);
    const Q *w = v+100;
    if (copy) {
        for (int j = 0; j < 4; j++) {
            int s = 4*j;
            sum[s|16] = add(sum[s|16], w[j]);
            sum[s|1] = sub(sum[s|1], w[j]);
        }
        co_cmi(sum, 16, 3, 12, w[4]);
    } else {
        sum[16] = add(sum[16], w[0]);
        co_cmi(sum, 1, 2, 0, neg(w[0]));
        for (int i = 1; i <= 2; i++) {
            sum[16|i] = add(sum[16|i], w[i]);
            sum[i] = sub(sum[i], w[i]);
        }
    }
    for (int i = 1; i < 32; i++) CHECK(eq(sum[i], target[i]));
}

/* Reduce the linear maps over F_2 by highest pivot. */
static int co_rank(int groups, int mask, const int *sizes, const int *rows) {
    int pivots[6] = {0}, r = 0, pos = 0;
    for (int j = 0; j < groups; j++) {
        for (int i = 0; i < sizes[j]; i++) {
            int x = rows[pos++];
            if (!(mask & (1 << j))) continue;
            for (int b = 5; b >= 0; b--) {
                if (!(x & (1 << b))) continue;
                if (pivots[b]) {
                    x ^= pivots[b];
                } else {
                    pivots[b] = x;
                    r++;
                    break;
                }
            }
        }
    }
    return r;
}

static void co_subspace(const Q *v, int len) {
    CHECK(len >= 2);
    int n = integer(v[0], 2, 4), r = integer(v[1], 1, 6);
    CHECK(len >= 2+n);
    int sizes[4], rows[16], m = 0;
    for (int i = 0; i < n; i++) m += (sizes[i] = integer(v[2+i], 1, 4));
    int full = (1 << n) - 1;
    CHECK(len == 2+n+m+1+full+(n == 4 ? 2 : 0));
    for (int i = 0; i < m; i++) rows[i] = integer(v[2+n+i], 1, (1 << r)-1);
    int distance = m;
    for (int x = 1; x < (1 << r); x++) {
        int weight = 0;
        for (int i = 0; i < m; i++) weight += co_popcount(rows[i] & x) & 1;
        if (weight < distance) distance = weight;
    }
    CHECK(distance > 0 && eq(v[2+n+m], z(distance)));
    Q h[16];
    h[0] = z(0);
    for (int mask = 1; mask <= full; mask++) {
        h[mask] = z(co_rank(n, mask, sizes, rows));
        CHECK(eq(h[mask], v[2+n+m+mask]));
    }
    CHECK(eq(h[full], z(r)));
    CoRule rules[85];
    int n_rules = co_rules(n, rules);
    for (int j = 0; j < n_rules; j++) CHECK(co_eval(h,rules[j]).n >= 0);
    if (n == 4) {
        Q ing = co_score(h, false), zy = co_score(h, true);
        CHECK(ing.n >= 0 && zy.n >= 0 && eq(v[len-2], ing) && eq(v[len-1], zy));
    }
}

/* A four-atom entropy becomes rational after exponentiation by 4 log(2). */
static Q co_exp4(const Q *b, int i, int j, int k) {
    return divq(mul(b[i|k], b[j|k]), mul(b[i|j|k], b[k]));
}

static void co_nonlinear(const Q *v, int len) {
    CHECK(len == 10);
    int atoms[4];
    for (int i = 0; i < 4; i++) {
        atoms[i] = integer(v[i], 0, 15);
        int c = (atoms[i] >> 2) & 1, d = atoms[i] >> 3;
        CHECK((atoms[i] & 1) == (c & d));
        CHECK(((atoms[i] >> 1) & 1) == (c | d));
        CHECK(i == 0 || atoms[i] > atoms[i-1]);
    }
    Q b[16];
    for (int s = 0; s < 16; s++) {
        Q product = z(1);
        for (int i = 0; i < 4; i++) {
            int multiplicity = 0;
            for (int j = 0; j < 4; j++)
                multiplicity += ((atoms[i] ^ atoms[j]) & s) == 0;
            product = mul(product, q(4, multiplicity));
        }
        b[s] = product;
    }
    Q ab = co_exp4(b,1,2,0), ac = co_exp4(b,1,2,4), ad = co_exp4(b,1,2,8);
    Q cd = co_exp4(b,4,8,0);
    CHECK(eq(v[4], ab) && eq(v[5], ac) && eq(v[6], ad) && eq(v[7], cd));
    Q ing = divq(mul(mul(ac,ad),cd), ab);
    CHECK(cmp(ing, z(1)) < 0);
    Q zy = mul(ab, co_exp4(b,1,12,0));
    zy = mul(zy, power(co_exp4(b,4,8,1),3));
    zy = divq(mul(zy, co_exp4(b,4,8,2)), power(cd,2));
    CHECK(cmp(zy,z(1)) >= 0 && eq(v[8],ing) && eq(v[9],zy));
}

static bool cones(const char *kind, const char *name, const Q *v, int n) {
    (void)name;
    if (!strcmp(kind, "shannon")) co_vector(v,n);
    else if (!strcmp(kind, "farkas")) co_cover(v,n);
    else if (!strcmp(kind, "zy")) co_lift(v,n,true);
    else if (!strcmp(kind, "ingleton")) co_lift(v,n,false);
    else if (!strcmp(kind, "subspace")) co_subspace(v,n);
    else if (!strcmp(kind, "nonlinear")) co_nonlinear(v,n);
    else return false;
    return true;
}
#endif
