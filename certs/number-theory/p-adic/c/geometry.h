/* For input rationals, sums of products have magnitude below 2^125.
   INT_MAX is therefore strictly larger than every finite order here. */
typedef struct { I n, d; } Rational;

static Rational rational(Node row) {
    check(len(row) == 2);
    Rational x = {val(row, 0), val(row, 1)};
    check(x.d > 0 && gcdll(x.n, x.d) == 1);
    return x;
}

static int distance_order(Rational a, Rational b, I p) {
    W top = sub(mul(a.n, b.d), mul(b.n, a.d));
    if (top == 0) return INT_MAX;
    return wide_order(top, p) - wide_order(a.d, p) - wide_order(b.d, p);
}

static void match_order(Node n, int order) {
    if (order == INT_MAX) check(len(n) == 0);
    else check(num(n) == order);
}

static void verify_product(Node row) {
    check(len(row) == 3);
    Rational x = rational(at(row, 1));
    check(x.n != 0);
    I top = llabs(x.n), bottom = x.d, prev = 1;
    Node support = at(row, 2);
    check(len(support) <= 122);
    for (int i = 0; i < len(support); ++i) {
        Node pair = at(support, i);
        check(len(pair) == 2);
        I p = val(pair, 0), e = val(pair, 1);
        check(p > prev && prime(p) && e && llabs(e) <= 61);
        I *part = e > 0 ? &top : &bottom;
        for (int j = 0; j < llabs(e); ++j) {
            check(*part % p == 0);
            *part /= p;
        }
        prev = p;
    }
    check(top == 1 && bottom == 1);
}

static void verify_geometry(Node r) {
    I tag = val(r, 0);
    if (tag == 13) {
        verify_product(r);
        return;
    }
    I p = val(r, 1);
    if (tag == 14) {
        check(len(r) == 3 && prime(p) == val(r, 2));
        return;
    }
    check(prime(p));
    Rational a = rational(at(r, 2));
    if (tag == 10) {
        check(len(r) == 4);
        match_order(at(r, 3), distance_order(a, (Rational){0, 1}, p));
    } else if (tag == 11) {
        check(len(r) == 7);
        Rational b = rational(at(r, 3)), c = rational(at(r, 4));
        int u = distance_order(a, b, p), v = distance_order(b, c, p);
        int w = distance_order(c, a, p);
        Node sides = at(r, 5);
        check(len(sides) == 3);
        match_order(at(sides, 0), u);
        match_order(at(sides, 1), v);
        match_order(at(sides, 2), w);
        int m = u < v ? u : v;
        check(w >= m && (u == v || w == m));
        int mask = (u == m) + 2 * (v == m) + 4 * (w == m);
        check((mask & (mask-1)) != 0 && val(r, 6) == mask);
    } else {
        check(tag == 12 && len(r) == 8);
        I s = val(r, 3), t = val(r, 5);
        int d = distance_order(a, rational(at(r, 4)), p);
        match_order(at(r, 6), d);
        bool inside = d == INT_MAX || d >= t;
        bool outside = d == INT_MAX || d >= s;
        bool ab = s >= t && inside, ba = s <= t && outside;
        I code = ab && ba ? 1 : ab ? 2 : ba ? 3 : 0;
        check(val(r, 7) == code);
    }
}
