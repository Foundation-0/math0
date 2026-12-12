/* Modular Horner evaluation keeps Newton traces bounded even for high degrees. */
static I lift_power(I p, I k) {
    check(0 <= k && k <= 61);
    I m = 1;
    for (I j = 0; j < k; ++j) {
        m = narrow(mul(m, p));
        check(m < (1LL << 62));
    }
    return m;
}

static I lift_eval(Node f, I x, I modulus, I *derivative) {
    I y = 0, z = 0;
    for (int j = len(f)-1; j >= 0; --j) {
        z = mod(add(mul(z, x), y), modulus);
        y = mod(add(mul(y, x), val(f, j)), modulus);
    }
    if (derivative) *derivative = z;
    return y;
}

static void lift_newton(Node r, I p, Node f) {
    check(len(r) == 5);
    I d = val(r, 3), factor = lift_power(p, d);
    Node trace = at(r, 4);
    check(2 <= len(trace) && len(trace) <= 62);
    I old_k = 0, old_x = 0, old_m = 1;
    for (int i = 0; i < len(trace); ++i) {
        Node step = at(trace, i);
        check(len(step) == 2);
        I k = val(step, 0), x = val(step, 1);
        check(d < k && k < 62 && k+d < 62);
        I m = lift_power(p, k), target = lift_power(p, k+d);
        check(0 <= x && x < m);
        I slope;
        check(lift_eval(f, x, target, &slope) == 0);
        check(slope % factor == 0 && (slope / factor) % p != 0);
        if (i) {
            check(k == 2*old_k - d);
            check(x % old_m == old_x);
            /* Verify the Newton equation directly modulo p^(2 old_k). */
            I previous = lift_eval(f, old_x, target, &slope);
            check(mod(add(previous, mul(slope, sub(x, old_x))), target) == 0);
        }
        old_k = k;
        old_m = m;
        old_x = x;
    }
}

static void lift_failure(Node r, I p, Node f) {
    check(len(r) == 7 && val(f, len(f)-1) == 1);
    I x = val(r, 3), e = val(r, 4), d = val(r, 5), k = val(r, 6);
    check(1 <= k && k <= 12 && 0 <= d && d < 61);
    check(0 <= e && e <= 2*d && e < 61);
    I modulus = lift_power(p, k);
    check(modulus <= 4096);
    I m = lift_power(p, (d > e ? d : e) + 1);
    I slope, value = lift_eval(f, x, m, &slope);
    check(wide_order(value, p) == e && wide_order(slope, p) == d);
    for (I y = 0; y < modulus; ++y)
        check(lift_eval(f, y, modulus, NULL) != 0);
}

static void lift_teich(Node r, I p) {
    check(len(r) == 4 && p <= 257 && val(r, 2) > 0);
    I m = lift_power(p, val(r, 2)), w[257];
    Node units = at(r, 3);
    check(len(units) == p-1);
    for (int i = 1; i < p; ++i) {
        w[i] = val(units, i-1);
        check(0 < w[i] && w[i] < m && w[i] % p == i);
        check(powmod(w[i], p-1, m) == 1);
    }
    for (int i = 1; i < p; ++i)
        for (int j = i; j < p; ++j)
            check(mod(mul(w[i], w[j]), m) == w[i*j % p]);
}

enum { LIFT_DIM = 16 };
typedef I LiftMatrix[LIFT_DIM][LIFT_DIM];

static void lift_matrix(Node a, int n, LiftMatrix out) {
    check(len(a) == n);
    for (int i = 0; i < n; ++i) {
        Node row = at(a, i);
        check(len(row) == n);
        for (int j = 0; j < n; ++j)
            out[i][j] = val(row, j);
    }
}

static W lift_norm(const LiftMatrix a, int n) {
    W norm = 0;
    for (int i = 0; i < n; ++i) {
        W sum = 0;
        for (int j = 0; j < n; ++j)
            sum = add(sum, llabs(a[i][j]));
        if (sum > norm) norm = sum;
    }
    return norm;
}

static void lift_hilbert(Node r, int n, I p, I m, const LiftMatrix a) {
    I scale = val(r, 8);
    check(scale > 0);
    LiftMatrix b;
    lift_matrix(at(r, 9), n, b);
    int ones = 0;
    for (int i = 0; i < n; ++i) {
        I rhs = val(at(r, 3), i);
        check(rhs == 0 || rhs == 1);
        if (rhs == 1) ++ones;
        for (int j = 0; j < n; ++j) {
            check(mul(a[i][j], i+j+1) == scale);
            W entry = 0;
            for (int t = 0; t < n; ++t)
                entry = add(entry, mul(a[i][t], b[t][j]));
            check(entry == (i == j ? scale : 0));
        }
    }
    check(ones == 1);
    W numerator = mul(lift_norm(a, n), lift_norm(b, n));
    check(mul(m / p, scale) <= numerator && numerator < mul(m, scale));
}

static void lift_dixon(Node r, I p, bool hilbert) {
    check(len(r) == (hilbert ? 10 : 8));
    int n = len(at(r, 2));
    check(1 <= n && n <= LIFT_DIM);
    LiftMatrix a, inverse;
    lift_matrix(at(r, 2), n, a);
    lift_matrix(at(r, 4), n, inverse);
    Node rhs = at(r, 3), digits = at(r, 5), u = at(r, 6);
    I v = val(r, 7);
    check(len(rhs) == n && len(u) == n && 1 <= len(digits) && len(digits) <= 61);
    check(v > 0 && gcdll(v, p) == 1);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            check(0 <= inverse[i][j] && inverse[i][j] < p);
            I z = 0;
            for (int t = 0; t < n; ++t)
                z = mod(add(z, mul(a[i][t], inverse[t][j])), p);
            check(z == (i == j));
        }
    }

    /* Invertibility makes every canonical prefix solution unique. */
    I x[LIFT_DIM] = {0}, m = 1;
    for (int t = 0; t < len(digits); ++t) {
        Node row = at(digits, t);
        check(len(row) == n);
        I next_m = narrow(mul(m, p));
        check(next_m < (1LL << 62));
        for (int i = 0; i < n; ++i) {
            I digit_i = val(row, i);
            check(0 <= digit_i && digit_i < p);
            x[i] = narrow(add(x[i], mul(m, digit_i)));
        }
        m = next_m;
        for (int i = 0; i < n; ++i) {
            I z = 0;
            for (int j = 0; j < n; ++j)
                z = mod(add(z, mul(a[i][j], x[j])), m);
            check(z == mod(val(rhs, i), m));
        }
    }

    /* Prove uniqueness in the symmetric reconstruction box directly. */
    I g = v;
    check(mul(2, mul(v, v)) < m);
    for (int i = 0; i < n; ++i) {
        I y = val(u, i);
        check(mul(2, mul(y, y)) < m);
        check(mod(sub(mul(v, x[i]), y), m) == 0);
        g = gcdll(g, y);
        W lhs = 0;
        for (int j = 0; j < n; ++j)
            lhs = add(lhs, mul(a[i][j], val(u, j)));
        check(lhs == mul(v, val(rhs, i)));
    }
    check(g == 1);
    if (hilbert) lift_hilbert(r, n, p, m, a);
}

static void verify_lifting(Node r) {
    I tag = val(r, 0), p = val(r, 1);
    check(prime(p));
    if (tag == 30 || tag == 31) {
        Node f = at(r, 2);
        check(2 <= len(f) && len(f) <= 65 && val(f, len(f)-1) != 0);
        if (tag == 30) lift_newton(r, p, f);
        else lift_failure(r, p, f);
    } else if (tag == 32) {
        lift_teich(r, p);
    } else {
        check(tag == 50 || tag == 51);
        lift_dixon(r, p, tag == 51);
    }
}
