/* Complete support, Hilbert reciprocity, and diagonal quadratic forms. */

static int local_strip(I *x, I p) {
    int odd = 0;
    check(*x != 0 && p > 1);
    while (*x % p == 0) {
        *x /= p;
        odd ^= 1;
    }
    return odd;
}

/* Divide through the original inputs. In a pair record divide the claimed
   squarefree representatives in parallel, once per odd exponent. */
static void local_support(Node rows, const I *a, int n, const I *reduced) {
    I rest[5], kernel[5];
    check(len(rows) >= 2 && val(at(rows, 0), 0) == 0 && val(at(rows, 1), 0) == 2);
    for (int j = 0; j < n; ++j) {
        check(a[j] != 0);
        rest[j] = a[j];
        if (reduced) kernel[j] = reduced[j];
    }
    I last = 0;
    for (int i = 1; i < len(rows); ++i) {
        I p = val(at(rows, i), 0);
        check(p > last && prime(p));
        last = p;
        bool used = (p == 2);
        for (int j = 0; j < n; ++j) {
            if (rest[j] % p == 0) used = true;
            if (local_strip(&rest[j], p) && reduced) {
                check(kernel[j] % p == 0);
                kernel[j] /= p;
            }
        }
        check(used);
    }
    for (int j = 0; j < n; ++j) {
        check(rest[j] == 1 || rest[j] == -1);
        if (reduced) check(kernel[j] == rest[j]);
    }
}

/* Return the symbol. Optional trace contains exponents modulo two,
   local units, and the three contributions to the sign. */
static int local_symbol(I a, I b, I p, I *trace) {
    int i = 0, j = 0, s, t = 0, w = 0;
    I u, v;
    if (!p) {
        u = a < 0 ? -1 : 1;
        v = b < 0 ? -1 : 1;
        s = (u < 0 && v < 0);
    } else {
        i = local_strip(&a, p);
        j = local_strip(&b, p);
        I m = p == 2 ? 8 : p;
        u = mod(a, m);
        v = mod(b, m);
        if (p == 2) {
            s = (u % 4 == 3 && v % 4 == 3);
            t = i && (v == 3 || v == 5);
            w = j && (u == 3 || u == 5);
        } else {
            s = i && j && p % 4 == 3;
            t = i && powmod(v, p / 2, p) != 1;
            w = j && powmod(u, p / 2, p) != 1;
        }
    }
    int sign = (s ^ t ^ w) ? -1 : 1;
    if (trace) {
        I row[9] = {p, i, j, u, v, s, t, w, sign};
        memcpy(trace, row, sizeof row);
    }
    return sign;
}

static bool local_square(I a, I p) {
    if (p == 0) return a > 0;
    if (local_strip(&a, p)) return false;
    if (p == 2) return mod(a, 8) == 1;
    return powmod(mod(a, p), p / 2, p) == 1;
}

static void local_pair(Node r) {
    check(len(r) == 6);
    I inputs[] = {val(r, 1), val(r, 2)};
    I reduced[] = {val(r, 3), val(r, 4)};
    Node rows = at(r, 5);
    local_support(rows, inputs, 2, reduced);
    int sign = 1;
    for (int i = 0; i < len(rows); ++i) {
        Node row = at(rows, i);
        I p = val(row, 0), trace[9];
        check(len(row) == 9);
        sign *= local_symbol(reduced[0], reduced[1], p, trace);
        for (int k = 1; k < 9; ++k) check(val(row, k) == trace[k]);
    }
    check(sign == 1);
}

static void local_zero(Node point, const I *a, int n, I p) {
    check(len(point) == n);
    W total = 0;
    I g = p;
    for (int i = 0; i < n; ++i) {
        I x = val(point, i);
        if (p) check(x >= 0 && x < p);
        else check(llabs(x) < (1LL << 55));
        g = gcdll(g, llabs(x));
        total = add(total, mul(a[i], mul(x, x)));
    }
    check(g == 1);
    check(p ? mod(total, p) == 0 : total == 0);
}

static void local_form(Node r) {
    check(len(r) == 5);
    Node coeff = at(r, 1), sol = at(r, 2), rows = at(r, 3), bad = at(r, 4);
    int n = len(coeff);
    check(n >= 3 && n <= 5);
    int negatives = 0;
    I a[5], det = 1;
    for (int i = 0; i < n; ++i) {
        a[i] = val(coeff, i);
        check(a[i] != 0 && llabs(a[i]) <= 4095);
        negatives += a[i] < 0;
        det = narrow(mul(det, a[i]));
    }
    local_support(rows, a, n, NULL);
    int obstruction_count = 0, product = 1;
    for (int i = 0; i < len(rows); ++i) {
        Node row = at(rows, i);
        check(len(row) == 6);
        I p = val(row, 0);
        int c = 1;
        for (int j = 1; j < n; ++j) {
            for (int k = 0; k < j; ++k) c *= local_symbol(a[j], a[k], p, NULL);
        }
        product *= c;
        bool square = local_square(det, p);
        int ternary = 0;
        bool iso;
        if (n == 3) {
            I x = narrow(mul(-a[0], a[1])), y = narrow(mul(-a[0], a[2]));
            ternary = local_symbol(x, y, p, NULL);
            iso = c == local_symbol(-1, -det, p, NULL);
            check(iso == (ternary == 1));
        } else if (p == 0) {
            iso = negatives > 0 && negatives < n;
        } else if (n == 4 && square) {
            iso = c == (p == 2 ? -1 : 1);
        } else {
            iso = true;
        }
        check(val(row, 1) == c && val(row, 2) == square);
        check(val(row, 3) == ternary && val(row, 4) == iso);
        if (p) local_zero(at(row, 5), a, n, p);
        else check(len(at(row, 5)) == 0);
        if (!iso) {
            check(val(bad, obstruction_count) == p);
            ++obstruction_count;
        }
    }
    check(product == 1 && len(bad) == obstruction_count);
    if (n == 3) check(obstruction_count % 2 == 0);
    if (obstruction_count) check(len(sol) == 0);
    else local_zero(sol, a, n, 0);
}

static void verify_local(Node r) {
    if (val(r, 0) == 40) local_pair(r);
    else {
        check(val(r, 0) == 41);
        local_form(r);
    }
}
