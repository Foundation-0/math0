/* Check the claimed polygon by supporting lines, with no hull construction. */
static void verify_polygon(Node r, int p, Node f, int n) {
    check(len(r) == 10 && val(f, n) != 0);
    Node g = at(r, 4), edges = at(r, 7);
    I c = val(r, 3), k = val(r, 5);
    check(len(g) == n + 1 && llabs(c) <= (n <= 24 ? 4 : 1));
    check(0 <= k && k <= 7);
    if (k) {
        check(c == 1 && p <= n + 1);
        int stride = 1;
        for (int i = 1; i < k; ++i) {
            stride *= p;
            check(stride <= n);
        }
        check((p - 1) * stride == n);
        for (int i = 0; i <= n; ++i)
            check(val(f, i) == (i % stride == 0));
    }

    /* Horner evaluation of f at the polynomial X+c. */
    W y[65] = {0};
    for (int i = n; i >= 0; --i) {
        for (int j = n - i; j > 0; --j)
            y[j] = add(y[j-1], mul(c, y[j]));
        y[0] = add(val(f, i), mul(c, y[0]));
    }

    int h[65], z = n;
    bool eisenstein = n > 0;
    for (int i = n; i >= 0; --i) {
        I a = val(g, i);
        check(y[i] == a);
        h[i] = a ? vp(a, p) : -1;
        if (a) z = i;
        if (i == n) eisenstein &= h[i] == 0;
        else if (i == 0) eisenstein &= h[i] == 1;
        else eisenstein &= h[i] != 0;
    }
    check(val(r, 6) == z && len(edges) <= n);
    int left = z, last_rise = 0, last_run = 0;
    for (int e = 0; e < len(edges); ++e) {
        Node edge = at(edges, e);
        check(len(edge) == 9 && val(edge, 0) == left && val(edge, 1) == h[left]);
        I endpoint = val(edge, 2);
        check(left < endpoint && endpoint <= n);
        int right = (int)endpoint;
        check(h[right] >= 0 && val(edge, 3) == h[right]);
        /* Indices and valuations are at most 64, so int products fit. */
        int rise = h[right] - h[left], run = right - left;
        if (e) check(last_rise * run < rise * last_run);
        for (int i = left + 1; i < right; ++i)
            if (h[i] >= 0) check((h[i] - h[left]) * run >= rise * (i - left));
        I scale = gcdll(rise, run);
        check(val(edge, 4) == run);
        check(val(edge, 5) == rise / scale && val(edge, 6) == run / scale);
        check(val(edge, 7) == -rise / scale && val(edge, 8) == run / scale);
        left = right;
        last_rise = rise;
        last_run = run;
    }
    check(left == n);
    bool dumas = z == 0 && len(edges) == 1 && gcdll(h[n] - h[0], n) == 1;
    check(val(r, 8) == eisenstein && val(r, 9) == dumas);
}

/* For a nonzero integral root x of sum a_i X^i, a_0 must be divisible
   by x. Replace a_1 by a_1 + a_0/x and repeat to avoid powers of x. */
static bool series_root(Node f, int p, I t, I x) {
    W carry = val(f, 0);
    if (!x) return carry == 0;
    for (int i = 1; i <= len(f); ++i) {
        if (carry % x != 0) return false;
        I a = i == len(f) ? t : val(f, i);
        W coefficient = sub(a, mul(p, val(f, i-1)));
        carry = add(carry / x, coefficient);
    }
    return carry == 0;
}

static void verify_series(Node r, int p, Node f, int n) {
    check(len(r) == 7);
    I t = val(r, 3);
    int minimum = INT_MAX, last = -1;
    for (int i = 0; i <= n + 1; ++i) {
        I a = i == n + 1 ? t : val(f, i);
        if (a) {
            int order = vp(a, p);
            if (order <= minimum) {
                minimum = order;
                last = i;
            }
        }
    }
    check(last >= 0 && val(r, 4) == minimum && val(r, 5) == last);
    Node roots = at(r, 6);
    check(len(roots) == 0 || len(roots) == last);
    for (int i = 0; i < len(roots); ++i) {
        I x = val(roots, i);
        if (i) check(val(roots, i-1) < x);
        check(series_root(f, p, t, x));
    }
}

static void verify_polygons(Node r) {
    I tag = val(r, 0), p = val(r, 1);
    Node f = at(r, 2);
    check(p <= INT_MAX && prime(p) && len(f) >= 1 && len(f) <= 65);
    if (tag == 20) verify_polygon(r, (int)p, f, len(f) - 1);
    else {
        check(tag == 21);
        verify_series(r, (int)p, f, len(f) - 1);
    }
}
