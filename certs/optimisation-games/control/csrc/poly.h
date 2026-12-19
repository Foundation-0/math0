/* Rational polynomial certificates. Coefficients are in ascending order. */
#ifndef CONTROL_CERT_POLY_H
#define CONTROL_CERT_POLY_H

enum { PO_DEGREE = 10, PO_BOX_DEGREE = 8, PO_SIZE = PO_DEGREE + 1 };

/* Strict stability needs no epsilon pivot or auxiliary polynomial. A zero
 * first entry already contradicts positivity of the entire first column. */
static int po_routh(int n, const Q *a)
{
    Q row[PO_SIZE][PO_DEGREE / 2 + 1];
    for (int i = 0; i <= n; ++i) {
        int width = (n - i) / 2 + 1;
        for (int j = 0; j < width; ++j) {
            if (i < 2) {
                Q x = a[n - i - 2 * j];
                row[i][j] = signq(a[n]) < 0 ? neg(x) : x;
            } else {
                Q x = row[i - 2][j + 1];
                if (2 * (j + 1) <= n - (i - 1)) {
                    Q ratio = divq(row[i - 1][j + 1], row[i - 1][0]);
                    x = sub(x, mul(row[i - 2][0], ratio));
                }
                row[i][j] = x;
            }
        }
        if (signq(row[i][0]) <= 0)
            return 0;
    }
    return 1;
}

/* Bareiss elimination on the leading k-by-k Hurwitz minor. Row exchanges
 * keep the preceding pivot as divisor, with parity applied at the end. */
static Q po_minor(const Q *a, int n, int k)
{
    Q h[PO_DEGREE][PO_DEGREE];
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j) {
            int power = n - 1 + i - 2 * j;
            h[i][j] = 0 <= power && power <= n ? a[power] : qi(0);
        }

    int odd = 0;
    Q previous = qi(1);
    for (int r = 0; r < k - 1; ++r) {
        int p = r;
        while (p < k && signq(h[p][r]) == 0)
            ++p;
        if (p == k)
            return qi(0);
        if (p != r) {
            odd = !odd;
            for (int j = r; j < k; ++j) {
                Q tmp = h[p][j];
                h[p][j] = h[r][j];
                h[r][j] = tmp;
            }
        }
        Q pivot = h[r][r];
        for (int i = r + 1; i < k; ++i)
            for (int j = r + 1; j < k; ++j) {
                Q x = sub(mul(pivot, h[i][j]), mul(h[i][r], h[r][j]));
                h[i][j] = divq(x, previous);
            }
        previous = pivot;
    }
    return odd ? neg(h[k - 1][k - 1]) : h[k - 1][k - 1];
}

static int po_lienard_chipart(int n, const Q *a)
{
    Q c[PO_SIZE];
    for (int i = 0; i <= n; ++i) {
        if (signq(a[i]) != signq(a[n]))
            return 0;
        c[i] = signq(a[i]) > 0 ? a[i] : neg(a[i]);
    }
    for (int k = 1; k <= n; k += 2)
        if (signq(po_minor(c, n, k)) <= 0)
            return 0;
    return 1;
}

static int po_continuous(int n, const Q *a)
{
    require(signq(a[n]) != 0, "zero leading coefficient");
    int verdict = po_routh(n, a);
    require(verdict == po_lienard_chipart(n, a), "Hurwitz tests disagree");
    return verdict;
}

/* Direct Jury-Marden recursion. Subtract the reflected row times the
 * reflection coefficient, delete the zero constant and rescale to monic. */
static int po_jury(int n, const Q *a)
{
    Q row[PO_SIZE], next[PO_SIZE];
    for (int i = 0; i <= n; ++i)
        row[i] = divq(a[i], a[n]);
    for (int d = n; d > 0; --d) {
        Q r = row[0];
        if (cmp(r, qi(-1)) <= 0 || cmp(r, qi(1)) >= 0)
            return 0;
        if (d == 1)
            break;
        Q lead = sub(qi(1), mul(r, r));
        for (int i = 0; i < d - 1; ++i)
            next[i] = divq(sub(row[i + 1], mul(r, row[d - 1 - i])), lead);
        for (int i = 0; i < d - 1; ++i)
            row[i] = next[i];
        row[d - 1] = qi(1);
    }
    return 1;
}

/* Homogeneous Horner evaluation of (1-s)^n p((1+s)/(1-s)). A vanishing
 * leading term means p(-1)=0. Testing the lower degree would lose a root. */
static int po_cayley(int n, const Q *a)
{
    Q b[PO_SIZE], minus[PO_SIZE];
    b[0] = a[n];
    minus[0] = qi(1);
    for (int d = 1; d <= n; ++d) {
        b[d] = minus[d] = qi(0);
        for (int j = d; j >= 1; --j) {
            minus[j] = sub(minus[j], minus[j - 1]);
            b[j] = add(add(b[j], b[j - 1]), mul(a[n - d], minus[j]));
        }
        b[0] = add(b[0], a[n - d]);
    }
    return signq(b[n]) != 0 && po_continuous(n, b);
}

/* Check both the real part and the coefficient of i*omega in Q. */
static void po_crossing(int n, const Q *a, Q omega2)
{
    require(signq(omega2) > 0, "nonpositive squared frequency");
    Q part[2] = {qi(0), qi(0)};
    for (int i = n; i >= 0; --i)
        part[i % 2] = sub(a[i], mul(omega2, part[i % 2]));
    require(!signq(part[0]) && !signq(part[1]), "missing imaginary-axis root");
}

static void po_read_coeffs(int n, Q *a)
{
    for (int i = 0; i <= n; ++i)
        a[i] = read_q();
}

static void po_intervals(int n, Q *lo, Q *hi)
{
    po_read_coeffs(n, lo);
    po_read_coeffs(n, hi);
    for (int i = 0; i <= n; ++i)
        require(signq(lo[i]) > 0 && cmp(lo[i], hi[i]) <= 0, "invalid interval");
}

static int po_corners(int n, const Q *lo, const Q *hi, Q corner[4][PO_SIZE])
{
    static const char pattern[4][5] = {"LLHH", "HHLL", "HLLH", "LHHL"};
    int count = 0;
    for (int j = 0; j < 4; ++j) {
        for (int i = 0; i <= n; ++i)
            corner[j][i] = pattern[j][i % 4] == 'H' ? hi[i] : lo[i];
        int stable = po_continuous(n, corner[j]);
        require(stable == read_int(0, 1), "incorrect corner verdict");
        count += stable;
    }
    return count;
}

static void po_box(void)
{
    int n = read_int(1, PO_BOX_DEGREE);
    Q lo[PO_SIZE], hi[PO_SIZE], corner[4][PO_SIZE];
    po_intervals(n, lo, hi);
    int good = po_corners(n, lo, hi, corner);

    /* Count masks even for zero-width intervals. The finite enumeration
     * is a check on the four tests, not a proof over the full box. */
    int size = 1 << (n + 1);
    int count = 0;
    for (int bits = 0; bits < size; ++bits) {
        Q a[PO_SIZE];
        for (int i = 0; i <= n; ++i)
            a[i] = bits & (1 << i) ? hi[i] : lo[i];
        count += po_continuous(n, a);
    }
    require(count == read_int(0, size), "incorrect stable vertex count");
    require((count == size) == (good == 4), "corner and vertex tests disagree");
    int index = read_int(0, 4);
    Q omega2 = read_q();
    if (index == 0)
        require(!signq(omega2), "missing corner index");
    else
        po_crossing(n, corner[index - 1], omega2);
}

static Q po_delta2(const Q *a)
{
    return sub(mul(a[1], a[2]), mul(a[0], a[3]));
}

static void po_segment(int dip)
{
    Q lo[4], hi[4], slope[4], corner[4][PO_SIZE];
    po_intervals(3, lo, hi);
    for (int i = 0; i < 4; ++i)
        slope[i] = sub(hi[i], lo[i]);

    /* Delta2(t) = c + b*t + a*t^2 on the positive cubic segment. */
    Q c = po_delta2(lo);
    Q end = po_delta2(hi);
    Q a = po_delta2(slope);
    Q b = sub(sub(end, c), a);
    Q minimum = cmp(c, end) < 0 ? c : end;
    if (signq(a) > 0 && signq(b) < 0 && cmp(neg(b), add(a, a)) < 0)
        minimum = sub(c, divq(mul(b, b), mul(qi(4), a)));
    require(signq(minimum) == (dip ? -1 : 1) && eq(minimum, read_q()), "invalid segment minimum");
    require(po_continuous(3, lo) && po_continuous(3, hi), "unstable endpoint");
    require(po_corners(3, lo, hi, corner) < 4, "box has no failing corner");
}

/* Opposite damping signs yield identical round-to-nearest binary64 input.
 * Every rounded coefficient is a positive normal power of two. The smaller
 * of its two adjacent gaps is 2^-53 times the coefficient. */
static void po_edge(void)
{
    Q d = read_q();
    Q r = qi(65536);
    Q square = mul(r, r);
    Q tiny = divq(qi(1), mul(square, qi(128)));
    require(eq(d, tiny) || eq(d, neg(tiny)), "wrong damping");
    Q p[4], rounded[4];
    po_read_coeffs(3, p);
    po_read_coeffs(3, rounded);

    /* (s+R)(s^2+d*s+R^2), with nonreal pair of real part -d/2. */
    Q base[4] = {mul(square, r), square, r, qi(1)};
    Q shift[4] = {qi(0), mul(r, d), d, qi(0)};
    Q scale = mul(square, qi(1 << 22));
    for (int i = 0; i < 4; ++i) {
        require(eq(p[i], add(base[i], shift[i])), "edge factorization");
        require(eq(rounded[i], base[i]), "incorrect rounded polynomial");
        Q diff = sub(p[i], rounded[i]);
        Q radius = divq(rounded[i], scale);
        require(cmp(diff, neg(radius)) > 0 && cmp(diff, radius) < 0,
                "outside strict rounding cell");
    }
    int stable = po_continuous(3, p);
    require(stable == (signq(d) > 0) && stable == read_int(0, 1), "incorrect edge verdict");
    require(!po_continuous(3, rounded), "rounded polynomial is strictly stable");
    po_crossing(3, rounded, square);
}

/* Both cubics are monic with a2=3. Only a1 needs rounding. Within
 * (1,2) successive normal binary64 values are spaced exactly 2^-52. */
static void po_flip(void)
{
    Q a[4], r[4];
    a[0] = read_q();
    a[1] = read_q();
    a[2] = qi(3);
    a[3] = qi(1);
    memcpy(r, a, sizeof a);
    r[1] = read_q();
    require(eq(a[0], qi(4)) || eq(a[0], qi(5)), "unexpected cubic constant");
    const I unit = (I)1 << 52;
    Q scale = {unit, 1};
    Q m = mul(r[1], scale);
    require(m.d == 1 && m.n > unit && m.n < 2 * unit,
            "unrepresentable rounded entry");
    Q twice = mul(mul(qi(2), scale), sub(a[1], r[1]));
    require(cmp(twice, qi(-1)) > 0 && cmp(twice, qi(1)) < 0, "wrong nearest value");
    Q original = po_delta2(a), stored = po_delta2(r);
    require(eq(original, read_q()) && eq(stored, read_q()), "second determinant");
    require(magnitude(original.n) == 1 && original.d == 8 * unit &&
            magnitude(stored.n) == 1 && stored.d == unit, "wrong determinant gaps");
    require(signq(original) * signq(stored) == -1, "no strict flip");
    int exact_stable = po_continuous(3, a);
    require(exact_stable != po_continuous(3, r), "no Hurwitz flip");

    /* Write the real companion eigenvalue as -3+t. The shifted polynomial
     * is t^3 - 6t^2 + (9+q)t - u, where q=r[1] and the fused operation
     * u=3q-a0 is exactly representable. One Newton step from 0 evaluates
     * RN(u/RN(9+q)). D/2^52 is the rounded slope, N/2^108 the step size. */
    Q d = read_q();
    Q n = read_q();
    require(d.d == 1 && d.n > 10 * unit && d.n < 11 * unit &&
            n.d == 1 && n.n > unit && n.n < 2 * unit, "invalid Newton scales");
    I h = 9 * unit + m.n;
    require(d.n % 8 == 0 && magnitude(h - d.n) < 4, "slope rounding cell");
    const I target = (I)1 << 108;
    require(2 * magnitude(product(d.n, n.n) - target) < d.n, "step rounding cell");

    /* The previous bounds put both products below 2^109. An unrounded
     * slope gives an error below 1/4 ulp. At the root |t| < 2^-55,
     * |6t^2-t^3|/(9+q) < 2^-110 adds less than another 1/4 ulp.
     * By Vieta the conjugate real part rounds to -sign(u) N/2^109. */
    require(4 * magnitude(product(h, n.n) - target) < h, "root rounding cell");
    I pair_numerator = signq(stored) > 0 ? -n.n : n.n;
    require((pair_numerator > 0) == exact_stable, "no companion sign reversal");
}

static int verify_poly(const char *tag)
{
    int ct = strcmp(tag, "CT") == 0;
    if (ct || strcmp(tag, "DT") == 0) {
        int n = read_int(1, PO_DEGREE);
        Q a[PO_SIZE];
        po_read_coeffs(n, a);
        require(signq(a[n]) != 0, "zero leading coefficient");
        int stable = ct ? po_continuous(n, a) : po_jury(n, a);
        if (!ct)
            require(stable == po_cayley(n, a), "Schur tests disagree");
        require(stable == read_int(0, 1), "incorrect stability verdict");
    } else if (strcmp(tag, "BOX") == 0) {
        po_box();
    } else if (strcmp(tag, "SEG") == 0) {
        po_segment(0);
    } else if (strcmp(tag, "DIP") == 0) {
        po_segment(1);
    } else if (strcmp(tag, "FLIP") == 0) {
        po_flip();
    } else if (strcmp(tag, "EDGE") == 0) {
        po_edge();
    } else {
        return 0;
    }
    return 1;
}

#endif
