#!/usr/bin/env python3
"""Finite Weil, Jensen and Euler certificates. No input files or numerical roots."""

from fractions import Fraction as Q
from itertools import combinations, count, product
from math import comb, factorial, prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def rational(x):
    if type(x) not in (int, Q):
        raise TypeError("expected integer or Fraction")
    return Q(x)


def convolution(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i + j] += u * v
    return c


def det(matrix):
    n = len(matrix)
    a = [list(map(rational, row)) for row in matrix]
    check(all(len(row) == n for row in a), "square matrix")
    d = Q(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            d = -d
        d *= a[j][j]
        for i in range(j + 1, n):
            if a[i][j]:
                t = a[i][j] / a[j][j]
                for k in range(j + 1, n):
                    a[i][k] -= t * a[j][k]
    return d


def minors(matrix):
    n = len(matrix)
    check(all(len(row) == n for row in matrix), "square form")
    check(all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i)),
          "symmetric form")
    return {idx: det([[matrix[i][j] for j in idx] for i in idx])
            for k in range(1, n + 1) for idx in combinations(range(n), k)}


def psd(matrix):
    return all(d >= 0 for d in minors(matrix).values())


def lower_bound(ds):
    """Least positive eigenvalue bound for nonzero positive semidefinite forms."""
    check(min(ds.values()) >= 0, "bound requires positivity")
    rank = max(len(i) for i, d in ds.items() if d)
    trace = sum(d for i, d in ds.items() if len(i) == 1)
    return rank, sum(d for i, d in ds.items() if len(i) == rank) / trace**(rank-1)


def newton(p):
    """p is ascending in T, with p(0)=1. Yield S_0,S_1,... for reciprocal roots."""
    p = tuple(map(rational, p))
    m = len(p) - 1
    check(m > 0 and p[0] == 1, "Newton normalization")
    s = [Q(m)]
    yield s[0]
    for k in count(1):
        s.append(-sum(p[j] * (k if k == j else s[k-j])
                      for j in range(1, min(m, k) + 1)))
        yield s[-1]


def traces(p, k):
    stream = newton(p)
    return [next(stream) for _ in range(k + 1)]


def reciprocal(p, q):
    g = (len(p) - 1) // 2
    return (type(q) is int and q > 1 and g > 0 and len(p) == 2*g+1 and p[0] == 1
            and all(p[2*g-j] == q**(g-j) * p[j] for j in range(g)))


def weil(s, q, n):
    return [[q**min(i, j) * s[abs(i-j)] for j in range(n+1)] for i in range(n+1)]


def hankels(s, q, g):
    # Each trace node alpha+q/alpha occurs once per reciprocal pair.
    u = [sum(comb(k, j) * q**min(j, k-j) * s[abs(2*j-k)]
             for j in range(k+1)) / Q(2) for k in range(2*g+1)]
    return ([[u[i+j] for j in range(g)] for i in range(g)],
            [[4*q*u[i+j]-u[i+j+2] for j in range(g)] for i in range(g)])


def li(s, q, n):
    return s[0] - s[2*n] / Q(q**n)


def obstruction(p, q):
    """None on the circle, otherwise earliest finite certificates in the text."""
    check(reciprocal(p, q), "reciprocity required")
    m = len(p) - 1
    s = traces(p, 2*m)
    h, local = hankels(s, q, m//2)
    ds = minors(weil(s, q, m-1))
    negatives = [(idx[-1], len(idx), idx, d) for idx, d in ds.items() if d < 0]
    check((not negatives) == (psd(h) and psd(local)), "Hankel agreement")
    if not negatives:
        return None
    first = min(negatives)
    at_first = min((d, idx) for n, _, idx, d in negatives if n == first[0])
    lag = None
    seq = newton(p)
    next(seq)
    for k in count(1):
        sk = next(seq)
        delta = m*m*q**k - sk**2
        if lag is None and delta < 0:
            lag = (k, delta)
        if k % 2 == 0:
            value = m - sk / Q(q**(k//2))
            if value < 0:
                check(lag is not None, "Li failure forces bad lag")
                return first, at_first, lag, (k//2, value)


def mod_f(a, f):
    """Remainder modulo monic f over the five-element field, padded to degree < d."""
    d = len(f) - 1
    check(f[-1] == 1, "monic modulus")
    v = list(a) + [0] * max(0, d-len(a))
    for k in range(len(v) - 1, d-1, -1):
        for j in range(d):
            v[k-d+j] -= v[k] * f[j]
    return [x % 5 for x in v[:d]]


def norm5(h, f):
    # Determinant of multiplication in F_5[x]/f, with images recorded as rows.
    rows = [mod_f([0]*i + list(h), f) for i in range(len(f)-1)]
    value = det(rows)
    check(value.denominator == 1, "integral matrix determinant")
    return value.numerator % 5


def numerator(f):
    check(norm5([i*f[i] for i in range(1, len(f))], f) != 0, "squarefree f")
    out, census = [], []
    for d in range(len(f)-1):
        signs = [(0, 1, -1, -1, 1)[norm5(h + (1,), f)]
                 for h in product(range(5), repeat=d)]
        out.append(sum(signs))
        census.append(tuple(signs.count(e) for e in (1, 0, -1)))
    return out, census


def points(f, degree):
    check(degree in (1, 2), "field degree")
    field = list(product(range(5), range(1 if degree == 1 else 5)))

    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c + 2*b*d) % 5, (a*d + b*c) % 5

    squares = [mul(y, y) for y in field]
    total = 1
    for x in field:
        y = (0, 0)
        for coef in reversed(f):
            a, b = mul(x, y)
            y = ((a+coef) % 5, b)
        total += squares.count(y)
    return total


def check_curves():
    e = [1, 3, 5]
    c = [1, 1, 4, 5, 25]
    repeated = convolution(e, e)
    cases = [
        ("E", [1, 1, 0, 1], e, [11, 99, 176, 99, 9251, 57024, 55451, 237699],
         [2, 11, 0]),
        ("C", [1, 1, 0, 1, 0, 1], c, [27, 163, 192, 2403, 15027, 64768, 364587, 689283],
         [4, 79, 6750, 2750000, 0]),
        ("E twice", None, repeated, [], [4, 44, 0, 0, 0])]
    check(c == convolution(e, [1, -2, 5]), "genus two factorization")
    check(not reciprocal([1, 3, 4], 5), "reject wrong constant in characteristic polynomial")
    for name, f, p, expected, leading in cases:
        m = len(p) - 1
        s = traces(p, 16)
        if f:
            poly, census = numerator(f)
            check(poly == p, name + " character sums")
            pts = [points(f, k) for k in (1, 2)]
            check(pts == [1 + 5**k - s[k] for k in (1, 2)], name + " point counts")
            print(name, "counts", pts, "character (+,0,-)", census)
        check(obstruction(p, 5) is None, name + " circle")
        check([det(weil(s, 5, j)) for j in range(m+1)] == leading, name + " leading")
        rank, bound = lower_bound(minors(weil(s, 5, m)))
        bounds = {"E": Q(385, 62), "C": Q(2609375, 43307231), "E twice": Q(22560, 71)}
        check(rank == (4 if p == c else 2) and bound == bounds[name], name + " rank and gap")
        values = [li(s, 5, n) for n in range(1, 9)]
        if p == e:
            check(s[1] == -3, "raw T coordinate counterexample")
            elliptic_values = values
        if expected:
            check(values == [Q(x, 5**n) for n, x in enumerate(expected, 1)], name + " Li")
        else:
            check(values == [2*x for x in elliptic_values], "multiplicity")
        print(name, "Li", *values, "rank", rank, "lower", bound)
    endpoint = [1, -4, 4]
    check(obstruction(endpoint, 4) is None and
          all(li(traces(endpoint, 16), 4, n) == 0 for n in range(1, 9)),
          "projective endpoint")


def split(r, masked=False, cosine=Q(3, 5)):
    r = rational(r)
    cosine = rational(cosine)
    check(r > 0 and abs(cosine) < 1, "nonreal quartet")
    p = convolution([1, -4*r*cosine, 4*r*r],
                    [1, -4*cosine/r, 4/r**2])
    return convolution(p, [1, 0, 4]) if masked else p


def check_splits():
    check(obstruction(split(Q(1)), 4) is None, "unsplit quartet")
    data = [
        (Q(11, 10), Q(3, 5), False, 2, 7, 7, Q(-351100689408, 5719140625)),
        (Q(101, 100), Q(3, 5), False, 2, 17, 17, Q(-16881600660838848, 25405371337890625)),
        (Q(11, 10), Q(3, 5), True, 4, 10, 10,
         Q(-243927884650424123794633261056, 19155446635260009765625)),
        (Q(6, 5), Q(4, 5), False, 2, 4, 5, Q(-244346432, 3515625))]
    for r, cosine, mask, n, ell, k, expected in data:
        p = split(r, mask, cosine)
        first, smallest, lag, hit = obstruction(p, 4)
        idx = tuple(range(n+1))
        check(first == (n, n+1, idx, expected) and smallest == (expected, idx), "first W")
        check((lag[0], hit[0]) == (ell, k), "least lag and first Li")
        # Independent angular trace formula with the cosine recurrence.
        c = [Q(1), cosine]
        for j in range(2, 2*k+1):
            c.append(2*c[1]*c[-1] - c[-2])
        b = [2*(r**j+r**(-j))*u + (2*(-1)**(j//2) if mask and j%2 == 0 else 0)
             for j, u in enumerate(c)]
        check([2**j * x for j, x in enumerate(b)] == traces(p, 2*k), "quartet traces")
        check(all(b[2*j] <= b[0] for j in range(1, k)) and b[2*k] > b[0], "Li prefix")
        check(all(abs(b[j]) <= b[0] for j in range(1, ell)) and abs(b[ell]) > b[0], "lag prefix")
        check(lag[1] == 4**ell * (b[0]**2 - b[ell]**2) and hit[1] == b[0]-b[2*k], "values")
        print("r", r, "cos", cosine, "mask", int(mask), "W", idx, expected,
              "lag", ell, lag[1], "n*", hit[0], hit[1])
    r = Q(11, 10)
    first, _, lag, hit = obstruction([1, -2*(r+1/r), 4], 4)
    check(first == (1, 2, (0, 1), -4*(r-1/r)**2)
          and lag == (1, first[-1]) and hit == (1, -(r-1/r)**2), "real pair")
    rho = [1/(1-u**2) for u in (r, 1/r)]
    check(sum(rho) == 1 and sum(1/x for x in rho) == hit[1] < 0, "reciprocal in Li sum")
    print("real split", "W", first[-1], "lag", lag[0], "n*", hit[0], hit[1])


def ratchet():
    a = Q(1, 2)
    b = 1 - a*a
    for t, expected in [(Q(1, 2), None), (Q(3, 4), 3), (Q(1), 2)]:
        d = [Q(1), b]
        for k in range(2, 6):
            d.append((b-t*t)*d[-1] - a*a*t*t*d[-2])
            mat = [[(a if j == i else t if j == i+1 else 0) for j in range(k)]
                   for i in range(k)]
            defect = [[int(i == j)-sum(row[i]*row[j] for row in mat)
                       for j in range(k)] for i in range(k)]
            check(det(defect) == d[-1], "tridiagonal recurrence")
            check(psd(defect) == (expected is None or k < expected), "compression test")
        check(d[2] == b*b-t*t, "two-dimensional threshold")
        check(next((k for k, v in enumerate(d) if v < 0), None) == expected,
              "first negative leading minor")
        print("shift", t, "D_1..D_5", *d[1:])


def jensen(seq, degree, start=0):
    check(1 <= degree and 0 <= start and start+degree < len(seq), "window")
    check(all(rational(x) > 0 for x in seq), "positive sequence")
    return [comb(degree, j)*rational(seq[start+j]) for j in range(degree+1)]


def hermite(f):
    """Coefficients in increasing degree. The polynomial can have multiple roots."""
    a = list(map(rational, f))
    d = len(a) - 1
    check(d >= 1 and a[-1] != 0, "degree")
    s = traces([v/a[-1] for v in reversed(a)], 2*d-2)
    return [[s[i+j] for j in range(d)] for i in range(d)]


def hyperbolic(f):
    return psd(hermite(f))


def bernoulli_proxy():
    b = [Q(1)]
    for n in range(1, 11):
        b.append(-sum(comb(n+1, k)*b[k] for k in range(n)) / (n+1))
    return [abs(b[k])/factorial(k) for k in range(2, 11, 2)]


def euler(s):
    return prod(1/(1-Q(p)**(-s)) for p in (2, 3))


def euler_checks():
    check(euler(2) == Q(3, 2) and euler(-1) == Q(1, 2), "reflection failure")
    center = Q(1, 2)
    check(center*(center-1) == Q(-1, 4), "sign of completion factor")
    trunc, full = [], []
    for s in range(2, 7):
        v = (1+Q(2)**(-s)) * (1+Q(3)**(-s))
        check(v == sum(Q(n)**(-s) for n in (1, 2, 3, 6)), "Dirichlet expansion")
        check(v == euler(s)*prod(1-Q(p)**(-2*s) for p in (2, 3)), "geometric identity")
        check(euler(s)*sum(w*Q(n)**(-s) for n, w in [(1, 1), (2, -1), (3, -1), (6, 1)])
              == 1, "inverse identity")
        check(euler(s) > v > 0, "positive tail")
        trunc.append(v)
        full.append(euler(s))
    return full, trunc


def evaluate(f, x):
    return sum(c*x**j for j, c in enumerate(f))


def check_jensen():
    base = [1, 2, Q(5, 2), 2, 1]
    v = [-1, 1, -1, 1, -1]
    radius = Q(1, 16)
    edge = [a+radius*b for a, b in zip(base, v)]
    bad = [11, 25, 29, 25, 11]
    check([12*a+b for a, b in zip(base, v)] == bad, "sharp direction")
    f = jensen(base, 4)
    for x, value in [(Q(-4), -47), (Q(-1), 1), (Q(-1, 4), Q(-47, 256))]:
        check(evaluate(f, x) == value, "barrier evaluation")
        margin = abs(value) - radius*(1+abs(x))**4
        check(margin == 0 if x == -1 else margin > 0, "box margins")
    check([16*x for x in jensen(edge, 4)] == convolution([1, 2, 1], [15, 102, 15]),
          "boundary double root")
    check(evaluate(jensen(bad, 4), -1) == -4, "outside box")

    full, trunc = euler_checks()
    bern = bernoulli_proxy()
    check(bern == [Q(1, d) for d in (12, 720, 30240, 1209600, 47900160)], "Bernoulli")
    for name, seq, pattern in [
            ("center", base, "++++++"), ("boundary", edge, "++++++"),
            ("separation", bad, "+++++-"), ("repeated", [1]*5, "++++++"),
            ("Bernoulli", bern, "------"), ("Euler", full, "------"),
            ("Dirichlet", trunc, "------")]:
        signs, discriminants = "", []
        for d in (2, 3, 4):
            for n in range(5-d):
                p = jensen(seq, d, n)
                ds = minors(hermite(p))
                disc = ds[tuple(range(d))] * p[-1]**(2*d-2)
                discriminants.append(disc)
                passed = min(ds.values()) >= 0
                signs += "+" if passed else "-"
                if d == 2:
                    check(disc == 4*(seq[n+1]**2-seq[n]*seq[n+2]), "Turan")
                if name == "repeated":
                    check(lower_bound(ds)[0] == 1, "rank one")
                if name == "boundary" and d == 4:
                    check(lower_bound(ds)[0] == 3, "rank three")
                if d == 4 and pattern == "------":
                    check(disc > 0 and not passed, "determinant shortcut")
                if d == 4 and name == "separation":
                    check(ds[(1, 2, 3)] == Q(-2759982336, 161051), "quartic subminor")
                    check(ds[(0, 1, 2, 3)] == Q(-1579585536, 161051), "quartic determinant")
        check(signs == pattern, name + " windows")
        if name == "separation":
            check(discriminants == [1224, 864, 1224, 1670868, 1670868, -17375440896],
                  "all separating discriminants")
        print(name, signs, "a", *seq)
    trap = [2, 4, 6, 4, 1]
    ds = minors(hermite(trap))
    check([ds[tuple(range(k))] for k in range(1, 5)] == [4, 0, 0, 256]
          and ds[(0, 2)] == -16 and not hyperbolic(trap), "weak leading test")


if __name__ == "__main__":
    check_curves()
    check_splits()
    ratchet()
    check_jensen()
    print("PASS finite certificates | NO_FORCED_LINK")
