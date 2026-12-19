"""Newton polygons of translates and Strassmann bounds on the closed unit ball."""

from fractions import Fraction

from common import check, prime, vp


def _input(p, f):
    check(type(p) is int and p < 1 << 31 and prime(p), "invalid local prime")
    check(type(f) is list and 1 <= len(f) <= 65 and all(type(a) is int for a in f),
          "invalid coefficient list")


def _translate(f, c):
    # Coefficients of f(X+c) by the binomial theorem.
    g = [0] * len(f)
    for i, a in enumerate(f):
        choose = 1
        for j in range(i + 1):
            g[j] += a * choose * c ** (i - j)
            choose = choose * (i - j) // (j + 1)
    return g


def _turn(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0]))


def _cyclotomic(p, k):
    step = p ** (k - 1)
    degree = (p - 1) * step
    check(degree <= 64, "cyclotomic degree out of range")
    return [int(i % step == 0) for i in range(degree + 1)]


def newton(p, f, c=0, k=0):
    """Rebuild the lower hull, discarding intermediate collinear vertices."""
    _input(p, f)
    check(f[-1] != 0, "degree must be explicit")
    check(type(c) is int and abs(c) <= (4 if len(f) <= 25 else 1), "shift out of range")
    check(type(k) is int and 0 <= k <= 7, "invalid cyclotomic exponent")
    if k:
        check(c == 1 and f == _cyclotomic(p, k), "wrong prime-power cyclotomic")
    g = _translate(f, c)
    hull = []
    for i, a in enumerate(g):
        if a:
            point = (i, vp(a, p))
            while len(hull) >= 2 and _turn(hull[-2], hull[-1], point) <= 0:
                hull.pop()
            hull.append(point)

    z = hull[0][0]
    edges = []
    for (i, u), (j, v) in zip(hull, hull[1:]):
        slope = Fraction(v - u, j - i)
        h, d = slope.numerator, slope.denominator
        edges.append([i, u, j, v, j - i, h, d, -h, d])
    eisenstein = (g[0] != 0 and vp(g[0], p) == 1 and g[-1] % p != 0
                  and all(a % p == 0 for a in g[1:-1]))
    dumas = z == 0 and len(edges) == 1 and edges[0][6] == len(g) - 1
    return [20, p, f, c, g, k, z, edges, int(eisenstein), int(dumas)]


def strassmann(p, f, t=0, roots=()):
    """A polynomial prefix followed by t, p*t, p^2*t, ..."""
    _input(p, f)
    check(type(t) is int, "invalid tail")
    # Every nonzero term beyond t has strictly higher valuation than t.
    points = [(vp(a, p), -i) for i, a in enumerate(f + [t]) if a]
    check(points, "identically zero series")
    m, minus_n = min(points)
    n = -minus_n
    check(type(roots) in (tuple, list) and len(roots) in (0, n),
          "a sharp witness must list N roots")
    check(all(type(x) is int for x in roots) and list(roots) == sorted(set(roots)),
          "roots must be distinct and increasing")
    for x in roots:
        value = sum(a * x ** i for i, a in enumerate(f))
        check(value * (1 - p * x) + t * x ** len(f) == 0, "false root")
    return [21, p, f, t, m, n, list(roots)]


def verify(r):
    if r[0] == 20:
        check(len(r) == 10, "invalid Newton record")
        check(r == newton(r[1], r[2], r[3], r[5]), "wrong Newton data")
    elif r[0] == 21:
        check(len(r) == 7, "invalid Strassmann record")
        check(r == strassmann(r[1], r[2], r[3], r[6]), "wrong Strassmann data")
    else:
        raise ValueError("unknown polygon or series record")


def _split(roots):
    f = [1]
    for x in roots:
        f = [a - x * b for a, b in zip([0] + f, f + [0])]
    return f


def records():
    for p in (2, 3, 5, 7, 11, 13):
        for k in range(1, 8):
            if (p - 1) * p ** (k - 1) <= 64:
                yield newton(p, _cyclotomic(p, k), 1, k)
        for n in (2, 3, 4, 5):
            yield newton(p, [-p] + [0] * (n - 1) + [1])
            yield newton(p, [-p**2] + [0] * (n - 1) + [1])
        yield newton(p, [1, 0, 0, p**2])          # positive slope
        yield newton(p, [p**2, p, 1])             # collinear midpoint
        yield newton(p, [p**2, 1, 1])             # two slopes
        yield newton(p, [0, 0, p, 1])             # zero root of order two
        yield newton(p, [0, 0, 1])                # no finite slopes
        yield newton(p, [p**7, p**4, 1, 0, 1, p, p**3])
        yield newton(p, _split([1, -1, p, -p, p**2, p**3]))
        for c in (-2, 2):
            yield newton(p, _translate([-p, p, 0, 1], -c), c)

        # Same constant prefix, with the first omitted term higher, tied or lower.
        yield strassmann(p, [1])
        yield strassmann(p, [1], p)
        yield strassmann(p, [1], p - 1, [1])
        yield strassmann(p, [p], p * p - 1, [p])
        yield strassmann(p, [0, 0], 1)
        yield strassmann(p, [1, 0, 1])
        for roots in ([-1, 1], [-p, 0, p], [-2, -1, 0, 1, 2]):
            f = _split(roots)
            yield strassmann(p, f, 0, roots)
            # A unit factor raises the degree while leaving N fixed.
            extended = [a - p*b for a, b in zip(f + [0], [0] + f)]
            yield strassmann(p, [p**2 * a for a in extended], 0, roots)
            # Divide by the unit 1-pX, preserving the roots but adding a tail.
            series = []
            a = 0
            for b in f:
                a = b + p * a
                series.append(a)
            yield strassmann(p, series[:-1], series[-1], roots)
