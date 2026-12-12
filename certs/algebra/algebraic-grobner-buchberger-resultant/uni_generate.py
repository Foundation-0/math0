"""Construct integer resultant certificates and binary64 counterexamples."""

from fractions import Fraction
from itertools import product
from math import gcd, lcm


def times(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            c[i + j] += ai * bj
    return c


def subtract(a, b):
    c = a + [0] * max(0, len(b) - len(a))
    for i, bi in enumerate(b):
        c[i] -= bi
    while c and not c[-1]:
        c.pop()
    return c


def divrem(a, b):
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        degree = len(a) - len(b)
        q[degree] = Fraction(a[-1], b[-1])
        a = subtract(a, times([0] * degree + [q[degree]], b))
    return q, a


def cofactor_data(f, g, res):
    # Keep the two Bezout representations through rational long division.
    a, b = f, g
    s, t, u, v = [1], [], [], [1]
    while b:
        q, r = divrem(a, b)
        a, b = b, r
        s, t, u, v = u, v, subtract(s, times(q, u)), subtract(t, times(q, v))
    length = lcm(*(c.denominator for c in a))
    integral = [int(c * length) for c in a]
    scale = gcd(*integral) * (1 if a[-1] > 0 else -1)
    primitive = [c // scale for c in integral]
    if len(a) > 1:
        return primitive, [], []

    def normalize(coefs):
        scaled = [Fraction(res, a[0]) * c for c in coefs]
        if any(c.denominator != 1 for c in scaled):
            raise ArithmeticError("nonintegral cofactor")
        return [c.numerator for c in scaled]

    return primitive, normalize(s), normalize(t)


def rational_certificate(f, g):
    """Return R,u,v for nonzero Q[x] inputs in canonical ascending order."""
    def integers(poly):
        if not poly or not poly[-1] or any(type(x) not in (int, Fraction) for x in poly):
            raise ValueError("nonzero rational polynomial required")
        s = lcm(*(x.denominator for x in poly))
        return s, [int(x * s) for x in poly]

    a, left = integers(f)
    b, right = integers(g)
    m, n = len(f) - 1, len(g) - 1
    if not m + n:
        return Fraction(1), [Fraction(1, f[0])], []
    value = bareiss(sylvester(left, right))
    _, u, v = cofactor_data(left, right, value)
    scale = a**n * b**m
    return (Fraction(value, scale), [Fraction(a*c, scale) for c in u],
            [Fraction(b*c, scale) for c in v])


def sylvester(f, g):
    m, n = len(f) - 1, len(g) - 1
    return [[0] * i + p[::-1] + [0] * (k - i - 1)
            for p, k in ((f, n), (g, m)) for i in range(k)]


def bareiss(matrix):
    """Signed determinant with exact pivot divisions. Consumes its input."""
    if not matrix:
        return 1
    prev = sign = 1
    size = len(matrix)
    for j in range(size - 1):
        if not matrix[j][j]:
            pivot = next((i for i in range(j + 1, size) if matrix[i][j]), None)
            if pivot is None:
                return 0
            matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
            sign = -sign
        d = matrix[j][j]
        for i in range(j + 1, size):
            for k in range(j + 1, size):
                numerator = d * matrix[i][k] - matrix[i][j] * matrix[j][k]
                matrix[i][k], rem = divmod(numerator, prev)
                if rem:
                    raise ArithmeticError("nonexact Bareiss division")
            matrix[i][j] = 0
        prev = d
    return sign * matrix[-1][-1]


def bezout(f, g):
    """Expand (x^i y^j - x^j y^i)/(x-y) as a geometric sum for i > j."""
    p = max(len(f), len(g)) - 1
    a = f + [0] * (p + 1 - len(f))
    b = g + [0] * (p + 1 - len(g))
    matrix = [[0] * p for _ in range(p)]
    for i in range(1, p + 1):
        for j in range(i):
            coefficient = a[i] * b[j] - a[j] * b[i]
            for k in range(i - j):
                matrix[i - 1 - k][j + k] += coefficient
    return matrix


def trace_det(matrix):
    """Faddeev-LeVerrier recurrence over integers."""
    n = len(matrix)
    acc = [[int(i == j) for j in range(n)] for i in range(n)]
    c = 1
    for k in range(1, n + 1):
        columns = list(zip(*acc))
        acc = [[sum(x * y for x, y in zip(row, col)) for col in columns]
               for row in matrix]
        c, rem = divmod(-sum(acc[i][i] for i in range(n)), k)
        if rem:
            raise ArithmeticError("nonexact trace division")
        for i in range(n):
            acc[i][i] += c
    return (-1) ** n * c


def floating_det(matrix):
    """Binary64 partial pivoting. Each multiply and subtraction rounds separately."""
    a = [list(map(float, row)) for row in matrix]
    n = len(a)
    det = 1.0
    for j in range(n):
        pivot = max(range(j, n), key=lambda i: abs(a[i][j]))
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            det = -det
        if not a[j][j]:
            return 0.0
        det *= a[j][j]
        for i in range(j + 1, n):
            multiplier = a[i][j] / a[j][j]
            for k in range(j + 1, n):
                a[i][k] -= multiplier * a[j][k]
    return det


def certificate(label, kind, f, g):
    res = bareiss(sylvester(f, g))
    primitive, u, v = cofactor_data(f, g, res)
    return {
        "id": label, "kind": kind, "f": f, "g": g,
        "res": res, "swap": bareiss(sylvester(g, f)),
        "bezout_det": trace_det(bezout(f, g)),
        "gcd": primitive, "u": u, "v": v,
    }


def discriminant(label, f, drift=None):
    m = len(f) - 1
    diff = [i * f[i] for i in range(1, m + 1)]
    kind = "discriminant" if drift is None else "binary64"
    row = certificate(label, kind, f, diff)
    delta, rem = divmod((-1) ** (m * (m - 1) // 2) * row["res"], f[-1])
    if rem:
        raise ArithmeticError("nonintegral discriminant")
    row["delta"] = delta
    if drift is not None:
        row["float_det_hex"] = floating_det(sylvester(f, diff)).hex()
        row["drift"] = drift
    return row


def sample(degree, seed):
    low = [((i + 3) * (seed + 1) + i * i) % 17 - 8 for i in range(degree)]
    return low + [(-1) ** seed * (1 + seed % 5)]


def products():
    for m, n in product(range(6), repeat=2):
        if not m and not n:
            continue
        for s in range(5 if m and n else 4):
            if s == 4:
                common = [n - m, 2]
                f = times(common, sample(m - 1, n))
                g = times(common, sample(n - 1, m + 1))
            else:
                f, g = sample(m, n + s), sample(n, m + 2 * s + 1)
            h = g if s == 3 and n else sample(1 + s % 3, n + m + s)
            row = certificate(f"mul-{m}-{n}-{s}", "multiplicative", f, g)
            row.update(factor=h, factor_res=bareiss(sylvester(h, g)),
                       product_res=bareiss(sylvester(times(f, h), g)))
            yield row


def families():
    for a, b, c in product((-2, -1, 1, 3), range(-3, 4), (-2, 0, 1, 3)):
        yield [c, b, a]
    for a, b, c, d in product((-2, 1, 3), (0, -2, 1), (-3, 0, 2), (-2, 0, 1, 2)):
        yield [d, c, b, a]
    for degree in (4, 5):
        for k in range(12):
            yield sample(degree, k)
            repeated = [k - 1, 2]
            yield times(times(repeated, repeated), sample(degree - 2, k + 4))
        yield times([1, 0, 2, 0, 1], [1] if degree == 4 else [1, -1])


def close_pair(n):
    return times([1 - n, n], [-n, n + 1])


def rows():
    yield from products()
    for i, f in enumerate(families()):
        yield discriminant(f"disc-{len(f) - 1}-{i}", f)
    yield discriminant("near-quadratic", close_pair(6486), "false-zero")
    yield discriminant("near-cubic", times(close_pair(5024), [-2, 1]), "wrong-sign")
    yield discriminant("near-quartic", times(close_pair(5099), [-3, 0, 1]), "wrong-sign")
    yield discriminant("double-root", times([-7, 101], [-7, 101]), "false-nonzero")
    wilkinson = [1]
    for i in range(1, 17):
        wilkinson = times(wilkinson, [-i, 1])
    yield discriminant("wilkinson-16", wilkinson, "wrong-sign")
