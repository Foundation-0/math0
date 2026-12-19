"""Exact row-basis arithmetic for positive definite integral Gram matrices."""

from fractions import Fraction
from math import isqrt, lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def gram(rows, scale):
    """Row i gives the numerator of a vector divided by sqrt(scale)."""
    products = [[dot(a, b) for b in rows] for a in rows]
    require(all(x % scale == 0 for row in products for x in row), "nonintegral Gram")
    return [[x // scale for x in row] for row in products]


def bareiss(matrix):
    """Use the leading principal minors as pivots and check every division."""
    a = [list(row) for row in matrix]
    n = len(a)
    previous = 1
    for k in range(n):
        pivot = a[k][k]
        require(pivot > 0, "nonpositive principal minor")
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(num, previous)
                require(rem == 0, "inexact Bareiss division")
        previous = pivot
    return previous


def dual_gram(matrix):
    """The rows of G^{-1} B pair with B as the identity and have Gram G^{-1}."""
    n = len(matrix)
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    a = [[Fraction(x) for x in row + unit]
         for row, unit in zip(matrix, identity, strict=True)]
    for k in range(n):
        a[k] = [x / a[k][k] for x in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                a[i] = [x - a[i][k] * y for x, y in zip(a[i], a[k], strict=True)]
    inverse = [row[n:] for row in a]
    require([[dot(row, col) for col in matrix] for row in inverse] == identity,
            "dual pairing is not the identity")
    return inverse


def _ldl(matrix):
    """Write G = L diag(d) L^T with L unit lower triangular."""
    n = len(matrix)
    lower = [[Fraction(i == j) for j in range(n)] for i in range(n)]
    d = []
    for j in range(n):
        for i in range(j, n):
            value = Fraction(matrix[i][j]) - sum(
                lower[i][k] * lower[j][k] * d[k] for k in range(j))
            if i == j:
                require(value > 0, "nonpositive LDL pivot")
                d.append(value)
            else:
                lower[i][j] = value / d[j]
    return lower, d


def sphere(matrix, bound):
    """Yield all (squared norm, coefficients) with squared norm <= bound.

    Clear denominators to reduce the quadratic form to a sum of positively
    weighted integer squares. At level j the higher coefficients are fixed,
    so both endpoints of the remaining interval follow from a single isqrt.
    """
    n = len(matrix)
    lower, d = _ldl(matrix)
    columns = list(zip(*lower))
    steps = [lcm(*(x.denominator for x in col)) for col in columns]
    forms = [[int(x * p) for x in col] for col, p in zip(columns, steps, strict=True)]
    weights = [Fraction(v, p * p) for v, p in zip(d, steps, strict=True)]
    scale = lcm(*(w.denominator for w in weights))
    costs = [int(w * scale) for w in weights]
    coeffs = [0] * n

    def visit(j, remaining):
        if j < 0:
            require(remaining % scale == 0, "nonintegral norm")
            yield bound - remaining // scale, tuple(coeffs)
            return
        shift = sum(forms[j][i] * coeffs[i] for i in range(j + 1, n))
        radius = isqrt(remaining // costs[j])
        step = steps[j]
        for z in range(-((radius + shift) // step), (radius - shift) // step + 1):
            coeffs[j] = z
            yield from visit(j - 1, remaining - costs[j] * (step * z + shift) ** 2)

    yield from visit(n - 1, bound * scale)
