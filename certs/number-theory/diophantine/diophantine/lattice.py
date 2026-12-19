"""Exact row LLL and witnesses for two different uses of a short vector."""

from fractions import Fraction
from math import isqrt, prod

from .common import require


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def _reduce(x, r, y):
    return [a - r * b for a, b in zip(x, y)]


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def _product(left, right):
    columns = list(zip(*right))
    return [[_dot(row, col) for col in columns] for row in left]


def bareiss(matrix):
    """Row-pivoted, fraction-free determinant of a square integer matrix."""
    n = len(matrix)
    require(n > 0 and all(len(row) == n for row in matrix), "not square")
    a = [list(row) for row in matrix]
    sign = previous = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                t = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(t, previous)
                require(rem == 0, "inexact Bareiss step")
        previous = a[k][k]
    return sign * a[-1][-1]


def _orthogonalize(basis):
    stars, mu, norms = [], [], []
    for row in basis:
        coeff = [_dot(row, s) / norm for s, norm in zip(stars, norms)]
        t = list(map(Fraction, row))
        for r, s in zip(coeff, stars):
            t = _reduce(t, r, s)
        norm = _dot(t, t)
        require(norm > 0, "dependent basis")
        stars.append(t)
        mu.append(coeff)
        norms.append(norm)
    return mu, norms


def lll(basis, delta=Fraction(99, 100)):
    """Return U and R = U B. All rounding acts on fractions, ties to even."""
    n = len(basis)
    require(n > 0 and all(len(row) == len(basis[0]) for row in basis), "shape")
    require(all(type(x) in (int, Fraction) for row in basis for x in row), "entry")
    require(type(delta) is Fraction and Fraction(1, 4) < delta < 1, "delta")
    u, r = _identity(n), [list(row) for row in basis]
    k = 1
    mu, norms = _orthogonalize(r)
    while k < n:
        # This shear changes only the coefficients of b_k, not any stars.
        for j in reversed(range(k)):
            q = round(mu[k][j])
            if q:
                u[k] = _reduce(u[k], q, u[j])
                r[k] = _reduce(r[k], q, r[j])
                mu[k][j] -= q
                for h in range(j):
                    mu[k][h] -= q * mu[j][h]
        if norms[k] >= (delta - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            for matrix in (u, r):
                matrix[k], matrix[k - 1] = matrix[k - 1], matrix[k]
            mu, norms = _orthogonalize(r)
            k = max(1, k - 1)
    return u, r


def _relation_basis(a, b, scale):
    # alpha^(2j) = x + y sqrt(ab). Both floor operations are exact.
    x, y = 1, 0
    basis = _identity(5)
    for row in basis:
        row.append(isqrt(scale**2 * x + isqrt(scale**4 * y**2 * a * b)))
        x, y = (a + b)*x + 2*a*b*y, 2*x + (a + b)*y
    return basis


def _relation(coeff, a, b):
    """Horner evaluation in the basis 1, sqrt(a), sqrt(b), sqrt(ab)."""
    x = y = z = w = 0
    for c in reversed(coeff):
        x, y, z, w = c + a*y + b*z, x + b*w, x + a*w, y + z
    return coeff[-1] == 1 and (x, y, z, w) == (0, 0, 0, 0)


def _simultaneous_basis(rad, scale):
    top = [1, *(isqrt(a * scale**2) for a in rad)]
    return [top, *([0, *(-scale * x for x in row)] for row in _identity(len(rad)))]


def _within(row, rad, k):
    q, *nums = row
    return q > 0 and all(
        p > 0 and (p*k - 1)**2 < a * (q*k)**2 < (p*k + 1)**2
        for a, p in zip(rad, nums)
    )


def _nonsquare(a):
    return isqrt(a)**2 != a


def _decode(values):
    require(len(values) >= 5, "truncated basis header")
    mode, n, m, num, den = values[:5]
    require(mode in (0, 1, 2) and 2 <= n <= 5 and n <= m <= 6, "shape")
    require((num, den) in ((3, 4), (99, 100)), "unsupported delta")
    stop = 5 + 2*n*m + n*n
    require(len(values) == stop + (0, 4, n + 2)[mode], "basis length")
    start = 5
    matrices = []
    for width, limit in ((m, 10**8), (n, 10**4), (m, 10**8)):
        block = values[start:start + n*width]
        require(all(abs(x) <= limit for x in block), "matrix entry too large")
        matrices.append([block[i:i + width] for i in range(0, n*width, width)])
        start += n*width
    return mode, Fraction(num, den), *matrices, values[stop:]


def verify(values):
    require(type(values) is list and all(type(x) is int for x in values), "expected integers")
    mode, delta, basis, u, reduced, extra = _decode(values)
    require(abs(bareiss(u)) == 1, "non-unimodular transition")
    require(_product(u, basis) == reduced, "incorrect product")
    require(prod(_dot(r, r) for r in reduced) <= 10**17, "Gram budget")
    mu, norms = _orthogonalize(reduced)
    for i in range(1, len(basis)):
        require(all(2*abs(x) <= 1 for x in mu[i]), "size reduction")
        projection = norms[i] + mu[i][-1]**2 * norms[i - 1]
        require(delta * norms[i - 1] <= projection, "Lovasz condition")
    if mode == 1:
        scale, index, a, b = extra
        require(1 <= scale <= 10**5 and 0 <= index < 5, "relation index or scale")
        require(2 <= a < b <= 7 and all(map(_nonsquare, (a, b, a*b))), "degree")
        require(basis == _relation_basis(a, b, scale), "incorrect powers")
        require(_relation(u[index], a, b), "not a monic annihilator")
    if mode == 2:
        scale, index, k, *rad = extra
        require(1 <= scale <= 10**5 and 0 <= index < len(u), "approximation index or scale")
        require(len(rad) >= 2 and rad == sorted(set(rad)), "radicands")
        require(all(2 <= x <= 7 and _nonsquare(x) for x in rad), "square radical")
        require(basis == _simultaneous_basis(rad, scale), "incorrect embedding")
        row = u[index]
        require(1 <= k <= 1000 and row[0] <= k**len(rad), "denominator bound")
        require(_within(row, rad, k), "approximation bound")
        require(not _within(row, rad, k + 1), "non-sharp reciprocal threshold")


def _encode(mode, delta, basis, u, reduced, extra):
    matrices = [x for matrix in (basis, u, reduced) for row in matrix for x in row]
    return [mode, len(basis), len(basis[0]), delta.numerator, delta.denominator,
            *matrices, *extra]


def _orient(u, r, column):
    for i, row in enumerate(u):
        if row[column] < 0:
            u[i] = [-x for x in row]
            r[i] = [-x for x in r[i]]


def generate():
    weak, strong = Fraction(3, 4), Fraction(99, 100)
    for name, basis in (
        ("threshold", [[8, 0], [0, 7]]),
        ("ties", [[2, 0, 0], [1, 1, 1]]),
        ("ternary", [[1, 1, 1], [-1, 0, 2], [3, 5, 6]]),
        ("pivot", [[27, 3, -12, 6], [3, 8, 7, 0], [4, 10, 5, -2], [1, -7, 25, 14]]),
    ):
        yield f"lll-{name}", _encode(0, weak, basis, *lll(basis, weak), [])

    for a, b in ((2, 3), (2, 5), (3, 5)):
        scale = 100000
        basis = _relation_basis(a, b, scale)
        u, r = lll(basis, strong)
        _orient(u, r, -1)
        index = next(i for i, row in enumerate(u) if _relation(row, a, b))
        yield f"relation-{a}-{b}", _encode(1, strong, basis, u, r, [scale, index, a, b])

    for scale, rad in ((10000, [2, 3]), (10000, [3, 5]), (512, [2, 3, 5]), (100, [2, 3, 5, 7])):
        basis = _simultaneous_basis(rad, scale)
        u, r = lll(basis, strong)
        _orient(u, r, 0)
        k = 1
        while _within(u[0], rad, k + 1):
            k += 1
        name = "simultaneous-" + "-".join(map(str, rad))
        yield name, _encode(2, strong, basis, u, r, [scale, 0, k, *rad])


def mutations(values):
    mode, delta, basis, u, reduced, extra = _decode(values)
    # Preserve R = U B in both attacks. The diagonal example stays reduced after scaling.
    for label, last in (
        ("determinant-two", [2*x for x in u[-1]]),
        ("unreduced-shear", _reduce(u[-1], -2, u[0])),
    ):
        bad = [*u[:-1], last]
        yield label, _encode(mode, delta, basis, bad, _product(bad, basis), extra)
    bad = [row.copy() for row in reduced]
    bad[-1][-1] += 1
    yield "wrong-product", _encode(mode, delta, basis, u, bad, extra)
    if mode == 0:
        dependent = [*basis[:-1], basis[0]]
        yield "rank-loss", _encode(mode, delta, dependent, u, _product(u, dependent), [])
        if len(u) == 2:
            yield "failed-lovasz", _encode(mode, Fraction(99, 100), basis, u, reduced, [])
    else:
        wrong_scale = [extra[0] - 1, *extra[1:]]
        yield "wrong-scale", _encode(mode, delta, basis, u, reduced, wrong_scale)
        changed = extra.copy()
        if mode == 1:
            changed[1] = (changed[1] + 1) % len(u)
            yield "spurious-relation", _encode(mode, delta, basis, u, reduced, changed)
        else:
            changed[2] += 1
            yield "overstated-precision", _encode(mode, delta, basis, u, reduced, changed)
