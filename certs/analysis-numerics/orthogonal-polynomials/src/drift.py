"""Reproducible Vandermonde fits on [0,1] against exact shifted Chebyshev series."""

from fractions import Fraction
from math import comb
from struct import Struct


CASES = ((32, 16), (32, 24), (64, 32), (64, 48), (64, 64))
_SINGLE = Struct("!f")


def _shifted(n):
    """Ascending monomial coefficients of T_n(2x-1), from its binomial sum."""
    return [(-1) ** n] + [
        (-4) ** k * (-1) ** n * n * comb(n + k, 2 * k) // (n + k)
        for k in range(1, n + 1)
    ]


def _moments(degree):
    """Moments of the probability density 1/(pi sqrt(x(1-x)))."""
    return [Fraction(comb(2 * j, j), 4 ** j) for j in range(degree + 1)]


def _products(coefficients, moments):
    """Return all <q, x^j> up through the degree of q."""
    return [
        sum(c * moments[i + j] for i, c in enumerate(coefficients))
        for j in range(len(coefficients))
    ]


def project(coefficients):
    """Project ascending rational monomials onto T_k(2x-1), including full c_0."""
    q = list(map(Fraction, coefficients))
    if not q:
        raise ValueError("expected polynomial coefficients")
    mixed = _products(q, _moments(2 * (len(q) - 1)))
    # The constant has norm squared one. Every other mode has norm squared 1/2.
    return [mixed[0]] + [
        2 * sum(c * m for c, m in zip(_shifted(k), mixed))
        for k in range(1, len(q))
    ]


def clenshaw(series, x):
    """Evaluate a shifted Chebyshev series with rational backward recurrence."""
    if not series:
        raise ValueError("expected a Chebyshev series")
    t = 2 * Fraction(x) - 1
    b1 = b2 = Fraction(0)
    for c in reversed(series[1:]):
        b1, b2 = Fraction(c) + 2 * t * b1 - b2, b1
    return Fraction(series[0]) + t * b1 - b2


def _single(value):
    """Round a binary operation to binary32."""
    return _SINGLE.unpack(_SINGLE.pack(value))[0]


def _single_input(value):
    """Round a rational directly to binary32, including ties to even."""
    x = Fraction(value)
    if not x:
        return 0.0
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if abs(x) < Fraction(2) ** exponent:
        exponent -= 1
    unit = Fraction(2) ** max(-149, exponent - 23)
    return _single(round(x / unit) * unit)


def _fit(nodes, samples, convert, rnd):
    """Vandermonde solve by partial pivoting with an explicit rounding order."""
    rows = []
    for x, y in zip(nodes, samples, strict=True):
        z = convert(x)
        row = [1.0]
        for _ in range(1, len(nodes)):
            row.append(rnd(row[-1] * z))
        rows.append(row + [convert(y)])

    size = len(rows)
    for i in range(size):
        p = max(range(i, size), key=lambda j: abs(rows[j][i]))
        rows[i], rows[p] = rows[p], rows[i]
        if rows[i][i] == 0:
            raise ValueError("zero Vandermonde pivot")
        for j in range(i + 1, size):
            scale = rnd(rows[j][i] / rows[i][i])
            for k in range(i + 1, size + 1):
                rows[j][k] = rnd(rows[j][k] - rnd(scale * rows[i][k]))

    fitted = [0.0] * size
    for i in reversed(range(size)):
        residual = rows[i][-1]
        for j in range(i + 1, size):
            residual = rnd(residual - rnd(rows[i][j] * fitted[j]))
        fitted[i] = rnd(residual / rows[i][i])
    return fitted


def _gram(mode, moments, convert, rnd):
    """Rounded <T_n,1> and <T_n,T_n> by monomial moment contraction."""
    u = list(map(convert, mode))
    mu = list(map(convert, moments))
    cross = norm = 0.0
    for i, a in enumerate(u):
        cross = rnd(cross + rnd(a * mu[i]))
        for j, b in enumerate(u):
            norm = rnd(norm + rnd(rnd(a * b) * mu[i + j]))
    return Fraction(cross), Fraction(norm)


def _witness(bits, n):
    mode = _shifted(n)
    moments = _moments(2 * n)
    mixed = _products(mode, moments)
    if mixed[0] != 0 or sum(a * b for a, b in zip(mode, mixed)) != Fraction(1, 2):
        raise ValueError("exact Gram check failed")

    # q = T_n + T_(n-1)/2 + 1/4 in shifted coordinates.
    q = [a + Fraction(b, 2) for a, b in zip(mode, _shifted(n - 1) + [0])]
    q[0] += Fraction(1, 4)
    series = project(q)
    if series != [Fraction(1, 4)] + [0] * (n - 2) + [Fraction(1, 2), 1]:
        raise ValueError("exact projection failed")
    nodes = [Fraction(j, n) for j in range(n + 1)]
    samples = []
    for x in nodes:
        y = Fraction(0)
        for a in reversed(q):
            y = y * x + a
        if y != clenshaw(series, x):
            raise ValueError("Clenshaw disagrees with exact Horner")
        samples.append(y)

    # ||V||_inf = n+1 at x=1 and ||V^-1||_inf >= ||q||_inf / ||Vq||_inf.
    lower = (n + 1) * max(map(abs, q)) / max(map(abs, samples))
    convert, rnd = (_single_input, _single) if bits == 32 else (float, float)
    fitted = _fit(nodes, samples, convert, rnd)
    endpoint = 0.0
    for a in reversed(fitted):
        endpoint = rnd(endpoint + a)
    cross, norm = _gram(mode, moments, convert, rnd)
    leading = Fraction(fitted[-1])
    endpoint = Fraction(endpoint)
    if (lower < 10 ** (11 if bits == 32 else 24)
            or abs(leading - q[-1]) * 100 < 99 * q[-1]
            or abs(endpoint - samples[-1]) < Fraction(1, 4)
            or abs(cross) < 1000 or abs(norm - Fraction(1, 2)) < 10 ** 12):
        raise ValueError("floating-point failure thresholds missed")
    return {
        "kind": "drift", "id": f"drift-{bits}-{n}", "bits": bits, "degree": n,
        "projection": list(map(str, series)), "condition_lower_bound": str(lower),
        "gram_cross": str(cross), "gram_norm": str(norm),
        "fitted_leading": str(leading), "fitted_endpoint": str(endpoint),
        "exact_endpoint": str(samples[-1]),
    }


def records():
    """Yield the fixed binary32 and binary64 stress cases."""
    for bits, degree in CASES:
        yield _witness(bits, degree)


def verify(record):
    """Recompute both arithmetic paths for a bounded, known case."""
    if type(record) is not dict:
        raise ValueError("expected drift record")
    bits, degree = record.get("bits"), record.get("degree")
    if type(bits) is not int or type(degree) is not int or (bits, degree) not in CASES:
        raise ValueError("unknown drift case")
    if record != _witness(bits, degree):
        raise ValueError("incorrect drift witness")
