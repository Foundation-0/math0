"""Strict stability of real rational polynomials, constant coefficient first."""

from fractions import Fraction
from functools import cache
from json import dumps
from math import gcd, lcm


def _primitive(p):
    scale = lcm(*(a.denominator for a in p))
    q = [a.numerator * (scale // a.denominator) for a in p]
    content = gcd(*q) * (1 if q[-1] > 0 else -1)
    return [a // content for a in q]


def _bareiss(matrix):
    """Leading determinants, pivoting each principal submatrix separately."""
    minors = []
    for n in range(1, len(matrix) + 1):
        m = [row[:n] for row in matrix[:n]]
        sign = previous = 1
        for k in range(n - 1):
            pivot = next((i for i in range(k, n) if m[i][k]), None)
            if pivot is None:
                sign = 0
                break
            if pivot != k:
                m[k], m[pivot] = m[pivot], m[k]
                sign *= -1
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    numerator = m[k][k] * m[i][j] - m[i][k] * m[k][j]
                    m[i][j], residue = divmod(numerator, previous)
                    if residue:
                        raise ValueError("inexact Bareiss division")
            previous = m[k][k]
        minors.append(sign * m[-1][-1])
    return minors


def _border(matrix):
    """Independent determinants via the characteristic polynomial of each border.

    For [A b; c d], expand det(tI-A) * (t-d-c(tI-A)^(-1)b) at infinity.
    Retain all nonnegative powers of t. No pivots or divisions are needed.
    """
    poly, minors = [1], []
    for k, row in enumerate(matrix):
        v = [r[k] for r in matrix[:k]]
        series = [1, -row[k]]
        for _ in range(k):
            series.append(-sum(a * b for a, b in zip(row, v)))
            v = [sum(a * b for a, b in zip(r, v)) for r in matrix[:k]]
        poly = [sum(a * b for a, b in zip(poly, series[j::-1]))
                for j in range(k + 2)]
        minors.append((-1)**(k + 1) * poly[-1])
    return minors


def _hurwitz(p):
    n = len(p) - 1
    return [[p[n - k] if 0 <= k <= n else 0
             for k in (2 * j + 1 - i for j in range(n))] for i in range(n)]


def _schur_cohn(p):
    # A A^T - B B^T for lower triangular Toeplitz matrices with first
    # columns (a_n, ..., a_1) and (a_0, ..., a_{n-1}).
    n = len(p) - 1
    return [[sum(p[n-i+k] * p[n-j+k] - p[i-k] * p[j-k]
                 for k in range(min(i, j) + 1))
             for j in range(n)] for i in range(n)]


def _jury(p):
    """Margins of the Schur reduction through its first failure or degree zero."""
    margins = []
    while len(p) > 1:
        margins.append(p[-1]**2 - p[0]**2)
        if margins[-1] <= 0:
            break
        # (a_n p(z) - a_0 z^n p(1/z)) / z
        p = _primitive([p[-1] * a - p[0] * b
                        for a, b in zip(p[1:], p[-2::-1])])
    return margins


def _multiply(a, b):
    q = [0] * (len(a) + len(b) - 1)
    for i, s in enumerate(a):
        for j, t in enumerate(b):
            q[i + j] += s * t
    return q


def _cayley(p):
    # (z+1)^n p((z-1)/(z+1)). Degree drops exactly at p(1) = 0.
    q, denominator = [p[-1]], [1]
    for a in p[-2::-1]:
        denominator = _multiply(denominator, [1, 1])
        q = [x + a*y for x, y in zip(_multiply(q, [-1, 1]), denominator)]
    return q


def _positive(values):
    return all(x > 0 for x in values)


def certificate(coeffs):
    """Compute exact witnesses for an ascending int or Fraction sequence.

    Determinants refer to the primitive integer polynomial with positive lead.
    """
    coeffs = tuple(coeffs)
    if (len(coeffs) < 2 or not coeffs[-1] or
            any(type(x) not in (int, Fraction) for x in coeffs)):
        raise ValueError("expected a nonconstant rational polynomial")
    p = _primitive(coeffs)
    hurwitz = _bareiss(_hurwitz(p))
    schur = _bareiss(_schur_cohn(p))
    margins = _jury(p)
    left, disk = _positive(hurwitz), _positive(schur)
    q = _cayley(p)
    if left != (q[-1] != 0 and _positive(_jury(_primitive(q)))):
        raise ValueError("Hurwitz and Cayley tests disagree")
    if disk != _positive(margins):
        raise ValueError("Schur-Cohn and Jury tests disagree")
    return dict(coefficients=list(map(str, coeffs)), hurwitz_minors=hurwitz,
                schur_minors=schur, jury_margins=margins,
                left_half_plane=left, unit_disk=disk)


def _factors():
    # All factors are linear or have strictly negative discriminant.
    for n in range(2, 21):
        factors = [(1, 2, 4) if i % 2 else (1, 1, 2) for i in range(n // 2)]
        yield f"stable-{n}", factors + [(1, 2)] * (n % 2)
    yield "right-inside", [(-1, 2), (2, 1, 5)]
    yield "left-outside", [(2, 1), (1, 2, 4)]
    yield "positive-coefficients", [(1, 1), (4, -1, 2)]
    yield "imaginary-inside", [(1, 0, 4), (1, 2)]
    yield "imaginary-unit", [(1, 0, 1)]
    yield "left-unit", [(2, 1, 2)]
    yield "minus-one", [(1, 1), (1, 2)]
    yield "plus-one", [(-1, 1), (1, 2)]
    yield "zero", [(0, 1)] * 3 + [(1, 2)]
    yield "reciprocal", [(2, 1), (1, 2)]
    yield "late-jury-failure", [(1, 3), (-2, 1)]
    yield "zero-hurwitz-pivot", [(1, 1), (2, -1, 1)]
    yield "zero-schur-pivot", [(2, 1), (1, 0, 2)]
    m = 2**80
    for s in (-1, 1):
        yield f"near-circle{s:+}", [(m + s, m), (1, 2)]
        yield f"near-axis{s:+}", [(1, s, m)]


@cache
def _inputs():
    inputs = {}
    for i, (name, factors) in enumerate(_factors()):
        p = [Fraction(-3, 7) if i % 2 else 1]
        left = disk = True
        for f in factors:
            if f[-1] <= 0 or (len(f) == 3 and f[1]**2 >= 4*f[0]*f[2]):
                raise ValueError("invalid test factor")
            # Re(root) = -b/(2a) and |root|^2 = c/a for a conjugate pair.
            left &= f[-2] > 0
            disk &= abs(f[0]) < f[-1]
            p = _multiply(p, f)
        inputs[name] = (p, left, disk)
    return inputs


def cases():
    """Deterministic named stability witnesses for the JSONL dataset."""
    return [dict(name=name, **certificate(p)) for name, (p, _, _) in _inputs().items()]


def _replay(p):
    """Use descending monic coefficients for the independent calculations."""
    q = [Fraction(x, p[-1]) for x in reversed(p)]
    n = len(q) - 1
    # Clearing denominators of a monic polynomial gives primitive coefficients.
    d = lcm(*(x.denominator for x in q))
    b = [x.numerator * (d // x.denominator) for x in q]

    # Odd and even coefficient rows alternate, shifting one place per pair.
    h = []
    for i in range(n):
        row = [0] * (i // 2) + b[1 - i % 2::2]
        h.append(row + [0] * (n - len(row)))

    # For B(x) with ascending coefficients b and its reversal R(x),
    # (1-xy) S(x,y) = B(x)B(y) - R(x)R(y). Read off the coefficients.
    s = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            diagonal = s[i-1][j-1] if i and j else 0
            s[i][j] = diagonal + b[i]*b[j] - b[-1-i]*b[-1-j]

    # Monic reflection coefficients. Record each margin in integer units.
    margins = []
    while len(q) > 1:
        alpha = q[-1]
        norm = 1 - alpha**2
        margin = d**2 * norm
        if margin.denominator != 1:
            raise ValueError("nonintegral Jury margin")
        margins.append(margin.numerator)
        if norm <= 0:
            break
        q = [(q[i] - alpha*q[-1-i]) / norm for i in range(len(q)-1)]
        d = lcm(*(x.denominator for x in q))
    return _border(h), _border(s), margins


def verify(row):
    """Check a named row against independent minors and known exact factors."""
    name = row.get("name") if isinstance(row, dict) else None
    if type(name) is not str or name not in _inputs():
        raise ValueError("unknown stability case")
    p, left, disk = _inputs()[name]
    h, s, margins = _replay(p)
    if left != (min(h) > 0) or disk != (min(s) > 0) or disk != (min(margins) > 0):
        raise ValueError(f"factor classification mismatch for {name}")
    expected = dict(name=name, coefficients=[str(x) for x in p],
                    hurwitz_minors=h, schur_minors=s, jury_margins=margins,
                    left_half_plane=left, unit_disk=disk)
    # Compare JSON types too, since True == 1 and False == 0.
    if dumps(row, sort_keys=True) != dumps(expected, sort_keys=True):
        raise ValueError(f"invalid stability witness for {name}")


def mutations(rows):
    """Corrupt each field, including every minor and margin on short traces."""
    count = 0
    for row in rows:
        verify(row)
        for field, value in row.items():
            if isinstance(value, list):
                variants = []
                indices = range(len(value)) if len(value) <= 5 else [-1]
                for i in indices:
                    altered = value.copy()
                    altered[i] = "invalid" if field == "coefficients" else value[i] + 1
                    variants.append(altered)
            else:
                variants = [not value, int(value)] if isinstance(value, bool) else ["unknown"]
            for variant in variants:
                try:
                    verify({**row, field: variant})
                except ValueError:
                    count += 1
                else:
                    raise ValueError(f"accepted stability mutation in {field}")
    return count
