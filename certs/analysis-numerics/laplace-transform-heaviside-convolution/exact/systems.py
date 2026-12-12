"""Factored inversion, companion realisations, Hurwitz tests and ODEs."""

from fractions import Fraction as Q

from .matching import match
from .rational import (
    RF,
    ZERO,
    add,
    cover,
    factored,
    image,
    initial_jet,
    mul,
    order,
    poly,
    scalar,
    scale,
    translate,
)


def invert(num, den, poles):
    """Require agreement on every Laurent coefficient, including cancellations."""
    num, den = tuple(num), tuple(den)
    residues = cover(num, den, poles)
    if residues != match(num, den, poles):
        raise ValueError("residue disagreement")
    terms = tuple((r, a, k - 1) for (a, k), r in sorted(residues.items()) if r)
    if image(terms) != RF(num, den):
        raise ValueError("reconstruction failed")
    return terms


def _det(rows):
    """Eliminate below each pivot with the previous pivot as exact divisor."""
    previous = Q(1)
    sign = 1
    for i in range(len(rows) - 1):
        if not rows[i][i]:
            swap = next((j for j in range(i + 1, len(rows)) if rows[j][i]), None)
            if swap is None:
                return Q(0)
            rows[swap], rows[i] = rows[i], rows[swap]
            sign = -sign
        pivot = rows[i][i]
        for j in range(i + 1, len(rows)):
            for k in range(i + 1, len(rows)):
                rows[j][k] = (pivot * rows[j][k] - rows[j][i] * rows[i][k]) / previous
        previous = pivot
    return sign * rows[-1][-1]


def hurwitz(den):
    """All leading Hurwitz minors, with positive leading coefficient."""
    d = poly(den)
    if d == ZERO:
        raise ValueError("zero characteristic polynomial")
    a = d[::-1] if d[-1] > 0 else tuple(-x for x in reversed(d))
    n = len(a) - 1
    matrix = [
        [a[2 * j - i + 1] if 0 <= 2 * j - i + 1 <= n else Q(0) for j in range(n)] for i in range(n)
    ]
    return tuple(_det([row[:m] for row in matrix[:m]]) for m in range(1, n + 1))


def bibo(h):
    return len(h.num) <= len(h.den) and all(x > 0 for x in hurwitz(h.den))


def admissible(h):
    """FVT for ordinary strictly proper images, after cancellation in sH."""
    return h.strictly_proper() and bibo(RF((0,) + h.num, h.den))


def _companion(h):
    """Verify (sI-A) v = D e_n and c^T v = N with v_i = s^i."""
    d, n = h.den, h.num
    size = len(d) - 1
    basis = [tuple(Q(i == j) for j in range(size)) for i in range(size)]
    a = basis[1:] + [tuple(-x for x in d[:-1])]
    c = n + (Q(0),) * (size - len(n))
    for i, row in enumerate(a):
        # A row times v has precisely the row's coefficients.
        lhs = add((0,) + basis[i], scale(row, -1))
        if lhs != scale(d, basis[-1][i]):
            raise ValueError("companion polynomial residual")
    if poly(c) != n:
        raise ValueError("companion output residual")
    return a, c, basis[-1]


def _dot(v, w):
    return sum((x * y for x, y in zip(v, w, strict=True)), Q(0))


def values(h):
    """Compare c^T exp(At) e_n at both endpoints with rational limits.

    A simple zero contributes the spectral projection v w^T / (w^T v).
    Other admissible modes decay. No factorisation over Q is needed.
    """
    if not h.strictly_proper():
        raise ValueError("IVT requires an ordinary strictly proper image")
    d, n = h.den, h.num
    if n == ZERO:
        return Q(0), Q(0)
    a, c, b = _companion(h)
    initial = _dot(c, b)
    if initial != (n[-1] / d[-1] if len(n) == len(d) - 1 else 0):
        raise ValueError("IVT residual")
    if not admissible(h):
        return initial, None
    final = Q(0)
    if not d[0]:
        v, w = b[::-1], d[1:]
        if (
            not _dot(w, v)
            or any(_dot(row, v) for row in a)
            or any(_dot(w, col) for col in zip(*a, strict=True))
        ):
            raise ValueError("invalid zero-mode projection")
        final = _dot(c, v) * _dot(w, b) / _dot(w, v)
    sh = RF((0,) + n, d)
    if final != sh.num[0] / sh.den[0]:
        raise ValueError("FVT residual")
    return initial, final


def _boundary(p, jets):
    # The coefficient of s^i is sum_{k>i} p_k y^(k-1-i)(0+).
    return poly(
        sum((p[k] * jets[k - 1 - i] for k in range(i + 1, len(p))), Q(0)) for i in range(len(p) - 1)
    )


def solve(d, n, poles, u, initials):
    """Invert D(s)Y = N(s)U + B_D(y) - B_N(u) for classical derivatives."""
    d, n, u = poly(d), poly(n), tuple(u)
    y0 = tuple(map(scalar, initials))
    if len(d) < 2 or len(y0) != len(d) - 1 or scale(factored(poles), d[-1]) != d:
        raise ValueError("invalid ODE order, factors or initial vector")
    u0 = tuple(initial_jet(u, j) for j in range(len(n) - 1))
    rhs = add(_boundary(d, y0), scale(_boundary(n, u0), -1))
    transform = image(u)
    combined = dict(poles)
    # Only the actual poles of U enter D times the reduced denominator of U.
    for a in {a for _, a, _ in u}:
        expansion = translate(transform.den, a)
        power = next(i for i, c in enumerate(expansion) if c)
        if power:
            combined[a] = combined.get(a, 0) + power
    return invert(
        add(mul(n, transform.num), mul(rhs, transform.den)), mul(d, transform.den), combined
    )


def recurrence(d, n, u, initials, steps):
    """Compute the discrete sequence y^(j)(0+) directly from the ODE."""
    d, n, u = poly(d), poly(n), tuple(u)
    y = list(map(scalar, initials))
    if len(d) < 2 or len(y) != len(d) - 1:
        raise ValueError("initial vector must have length deg D")
    for j in range(order(steps)):
        forcing = sum(c * initial_jet(u, j + k) for k, c in enumerate(n))
        lower = sum(c * y[j + k] for k, c in enumerate(d[:-1]))
        y.append((forcing - lower) / d[-1])
    return tuple(y)
