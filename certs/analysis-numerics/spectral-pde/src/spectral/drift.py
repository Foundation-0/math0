"""Deterministic binary64 counterexamples with exact rational controls."""

import sys
from fractions import Fraction as Q


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _heat():
    alpha, dt, dx = Q(1, 100), Q(81, 50), Q(9, 50)
    ratio = alpha * dt / (dx * dx)
    rounded = float(alpha) * float(dt) / (float(dx) * float(dx))
    factor = 1 - 4 * ratio
    approx = 1.0 - 4.0 * rounded
    _require(factor == -1 and approx < -1, "expected Nyquist amplification")
    return dict(id="drift-heat", alpha=str(alpha), dt=str(dt), dx=str(dx),
                ratio=str(ratio), rounded_ratio=rounded.hex(),
                factor=str(factor), rounded_factor=approx.hex())


def _eliminate(matrix):
    # Eliminate vertex 0 first. Update the upper triangle and use symmetry.
    x, y, z = matrix[0]
    d = matrix[1][1] - (y / x) * y
    e = matrix[1][2] - (y / x) * z
    f = matrix[2][2] - (z / x) * z
    return [x, d, f - (e / d) * e]


def _grounded():
    # A three-site Neumann path ordered center, left, right. The right
    # endpoint has a one-ulp positive reaction. All inputs are binary64.
    q = Q(1, 2**49)
    matrix = [list(map(Q, row)) for row in
              ((15, -3, -12), (-3, 3, 0), (-12, 0, 12 + q))]
    rounded = [list(map(float, row)) for row in matrix]
    _require(rounded == matrix, "matrix conversion was inexact")
    pivots = _eliminate(matrix)
    failed = _eliminate(rounded)
    # The final diagonal entry of the inverse is the reciprocal of the
    # last Schur complement. Also check the entire third column directly.
    column = [1 / pivots[-1]] * 3
    _require([sum(a * b for a, b in zip(row, column)) for row in matrix]
             == [0, 0, 1], "incorrect inverse column")
    _require(min(pivots) > 0 > failed[-1], "expected pivot sign reversal")
    return dict(id="drift-grounded", reaction=str(q),
                matrix=[list(map(str, row)) for row in matrix],
                pivots=list(map(str, pivots)), inverse_column=list(map(str, column)),
                rounded_pivots=[p.hex() for p in failed],
                rounded_inverse_diagonal=(1.0 / failed[-1]).hex())


def _power(a, b, n):
    """Binary exponentiation in the Gaussian integers."""
    x, y = 1, 0
    while n:
        if n & 1:
            x, y = x * a - y * b, x * b + y * a
        n >>= 1
        if n:
            a, b = a * a - b * b, 2 * a * b
    return x, y


def _cayley():
    # H = [1], dt = 1. Rationalize (1 + i/2)/(1 - i/2).
    t = Q(1, 2)
    u, v = (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)
    n = 65536
    a, b = _power(3, 4, n)
    _require((u, v) == (Q(3, 5), Q(4, 5)) and a*a + b*b == 25**n,
             "exact unit norm lost")
    r, s = float(u), float(v)
    x, y = 1.0, 0.0
    for _ in range(n):
        x, y = x*r - y*s, x*s + y*r
    norm = x*x + y*y
    _require(norm - 1 > 1e-12, "expected accumulated norm error")
    return dict(id="drift-cayley", steps=n, factor=[str(u), str(v)], norm2="1",
                rounded_final=[x.hex(), y.hex()], rounded_norm2=norm.hex(),
                norm2_error=(norm - 1).hex())


_CASES = {"drift-heat": _heat, "drift-grounded": _grounded, "drift-cayley": _cayley}
CASE_IDS = tuple(_CASES)


def records():
    """Replay counterexamples in the stated order of elementary operations."""
    _require((sys.float_info.radix, sys.float_info.mant_dig, sys.float_info.rounds)
             == (2, 53, 1), "requires round-to-nearest binary64")
    return [case() for case in _CASES.values()]


def verify(record):
    """Require exact reproduction including the hexadecimal float encodings."""
    if type(record) is not dict or type(record.get("id")) is not str:
        raise ValueError("invalid contrast record")
    case = _CASES.get(record["id"])
    if case is None or record != case():
        raise ValueError("contrast mismatch")
    if "steps" in record and type(record["steps"]) is not int:
        raise ValueError("invalid step count")
