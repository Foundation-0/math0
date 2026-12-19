"""Continued-fraction witnesses for the two integral Pell equations."""

from math import gcd, isqrt
from sys import float_info

RADICANDS = (2, 3, 7, 13, 61, 109, 157, 313)
HARD = (61, 109, 157, 313)


def norm(d, x, y):
    return x * x - d * y * y


def binary64(d, x, y):
    """The operation order matters. Test the residual and a rearranged equality."""
    if (float_info.radix, float_info.mant_dig, float_info.rounds) != (2, 53, 1):
        raise ValueError("diagnostics require round-to-nearest binary64")
    left = float(x) * float(x)
    right = float(d) * (float(y) * float(y))
    return int(left - right), left == right + 1.0


def _period(d):
    a0 = isqrt(d)
    a, m, q = a0, 0, 1
    terms = []
    while True:
        m = q * a - m
        q = (d - m * m) // q
        a = (a0 + m) // q
        terms.append(a)
        if a == 2 * a0:
            return terms


def _record(d):
    period = _period(d)
    steps = period * (1 + len(period) % 2)
    x0, x, y0, y = 0, 1, 1, 0
    pairs = []
    for a in [isqrt(d)] + steps[:-1]:
        x0, x, y0, y = x, a * x + x0, y, a * y + y0
        pairs.append([x, y])
    obstruction = []
    if d in (3, 7):
        modulus = 3 if d == 3 else 4
        residues = sorted({norm(d, i, j) % modulus
                           for i in range(modulus) for j in range(modulus)})
        obstruction = [modulus, residues]
    rounding = {}
    if d in HARD:
        for u, v in ((x - x0, y - y0), (x0, y0), (x + x0, y + y0)):
            if binary64(d, u, v)[1] and abs(norm(d, u, v)) != 1:
                rounding = {"residual": binary64(d, x, y)[0],
                            "false_positive": [u, v, norm(d, u, v)]}
                break
    return {"kind": "pell", "d": d, "a0": isqrt(d), "period": period,
            "convergents": pairs, "positive": [x, y],
            "negative": pairs[len(period) - 1] if len(period) % 2 else [],
            "obstruction": obstruction, "binary64": rounding}


def records():
    for d in RADICANDS:
        yield _record(d)


def _check_period(d, a0, period):
    # The complete quotient is (sqrt(d)+m)/q. Certify both floor bounds
    # directly by squaring and demand the first return to its initial state.
    if not a0 * a0 < d < (a0 + 1) ** 2 or a0 < 1 or not period:
        raise ValueError("invalid integer part or empty period")
    start = (a0, d - a0 * a0)
    m, q = start
    seen = set()
    for a in period:
        if (m, q) in seen:
            raise ValueError("continued-fraction period repeats")
        seen.add((m, q))
        r = a * q - m
        if not (a >= 1 and r >= 0 and r * r < d < (r + q) ** 2):
            raise ValueError("invalid complete quotient digit")
        q, remainder = divmod(d - r * r, q)
        if remainder or q <= 0:
            raise ValueError("invalid surd denominator")
        m = r
    if (m, q) != start:
        raise ValueError("incomplete continued-fraction cycle")


def _check_solutions(d, a0, period, pairs, positive, negative):
    length = len(period)
    if len(pairs) != (2 if length % 2 else 1) * length:
        raise ValueError("wrong number of convergents")
    first = {1: [], -1: []}
    # Check each column of the convergent matrix, including its orientation.
    previous, older = (1, 0), (0, 1)
    for k, pair in enumerate(pairs):
        x, y = pair
        a = a0 if k == 0 else period[(k - 1) % length]
        if (x - older[0], y - older[1]) != (a * previous[0], a * previous[1]):
            raise ValueError("convergent recurrence failed")
        if x * previous[1] - y * previous[0] != (1 if k % 2 else -1):
            raise ValueError("wrong convergent determinant")
        z = norm(d, x, y)
        if z in first and not first[z]:
            first[z] = pair
        older, previous = previous, pair
    if not positive or positive != pairs[-1] or first != {1: positive, -1: negative}:
        raise ValueError("wrong or nonminimal Pell solution")
    if negative != (pairs[length - 1] if length % 2 else []):
        raise ValueError("negative solution disagrees with period parity")


def _round_int(n):
    """Round an integer to a 53-bit significand with ties to even."""
    step = 1 << max(0, n.bit_length() - 53)
    q, r = divmod(n, step)
    return (q + int(2*r > step or (2*r == step and q % 2))) * step


def _simulate(d, x, y):
    # Each operand and intermediate is integral throughout these examples.
    left = _round_int(_round_int(x)**2)
    right = _round_int(d * _round_int(_round_int(y)**2))
    return _round_int(left - right), left == _round_int(right + 1)


def _check_rounding(d, positive, report):
    if d not in HARD:
        if report != {}:
            raise ValueError("unexpected binary64 example")
        return
    if set(report) != {"residual", "false_positive"}:
        raise ValueError("missing binary64 witnesses")
    if binary64(d, *positive) != _simulate(d, *positive):
        raise ValueError("unexpected binary64 behavior")
    residual, _ = _simulate(d, *positive)
    if report["residual"] != residual or residual == 1:
        raise ValueError("wrong binary64 residual")
    u, v, z = report["false_positive"]
    if (min(u, v) <= 0 or gcd(u, v) != 1 or norm(d, u, v) != z or
            abs(z) == 1 or not _simulate(d, u, v)[1] or
            binary64(d, u, v) != _simulate(d, u, v)):
        raise ValueError("invalid binary64 false positive")


def verify(record):
    if set(record) != {"kind", "d", "a0", "period", "convergents", "positive",
                       "negative", "obstruction", "binary64"}:
        raise ValueError("invalid Pell fields")
    d, a0, period = record["d"], record["a0"], record["period"]
    if record["kind"] != "pell" or d not in RADICANDS:
        raise ValueError("unexpected Pell radicand")
    _check_period(d, a0, period)
    _check_solutions(d, a0, period, record["convergents"],
                     record["positive"], record["negative"])
    proof = record["obstruction"]
    if d in (3, 7):
        modulus, residues = proof
        if modulus != {3: 3, 7: 4}[d]:
            raise ValueError("wrong local modulus")
        squares = {a**2 % modulus for a in range(modulus)}
        possible = {(x - d * y) % modulus for x in squares for y in squares}
        if residues != sorted(possible) or modulus - 1 in possible:
            raise ValueError("invalid obstruction to negative Pell")
    elif proof != []:
        raise ValueError("unexpected obstruction")
    _check_rounding(d, record["positive"], record["binary64"])
