"""Rank loss on a filled triangle, with every input exactly representable.

Columns give new integral bases in the orders (0,1,2) and (01,02,12).
The two elementary collapses of edges after removing (12,012) leave
vertex 0. The resulting critical counts refer to the original simplices.
"""

from fractions import Fraction


def binary32(x):
    """Round a rational to a finite binary32 value, nearest with ties to even."""
    if not x:
        return Fraction(0)
    x = Fraction(x)
    exponent = abs(x.numerator).bit_length() - x.denominator.bit_length()
    if abs(x) < Fraction(2) ** exponent:
        exponent -= 1
    spacing = Fraction(2) ** max(exponent - 23, -149)
    result = round(x / spacing) * spacing
    if abs(result) >= 1 << 128:
        raise OverflowError("binary32 overflow")
    return result


def _eliminate(d1, d2, arithmetic):
    """Partial pivoting. The only two non-zero rows form a leading block."""
    rows = [[arithmetic(x) for x in row] for row in d1]
    rows.sort(key=lambda row: -abs(row[0]))
    first, second, _ = rows
    multiplier = arithmetic(second[0] / first[0])
    residual = [arithmetic(y - arithmetic(multiplier * x))
                for x, y in zip(first, second)]
    rank1 = 1 + int(any(residual))
    rank2 = int(any(arithmetic(x) for (x,) in d2))
    return {
        "multiplier": str(multiplier),
        "residual": list(map(str, residual)),
        "ranks": [rank1, rank2],
        "betti": [3 - rank1, 3 - rank1 - rank2, 1 - rank2],
    }


def witness():
    n = 1 << 13
    d1 = [[n + 1, n, 0], [n, n - 1, 0], [0, 0, 0]]
    d2 = [[0], [0], [1]]
    return {
        "basis0": [[-1, -1, 1], [1, 0, 0], [0, 1, 0]],
        "basis1": [[n + 1, n, 1], [n, n - 1, -1], [0, 0, 1]],
        "d1": d1, "d2": d2,
        "collapse": [[[1, 2], [0, 1, 2]], [[1], [0, 1]], [[2], [0, 2]]],
        "critical": [1, 0, 0],
        "exact": _eliminate(d1, d2, Fraction),
        "binary32": _eliminate(d1, d2, binary32),
    }


def _product(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def _determinant(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)


def _same(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(_same(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(_same(x, y) for x, y in zip(a, b))
    return a == b


def verify(record):
    if not _same(record, witness()):
        raise ValueError("incorrect triangle elimination record")
    u, v = record["basis0"], record["basis1"]
    d1, d2 = record["d1"], record["d2"]
    original = [[-1, -1, 0], [1, 0, -1], [0, 1, 1]]
    if (abs(_determinant(u)) != 1 or abs(_determinant(v)) != 1
            or _product(original, v) != _product(u, d1)
            or _product(v, d2) != [[1], [-1], [1]]
            or _product(d1, d2) != [[0], [0], [0]]):
        raise ValueError("invalid integral change of bases")

    # Cross-check the elimination without relying on the rounding routine.
    # The multiplier lies in [1/2, 1), where half a unit is 2^-25.
    # The rounded multiplier times 8193 is 8192 - 1/8192, nearer to
    # 8192 than to its predecessor 8192 - 1/2048. Times 8192 it gives
    # 8191 exactly, cancelling the entry that should give the next pivot.
    exact, rounded = record["exact"], record["binary32"]
    if (Fraction(exact["multiplier"]) != Fraction(8192, 8193)
            or Fraction(rounded["multiplier"]) != Fraction(8191, 8192)
            or abs(Fraction(8192, 8193) - Fraction(8191, 8192)) >= Fraction(1, 1 << 25)
            or exact["residual"] != ["0", "-1/8193", "0"]
            or rounded["residual"] != ["0", "0", "0"]
            or exact["ranks"] != [2, 1] or rounded["ranks"] != [1, 1]
            or exact["betti"] != [1, 0, 0] or rounded["betti"] != [2, 1, 0]):
        raise ValueError("missing binary32 rank loss")

    cells = {(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)}
    for low, high in record["collapse"]:
        if (tuple(low) not in cells or len(high) != len(low) + 1
                or {s for s in cells if set(low) < set(s)} != {tuple(high)}):
            raise ValueError("invalid elementary collapse")
        cells.difference_update((tuple(low), tuple(high)))
    if cells != {(0,)} or record["critical"] != exact["betti"]:
        raise ValueError("invalid critical counts")
    # Each rank appears in two consecutive degrees, so Euler alone cannot
    # detect the error. Both weak inequalities in degrees 0 and 1 fail.
    b = rounded["betti"]
    if b[0] - b[1] + b[2] != 1 or b[0] <= 1 or b[1] <= 0:
        raise ValueError("missing Morse inequality obstruction")
