"""Tropical arithmetic over Q. None is the additive identity in either order."""

import re
from fractions import Fraction
from itertools import product


def _scalar(x):
    if x is not None and type(x) not in (int, Fraction):
        raise ValueError("expected int, Fraction or None")
    return x


def plus(a, b, *, maximize=False):
    """Tropical sum. None denotes +infinity for min and -infinity for max."""
    _scalar(a)
    _scalar(b)
    if a is None:
        return b
    if b is None:
        return a
    return max(a, b) if maximize else min(a, b)


def times(a, b):
    """Tropical product."""
    _scalar(a)
    _scalar(b)
    return None if a is None or b is None else a + b


def _shape(a):
    if not a or not a[0] or any(len(row) != len(a[0]) for row in a):
        raise ValueError("expected a nonempty rectangular matrix")
    for row in a:
        for x in row:
            _scalar(x)
    return len(a), len(a[0])


def identity(n):
    if type(n) is not int or n <= 0:
        raise ValueError("positive dimension required")
    return [[0 if i == j else None for j in range(n)] for i in range(n)]


def add(a, b, *, maximize=False):
    if _shape(a) != _shape(b):
        raise ValueError("incompatible shapes")
    return [[plus(x, y, maximize=maximize) for x, y in zip(u, v)] for u, v in zip(a, b)]


def matmul(a, b, *, maximize=False):
    """Rectangular tropical product over exact, unbounded scalars."""
    if _shape(a)[1] != _shape(b)[0]:
        raise ValueError("incompatible inner dimensions")
    choose = max if maximize else min
    cols = list(zip(*b))
    return [[choose((x + y for x, y in zip(row, col)
                     if x is not None and y is not None), default=None)
             for col in cols] for row in a]


def closure(a, *, maximize=False):
    """Repeated squaring, with an extra relaxation to detect improving cycles."""
    n, m = _shape(a)
    if n != m:
        raise ValueError("expected a square matrix")
    unit = identity(n)
    result = add(unit, a, maximize=maximize)
    length = 1
    while length < n - 1:
        result = matmul(result, result, maximize=maximize)
        length *= 2
    extended = matmul(a, result, maximize=maximize)
    if add(unit, extended, maximize=maximize) != result or any(
            result[i][i] != 0 for i in range(n)):
        raise ValueError("improving cycle")
    return result


def _encode(x):
    return None if x is None else str(x)


def _decode(x):
    if x is None:
        return None
    if (type(x) is not str or len(x) > 256 or
            not re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x)):
        raise ValueError("bad rational")
    try:
        q = Fraction(x)
    except ZeroDivisionError as exc:
        raise ValueError("bad denominator") from exc
    if str(q) != x:
        raise ValueError("noncanonical rational")
    return q


def records():
    out = []
    for nums in ((-5, -1, 0, 1, 7),
                 (Fraction(-7, 3), Fraction(-1, 3), 0, Fraction(2, 5), Fraction(9, 7)),
                 (-(2**65), Fraction(-1, 2**61), 0, 2**64, 2**64 + 1)):
        xs = [None, *nums]
        for high in (False, True):
            out.append({
                "kind": "semiring", "order": "max" if high else "min",
                "values": list(map(_encode, xs)),
                "sums": [[_encode(plus(x, y, maximize=high)) for y in xs] for x in xs],
                "products": [[_encode(times(x, y)) for y in xs] for x in xs],
            })
    return out


def verify(r):
    """Check both tables independently, then test the laws on every ordered triple."""
    if (type(r) is not dict or set(r) != {"kind", "order", "values", "sums", "products"}
            or r["kind"] != "semiring" or r["order"] not in ("min", "max")
            or type(r["values"]) is not list or not 3 <= len(r["values"]) <= 32):
        raise ValueError("invalid semiring record")
    xs = list(map(_decode, r["values"]))
    if len(set(xs)) != len(xs) or None not in xs or 0 not in xs:
        raise ValueError("need distinct values and both identities")
    high = r["order"] == "max"
    for field in ("sums", "products"):
        grid = r[field]
        if type(grid) is not list or len(grid) != len(xs):
            raise ValueError("invalid table height")
        for a, row in zip(xs, grid):
            if type(row) is not list or len(row) != len(xs):
                raise ValueError("invalid table width")
            for b, cell in zip(xs, row):
                if field == "products":
                    want = None if None in (a, b) else a + b
                elif None in (a, b):
                    want = b if a is None else a
                else:
                    want = a if (a > b) == high else b
                if _decode(cell) != want:
                    raise ValueError("incorrect tropical " + field)

    def op(a, b):
        return plus(a, b, maximize=high)

    for a, b, c in product(xs, repeat=3):
        if not (op(a, a) == op(None, a) == op(a, None) == a
                and times(0, a) == times(a, 0) == a
                and times(None, a) is None and times(a, None) is None
                and op(a, b) == op(b, a) and times(a, b) == times(b, a)
                and op(a, op(b, c)) == op(op(a, b), c)
                and times(a, times(b, c)) == times(times(a, b), c)
                and times(a, op(b, c)) == op(times(a, b), times(a, c))
                and times(op(a, b), c) == op(times(a, c), times(b, c))):
            raise ValueError("semiring law failed")
