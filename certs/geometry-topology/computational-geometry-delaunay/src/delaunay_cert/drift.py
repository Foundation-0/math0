"""Reproducible failures of two explicitly ordered floating predicates.

Each input is exactly representable. The binary32 evaluator rounds after
each operation by packing to single precision. The binary64 evaluator uses
separate Python float operations. There are no fused multiply-adds.
"""

from struct import Struct

from .predicates import incircle, orient2d


_SINGLE = Struct("<f")


def _binary32(value):
    return _SINGLE.unpack(_SINGLE.pack(value))[0]


_FORMATS = {"binary32": (1 << 24, _binary32), "binary64": (1 << 53, float)}


def _delta(p, q, r):
    return r(p[0] - q[0]), r(p[1] - q[1])


def _cross(u, v, r):
    return r(r(u[0] * v[1]) - r(u[1] * v[0]))


def _orient(a, b, c, r):
    return _cross(_delta(b, a, r), _delta(c, a, r), r)


def _incircle(a, b, c, d, r):
    def lift(p):
        x, y = p
        return r(r(x * x) + r(y * y))

    u, v, w = (_delta(p, d, r) for p in (a, b, c))
    first = r(lift(u) * _cross(v, w, r))
    second = r(lift(v) * _cross(w, u, r))
    third = r(lift(w) * _cross(u, v, r))
    return r(r(first + second) + third)


def _walk(scores, diagonal):
    """Flip a strict violation until the diagonal is legal or repeats.

    For each diagonal, always test the CCW triangle starting at its
    alphabetically first endpoint and following the quadrilateral.
    """
    path = [diagonal]
    while True:
        order, other = ("ABCD", "BD") if diagonal == "AC" else ("BCDA", "AC")
        if scores[order] <= 0:
            return path
        if other in path:
            return path + [other]
        path.append(other)
        diagonal = other


def _witness(precision, predicate):
    m, r = _FORMATS[precision]
    if predicate == "orient2d":
        pts = [[-m, -m], [m - 3, m - 2], [m - 4, m - 3]]
        orders = ("ABC", "BAC", "CAB")
        exact, rounded = orient2d, _orient
    else:
        pts = [[-m, 1 - m], [m - 1, -m], [m - 1, m - 1], [1 - m, m]]
        orders = ("ABCD", "BCDA", "DABC")
        exact, rounded = incircle, _incircle

    native = [[r(x), r(y)] for x, y in pts]
    if native != pts:
        raise ValueError("inexact witness input")
    expected, observed = {}, {}
    for order in orders:
        indices = [ord(label) - ord("A") for label in order]
        expected[order] = exact(*(pts[i] for i in indices))
        value = rounded(*(native[i] for i in indices), r)
        if not value.is_integer():
            raise ValueError("nonintegral rounded score")
        observed[order] = int(value)

    record = {"kind": "drift", "name": f"{precision}-{predicate}", "points": pts,
              "exact": expected, "rounded": observed}
    if predicate == "orient2d":
        if expected != {"ABC": 1, "BAC": -1, "CAB": 1} or (
                observed != {"ABC": -4 * m, "BAC": -2, "CAB": 0}):
            raise ValueError("triangle inversion did not reproduce")
    else:
        # Both triangulations must be geometrically flippable.
        for i in range(4):
            a, b, c = (pts[(i + j) % 4] for j in range(3))
            u, v, w = (native[(i + j) % 4] for j in range(3))
            if orient2d(a, b, c) <= 0 or _orient(u, v, w, r) <= 0:
                raise ValueError("nonconvex quadrilateral")
        k = 2 * (2 * m - 1) * (2 * m * m - 2 * m + 1)
        if expected != {"ABCD": -k, "BCDA": k, "DABC": k} or (
                observed != {"ABCD": 16 * m**3, "BCDA": 32 * m**3, "DABC": 0}):
            raise ValueError("inconsistent circle tests did not reproduce")
        record["exact_walk"] = _walk(expected, "AC")
        record["rounded_walk"] = _walk(observed, "AC")
    return record


def records():
    """Evaluate the inversion and the two-state flip cycle in each format."""
    return [_witness(fmt, predicate) for fmt in _FORMATS
            for predicate in ("orient2d", "incircle")]


def _same(actual, expected):
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        return actual.keys() == expected.keys() and all(
            _same(actual[k], v) for k, v in expected.items())
    if type(expected) is list:
        return len(actual) == len(expected) and all(
            _same(x, y) for x, y in zip(actual, expected))
    return actual == expected


def verify(record):
    """Replay a named witness and require exact types and values."""
    if type(record) is not dict or type(record.get("name")) is not str:
        raise ValueError("missing witness name")
    fmt, _, predicate = record["name"].partition("-")
    if fmt not in _FORMATS or predicate not in ("orient2d", "incircle"):
        raise ValueError("unknown witness")
    if not _same(record, _witness(fmt, predicate)):
        raise ValueError("invalid drift record")
