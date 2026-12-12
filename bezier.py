"""Construct exact Bézier certificates by binomial expansion and affine blends."""

from fractions import Fraction as Q
from math import comb, prod


def _encode(rows):
    return [[str(x) for x in row] for row in rows]


def _basis(n):
    # Each row expands one Bernstein polynomial in ascending powers of t.
    return [[0 if j < i else (-1)**(j-i) * comb(n, i) * comb(n-i, j-i)
             for j in range(n+1)] for i in range(n+1)]


def _elevation(n):
    rows = []
    for i in range(n+2):
        w = Q(i, n+1)
        rows.append([w if j == i-1 else 1-w if j == i else Q(0)
                     for j in range(n+1)])
    return rows


def basis_record(n):
    if type(n) is not int or n < 0:
        raise ValueError("nonnegative integer degree required")
    inverse = [[Q(comb(j, i), comb(n, i)) for j in range(n+1)]
               for i in range(n+1)]
    return {
        "kind": "bernstein", "degree": n, "basis": _encode(_basis(n)),
        "inverse": _encode(inverse), "elevation": _encode(_elevation(n)),
        "det": prod(comb(n, i) for i in range(n+1)),
        "marsden": [(-1)**i * comb(n, i) for i in range(n+1)],
    }


def _controls(points):
    net = [[Q(x) for x in point] for point in points]
    if not net or not net[0] or any(len(p) != len(net[0]) for p in net):
        raise ValueError("empty or ragged controls")
    return net


def split(points, u):
    """Read off both edges of the de Casteljau triangle, including their join."""
    return _edges(_controls(points), Q(u))


def _edges(level, u):
    left, right = [level[0]], [level[-1]]
    while len(level) > 1:
        level = [[(1-u)*x + u*y for x, y in zip(a, b)]
                 for a, b in zip(level, level[1:])]
        left.append(level[0])
        right.append(level[-1])
    return left, right[::-1]


def _apply(matrix, points):
    return [[sum(a*b for a, b in zip(row, axis)) for axis in zip(*points)]
            for row in matrix]


def _variations(points, form):
    values = [sum(a*x for a, x in zip(form, point)) + form[-1] for point in points]
    signs = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def curve_record(points, u):
    """Build a certificate for rational controls of a common positive dimension."""
    points = _controls(points)
    u = Q(u)
    if not 0 < u < 1:
        raise ValueError("interior split required")
    n, d = len(points)-1, len(points[0])
    unit = [[int(i == j) for j in range(n+1)] for i in range(n+1)]
    left_operator, right_operator = _edges(unit, u)
    left, right = _edges(points, u)
    derivative = [[n*(y-x) for x, y in zip(a, b)] for a, b in zip(points, points[1:])]
    grid = sorted({Q(i, n+3) for i in range(n+4)} | {u, Q(1, 2)})
    samples = [_edges(points, t)[0][-1] for t in grid]

    # Coordinate hyperplanes and two oblique sections, one through the first point.
    forms = [[int(i == j) for j in range(d)] + [0] for i in range(d)]
    forms += [[(-1)**i * (i+1) for i in range(d)] + [Q(1, 3)],
              [1]*d + [-sum(points[0])]]
    return {
        "kind": "bezier", "degree": n, "control": _encode(points), "u": str(u),
        "power": _encode(_apply(list(zip(*_basis(n))), points)),
        "hodograph": _encode(derivative), "elevated": _encode(_apply(_elevation(n), points)),
        "left": _encode(left), "right": _encode(right),
        "left_operator": _encode(left_operator), "right_operator": _encode(right_operator),
        "grid": [str(t) for t in grid], "samples": _encode(samples),
        "forms": _encode(forms),
        "variations": [[_variations(points, f), _variations(samples, f)] for f in forms],
    }


def records():
    for n in range(13):
        yield basis_record(n)
        for d, u in enumerate((Q(1, 5), Q(3, 7), Q(17, 19)), start=1):
            net = [[Q((-1)**i * (1 + (3*i+n) % 7), i+1),
                    Q(2*i-n, n+1), Q((i*i + 5*n) % 11 - 5, 3)][:d]
                   for i in range(n+1)]
            yield curve_record(net, u)
