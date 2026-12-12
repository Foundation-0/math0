"""Integer grid counts, polynomial interpolation and lattice volume checks."""

from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd

from .core import require


POLYGONS = {
    "unit": ((0, 0), (1, 0), (0, 1)),
    "box": ((-2, -1), (3, -1), (3, 2), (-2, 2)),
    "skew": ((-2, 1), (4, -2), (2, 5)),
    "hex": ((-3, 0), (-1, -2), (3, -1), (4, 2), (1, 4), (-2, 3)),
}


def turn(a, b, p):
    """Twice the signed area of the triangle abp."""
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def pick(vertices):
    """Check a strictly convex counterclockwise lattice polygon."""
    n = len(vertices)
    require(n >= 3 and all(len(v) == 2 for v in vertices), "polygon dimension")
    require(len(set(map(tuple, vertices))) == n, "repeated or missing vertices")
    require(all(type(x) is int for v in vertices for x in v), "nonlattice polygon")
    edges = tuple(zip(vertices, vertices[1:] + vertices[:1]))
    require(all(turn(a, b, v) > 0 for a, b in edges for v in vertices
                if v != a and v != b), "unsupported edge or orientation")
    fan = tuple(turn(vertices[0], a, b) for a, b in edges[1:-1])
    steps = tuple(gcd(b[0] - a[0], b[1] - a[1]) for a, b in edges)

    interior = boundary = 0
    box = (range(min(axis), max(axis) + 1) for axis in zip(*vertices))
    for point in product(*box):
        slack = min(turn(a, b, point) for a, b in edges)
        interior += slack > 0
        boundary += slack == 0
    require(boundary == sum(steps), "boundary count disagrees with edge indices")
    require(sum(fan) == 2 * interior + boundary - 2, "Pick identity")
    return fan, steps, (sum(fan), interior, boundary)


def reeve_weights(r, t, x, y, z):
    """Barycentric weights with sum rt for the four lifted generators."""
    return r * (t - x - y) + z, r * x - z, r * y - z, z


def reeve_heights(r):
    """Enumerate lattice representatives in the half-open lifted parallelepiped."""
    heights = {}
    for x, y, z, t in product(range(2), range(2), range(r), range(4)):
        if all(0 <= a < r for a in reeve_weights(r, t, x, y, z)):
            require(z not in heights, "duplicate representative")
            heights[z] = t
    require(len(heights) == r, "missing representative")
    return tuple(heights[z] for z in range(r))


def grid(family, d, r, t):
    """Count by testing closed and open halfspaces on the same grid."""
    require(family in ("simplex", "cube", "cross", "reeve"), "unknown family")
    if family == "reeve":
        box = (range(t + 1), range(t + 1), range(r * t + 1))
    else:
        box = (range(-t if family == "cross" else 0, t + 1),) * d
    closed = interior = 0
    for point in product(*box):
        if family == "simplex":
            slack = min(min(point), t - sum(point))
        elif family == "cube":
            slack = min(min(point), t - max(point))
        elif family == "cross":
            slack = t - sum(map(abs, point))
        else:
            slack = min(reeve_weights(r, t, *point))
        closed += slack >= 0
        interior += slack > 0
    return closed, interior


def interpolate(samples):
    """Lagrange interpolation at consecutive integers starting at zero."""
    nodes = range(len(samples))
    coeffs = [Fraction(0)] * len(samples)
    for i, value in enumerate(samples):
        term = [Fraction(value)]
        for j in nodes:
            if i != j:
                term = [(a - j * b) / (i - j)
                        for a, b in zip([Fraction(0)] + term, term + [Fraction(0)])]
        coeffs[:len(term)] = [a + b for a, b in zip(coeffs, term)]
    return tuple(coeffs)


def evaluate(coeffs, t):
    result = 0
    for c in reversed(coeffs):
        result = t * result + c
    return result


def ehrhart(emit, family, d, r=1):
    """Reconstruct L from t=0..d and reserve d+1..5 for extrapolation."""
    require(family in ("simplex", "cube", "cross", "reeve"), "unknown family")
    require(2 <= d <= 4 and r >= 1 and (family != "reeve" or d == 3), "parameters")
    key = f"lattice.{family}{r if family == 'reeve' else d}"
    closed, interior = zip(*(grid(family, d, r, t) for t in range(1, 6)))
    counts = (1,) + closed
    coeffs = interpolate(counts[:d + 1])
    scale = factorial(d)
    normalized = {"simplex": 1, "cube": scale, "cross": 2**d, "reeve": r}[family]
    require(coeffs[0] == 1 and coeffs[-1] * scale == normalized, key + " volume")

    # Multiply the counting series by (1-z)^(d+1).
    h = tuple(sum((-1)**j * comb(d + 1, j) * counts[i - j] for j in range(i + 1))
              for i in range(d + 1))
    require(min(h) >= 0 and sum(h) == normalized and h[-1] == interior[0], key + " h*")
    for t, (total, strict) in enumerate(zip(closed, interior), 1):
        require(evaluate(coeffs, t) == total, key + " closed")
        require((-1)**d * evaluate(coeffs, -t) == strict, key + " reciprocity")
        require(sum(a * comb(t + d - j, d) for j, a in enumerate(h)) == total,
                key + " counting series")

    if d == 3:
        require(closed[1] - 3*closed[0] + 3 + interior[0] == normalized,
                key + " two-dilation volume")
    if family == "reeve":
        vertices = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, r))
        for i, v in enumerate(vertices):
            expected = tuple(r * int(i == j) for j in range(4))
            require(reeve_weights(r, 1, *v) == expected, key + " vertex weights")
        base = turn(*(v[:2] for v in vertices[:3]))
        require(base * vertices[3][2] == normalized, key + " base times height")
        require((closed[0], interior[0]) == (4, 0), key + " emptiness")
        heights = reeve_heights(r)
        require(tuple(heights.count(i) for i in range(4)) == h == (1, 0, r - 1, 0),
                key + " height distribution")
        emit(key + ".vertices", *(x for v in vertices for x in v))
        emit(key + ".heights", *heights)

    scaled = tuple(c * scale for c in coeffs)
    require(all(a.denominator == 1 for a in scaled), key + " coefficient denominators")
    emit(key + ".closed", *closed)
    emit(key + ".interior", *interior)
    emit(key + ".polynomial", scale, *(a.numerator for a in scaled))
    emit(key + ".hstar", *h)
    emit(key + ".volume", coeffs[-1].numerator, coeffs[-1].denominator)


def certify(emit):
    for name, vertices in POLYGONS.items():
        key = "lattice.pick." + name
        triangles, boundary, counts = pick(vertices)
        emit(key + ".vertices", *(x for v in vertices for x in v))
        emit(key + ".triangles", *triangles)
        emit(key + ".boundary", *boundary)
        emit(key + ".counts", *counts)
    for d in range(2, 5):
        for family in ("simplex", "cube", "cross"):
            ehrhart(emit, family, d)
    for r in (1, 2, 3, 5, 7):
        ehrhart(emit, "reeve", 3, r)
