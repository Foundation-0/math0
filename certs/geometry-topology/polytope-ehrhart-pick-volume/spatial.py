"""Integral 3-polytopes from vertices, with all arithmetic in Z or Q."""

from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd


def _inputs():
    origin = (0, 0, 0)
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    cube = list(product(range(2), repeat=3))
    yield "simplex", [origin, *axes]
    yield "cube", cube
    yield "octahedron", [p for p in product(range(-1, 2), repeat=3)
                         if sum(map(abs, p)) == 1]
    yield "square-pyramid", [*product((-1, 1), (-1, 1), (0,)), (0, 0, 2)]
    yield "triangular-prism", [(x, y, z) for x, y, z in cube if x + y <= 1]
    yield "cuboctahedron", [p for p in product(range(-1, 2), repeat=3)
                            if sum(map(abs, p)) == 2]
    for k in (2, 3, 4):
        yield f"simplex-{k}", [origin, (k, 0, 0), (0, k, 0), (0, 0, k)]
    yield "skew-cube", [(x - y - 2, y + z - 1, z - 2) for x, y, z in cube]
    for r in (*range(1, 14), 20):
        yield f"reeve-{r}", [origin, axes[0], axes[1], (1, 1, r)]


def _delta(p, q):
    return tuple(x - y for x, y in zip(p, q))


def _cross(p, q):
    x, y, z = p
    a, b, c = q
    return y*c - z*b, z*a - x*c, x*b - y*a


def _dot(p, q):
    return p[0]*q[0] + p[1]*q[1] + p[2]*q[2]


def _hull(vertices):
    """Every facet contains a noncollinear triple exposing a supporting plane."""
    planes = set()
    for p, q, r in combinations(vertices, 3):
        n = _cross(_delta(q, p), _delta(r, p))
        g = gcd(*n)
        if g == 0:
            continue
        n = tuple(x // g for x in n)
        heights = [_dot(n, v) for v in vertices]
        d = _dot(n, p)
        if min(heights) == max(heights):
            raise ValueError("coplanar input")
        if d == max(heights):
            planes.add((*n, d))
        elif d == min(heights):
            planes.add(tuple(-x for x in (*n, d)))
    if len(planes) < 4:
        raise ValueError("no full-dimensional hull")
    return [list(plane) for plane in sorted(planes)]


def _triangulate(vertices, planes):
    """Pull the first vertex, then the least vertex in each opposite facet."""
    faces = [{i for i, v in enumerate(vertices) if _dot(n, v) == d}
             for *n, d in planes]
    if any(sum(i in f for f in faces) < 3 for i in range(len(vertices))):
        raise ValueError("input contains a nonvertex")
    edges = set()
    for f, g in combinations(faces, 2):
        common = f & g
        if len(common) > 2:
            raise ValueError("nonminimal edge")
        if len(common) == 2:
            edges.add(tuple(sorted(common)))
    chi = len(vertices) - len(edges) + len(faces) - 1
    tetrahedra = []
    determinants = []
    for face in faces:
        if 0 in face:
            continue
        i = min(face)
        opposite = face - {i}
        fan = [(j, k) for j, k in sorted(edges) if j in opposite and k in opposite]
        if len(fan) != len(face) - 2:
            raise ValueError("incomplete facet fan")
        for j, k in fan:
            p, q, r = (_delta(vertices[v], vertices[0]) for v in (i, j, k))
            det = _dot(p, _cross(q, r))
            if not det:
                raise ValueError("degenerate tetrahedron")
            if det < 0:
                j, k = k, j
            tetrahedra.append([0, i, j, k])
            determinants.append(abs(det))
    return tetrahedra, determinants, chi


def _count(vertices, planes, t):
    # Closed points by direct evaluation of every lattice candidate.
    xs, ys, zs = [range(t*min(axis), t*max(axis) + 1) for axis in zip(*vertices)]
    closed = sum(all(a*x + b*y + c*z <= t*d for a, b, c, d in planes)
                 for x, y, z in product(xs, ys, zs))
    # Independent open scan. For each column intersect the integer z intervals
    # from c*z <= t*d - 1 - a*x - b*y, including negative and zero c.
    interior = 0
    for x, y in product(xs, ys):
        lo, hi = zs[0], zs[-1]
        for a, b, c, d in planes:
            bound = t*d - 1 - a*x - b*y
            if c > 0:
                hi = min(hi, bound // c)
            elif c < 0:
                lo = max(lo, -((-bound) // c))
            elif bound < 0:
                break
        else:
            interior += max(0, hi - lo + 1)
    return [closed, interior]


def _interpolate(values):
    """Lagrange interpolation on 1, 2, 3, 4 leaves the constant free."""
    result = [Fraction(0)] * 4
    for i, y in enumerate(values, 1):
        terms = [Fraction(y)]
        for j in range(1, 5):
            if j != i:
                terms = [(a - j*b) / (i - j)
                         for a, b in zip([Fraction(0)] + terms, terms + [Fraction(0)])]
        result = [u + v for u, v in zip(result, terms)]
    return result


def _evaluate(coefficients, t):
    return sum(c * t**i for i, c in enumerate(coefficients))


def _integer(value):
    if value.denominator != 1:
        raise ValueError("inexact conversion to integer")
    return value.numerator


def _h_star(coefficients):
    # Evaluate at 0 through 3. The resulting binomial basis matrix is unit lower
    # triangular, so forward substitution has no divisibility assumptions.
    h = []
    for t in range(4):
        known = sum(x * comb(t + 3 - k, 3) for k, x in enumerate(h))
        h.append(_integer(_evaluate(coefficients, t) - known))
    return h


def _build(name, vertices):
    planes = _hull(vertices)
    cells, determinants, chi = _triangulate(vertices, planes)
    volume = Fraction(sum(determinants), 6)
    counts = [_count(vertices, planes, t) for t in range(1, 8)]
    c = _interpolate([closed for closed, _ in counts[:4]])
    if c[0] != chi or chi != 1 or c[3] != volume:
        raise ValueError(f"{name} Euler characteristic or volume")
    c6 = [_integer(6*x) for x in c]
    h = _h_star(c)
    if min(h) < 0 or h[0] != 1 or h[3] != counts[0][1] or sum(h) != 6*volume:
        raise ValueError(f"{name} h* invariants")
    for t, (closed, interior) in enumerate(counts, 1):
        if _evaluate(c, t) != closed or -_evaluate(c, -t) != interior:
            raise ValueError(f"{name} count or reciprocity at {t}")
        if sum(x*comb(t + 3 - k, 3) for k, x in enumerate(h)) != closed:
            raise ValueError(f"{name} binomial basis at {t}")
    if name in ("simplex", "cube", "skew-cube", "triangular-prism"):
        if any(det != 1 for det in determinants):
            raise ValueError(f"{name} expected a unimodular triangulation")
    if name.startswith("reeve-"):
        r = vertices[3][2]
        if (counts[0] != [4, 0] or volume != Fraction(r, 6)
                or c6 != [6, 12 - r, 6, r] or h != [1, 0, r - 1, 0]
                or (c[1] < 0) != (r >= 13)):
            raise ValueError(f"{name} Reeve obstruction")
    return {
        "name": name, "vertices": [list(p) for p in vertices], "planes": planes,
        "tetrahedra": cells, "volume": [volume.numerator, volume.denominator],
        "counts": counts, "c6": c6, "h": h,
    }


def records():
    for name, vertices in _inputs():
        yield _build(name, vertices)


def _same(actual, expected):
    # JSON booleans and floats must never stand in for exact integer fields.
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, list):
        return len(actual) == len(expected) and all(
            _same(x, y) for x, y in zip(actual, expected))
    return actual == expected


def verify(row):
    """Match the complete certificate against a reconstruction from its name."""
    if not isinstance(row, dict) or type(row.get("name")) is not str:
        raise ValueError("invalid solid record")
    name = row["name"]
    vertices = dict(_inputs()).get(name)
    if not vertices:
        raise ValueError("unknown solid")
    expected = _build(name, vertices)
    if row.keys() != expected.keys():
        raise ValueError(f"{name} unexpected fields")
    for key in expected:
        if not _same(row[key], expected[key]):
            raise ValueError(f"{name} inconsistent {key}")


def mutations():
    """Perturb each scalar in one full certificate, plus type-only faults."""
    row = _build("reeve-13", dict(_inputs())["reeve-13"])
    verify(row)

    def corrupt(path, value):
        if isinstance(value, list):
            for i, element in enumerate(value):
                yield from corrupt(path + (i,), element)
        else:
            yield path, value + 1 if type(value) is int else "unknown"

    edits = [(("h", 0), True), (("c6", 0), 6.0)]
    for field, value in row.items():
        edits.extend(corrupt((field,), value))
    for path, replacement in edits:
        damaged = deepcopy(row)
        target = damaged
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = replacement
        try:
            verify(damaged)
        except ValueError:
            continue
        raise ValueError(f"accepted mutation at {path}")
    return len(edits)
