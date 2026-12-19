"""Integer polygon enumeration, Pick identities and oriented triangle certificates."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _edges(p):
    return zip(p, p[1:] + p[:1])


def _turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def _area2(p):
    return sum(x * v - y * u for (x, y), (u, v) in _edges(p))


def _on(a, b, c):
    return (_turn(a, b, c) == 0 and
            (c[0] - a[0]) * (c[0] - b[0]) <= 0 and
            (c[1] - a[1]) * (c[1] - b[1]) <= 0)


def _intersects(a, b, c, d):
    return ((_turn(a, b, c) * _turn(a, b, d) < 0 and
             _turn(c, d, a) * _turn(c, d, b) < 0) or
            _on(a, b, c) or _on(a, b, d) or _on(c, d, a) or _on(c, d, b))


def _simple(p):
    if len(p) < 3 or len(set(p)) != len(p):
        return False
    for i, (a, b) in enumerate(_edges(p)):
        # Consecutive collinear segments may meet, but may not retrace.
        if _on(p[i - 1], a, b) or _on(a, b, p[i - 1]):
            return False
        for j in range(i + 2, len(p) - (i == 0)):
            if _intersects(a, b, p[j], p[(j + 1) % len(p)]):
                return False
    return True


def _box(p):
    xs, ys = zip(*p)
    return product(range(min(xs), max(xs) + 1), range(min(ys), max(ys) + 1))


def _enumerate(p, t):
    q = [(x * t, y * t) for x, y in p]
    edges = list(_edges(q))
    border = {u for a, b in edges for u in _box((a, b)) if _on(a, b, u)}
    inside = set()
    for u in _box(q):
        if u in border:
            continue
        # Wind a horizontal ray to the right. Half-open intervals count a
        # vertex once on a crossing and with net contribution zero at extrema.
        wind = 0
        for a, b in edges:
            if a[1] <= u[1] < b[1] and _turn(a, b, u) > 0:
                wind += 1
            if b[1] <= u[1] < a[1] and _turn(a, b, u) < 0:
                wind -= 1
        if wind:
            inside.add(u)
    return inside | border, inside


def _length(a, b):
    return gcd(abs(b[0] - a[0]), abs(b[1] - a[1]))


def _in_triangle(tri, u):
    return all(_turn(a, b, u) >= 0 for a, b in _edges(tri))


def _triangulate(p):
    """Clip ears, then split each triangle until all determinants are one."""
    polygon = list(p)
    stack = []
    while len(polygon) > 3:
        for i, b in enumerate(polygon):
            ear = (polygon[i - 1], b, polygon[(i + 1) % len(polygon)])
            if _turn(*ear) > 0 and not any(
                    u not in ear and _in_triangle(ear, u) for u in polygon):
                stack.append(ear)
                del polygon[i]
                break
        else:
            raise ValueError("no ear")
    stack.append(tuple(polygon))

    while stack:
        tri = stack.pop()
        if _turn(*tri) == 1:
            yield [list(u) for u in tri]
            continue
        for u in _box(tri):
            if u not in tri and _in_triangle(tri, u):
                stack.extend((a, b, u) for a, b in _edges(tri) if _turn(a, b, u) > 0)
                break
        else:
            raise ValueError("no lattice subdivision")


def _points(items):
    _require(type(items) is list and all(
        type(u) is list and len(u) == 2 and all(type(x) is int for x in u)
        for u in items), "expected integer vertices")
    return [tuple(u) for u in items]


def _check_mesh(p, triangles, lattice):
    # Unit CCW faces contribute positive winding. Cancellation of internal
    # edges leaves exactly the polygon's oriented chain, proving coverage
    # with multiplicity one off the edges.
    boundary = set()
    for a, b in _edges(p):
        n = _length(a, b)
        dx, dy = (b[0] - a[0]) // n, (b[1] - a[1]) // n
        u = a
        for _ in range(n):
            v = (u[0] + dx, u[1] + dy)
            boundary.add((u, v))
            u = v
    directed = set()
    vertices = set()
    for face in triangles:
        tri = _points(face)
        _require(len(tri) == 3 and _turn(*tri) == 1, "non-unit or reversed face")
        vertices.update(tri)
        for edge in _edges(tri):
            _require(edge not in directed, "duplicate oriented edge")
            directed.add(edge)
    outer = {(a, b) for a, b in directed if (b, a) not in directed}
    _require(outer == boundary, "mesh boundary")
    _require(vertices == lattice, "mesh lattice vertices")
    edges = {frozenset(e) for e in directed}
    _require(len(vertices) - len(edges) + len(triangles) == 1, "Euler relation")


def _ccw(p):
    _require(_simple(p), "non-simple polygon")
    return p if _area2(p) > 0 else p[::-1]


def verify(row):
    """Check a certificate directly, without rerunning ear clipping."""
    _require(type(row) is dict and set(row) == {
        "name", "vertices", "boundary", "area2", "counts", "triangles"
    } and type(row["name"]) is str and row["name"], "polygon record")
    p = _ccw(_points(row["vertices"]))
    area2, boundary = row["area2"], row["boundary"]
    _require(type(area2) is int and area2 == _area2(p), "shoelace")
    _require(type(boundary) is int and boundary == sum(_length(a, b) for a, b in _edges(p)),
             "boundary gcd")
    counts = row["counts"]
    _require(type(counts) is list and len(counts) == 8, "dilation count")
    _require(type(row["triangles"]) is list and len(row["triangles"]) == area2,
             "triangulation area")
    for t, pair in enumerate(counts, 1):
        closed, interior = _enumerate(p, t)
        _require(type(pair) is list and all(type(x) is int for x in pair) and
                 pair == [len(closed), len(interior)], "enumeration")
        total, inside = pair
        _require(total - inside == t * boundary, "segment count")
        _require(2 * inside + t * boundary - 2 == t * t * area2, "Pick")
        for s, count in ((t, total), (-t, inside)):
            _require(2 * count == area2 * s * s + boundary * s + 2, "Ehrhart")
        if t == 1:
            _check_mesh(p, row["triangles"], closed)


def _record(name, p):
    q = _ccw(p)
    return {
        "name": name,
        "vertices": [list(u) for u in p],
        "boundary": sum(_length(a, b) for a, b in _edges(p)),
        "area2": abs(_area2(p)),
        "counts": [[len(s) for s in _enumerate(p, t)] for t in range(1, 9)],
        "triangles": list(_triangulate(q)),
    }


def _canonical(p):
    # For distinct vertices the least cyclic rotation starts at the minimum.
    i = p.index(min(p))
    q = p[i:] + p[:i]
    return min(q, q[:1] + q[:0:-1])


def _grid():
    grid = tuple(product(range(3), repeat=2))
    symmetries = [
        {u: (2 - u[k] if a else u[k], 2 - u[1 - k] if b else u[1 - k])
         for u in grid}
        for k, a, b in product((0, 1), repeat=3)
    ]
    for n in range(3, 10):
        for subset in combinations(grid, n):
            for tail in permutations(subset[1:]):
                if tail[0] > tail[-1]:
                    continue
                p = subset[:1] + tail
                if _simple(p) and all(
                        p <= _canonical(tuple(m[u] for u in p)) for m in symmetries):
                    yield p


def records():
    named = {
        "triangle": [(-1, -2), (4, -1), (0, 3)],
        "rectangle": [(0, 0), (0, 3), (6, 3), (6, 0)],
        "parallelogram": [(-3, 0), (1, -1), (3, 2), (-1, 3)],
        "pentagon": [(-3, -1), (0, -2), (3, 0), (2, 3), (-2, 2)],
        "hexagon": [(-3, 0), (-2, -2), (2, -2), (3, 0), (2, 2), (-2, 2)],
        "reflex": [(0, 0), (5, 0), (2, 1), (4, 4), (0, 3)],
        "l-shape": [(0, 0), (5, 0), (5, 1), (2, 1), (2, 4), (0, 4)],
        "star": [(0, 4), (1, 1), (4, 0), (1, -1), (0, -4), (-1, -1), (-4, 0), (-1, 1)],
    }
    for name, p in named.items():
        yield _record(name, p)
    for i, p in enumerate(_grid(), 1):
        yield _record(f"grid-{i:03d}", p)


def bowtie():
    """A crossing at a half-lattice point preserves the boundary gcd count."""
    p = [(0, 0), (5, 5), (0, 5), (5, 0)]
    crossing = (Fraction(5, 2), Fraction(5, 2))
    _require(not _simple(p) and _on(p[0], p[1], crossing) and
             _on(p[2], p[3], crossing), "missing crossing")
    total, inside = _enumerate(p, 1)
    boundary = sum(_length(a, b) for a, b in _edges(p))
    rhs = 2 * len(inside) + boundary - 2
    area2 = abs(_area2(p))
    lobes = abs(_turn(p[1], p[2], crossing)) + abs(_turn(p[3], p[0], crossing))
    _require(boundary == len(total) - len(inside) == 20 and len(inside) == 4
             and area2 - rhs == -26 and lobes - rhs == -1, "bowtie witness")
    return {"name": "bowtie", "vertices": [list(u) for u in p],
            "crossing": [str(x) for x in crossing], "boundary": boundary,
            "interior": len(inside), "area2": area2, "residual": area2 - rhs,
            "lobes_area2": int(lobes), "lobes_residual": int(lobes - rhs)}


def mutations():
    from copy import deepcopy

    base = next(records())
    verify(base)
    faults = [
        ("vertices", bowtie()["vertices"]),
        ("vertices", [[0, 0], [2, 0], [1, 0], [0, 2]]),
        ("vertices", [[0, 0], [1, 0], [1, 1], [0, 0]]),
        ("area2", base["area2"] + 1),
        ("boundary", base["boundary"] - 1),
        ("counts", base["counts"][:-1]),
        ("triangles", base["triangles"][1:]),
    ]
    for t, k in product(range(8), range(2)):
        counts = deepcopy(base["counts"])
        counts[t][k] += 1
        faults.append(("counts", counts))
    mesh = base["triangles"]
    for face in [mesh[0][::-1], mesh[1], [[8, 8], [9, 8], [8, 9]]]:
        faults.append(("triangles", [face] + mesh[1:]))
    for key, value in faults:
        try:
            verify({**base, key: value})
        except ValueError:
            continue
        raise ValueError(f"accepted polygon corruption in {key}")
    return len(faults)
