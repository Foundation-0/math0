"""Homogeneous support enumeration and polar reconstruction over Q."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, lcm

from .core import require
from .regular import metric


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def rank(rows):
    """Integer elimination. Only pivot positions matter."""
    basis = {}
    for row in rows:
        for j in range(len(row)):
            x = row[j]
            if x:
                if j not in basis:
                    basis[j] = row
                    break
                p = basis[j]
                row = tuple(p[j] * a - x * b for a, b in zip(row, p, strict=True))
    return len(basis)


def cofactors(plane):
    """Signed maximal minors of a d by d+1 matrix, for d=2,3,4."""
    # Reuse all prefix minors when expanding along the last row.
    d = len(plane)
    columns = range(d + 1)
    u, v = plane[:2]
    pairs = {(i, j): u[i]*v[j] - u[j]*v[i] for i, j in combinations(columns, 2)}
    minors = pairs
    if d >= 3:
        w = plane[2]
        triples = {(i, j, k): w[i]*pairs[j, k] - w[j]*pairs[i, k] + w[k]*pairs[i, j]
                   for i, j, k in combinations(columns, 3)}
        minors = triples
    if d == 4:
        z = plane[3]
        minors = {(i, j, k, l): -z[i]*triples[j, k, l] + z[j]*triples[i, k, l]
                  - z[k]*triples[i, j, l] + z[l]*triples[i, j, k]
                  for i, j, k, l in combinations(columns, 4)}
    return tuple((-1)**j * minors[tuple(i for i in columns if i != j)] for j in columns)


def supports(points):
    """Return primitive covectors w with w·(x,1) <= 0. Last weights are positive."""
    d = len(points[0]) - 1
    require(rank(points) == d + 1, "lower dimensional hull")
    found = set()
    for plane in combinations(points, d):
        w = cofactors(plane)
        g = gcd(*w)
        if g == 0:
            continue
        # The sign of the first nonzero evaluation fixes the orientation.
        sign = 0
        for v in points:
            value = dot(w, v)
            if value:
                if sign * value > 0:
                    break
                sign = -1 if value > 0 else 1
        else:
            found.add(tuple(sign * a // g for a in w))
    return found


def integral(row):
    require(all(type(a) in (int, Fraction) for a in row), "nonrational entry")
    scale = lcm(*(a.denominator for a in row))
    return tuple(a.numerator * (scale // a.denominator) for a in row)


def facets(vertices):
    """Map rational points to irredundant primitive rows (a, b), a·x <= b."""
    require(len(vertices) > 0, "empty hull")
    d = len(vertices[0])
    require(2 <= d <= 4 and all(len(v) == d for v in vertices), "hull dimension")
    rows = tuple(integral((*v, 1)) for v in vertices)
    return tuple(sorted((*w[:-1], -w[-1]) for w in supports(rows)))


def vertices_from_halfspaces(rows, center):
    """Translate an interior point to zero, polarize and dualize back."""
    d = len(center)
    require(2 <= d <= 4 and len(rows) > 0, "halfspace dimension")
    integral(center)
    polar = []
    for row in rows:
        require(len(row) == d + 1, "halfspace row length")
        *a, b = integral(row)
        slack = b - dot(a, center)
        require(slack > 0, "center outside strict interior")
        polar.append(integral((*a, slack)))
    result = []
    for *a, c in supports(polar):
        # A supporting plane through or beyond the origin leaves a recession ray.
        require(c < 0, "unbounded intersection")
        result.append(tuple(t + Fraction(x, -c) for t, x in zip(center, a)))
    return tuple(sorted(result))


def members(mask):
    require(type(mask) is int and mask >= 0, "invalid mask")
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def incidence(vertices, rows):
    active = [0] * len(vertices)
    masks = []
    for j, (*a, b) in enumerate(rows):
        mask = 0
        for i, v in enumerate(vertices):
            s = b - dot(a, v)
            require(s >= 0, "negative slack")
            if s == 0:
                active[i] |= 1 << j
                mask |= 1 << i
        masks.append(mask)
    return active, masks


def face_lattice(vertices, rows, active, masks):
    """Enumerate bases of active normals at each vertex and close under incidence."""
    d = len(vertices[0])
    homogeneous = [integral((*v, 1)) for v in vertices]
    normals = [row[:-1] for row in rows]
    faces = [set() for _ in range(d)]
    seen = set()
    for i, bits in enumerate(active):
        incident = tuple(members(bits))
        require(rank(normals[j] for j in incident) == d, "vertex rank")
        require(all(bool(bits & (1 << j)) == bool(m & (1 << i))
                    for j, m in enumerate(masks)), "incidence transpose")
        for size in range(1, d+1):
            for subset in combinations(incident, size):
                mask = (1 << len(vertices)) - 1
                for j in subset:
                    mask &= masks[j]
                if mask in seen:
                    continue
                seen.add(mask)
                k = rank(homogeneous[u] for u in members(mask)) - 1
                require(0 <= k < d, "face dimension")
                faces[k].add(mask)
    require(faces[0] == {1 << i for i in range(len(vertices))}, "missing vertex")
    require(len(rows) == len(faces[-1]) and set(masks) == faces[-1], "facet rank")
    for k, layer in enumerate(faces):
        for mask in layer:
            tight = [j for j, m in enumerate(masks) if mask & m == mask]
            require(rank(normals[j] for j in tight) == d-k, "normal cone dimension")
            if k == d-2:
                require(len(tight) == 2, "ridge degree")
    return faces


def h_vector(f):
    """Coefficients of sum f_{i-1} (x-1)^(d-i), in descending order."""
    d = len(f)
    return tuple(sum((-1)**(k-i) * comb(d-i, k-i) * n
                     for i, n in enumerate((1, *f[:k]))) for k in range(d+1))


def gale(n, faces):
    """The complement of a facet sees even gaps in moment-curve order."""
    predicted = set()
    for subset in combinations(range(n), 4):
        outside = sorted(set(range(n)) - set(subset))
        if all(sum(i < v < j for v in subset) % 2 == 0
               for i, j in combinations(outside, 2)):
            predicted.add(sum(1 << v for v in subset))
    require(predicted == faces[3], "Gale evenness")
    require(len(predicted) == n*(n-3)//2, "facet bound")
    for i, j in combinations(range(n), 2):
        pair = (1 << i) | (1 << j)
        common = (1 << n) - 1
        for mask in predicted:
            if mask & pair == pair:
                common &= mask
        require(common == pair and pair in faces[1], "neighborliness")
    require(len(faces[1]) == comb(n, 2), "edge bound")


def cases():
    signs = (-1, 1)

    def simplex(d):
        return [tuple(int(i == j) for j in range(d)) for i in range(d+1)]

    def roots(d, weight):
        return [v for v in product((-1, 0, 1), repeat=d) if v.count(0) == d-weight]

    def orbit(a, b):
        for x, y in product(signs, repeat=2):
            v = (a*x, b*y, 0)
            for i in range(3):
                yield v[i:] + v[:i]

    yield "triangle", simplex(2)
    yield "square", list(product(signs, repeat=2))
    yield "tetrahedron", simplex(3)
    yield "cube", list(product(signs, repeat=3))
    yield "octahedron", roots(3, 1)
    yield "icosahedron", list(orbit(1, 2))
    yield "dodecahedron", list(product((-4, 4), repeat=3)) + list(orbit(6, 3))
    yield "pyramid", [(*v, 0) for v in product(signs, repeat=2)] + [(0, 0, 1)]
    yield "simplex4", simplex(4)
    yield "cube4", list(product(signs, repeat=4))
    yield "cross4", roots(4, 1)
    yield "cell24", roots(4, 2)
    for n in (6, 7, 8):
        yield f"cyclic{n}", [tuple(s**i for i in range(1, 5)) for s in range(1, n+1)]


def certify_case(emit, name, points):
    v = tuple(sorted(points))
    n, d = len(v), len(v[0])
    rows = facets(v)
    active, masks = incidence(v, rows)
    center = tuple(Fraction(sum(axis), n) for axis in zip(*v))
    require(vertices_from_halfspaces(rows, center) == v, "polar reconstruction")
    faces = face_lattice(v, rows, active, masks)
    f = tuple(map(len, faces))
    require(sum((-1)**k * m for k, m in enumerate(f)) == 1 - (-1)**d, "Euler")
    simplicial = all(m.bit_count() == d for m in masks)
    h = h_vector(f)
    if simplicial:
        require(h == h[::-1], "Dehn-Sommerville")
    if name == "pyramid":
        require(not simplicial and h != h[::-1], "pyramid control")
    if name.startswith("cyclic"):
        gale(n, faces)
    key = f"geo.{name}"
    emit(key + ".f", *f)
    emit(key + ".h", int(simplicial), *h)
    for i, vertex in enumerate(v):
        emit(f"{key}.v.{i}", *vertex, active[i])
    for j, row in enumerate(rows):
        emit(f"{key}.a.{j}", *row, masks[j])
    for k, layer in enumerate(faces):
        emit(f"{key}.faces.{k}", *sorted(layer))
    if d == 3 and name != "pyramid":
        dual = {"icosahedron": "dodecahedron", "dodecahedron": "icosahedron",
                "cube": "octahedron", "octahedron": "cube"}.get(name)
        emit(key + ".regular", *metric(name, v, faces, dict(cases())[dual] if dual else None))


def certify(emit):
    for name, points in cases():
        certify_case(emit, name, points)
