"""Metric check of regular realizations using pairs a+bφ with φ²=1+φ."""

from itertools import combinations, product

from .core import require


def inner(u, v):
    a = b = 0
    for (p, q), (r, s) in zip(u, v, strict=True):
        a += p*r + q*s
        b += p*s + q*r + q*s
    return a, b


def positive(a, b):
    # Compare 2a+b to -b√5, squaring only for like signs.
    t = 2*a + b
    if b <= 0:
        return t > 0 and t*t > 5*b*b
    return t >= 0 or t*t < 5*b*b


def lift(points):
    """Replace the two rational approximations with the regular dual pair."""
    magnitudes = {0: (0, 0), 1: (1, 0), 2: (0, 1), 3: (-1, 1), 4: (1, 0), 6: (0, 1)}

    def scalar(x):
        a, b = magnitudes[abs(x)]
        return (-a, -b) if x < 0 else (a, b)

    return [tuple(map(scalar, v)) for v in points]


def metric(name, points, faces, dual=None):
    if name == "tetrahedron":
        points = [(x, y, x*y) for y, x in product((-1, 1), repeat=2)]
        dual = [tuple(-x for x in v) for v in points]
    vertices = lift(points)
    radius = inner(vertices[0], vertices[0])
    require(all(inner(v, v) == radius for v in vertices), "circumsphere")
    # Pairwise distances distinguish all true edges from every diagonal.
    edge = None
    diagonals = []
    for (i, v), (j, w) in combinations(enumerate(vertices), 2):
        delta = tuple((a-c, b-d) for (a, b), (c, d) in zip(v, w))
        length = inner(delta, delta)
        if (1 << i) | (1 << j) in faces[1]:
            if edge is None:
                edge = length
            require(edge == length, "unequal edges")
        else:
            diagonals.append(length)
    require(edge is not None and positive(*edge), "edge length")
    for a, b in diagonals:
        require(positive(a - edge[0], b - edge[1]), "short diagonal")
    bound = (1, int(name in ("icosahedron", "dodecahedron")))
    masks = set()
    for normal in lift(dual):
        mask = 0
        for i, v in enumerate(vertices):
            a, b = inner(v, normal)
            if (a, b) == bound:
                mask |= 1 << i
            else:
                require(positive(bound[0]-a, bound[1]-b), "regular support")
        masks.add(mask)
    require(masks == faces[2], "regular face correspondence")
    return (*radius, *edge)
