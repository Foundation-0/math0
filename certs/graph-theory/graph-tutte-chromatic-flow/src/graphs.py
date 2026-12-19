"""Labeled multigraphs. Edge positions identify occurrences and fix orientations."""

from itertools import combinations, product
from typing import NamedTuple


class Graph(NamedTuple):
    n: int
    edges: tuple


def ring(n, offset=0, step=1):
    return tuple((i + offset, (i + step) % n + offset) for i in range(n))


def spokes(n):
    return tuple((i, i + n) for i in range(n))


def cone(n):
    return tuple((i, n) for i in range(n))


def theta(*lengths):
    edges = []
    n = 2
    for size in lengths:
        path = [0, *range(n, n + size - 1), 1]
        edges.extend(zip(path, path[1:]))
        n += size - 1
    return Graph(n, tuple(edges))


def catalogue():
    g = {"point": Graph(1, ()), "B2": Graph(2, ((0, 1), (0, 1)))}
    for n in range(3, 9):
        g[f"C{n}"] = Graph(n, ring(n))
        g[f"B{n}"] = Graph(2, ((0, 1),) * n)
    for n in (3, 4, 5):
        g[f"K{n}"] = Graph(n, tuple(combinations(range(n), 2)))
    for n in (2, 3):
        g[f"K{n}3"] = Graph(n + 3, tuple(product(range(n), range(n, n + 3))))
    g["theta123"] = theta(1, 2, 3)
    g["theta234"] = theta(2, 3, 4)
    for n in (4, 5, 6):
        g[f"W{n}"] = Graph(n, ring(n - 1) + cone(n - 1))
    for n, name in ((3, "prism"), (4, "cube")):
        g[name] = Graph(2 * n, ring(n) + ring(n, n) + spokes(n))
    g["bipyramid"] = Graph(5, ring(3) + tuple(product(range(3), (3, 4))))
    # The three independent parts are {0,2}, {1,3} and {4,5}.
    g["octahedron"] = Graph(6, ring(4) + tuple(product(range(4), (4, 5))))
    g["Petersen"] = Graph(10, ring(5) + ring(5, 5, 2) + spokes(5))

    g["path6"] = Graph(6, tuple((i, i + 1) for i in range(5)))
    g["star6"] = Graph(6, cone(5))
    g["fork6"] = Graph(6, ((0, 1), (0, 2), (0, 3), (3, 4), (3, 5)))
    g["barbell"] = Graph(6, ring(3) + ring(3, 3) + ((2, 3),))
    g["bouquet"] = Graph(1, ((0, 0),) * 4)
    g["looped_triangle"] = Graph(3, ring(3) + ((1, 1),))
    g["mixed"] = Graph(4, ring(3) + ((1, 0), (1, 1), (2, 3), (3, 3)))
    g["disjoint"] = Graph(6, ring(3) + ((3, 4), (4, 3)))
    # Glue two pieces at terminals 0 and 1, then reverse one attachment.
    left = ((0, 1), (0, 2), (0, 3), (1, 2), (2, 3))
    right = ((0, 4), (0, 5), (1, 4), (4, 5))
    flip = (1, 0, 2, 3, 4, 5)
    g["straight"] = Graph(6, left + right)
    g["twisted"] = Graph(6, left + tuple((flip[u], flip[v]) for u, v in right))
    return g


def embeddings():
    """Oriented face walks in dual vertex order, closing edges implicit."""
    for n in range(3, 9):
        yield f"C{n}", f"B{n}", [list(range(n)), list(reversed(range(n)))]
    # Face i contains rim edge i. The last face is the exterior.
    for name, r in (("K4", 3), ("W4", 3), ("W5", 4), ("W6", 5)):
        faces = [[i, (i + 1) % r, r] for i in range(r)]
        yield name, name, faces + [list(reversed(range(r)))]
    for name, dual, r in (("prism", "bipyramid", 3), ("cube", "octahedron", 4)):
        faces = []
        for i in range(r):
            j = (i + 1) % r
            faces.append([i, j, r + j, r + i])
        yield name, dual, faces + [list(reversed(range(r))), list(range(r, 2 * r))]
