"""Labelled, connected, simple graphs. Neighbors and faces are sorted."""

from itertools import combinations

from .core import require
from .hodge import surfaces


def edges(g):
    return tuple((i, j) for i, row in enumerate(g) for j in row if i < j)


def graph(n, pairs):
    rows = [set() for _ in range(n)]
    for i, j in pairs:
        require(0 <= i < n and 0 <= j < n and i != j, "invalid edge")
        rows[i].add(j)
        rows[j].add(i)
    return tuple(tuple(sorted(row)) for row in rows)


def ring(vertices):
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def graphs():
    """Values are (adjacency, filled triangles). A clique need not be a face."""
    data = {}

    def add(name, n, pairs, faces=None):
        g = graph(n, pairs)
        if faces is None:
            faces = tuple((i, j, k) for i, j, k in combinations(range(n), 3)
                          if j in g[i] and k in g[i] and k in g[j])
        data[name] = (g, faces)

    for name, faces in surfaces().items():
        add(name, 1 + max(t[2] for t in faces),
            (edge for t in faces for edge in combinations(t, 2)), faces)

    for n in range(3, 9):
        add(f"k{n}", n, combinations(range(n), 2))
    for d in range(1, 5):
        add(f"q{d}", 1 << d,
            ((i, i ^ (1 << j)) for i in range(1 << d) for j in range(d)))
    for n in (5, 6, 8, 10, 12, 14, 16):
        add(f"c{n}", n, ring(list(range(n))))

    for n in range(3, 9):
        add(f"barbell{n}", 2*n, [*combinations(range(n), 2),
                               *combinations(range(n, 2*n), 2), (0, n)])
    add("double_star", 8, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)])
    add("path", 7, [(i, i+1) for i in range(6)])
    add("petersen", 10, ring(list(range(5))) + ring([5, 7, 9, 6, 8])
        + [(i, i+5) for i in range(5)])
    add("heawood", 14, [(i, 7 + (i+j) % 7) for i in range(7) for j in (0, 1, 3)])
    # The star of a vertex in the regular {7,3} tiling, with free boundary.
    patch = [(0, i) for i in (1, 2, 3)]
    for i in range(3):
        path = [1+i, *range(4+4*i, 8+4*i), 1+(i+1) % 3]
        patch.extend(zip(path, path[1:]))
    add("heptagons", 16, patch)
    return data
