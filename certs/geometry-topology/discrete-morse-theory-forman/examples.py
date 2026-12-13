"""Triangulations and deterministic gradient fields. See GEOMETRY.md."""

from collections import defaultdict, deque
from itertools import combinations


def _grid(twisted):
    """Tile a square and glue its sides, reflecting the top for the Klein bottle."""
    def vertex(x, y):
        if twisted and y == 3:
            x = -x
        return 3 * (y % 3) + x % 3

    for y in range(3):
        for x in range(3):
            a, b = vertex(x, y), vertex(x + 1, y)
            c, d = vertex(x + 1, y + 1), vertex(x, y + 1)
            yield a, b, c
            yield a, c, d


def _projective():
    """Represent one triangle from each antipodal orbit of the icosahedron."""
    def ring(i):
        return 1 + i % 5

    for i in range(5):
        yield 0, ring(i), ring(i + 1)
        yield ring(i), ring(i + 1), ring(i + 3)


def _dunce():
    """Glue the boundary of a triangulated disc along the word a a a^-1."""
    boundary = (0, 1, 2, 0, 1, 2, 0, 2, 1)
    for i, a in enumerate(boundary):
        j = (i + 1) % 9
        b = boundary[j]
        u, v = 3 + i, 3 + j
        yield a, b, u
        yield b, u, v
        yield u, v, 12


def _tree(graph):
    """Visit each non-root node with the edge that first reached it."""
    root = min(graph)
    seen = {root}
    queue = deque([root])
    while queue:
        for node, edge in graph[queue.popleft()]:
            if node not in seen:
                seen.add(node)
                queue.append(node)
                yield node, edge
    if len(seen) != len(graph):
        raise ValueError("disconnected spanning tree")


def _field(triangles, seam=()):
    facets = tuple(sorted(tuple(sorted(t)) for t in triangles))
    if len(set(facets)) != len(facets) or any(len(set(t)) != 3 for t in facets):
        raise ValueError("folded or repeated triangle")
    stars = defaultdict(list)
    for t in facets:
        for edge in combinations(t, 2):
            stars[edge].append(t)
    if not set(seam) <= stars.keys():
        raise ValueError("missing seam")
    primal = defaultdict(list)
    for edge in sorted(stars):
        a, b = edge
        primal[(a,)].append(((b,), edge))
        primal[(b,)].append(((a,), edge))
    pairs = list(_tree(primal))
    used = {edge for _, edge in pairs}

    # The dual tree can only cross unused, two-sided edges.
    dual = {t: [] for t in facets}
    for edge, incident in stars.items():
        if len(incident) != (3 if edge in seam else 2):
            raise ValueError("unexpected edge degree")
        if edge not in used and edge not in seam:
            t, u = incident
            dual[t].append((u, edge))
            dual[u].append((t, edge))
    pairs.extend((edge, t) for t, edge in _tree(dual))
    return facets, tuple(pairs)


def examples():
    """Map each space to its facets and ordered (lower, upper) pairs."""
    return {
        "circle": (((0, 1), (0, 2), (1, 2)), (((1,), (0, 1)), ((2,), (0, 2)))),
        "sphere": _field(combinations(range(4), 3)),
        "torus": _field(_grid(False)),
        "projective": _field(_projective()),
        "klein": _field(_grid(True)),
        "dunce": _field(_dunce(), ((0, 1), (0, 2), (1, 2))),
        "ball": (((0, 1, 2), (1, 2, 3)), (((1,), (0, 1)), ((1, 2), (1, 2, 3)))),
    }
