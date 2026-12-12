"""Recognise the triangulations from their facets, independently of the builder."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb


def expected():
    """Return (face counts, ordinary Betti numbers, torsion by degree)."""
    free = ((), (), ())
    order_two = ((), (2,), ())
    spaces = {
        "octahedron": ((6, 12, 8), (1, 0, 1), free),
        "icosahedron": ((12, 30, 20), (1, 0, 1), free),
        "projective_plane": ((6, 15, 10), (1, 0, 0), order_two),
        "torus": ((7, 21, 14), (1, 2, 1), free),
        "klein_bottle": ((9, 27, 18), (1, 1, 0), order_two),
        "mobius_band": ((5, 10, 5), (1, 1, 0), free),
        "dunce_hat": ((13, 39, 27), (1, 0, 0), free),
    }
    for q in (2, 3, 6):
        # The cellular boundary of the disc is q times the base circle.
        counts = (3 * q + 4, 12 * q + 3, 9 * q)
        spaces[f"moore_{q}"] = counts, (1, 0, 0), ((), (q,), ())
    for d in range(6):
        counts = tuple(comb(d + 2, k + 1) for k in range(d + 1))
        betti = (2,) if d == 0 else (1,) + (0,) * (d - 1) + (1,)
        name = "tetrahedron" if d == 2 else f"hollow_{d}"
        spaces[name] = counts, betti, ((),) * (d + 1)
    return spaces


def _check(test, reason):
    if not test:
        raise ValueError(reason)


def _check_curve(edges, closed):
    """Check that a link or boundary graph is one cycle or one path."""
    graph = defaultdict(set)
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    degrees = [len(neighbours) for neighbours in graph.values()]
    _check(graph and all(d in (1, 2) for d in degrees), "branching or empty curve")
    _check(degrees.count(1) == (0 if closed else 2), "wrong number of ends")
    seen = set()
    pending = [min(graph)]
    while pending:
        vertex = pending.pop()
        if vertex not in seen:
            seen.add(vertex)
            pending.extend(graph[vertex] - seen)
    _check(len(seen) == len(graph), "disconnected curve")


def _orientable(facets):
    # Signs on the dual graph are forced by opposite directions on each
    # common edge. A contradictory cycle obstructs a global orientation.
    incident = defaultdict(list)
    for i, (a, b, c) in enumerate(facets):
        for u, v in ((a, b), (b, c), (c, a)):
            incident[tuple(sorted((u, v)))].append((i, 1 if u < v else -1))
    dual = defaultdict(list)
    for entries in incident.values():
        if len(entries) == 2:
            (i, a), (j, b) = entries
            dual[i].append((j, -a * b))
            dual[j].append((i, -a * b))
    signs = {0: 1}
    pending = [0]
    consistent = True
    while pending:
        i = pending.pop()
        for j, factor in dual[i]:
            sign = signs[i] * factor
            if j not in signs:
                signs[j] = sign
                pending.append(j)
            elif signs[j] != sign:
                consistent = False
    _check(len(signs) == len(facets), "disconnected dual graph")
    return consistent


def _surface(name, facets, vertices, incidence):
    # With the f-vector fixed, Euler characteristic, orientability and the
    # boundary count determine the connected surface by classification.
    _check(set(incidence.values()) <= {1, 2}, "non-manifold edge")
    boundary = [e for e, n in incidence.items() if n == 1]
    if name == "mobius_band":
        _check(len(boundary) == 5, "wrong length of boundary")
        _check_curve(boundary, True)
    else:
        _check(not boundary, "expected a closed surface")
    rim = {v for e in boundary for v in e}
    for v in vertices:
        link = [tuple(u for u in f if u != v) for f in facets if v in f]
        _check_curve(link, v not in rim)
        if name != "moore_2":
            _check(len(link) * len(vertices) == 3 * len(facets), "irregular vertex")
    orientable = name in {"tetrahedron", "octahedron", "icosahedron", "torus"}
    _check(_orientable(facets) == orientable, "wrong orientation type")


def _disc(name, facets, vertices, incidence):
    """Read the attaching word back from the triangulated collar.

    Each inner edge must support one cone triangle and one triangle
    running out to the perimeter. The remaining triangles give the walk
    on the base circle. These three families exhaust the specified count.
    """
    centre = max(vertices)
    ring = list(range(3, centre))
    base = {0, 1, 2}
    faces = set(facets)
    walk = []
    for i, v in enumerate(ring):
        edge = tuple(sorted((ring[i - 1], v)))
        _check((*edge, centre) in faces, "missing sector of the disc")
        outer = [a for a in base if (a, *edge) in faces]
        _check(len(outer) == 1, "invalid collar")
        walk.append(outer[0])
    steps = []
    for i, v in enumerate(ring):
        a, b = walk[i], walk[(i + 1) % len(walk)]
        _check((*sorted((a, b)), v) in faces, "missing outer triangle")
        steps.append(1 if (b - a) % 3 == 1 else -1)
    for e, count in incidence.items():
        expected_count = len(ring) // 3 if set(e) <= base else 2
        _check(count == expected_count, "wrong edge multiplicity or free face")
    _check(walk[0] == 0, "wrong base point")
    if name == "dunce_hat":
        # Two positive laps and one negative give degree one. The circle
        # map is homotopic to the identity, so its mapping cone contracts.
        # Every edge above has at least two cofaces, preventing any collapse.
        _check(steps == [1] * 6 + [-1] * 3, "wrong dunce hat word")
    else:
        degree = int(name.removeprefix("moore_"))
        _check(steps == [1] * (3 * degree), "wrong Moore space degree")


def verify(name, facets):
    catalogue = expected()
    _check(name in catalogue, "unknown triangulation")
    counts = catalogue[name][0]
    vertices = set(range(counts[0]))
    _check(len(facets) == counts[-1], "wrong number of facets")
    for face in facets:
        _check(len(face) == len(counts), "wrong facet dimension")
        _check(all(type(v) is int and v in vertices for v in face), "invalid vertex")
        _check(face == tuple(sorted(set(face))), "unordered or degenerate facet")
    _check(facets == sorted(set(facets)), "unordered or duplicate facets")

    if name.startswith("hollow_") or name == "tetrahedron":
        omitted = {frozenset(vertices.difference(face)) for face in facets}
        _check(omitted == {frozenset([v]) for v in vertices}, "incomplete shell")
        if name != "tetrahedron":
            return

    incidence = Counter(e for face in facets for e in combinations(face, 2))
    _check(len(incidence) == counts[1], "wrong number of edges")
    if name.startswith("moore_") or name == "dunce_hat":
        _disc(name, facets, vertices, incidence)
        if name != "moore_2":
            return
    _surface(name, facets, vertices, incidence)
