"""Small labeled triangulations and combinatorial checks of their topology."""

from collections import defaultdict
from itertools import combinations


def _check(ok, message):
    if not ok:
        raise ValueError(message)


def _sorted(facets):
    return sorted(tuple(sorted(f)) for f in facets)


def _orbit(n, *triangles):
    return [tuple((v + s) % n for v in t) for t in triangles for s in range(n)]


def _klein():
    # Roll the grid into a cylinder, then attach its two ends by reflection.
    def vertex(i, j):
        return (-i) % 3 if j == 3 else 3 * j + i % 3

    triangles = []
    for i in range(3):
        for j in range(3):
            a, b = vertex(i, j), vertex(i + 1, j)
            c, d = vertex(i + 1, j + 1), vertex(i, j + 1)
            triangles.extend([(a, b, c), (a, c, d)])
    return triangles


def _dunce_disk():
    # Walk the nine rim edges. Each of the first four inner vertices
    # covers two consecutive edges. Close the annulus, then fan the pentagon.
    inner = [9 + i // 2 for i in range(9)]
    disk = [(i, (i + 1) % 9, v) for i, v in enumerate(inner)]
    disk.extend((i, inner[i - 1], v) for i, v in enumerate(inner) if inner[i - 1] != v)
    disk.extend((9, j, j + 1) for j in range(10, 13))
    # Three copies of the same loop 0 -> 1 -> 2 -> 0, the last reversed.
    quotient = (0, 1, 2, 0, 1, 2, 0, 2, 1, 3, 4, 5, 6, 7)
    return _sorted(disk), quotient


def examples():
    strip = _orbit(5, (0, 1, 3))
    cap = [(5, i, (i + 1) % 5) for i in range(5)]
    disk, q = _dunce_disk()
    return {
        # A cone on K5 minus one edge, a sphere cap, and a free chord.
        "free": _sorted([(4, 5)] + [(0, a, b) for a, b in combinations(range(1, 6), 2)
                         if (a, b) != (4, 5)] + [(1, 2, 3)]),
        "circle": list(combinations(range(3), 2)),
        "sphere": list(combinations(range(4), 3)),
        "torus": _sorted(_orbit(7, (0, 1, 3), (0, 2, 3))),
        "rp2": _sorted(strip + cap),
        "klein": _sorted(_klein()),
        "mobius": _sorted(strip),
        "dunce": _sorted(tuple(q[i] for i in t) for t in disk),
    }


def _graph(edges):
    adjacency = defaultdict(set)
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    return adjacency


def _connected(graph):
    if not graph:
        return False
    seen, stack = set(), [next(iter(graph))]
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(graph[v] - seen)
    return len(seen) == len(graph)


def _orientation(incidence, n):
    # Across a common edge, induced orientations must cancel. Propagate
    # the forced face signs or exhibit a closed walk of sign product -1.
    dual = [[] for _ in range(n)]
    for sides in incidence.values():
        if len(sides) == 2:
            (a, s), (b, t) = sides
            dual[a].append((b, -s * t))
            dual[b].append((a, -s * t))
    signs = [0] * n
    signs[0] = 1
    paths = {0: [0]}
    stack = [0]
    while stack:
        a = stack.pop()
        for b, factor in dual[a]:
            if signs[b] == 0:
                signs[b] = signs[a] * factor
                paths[b] = paths[a] + [b]
                stack.append(b)
            elif signs[b] != signs[a] * factor:
                return {"orientable": False, "reversing_walk": paths[a] + paths[b][::-1]}
    _check(all(signs), "disconnected dual graph")
    return {"orientable": True, "face_signs": signs}


def _surface(faces, chi, has_boundary, orientable):
    """Check a compact connected surface with zero or one boundary component."""
    incidence = defaultdict(list)
    links = defaultdict(list)
    for index, face in enumerate(faces):
        for j, v in enumerate(face):
            edge = face[:j] + face[j + 1:]
            incidence[edge].append((index, (-1)**j))
            links[v].append(edge)
    _check(_connected(_graph(incidence)), "disconnected surface")
    _check(all(len(s) in (1, 2) for s in incidence.values()), "non-manifold edge")
    rim = {edge for edge, sides in incidence.items() if len(sides) == 1}
    boundary = _graph(rim)
    _check(bool(rim) == has_boundary, "unexpected boundary")
    if rim:
        _check(_connected(boundary) and all(len(g) == 2 for g in boundary.values()),
               "boundary must be one circle")
    for v, edges in links.items():
        link = _graph(edges)
        _check(_connected(link), "disconnected vertex link")
        # The link is a simple path at the rim and a circle elsewhere.
        for u, neighbors in link.items():
            expected = 1 if u in boundary.get(v, ()) else 2
            _check(len(neighbors) == expected, "bad link degree")
    _check(len(links) - len(incidence) + len(faces) == chi, "wrong Euler characteristic")
    witness = _orientation(incidence, len(faces))
    _check(witness["orientable"] == orientable, "wrong orientability")
    witness["boundary_edges"] = [list(edge) for edge in sorted(rim)]
    return witness


def _validate_dunce(faces):
    disk, q = _dunce_disk()
    witness = _surface(disk, 1, True, True)
    rim = {tuple(sorted((i, (i + 1) % 9))) for i in range(9)}
    _check(set(map(tuple, witness["boundary_edges"])) == rim, "incorrect disk rim")
    _check(q[:9] + (q[0],) == (0, 1, 2, 0, 1, 2, 0, 2, 1, 0), "wrong attaching map")
    _check(q[9:] == tuple(range(3, 8)), "identified interior vertices")
    # No incidental gluing of interior edges or faces is allowed.
    edges = {edge for t in disk for edge in combinations(t, 2)}
    projected = _sorted((q[a], q[b]) for a, b in edges - rim)
    _check(len(set(projected)) == len(projected) and all(a < b and b >= 3 for a, b in projected),
           "interior edge collapsed or identified")
    _check(_sorted(tuple(q[i] for i in t) for t in disk) == faces, "incorrect disk quotient")
    witness["facets"] = [list(t) for t in disk]
    return {"disk": witness, "quotient": list(q)}


# Vertex count, Euler characteristic, boundary present, orientable.
_SURFACES = {
    "sphere": (4, 2, False, True),
    "torus": (7, 0, False, True),
    "rp2": (6, 1, False, False),
    "klein": (9, 0, False, False),
    "mobius": (5, 0, True, False),
}


def validate(name, facets):
    """Check the named fixture. Face indices use lexicographic order."""
    _check(isinstance(facets, (tuple, list)) and facets, "empty or invalid complex")
    dimensions = (2, 3) if name == "free" else ((2,) if name == "circle" else (3,))
    for f in facets:
        _check(isinstance(f, (tuple, list)) and len(f) in dimensions,
               "wrong facet dimension")
        _check(all(type(v) is int for v in f) and sorted(set(f)) == list(f),
               "facet must have strictly increasing integer labels")
    faces = sorted(map(tuple, facets))
    _check(len(set(faces)) == len(faces), "repeated facet")
    if name == "circle":
        _check(faces == list(combinations(range(3), 2)), "expected a triangle rim")
        return {"cycle": [0, 1, 2, 0]}
    if name == "free":
        _check(faces == examples()["free"], "wrong comparison complex")
        return {"cycle": [0, 4, 5, 0], "dual_edge": [4, 5], "sphere_vertices": [0, 1, 2, 3]}
    if name == "dunce":
        return _validate_dunce(faces)
    _check(name in _SURFACES, "unknown fixture")
    n, chi, rim, orientable = _SURFACES[name]
    _check({v for t in faces for v in t} == set(range(n)), "wrong vertex labels")
    return _surface(faces, chi, rim, orientable)
