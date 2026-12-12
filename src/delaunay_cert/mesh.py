"""Certify a straight-line triangulation of the full convex hull."""

from fractions import Fraction
from itertools import combinations

from .planar import area2, hull, intersects, on_segment, verify_hull
from .predicates import check_point, incircle, orient2d


def _sides(face):
    a, b, c = face
    return (a, b, c), (b, c, a), (c, a, b)


def _incidence(faces):
    edges = {}
    for i, face in enumerate(faces):
        for u, v, w in _sides(face):
            edges.setdefault(tuple(sorted((u, v))), []).append((i, u, v, w))
    return edges


def _orientation(points, face):
    return orient2d(*(points[i] for i in face))


def _score(points, face, query):
    a, b, c = face
    return incircle(points[a], points[b], points[c], points[query])


def _topology(points, faces):
    """Check the embedding independently of the empty-circle condition."""
    boundary = hull(points)
    verify_hull(points, boundary)
    n = len(points)
    if type(faces) not in (tuple, list) or not 1 <= len(faces) <= 2 * n - 5:
        raise ValueError("invalid face count")
    seen = set()
    used = set()
    total = 0
    for face in faces:
        if (type(face) not in (list, tuple) or len(face) != 3
                or any(type(v) is not int or not 0 <= v < n for v in face)):
            raise ValueError("invalid triangle indices")
        key = frozenset(face)
        if key in seen:
            raise ValueError("duplicate face")
        seen.add(key)
        used.update(face)
        det = _orientation(points, face)
        if det <= 0:
            raise ValueError("face must have positive area")
        total += det
    if len(used) != n:
        raise ValueError("unused vertex")

    edges = _incidence(faces)
    neighbors = [set() for _ in faces]
    for (a, b), sides in edges.items():
        i, u, v, _ = sides[0]
        if len(sides) == 1:
            if any(orient2d(points[u], points[v], p) < 0 for p in points):
                raise ValueError("exposed edge inside hull")
        elif len(sides) == 2:
            j, x, y, _ = sides[1]
            if (x, y) != (v, u):
                raise ValueError("adjacent faces on the same side")
            neighbors[i].add(j)
            neighbors[j].add(i)
        else:
            raise ValueError("non-manifold edge")
        if any(on_segment(points[a], points[b], p)
               for k, p in enumerate(points) if k != a and k != b):
            raise ValueError("edge skips a vertex")

    for (a, b), (c, d) in combinations(edges, 2):
        if a not in (c, d) and b not in (c, d):
            if intersects(points[a], points[b], points[c], points[d]):
                raise ValueError("crossing edges")
    reached = {0}
    stack = [0]
    while stack:
        for j in neighbors[stack.pop()] - reached:
            reached.add(j)
            stack.append(j)
    if len(reached) != len(faces):
        raise ValueError("disconnected triangle graph")
    if total != area2([points[v] for v in boundary]):
        raise ValueError("triangles do not cover the hull exactly")
    if n - len(edges) + len(faces) + 1 != 2:
        raise ValueError("Euler characteristic mismatch")
    return edges


def _distance2(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def circumcenter(a, b, c):
    """Solve the two perpendicular bisectors exactly in a frame based at a."""
    for point in (a, b, c):
        check_point(point, 2)
    x, y = b[0] - a[0], b[1] - a[1]
    u, v = c[0] - a[0], c[1] - a[1]
    denominator = 2 * (x * v - y * u)
    if not denominator:
        raise ValueError("collinear sites have no unique circumcircle")
    r, s = x * x + y * y, u * u + v * v
    return (a[0] + Fraction(r * v - s * y, denominator),
            a[1] + Fraction(s * x - r * u, denominator))


def certify(points, faces):
    """Verify the full mesh and return exact, reproducible certificate fields."""
    edges = _topology(points, faces)
    circles = []
    for face in faces:
        a, b, c = (points[i] for i in face)
        center = circumcenter(a, b, c)
        radius2 = _distance2(center, a)
        if _distance2(center, b) != radius2 or _distance2(center, c) != radius2:
            raise ValueError("circumradius mismatch")
        circles.append((*center, radius2))

    local = ties = 0
    for (a, b), sides in edges.items():
        if len(sides) == 2:
            i, _, _, u = sides[0]
            j, _, _, v = sides[1]
            score = _score(points, faces[i], v)
            if score > 0 or _score(points, faces[j], u) != score:
                raise ValueError("non-Delaunay edge")
            local += 1
            ties += int(score == 0)
            dot = sum((circles[i][k] - circles[j][k]) * (points[b][k] - points[a][k])
                      for k in range(2))
            if dot != 0:
                raise ValueError("non-orthogonal dual edge")

    queries = zeros = 0
    for face in faces:
        for i in range(len(points)):
            if i not in face:
                score = _score(points, face, i)
                if score > 0:
                    raise ValueError("site inside circumcircle")
                queries += 1
                zeros += int(score == 0)
    return {
        "vertices": len(points), "edges": len(edges), "faces": len(faces) + 1,
        "local": local, "local_ties": ties, "global": queries, "global_ties": zeros,
        "circles": circles,
    }
