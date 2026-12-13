"""Construct a triangulation, legalize it and replay strict Lawson flips."""

from fractions import Fraction

from .mesh import _incidence, _orientation, _score, _sides, _topology, certify
from .planar import hull


def _seed(points):
    """Fan the extreme hull, then split every face containing a new site."""
    ring = hull(points)
    faces = [(ring[0], a, b) for a, b in zip(ring[1:], ring[2:])]
    for p in range(len(points)):
        if p in ring:
            continue
        updated = []
        for face in faces:
            pieces = [(a, b, p) for a, b, _ in _sides(face)]
            areas = [_orientation(points, f) for f in pieces]
            if min(areas) < 0:
                updated.append(face)
            else:
                # An edge insertion splits both incident faces, dropping
                # their zero-area pieces. This also handles hull edges.
                updated.extend(f for f, area in zip(pieces, areas) if area)
        faces = updated
    _topology(points, faces)
    return faces


def _flip(points, faces, sides):
    (i, u, v, a), (j, _, _, b) = sides
    before = _score(points, faces[i], b)
    if before <= 0:
        raise ValueError("flip requires a strictly illegal edge")
    left, right = (a, u, b), (b, v, a)
    if min(_orientation(points, left), _orientation(points, right)) <= 0:
        raise ValueError("non-convex flip")
    after = _score(points, left, v)
    if after != -before or _score(points, right, u) != after:
        raise ValueError("replacement diagonal is not strictly legal")
    faces[i], faces[j] = left, right
    return {"remove": sorted((u, v)), "insert": sorted((a, b)),
            "before": before, "after": after}


def triangulate(points):
    """Return initial triangles, strict flip trace and certified final triangles."""
    initial = _seed(points)
    faces = initial.copy()
    steps = []
    while True:
        for sides in _incidence(faces).values():
            if len(sides) == 2 and _score(points, faces[sides[0][0]], sides[1][3]) > 0:
                steps.append(_flip(points, faces, sides))
                if len(steps) > len(points) * (len(points) - 1) // 2:
                    raise ValueError("strict flip bound exceeded")
                break
        else:
            certify(points, faces)
            return initial, steps, faces


def replay(points, initial, steps, final):
    """Validate any supplied strict flip order, including every recorded score."""
    _topology(points, initial)
    if type(steps) is not list or len(steps) > len(points) * (len(points) - 1) // 2:
        raise ValueError("invalid flip count")
    faces = [tuple(f) for f in initial]
    for step in steps:
        if type(step) is not dict:
            raise ValueError("invalid flip record")
        for field in ("remove", "insert"):
            edge = step.get(field)
            if (type(edge) is not list or len(edge) != 2
                    or any(type(i) is not int for i in edge)):
                raise ValueError("invalid diagonal")
        sides = _incidence(faces).get(tuple(step["remove"]), ())
        if len(sides) != 2:
            raise ValueError("expected an interior edge")
        actual = _flip(points, faces, sides)
        if step != actual or any(type(step[k]) not in (int, Fraction) for k in ("before", "after")):
            raise ValueError("incorrect flip record")
    proof = certify(points, final)
    if faces != [tuple(f) for f in final]:
        raise ValueError("final triangles do not match flip trace")
    return proof
