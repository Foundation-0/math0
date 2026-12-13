"""Convex support, simple polygons and independent lattice point counts."""

from fractions import Fraction
from math import ceil, floor, gcd

from .predicates import check_point, orient2d


def _vertices(points, *, lattice=False):
    if type(points) not in (list, tuple) or len(points) < 3:
        raise ValueError("expected at least three points")
    result = []
    for point in points:
        check_point(point, 2)
        if lattice and any(type(x) is not int for x in point):
            raise ValueError("expected lattice coordinates")
        result.append(tuple(point))
    if len(set(result)) != len(result):
        raise ValueError("duplicate point")
    return result


def _edges(ring):
    for i, b in enumerate(ring):
        yield ring[i - 1], b


def area2(polygon):
    """Return the signed shoelace sum, positive for counterclockwise order."""
    return sum(a[0] * b[1] - a[1] * b[0] for a, b in _edges(polygon))


def on_segment(a, b, p):
    """Test membership of p in the closed segment ab."""
    return (min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
            and orient2d(a, b, p) == 0)


def intersects(a, b, c, d):
    """Test closed segments ab and cd for any contact, including overlap."""
    for k in (0, 1):
        if (max(a[k], b[k]) < min(c[k], d[k])
                or max(c[k], d[k]) < min(a[k], b[k])):
            return False
    u, v = orient2d(a, b, c), orient2d(a, b, d)
    w, z = orient2d(c, d, a), orient2d(c, d, b)
    return ((u == 0 and on_segment(a, b, c))
            or (v == 0 and on_segment(a, b, d))
            or (w == 0 and on_segment(c, d, a))
            or (z == 0 and on_segment(c, d, b))
            or ((u < 0 < v or v < 0 < u) and (w < 0 < z or z < 0 < w)))


def hull(points):
    """Build a strict CCW hull by monotone chain, starting at the minimum."""
    points = _vertices(points)
    order = sorted(range(len(points)), key=points.__getitem__)

    def chain(indices):
        result = []
        for i in indices:
            while len(result) >= 2:
                if orient2d(points[result[-2]], points[result[-1]], points[i]) > 0:
                    break
                result.pop()
            result.append(i)
        return result

    cycle = chain(order)[:-1] + chain(reversed(order))[:-1]
    if len(cycle) < 3:
        raise ValueError("collinear point set")
    return cycle


def verify_hull(points, indices):
    """Check strict turns and every supporting half-plane without rebuilding."""
    points = _vertices(points)
    if (type(indices) not in (list, tuple) or not 3 <= len(indices) <= len(points)
            or any(type(i) is not int or not 0 <= i < len(points) for i in indices)
            or len(set(indices)) != len(indices)):
        raise ValueError("invalid hull cycle")
    ring = [points[i] for i in indices]
    for i, c in enumerate(ring):
        a, b = ring[i - 2], ring[i - 1]
        if orient2d(a, b, c) <= 0:
            raise ValueError("hull must turn strictly counterclockwise")
        if any(orient2d(a, b, p) < 0 for p in points):
            raise ValueError("point outside supporting half-plane")


def _check_simple(polygon):
    edges = list(_edges(polygon))
    for i, (a, b) in enumerate(edges):
        prev = polygon[i - 2]
        if orient2d(prev, a, b) == 0 and not on_segment(prev, b, a):
            raise ValueError("overlapping adjacent edges")
        for j in range(i + 2, len(edges)):
            if i == 0 and j == len(edges) - 1:
                continue
            if intersects(a, b, *edges[j]):
                raise ValueError("nonadjacent edges intersect")


def _integer_union(intervals):
    """Count the integers covered by a union of inclusive integer intervals."""
    count = 0
    last = None
    for lo, hi in sorted(intervals):
        if last is not None:
            lo = max(lo, last + 1)
        if lo <= hi:
            count += hi - lo + 1
            last = hi
    return count


def _scan(polygon):
    """Count interior and boundary points by exact even-odd scan conversion."""
    edges = list(_edges(polygon))
    ys = [y for _, y in polygon]
    interior = boundary = 0
    for y in range(min(ys), max(ys) + 1):
        crossings, border = [], []
        for (ax, ay), (bx, by) in edges:
            if ay > by:
                ax, ay, bx, by = bx, by, ax, ay
            if y < ay or y > by:
                continue
            if ay == by:
                border.append((min(ax, bx), max(ax, bx)))
                continue
            x = Fraction(ax * (by - y) + bx * (y - ay), by - ay)
            if x.denominator == 1:
                border.append((x.numerator, x.numerator))
            # Half-open edges count a crossing vertex once and tangencies
            # twice or zero times. Closed border spans keep horizontal runs.
            if y < by:
                crossings.append(x)
        if len(crossings) % 2:
            raise ValueError("unpaired scanline intersection")
        crossings.sort()
        spans = [(ceil(lo), floor(hi))
                 for lo, hi in zip(crossings[::2], crossings[1::2])]
        on_edge = _integer_union(border)
        boundary += on_edge
        interior += _integer_union(border + spans) - on_edge
    return interior, boundary


def _scan_rows(points):
    """Choose the shorter axis and check work before visiting any scanlines."""
    xs, ys = zip(*points)
    width, height = max(xs) - min(xs), max(ys) - min(ys)
    n = len(points)
    if n * (n + 1 + min(width, height)) > 1_000_000:
        raise ValueError("polygon exceeds scan and simplicity work limit")
    return points if height <= width else [(y, x) for x, y in points]


def pick(polygon):
    """Certify a simple lattice polygon in either winding, without a closing copy."""
    points = _vertices(polygon, lattice=True)
    rows = _scan_rows(points)
    _check_simple(points)
    double_area = abs(area2(points))
    border = sum(gcd(bx - ax, by - ay) for (ax, ay), (bx, by) in _edges(points))
    interior, measured_border = _scan(rows)
    if measured_border != border or 2 * interior + border - 2 != double_area:
        raise ValueError("lattice count disagrees with boundary or area")
    return {"area2": double_area, "interior": interior, "boundary": border}


def verify_pick(polygon, claim):
    """Recompute all three quantities, including claims that satisfy the identity."""
    if (type(claim) is not dict or set(claim) != {"area2", "interior", "boundary"}
            or any(type(x) is not int for x in claim.values())):
        raise ValueError("invalid lattice claim")
    if claim != pick(polygon):
        raise ValueError("incorrect lattice counts")
