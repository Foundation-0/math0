"""Exact certificates for centrally symmetric bodies and lattice polytopes."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd, lcm, prod


def _diagonal(n, value):
    return [[value if i == j else 0 for j in range(n)] for i in range(n)]


def _inverse(matrix):
    """Return determinant and inverse by exact row operations."""
    n = len(matrix)
    rows = [list(map(Fraction, row + col)) for row, col in zip(matrix, _diagonal(n, 1))]
    det = Fraction(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            raise ValueError("singular matrix")
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            det = -det
        scale = rows[j][j]
        det *= scale
        rows[j] = [x / scale for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[j])]
    return det, [row[n:] for row in rows]


def _apply(matrix, vector):
    return [sum(a * x for a, x in zip(row, vector)) for row in matrix]


def _compose(left, right):
    columns = [_apply(left, col) for col in zip(*right)]
    return [list(row) for row in zip(*columns)]


def _extend(echelon, vector):
    """Extend a row basis using integer elimination, returning True on a rank jump."""
    row = list(vector)
    for j, pivot in echelon:
        if row[j]:
            row = [pivot[j] * x - row[j] * y for x, y in zip(row, pivot)]
    for j, x in enumerate(row):
        if x:
            echelon.append((j, row))
            return True
    return False


def _minkowski(label, lattice, body, shape, boundary):
    """K = A times the unit box or cross-polytope. Lattice columns form B.

    For strict volume excess, K/2 has volume above one fundamental cell.
    Two points of K/2 coincide modulo B, giving a nonzero difference in K.
    Enumerate to exhibit such a point and all successive rank thresholds.
    The inside count excludes the origin and includes both signs.
    For open bodies, the minima are infima computed using the closure.
    """
    n = len(lattice)
    if shape not in ("box", "cross") or boundary not in ("open", "closed"):
        raise ValueError("unknown body or boundary convention")
    if any(type(x) is not int for row in lattice for x in row):
        raise ValueError("expected an integral lattice basis")
    det_b, inv_b = _inverse(lattice)
    det_a, inv_a = _inverse(body)
    volume = abs(det_a) * 2**n / (1 if shape == "box" else factorial(n))
    threshold = abs(det_b) * 2**n
    comparison = "equal"
    if volume != threshold:
        comparison = "strict" if volume > threshold else "below"

    # The gauge of Bz is ||A^-1 Bz||. Clear denominators once.
    transform = _compose(inv_a, lattice)
    denominator = lcm(*(x.denominator for row in transform for x in row))
    scaled = [[int(x * denominator) for x in row] for row in transform]
    norm, dual = (max, sum) if shape == "box" else (sum, max)

    # At radius R the closure contains the original basis, so lambda_n <= R.
    # Take R >= 1 to also count points in K. Each |z_i| is bounded by R
    # times the dual norm of row i of B^-1 A.
    limit = max(denominator, *(norm(map(abs, col)) for col in zip(*scaled)))
    radius = Fraction(limit, denominator)
    bounds = [int(radius * dual(map(abs, row))) for row in _compose(inv_b, body)]
    candidates = []
    inside = 0
    for z in product(*(range(-b, b + 1) for b in bounds)):
        if next((x for x in z if x), 0) <= 0:
            continue  # Keep one representative of each nonzero opposite pair.
        value = norm(map(abs, _apply(scaled, z)))
        if value <= limit:
            candidates.append((value, z))
        if value < denominator or (boundary == "closed" and value == denominator):
            inside += 2

    echelon, minima, witnesses = [], [], []
    for value, z in sorted(candidates):
        if _extend(echelon, z):
            minima.append(Fraction(value, denominator))
            witnesses.append(list(z))
            if len(minima) == n:
                break
    if len(minima) != n or (volume > threshold and not inside):
        raise ValueError("missing independent vectors or strict-volume witness")
    ratio = prod(minima) * volume / threshold
    if not Fraction(1, factorial(n)) <= ratio <= 1:
        raise ValueError("successive minima violate the volume bounds")

    coefficients = witnesses[0] if inside else []
    return {
        "kind": "minkowski", "id": label,
        "lattice": lattice, "body": [list(map(str, row)) for row in body],
        "shape": shape, "boundary": boundary,
        "volume": str(volume), "determinant": int(abs(det_b)),
        "comparison": comparison, "inside_count": inside,
        "coefficients": coefficients.copy(),
        "point": _apply(lattice, coefficients) if inside else [],
        "minima": list(map(str, minima)), "witnesses": witnesses,
        "radius": str(radius), "bounds": bounds, "second_ratio": str(ratio),
    }


def _cross(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def _on_segment(a, b, p):
    return _cross(a, b, p) == 0 and all(
        min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, p)
    )


def _intersect(a, b, c, d):
    if _on_segment(a, b, c) or _on_segment(a, b, d):
        return True
    if _on_segment(c, d, a) or _on_segment(c, d, b):
        return True
    return _cross(a, b, c) * _cross(a, b, d) < 0 and _cross(c, d, a) * _cross(c, d, b) < 0


def _edges(vertices):
    return list(zip(vertices, vertices[1:] + vertices[:1]))


def _simple(vertices):
    if len(vertices) < 3 or len(set(map(tuple, vertices))) != len(vertices):
        raise ValueError("expected distinct polygon vertices")
    edges = _edges(vertices)
    for (a, b), (c, d) in combinations(edges, 2):
        if b == c or d == a:
            if d == a:
                a, b, d = c, d, b
            if _on_segment(a, b, d) or _on_segment(b, d, a):
                raise ValueError("overlapping adjacent edges")
        elif _intersect(a, b, c, d):
            raise ValueError("self-intersecting polygon")


def _classify(edges, point):
    """Use half-open vertical intervals to count each crossing once."""
    winding = 0
    y = point[1]
    for a, b in edges:
        if _on_segment(a, b, point):
            return "boundary"
        if a[1] <= y < b[1] and _cross(a, b, point) > 0:
            winding += 1
        if b[1] <= y < a[1] and _cross(a, b, point) < 0:
            winding -= 1
    return "interior" if winding else "outside"


def _polygon_counts(vertices, t):
    scaled = [(x * t, y * t) for x, y in vertices]
    edges = _edges(scaled)
    interior = boundary = 0
    for point in product(*(range(min(axis), max(axis) + 1) for axis in zip(*scaled))):
        location = _classify(edges, point)
        interior += location == "interior"
        boundary += location == "boundary"
    return interior, boundary


def _ehrhart(coefficients, counts):
    for t, count in enumerate(counts):
        if sum(c * t**i for i, c in enumerate(coefficients)) != count:
            raise ValueError("dilate count disagrees with Ehrhart polynomial")
    return list(map(str, coefficients))


def _pick(label, vertices):
    _simple(vertices)
    edges = _edges(vertices)
    area = Fraction(abs(sum(x * v - y * u for (x, y), (u, v) in edges)), 2)
    interior, boundary = _polygon_counts(vertices, 1)
    if boundary != sum(gcd(x - u, y - v) for (x, y), (u, v) in edges):
        raise ValueError("boundary count disagrees with edge lengths")
    if area != interior + Fraction(boundary, 2) - 1:
        raise ValueError("Pick identity failed")
    counts = [1, interior + boundary] + [sum(_polygon_counts(vertices, t)) for t in range(2, 5)]
    return {
        "kind": "pick", "id": label, "vertices": vertices,
        "volume": str(area), "interior": interior, "boundary": boundary,
        "ehrhart": _ehrhart([1, Fraction(boundary, 2), area], counts),
        "counts": counts,
    }


def _reeve_counts(r, t):
    """Count integral vertical fibers via the four barycentric inequalities."""
    interior = total = 0
    for x, y in product(range(t + 1), repeat=2):
        lo, hi = max(0, r * (x + y - t)), r * min(x, y)
        total += max(0, hi - lo + 1)
        interior += max(0, hi - lo - 1)
    return interior, total - interior


def reeve(r):
    """Return an empty lattice tetrahedron and its exact Ehrhart polynomial.

    In tP the barycentric weights are (t-x-y+z/r, x-z/r, y-z/r, z/r).
    Their fractional parts are all zero or (a,1-a,1-a,a) for a=k/r,
    1 <= k < r. Conversely either residue tuple plus any nonnegative
    integer weights yields integral x,y,z,t. The integer weights sum to
    t or t-2. Stars and bars gives C(t+3,3) + (r-1) C(t+1,3) for all t >= 0.
    At t=1 only the four vertices occur, regardless of r.
    """
    if type(r) is not int or r < 1:
        raise ValueError("r must be a positive integer")
    vertices = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, r]]
    volume = abs(_inverse(vertices[1:])[0]) / 6
    interior, boundary = _reeve_counts(r, 1)
    if (interior, boundary) != (0, 4) or volume != Fraction(r, 6):
        raise ValueError("invalid Reeve simplex")
    coefficients = [1, Fraction(12 - r, 6), 1, Fraction(r, 6)]
    counts = [sum(_reeve_counts(r, t)) for t in range(7)]
    return {
        "kind": "reeve", "id": f"reeve-{r}", "r": r, "vertices": vertices,
        "volume": str(volume), "interior": interior, "boundary": boundary,
        "h_star": [1, 0, r - 1, 0],
        "ehrhart": _ehrhart(coefficients, counts), "counts": counts,
    }


def _bodies():
    for n in range(1, 9):
        yield f"cube-open-{n}", _diagonal(n, 1), _diagonal(n, 1), "box", "open"
        bigger = _diagonal(n, Fraction(n + 2, n + 1))
        yield f"cube-strict-{n}", _diagonal(n, 1), bigger, "box", "open"
    yield "cube-closed-2", _diagonal(2, 1), _diagonal(2, 1), "box", "closed"
    yield (
        "skew-box", [[7, 4], [2, 2]], [[3, Fraction(1, 2)], [0, Fraction(3, 2)]],
        "box", "closed",
    )
    yield (
        "octahedron", [[1, 0, 0], [0, 2, 0], [0, 0, 6]],
        [[9, 0, 0], [0, 6, 0], [0, 0, 4]], "cross", "closed",
    )
    yield (
        "skew-octahedron", [[2, 1, 0], [1, 2, 1], [0, 0, 2]],
        [[0, 4, 1], [3, 1, 0], [1, 0, 4]], "cross", "open",
    )


def _polygons():
    return {
        "pick-primitive": [[0, 0], [1, 0], [0, 1]],
        "pick-clockwise": [[-3, -2], [-2, 2], [3, 3], [2, -1]],
        "pick-collinear": [[0, 0], [2, 0], [5, 0], [5, 3], [0, 3]],
        "pick-concave": [[0, 0], [5, 0], [5, 2], [2, 2], [2, 5], [0, 5]],
        "pick-notch": [[-2, -1], [3, -1], [3, 4], [1, 1], [-2, 4]],
    }


_HEIGHTS = (1, 2, 3, 6, 7, 12, 37, 10**30 + 7)


def ids():
    """Identifiers of the finite corpus in generation order."""
    labels = [case[0] for case in _bodies()]
    labels.extend(_polygons())
    labels.extend(f"reeve-{r}" for r in _HEIGHTS)
    return labels


def records():
    result = [_minkowski(*case) for case in _bodies()]
    result.extend(_pick(label, vertices) for label, vertices in _polygons().items())
    result.extend(reeve(r) for r in _HEIGHTS)
    return result


def _same(value, expected):
    if type(value) is not type(expected):
        return False
    if isinstance(expected, list):
        return len(value) == len(expected) and all(
            _same(x, y) for x, y in zip(value, expected)
        )
    if isinstance(expected, dict):
        return value.keys() == expected.keys() and all(
            _same(value[k], v) for k, v in expected.items()
        )
    return value == expected


def verify(record):
    """Recompute the named problem from bounded inputs, rejecting extra fields."""
    if type(record) is not dict or type(record.get("id")) is not str:
        raise ValueError("missing geometry identifier")
    label = record["id"]
    polygons = _polygons()
    if label.startswith("reeve-"):
        expected = reeve(record.get("r"))
    elif label in polygons:
        expected = _pick(label, polygons[label])
    else:
        case = next((args for args in _bodies() if args[0] == label), None)
        if case is None:
            raise ValueError("unknown geometry problem")
        expected = _minkowski(*case)
    if not _same(record, expected):
        raise ValueError("incorrect geometry certificate")
