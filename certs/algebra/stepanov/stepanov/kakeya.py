"""Multiplicity lower bounds, deficient sets and concrete Kakeya line unions."""

from collections import Counter
from copy import deepcopy
from itertools import product
from math import comb

from .algebra import Field, check, hasse_weight, nullvector


def _indices(n, d):
    """Weak compositions of d, in lexicographic order."""
    if n == 1:
        yield (d,)
    else:
        for a in range(d + 1):
            for tail in _indices(n - 1, d - a):
                yield (a,) + tail


def _jets(n, m):
    for w in range(m):
        yield from _indices(n, w)


def _admissible(alpha, q, m):
    # A projective chart only constrains exponents before the last active one.
    j = max((i for i, a in enumerate(alpha) if a), default=0)
    return sum(alpha) + (q - 1) * sum(a // q for a in alpha[:j]) < m * q


def _bounds(q, n, m):
    jets = comb(n + m - 1, n)
    d, order = max((min(q*t, q*m - (q-1)*(t-1)) - 1, t) for t in range(1, m+1))
    layers = [sum(_admissible(a, q, m) for a in _indices(n, k)) for k in range(q*m)]
    return dict(jets=jets, dkss_degree=d, dkss_order=order,
                dkss_bound=-(-comb(n+d, n) // jets),
                dkss_limit=-(-q**(2*n) // (2*q-1)**n),
                layers=layers, lower=-(-sum(layers) // jets))


def _monomial(a, beta, point, q):
    v = hasse_weight(a, beta, q)
    if v:
        for e, b, x in zip(a, beta, point):
            v = v * pow(x, e - b, q) % q
    return v


def _jet(poly, beta, point, q):
    return sum(c * _monomial(a, beta, point, q) for a, c in poly.items()) % q


def _interpolate(q, n, m, size):
    # Project to two coordinates to keep this example's matrix small. For m=4
    # the extra factor kills the top form as a function on rational directions.
    if m == 4:
        basis = [(i, j) for i in range(q) for j in range(2*q-i)]
        factors = {(q, 1): 1, (1, q): -1}
        order = 3
    else:
        basis = [a for a in _jets(2, m*q) if _admissible(a, q, m)]
        factors = {(0, 0): 1}
        order = m
    capacity = (len(basis)-1) // comb(order+1, 2)
    footprint = max(-(-size // q**(n-2)), min(q, capacity))
    check(footprint <= capacity, "insufficient binary monomials")
    pairs = [((i+1) % q, ((i+1)**2 + i//q) % q) for i in range(footprint)]
    rows = ([_monomial(a, beta, x, q) for a in basis]
            for x in pairs for beta in _jets(2, order))
    vector = nullvector(rows, len(basis), Field(q))
    if vector is None:
        raise ValueError("empty projected kernel")
    poly = Counter()
    for (i, j), c in zip(basis, vector):
        for (u, v), scalar in factors.items():
            poly[(i+u, j+v) + (0,)*(n-2)] += c * scalar
    points = sorted([list(x + tail) for tail in product(range(q), repeat=n-2)
                     for x in pairs][:size])
    return points, {a: c % q for a, c in poly.items() if c % q}


def _directions(q, n):
    for j in range(n):
        for prefix in product(range(q), repeat=j):
            yield prefix + (1,) + (0,)*(n-j-1)


def _obstruction(poly, q, n, m):
    d = max(map(sum, poly))
    top = {a: c for a, c in poly.items() if sum(a) == d}
    for beta in _jets(n, m):
        if d - sum(beta) >= q * (m - sum(beta)):
            break
        for b in _directions(q, n):
            value = _jet(top, beta, b, q)
            if value:
                return d, list(b), list(beta), value
    raise ValueError("no obstructed direction")


def _incidences(points, b, q):
    # Quotient by the line span(b) using the last nonzero coordinate as pivot.
    j = max(i for i, x in enumerate(b) if x)
    counts = Counter(tuple((x - point[j] * y) % q for x, y in zip(point, b))
                     for point in points)
    hist = Counter(counts.values())
    return [q**(len(b)-1) - len(counts)] + [hist[i] for i in range(1, q+1)]


def _construction(q, n):
    lines = []
    union = set()
    for b in _directions(q, n):
        j = max(i for i, x in enumerate(b) if x)
        a = tuple(x*x % q if i < j else 0 for i, x in enumerate(b))
        lines.append([*b, *a])
        for t in range(q):
            union.add(tuple((x + t*y) % q for x, y in zip(a, b)))
    return lines, len(union)


def generate():
    for q, n in ((3, 5), (5, 4), (7, 4)):
        for m in (1, 2, 4):
            data = _bounds(q, n, m)
            points, poly = _interpolate(q, n, m, data["lower"] - 1)
            degree, b, beta, value = _obstruction(poly, q, n, m)
            lines, size = _construction(q, n)
            yield dict(kind="kakeya", q=q, n=n, m=m, **data, points=points,
                       terms=[[c, *a] for a, c in sorted(poly.items())], degree=degree,
                       direction=b, derivative=beta, value=value,
                       incidences=_incidences(points, b, q), lines=lines, size=size)


def _vector(v, length, ceiling):
    check(type(v) is list and len(v) == length, "vector length")
    check(all(type(x) is int and 0 <= x < ceiling for x in v), "coordinate out of range")


def verify(record):
    check(type(record) is dict and set(record) == set(
        "kind q n m jets dkss_degree dkss_order dkss_bound dkss_limit layers lower "
        "points terms degree direction derivative value incidences lines size".split()), "Kakeya schema")
    q, n, m = (record[k] for k in ("q", "n", "m"))
    check(type(q) is int and type(m) is int, "Kakeya parameters")
    check(record["kind"] == "kakeya" and q in (3, 5, 7) and m in (1, 2, 4),
          "Kakeya parameters")
    check(type(n) is int and 2 <= n <= 5 and q**n <= 2500, "ambient dimension")
    bounds = _bounds(q, n, m)
    check(all(record[k] == v for k, v in bounds.items()), "incorrect dimension count")
    points = record["points"]
    check(type(points) is list and len(points) == bounds["lower"] - 1, "deficient set size")
    for x in points:
        _vector(x, n, q)
    check(all(a < b for a, b in zip(points, points[1:])), "point order")

    terms = record["terms"]
    check(type(terms) is list and 1 <= len(terms) <= 128, "polynomial length")
    poly = {}
    previous = ()
    for term in terms:
        _vector(term, n+1, q*m)
        c, a = term[0], tuple(term[1:])
        check(0 < c < q and previous < a and _admissible(a, q, m), "invalid monomial")
        previous = a
        poly[a] = c
    d = max(map(sum, poly))
    check(d == record["degree"] and d >= m, "polynomial degree")
    # Equal projections give identical jets. Any derivative in an absent
    # variable vanishes identically, independently of the evaluation point.
    active = [i for i in range(n) if any(a[i] for a in poly)]
    small = {tuple(a[i] for i in active): c for a, c in poly.items()}
    projected = {tuple(x[i] for i in active) for x in points}
    for beta in _jets(len(active), m):
        check(all(_jet(small, beta, x, q) == 0 for x in projected), "nonzero Hasse coefficient")

    b, beta = record["direction"], record["derivative"]
    _vector(b, n, q)
    _vector(beta, n, m)
    check(next((x for x in reversed(b) if x), 0) == 1, "unnormalized direction")
    w = sum(beta)
    check(w < m and d - w < q * (m - w), "line inequality")
    top = {a: c for a, c in poly.items() if sum(a) == d}
    check(0 < _jet(top, beta, b, q) == record["value"], "leading jet")
    hist = _incidences(points, b, q)
    limit = (d - w) // (m - w)
    check(not any(hist[limit+1:]) and hist == record["incidences"], "incidence histogram")
    lines, size = _construction(q, n)
    check(record["lines"] == lines and record["size"] == size >= bounds["lower"], "Kakeya line union")


def mutants(record):
    """Independent faults on a valid record, including algebraic failures."""
    q, n, m = (record[k] for k in ("q", "n", "m"))
    for key in ("jets", "dkss_degree", "dkss_order", "dkss_bound", "dkss_limit",
                "lower", "degree", "size"):
        yield "wrong_" + key, {**record, key: record[key] + 1}
    for key, value in (("q", 4), ("n", 1), ("m", 0), ("terms", []),
                       ("direction", [0]*n), ("derivative", [m]*n), ("value", 0)):
        yield "invalid_" + key, {**record, key: value}
    for key in ("points", "lines", "layers", "incidences"):
        yield "short_" + key, {**record, key: record[key][:-1]}
    for label, key, i, j, value in (
            ("unreduced_coordinate", "points", 0, 0, q),
            ("zero_coefficient", "terms", 0, 0, 0),
            ("unreduced_coefficient", "terms", 0, 0, q),
            ("oversized_exponent", "terms", 0, 1, m*q),
            ("negative_exponent", "terms", 0, 1, -1),
            ("repeated_direction", "lines", 1, 0, 1),
            ("false_anchor", "lines", 0, n+1, 1)):
        bad = deepcopy(record)
        bad[key][i][j] = value
        yield label, bad
    for key in ("points", "terms"):
        bad = deepcopy(record)
        bad[key][1] = bad[key][0]
        yield "duplicate_" + key, bad
    for key in ("layers", "incidences"):
        bad = deepcopy(record)
        bad[key][0] += 1
        bad[key][1] -= 1
        yield "redistributed_" + key, bad

    # Adding 1 preserves degree, support constraints and the leading obstruction.
    # In characteristic three, adding (Y-1)^3 also preserves orders 0, 1, 2
    # since the chosen projected points all have Y=1.
    for power in ([0, 3] if (q, n, m) == (3, 5, 4) else [0]):
        poly = {tuple(row[1:]): row[0] for row in record["terms"]}
        poly[(0,)*n] = poly.get((0,)*n, 0) + (1 if power == 0 else -1)
        if power:
            a = (0, power) + (0,)*(n-2)
            poly[a] = poly.get(a, 0) + 1
        terms = [[c % q, *a] for a, c in sorted(poly.items()) if c % q]
        yield f"jet_order_{power}", {**record, "terms": terms}
