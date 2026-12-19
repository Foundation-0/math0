"""Explicit slices of the three-term progression indicator, in prime fields."""

from collections import defaultdict
from copy import deepcopy
from itertools import product
from math import comb


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _int(value, lo, hi):
    _require(type(value) is int and lo <= value <= hi, "integer out of range")
    return value


def _list(value, size):
    _require(type(value) is list and len(value) == size, "incorrect array size")
    return value


def _budget(p, n):
    """Count admitted monomials with a truncated generating function."""
    thresholds = [((p - 1) * n - i) // 3 for i in range(3)]
    coeffs = [1] + [0] * thresholds[0]
    for _ in range(n):
        coeffs = [sum(coeffs[max(0, d - p + 1):d + 1]) for d in range(len(coeffs))]
    counts = [sum(coeffs[:t + 1]) for t in thresholds]
    return dict(n=n, thresholds=thresholds, counts=counts,
                bound=sum(counts), eg_bound=3 * counts[0])


def _factor(p):
    """Sparse coefficients of 1 - (x - 2y + z)^(p-1)."""
    yield 0, 0, 0, 1
    for a in range(p):
        for b in range(p - a):
            c = p - 1 - a - b
            yield a, b, c, -comb(p - 1, a) * comb(p - 1 - a, b) * (-2)**b % p


def _slices(p, n, thresholds):
    groups = defaultdict(list)
    for factors in product(_factor(p), repeat=n):
        exponents = [[term[i] for term in factors] for i in range(3)]
        axis = next(i for i in range(3) if sum(exponents[i]) <= thresholds[i])
        codes = [sum(e * p**j for j, e in enumerate(row)) for row in exponents]
        coeff = 1
        for term in factors:
            coeff = coeff * term[3] % p
        groups[axis, codes.pop(axis)].append([*codes, coeff])
    return [[i, e, sorted(terms)] for (i, e), terms in sorted(groups.items())]


def generate():
    """Produce one fully expanded base certificate per prime and its tensor power."""
    for p, n in ((3, 3), (5, 2)):
        points = [[*u, sum(x*x for x in u) % p] for u in product(range(p), repeat=n-1)]
        data = _budget(p, n)
        power = _budget(p, 12)
        power["rank"] = len(points)**(12 // n)
        yield dict(kind="slice", p=p, points=points, rank=len(points), power=power,
                   slices=_slices(p, n, data["thresholds"]), **data)


def _check_budget(data, p, n, rank):
    # Independent inclusion-exclusion on unrestricted integer compositions.
    total = (p - 1) * n
    thresholds = [(total - i) // 3 for i in range(3)]
    counts = [
        sum((-1)**j * comb(n, j) * comb(t - p*j + n, n)
            for j in range(t // p + 1))
        for t in thresholds
    ]
    for field, expected in (("thresholds", thresholds), ("counts", counts)):
        for value, goal in zip(_list(data[field], 3), expected):
            _int(value, goal, goal)
    _int(data["bound"], sum(counts), sum(counts))
    _int(data["eg_bound"], 3*counts[0], 3*counts[0])
    _int(data["rank"], rank, rank)
    _require(rank <= sum(counts), "rank exceeds slice bound")


def _check_polynomial(data, p, n):
    # Multiply out the indicator in the formal polynomial ring, with one
    # base-p digit per coordinate. Exponents never carry into the next digit.
    expected = {(0, 0, 0): 1}
    for i in range(n):
        power = expected
        for _ in range(p - 1):
            terms = defaultdict(int)
            for monomial, coeff in power.items():
                for axis, scale in enumerate((1, -2, 1)):
                    key = list(monomial)
                    key[axis] += p**i
                    terms[tuple(key)] += scale * coeff
            power = terms
        expected.update({key: -value % p for key, value in power.items()})

    q = p**n
    degree = [sum(code // p**i % p for i in range(n)) for code in range(q)]
    previous_group = (-1, -1)
    for group in _list(data["slices"], data["bound"]):
        axis, code, terms = _list(group, 3)
        _int(axis, 0, 2)
        _int(code, 0, q - 1)
        _require(previous_group < (axis, code), "slice order or duplicate")
        previous_group = axis, code
        _require(type(terms) is list and 0 < len(terms) <= q*q, "invalid slice")
        previous_term = (-1, -1)
        for term in terms:
            a, b, coeff = _list(term, 3)
            _int(a, 0, q - 1)
            _int(b, 0, q - 1)
            _int(coeff, 1, p - 1)
            _require(previous_term < (a, b), "term order or duplicate")
            previous_term = a, b
            key = [a, b]
            key.insert(axis, code)
            low = [degree[e] <= t for e, t in zip(key, data["thresholds"])]
            _require(low[axis] and not any(low[:axis]), "wrong distinguished axis")
            _require(expected.pop(tuple(key), None) == coeff, "incorrect monomial")
    _require(not expected, "incomplete factorization")


def verify(record):
    """Check the polynomial identity, diagonal restriction and product bound."""
    common = {"n", "rank", "thresholds", "counts", "bound", "eg_bound"}
    fields = common | {"kind", "p", "points", "power", "slices"}
    _require(type(record) is dict and set(record) == fields, "slice schema")
    _require(record["kind"] == "slice", "slice kind")
    p, n = _int(record["p"], 3, 5), _int(record["n"], 2, 3)
    _require((p, n) in ((3, 3), (5, 2)), "unsupported base field or dimension")
    points = record["points"]
    _require(type(points) is list and 1 <= len(points) <= p**n, "point count")
    for point in points:
        for x in _list(point, n):
            _int(x, 0, p-1)
    _require(all(a < b for a, b in zip(points, points[1:])), "point order or duplicate")
    support = set(map(tuple, points))
    for a, b in product(points, repeat=2):
        c = tuple((2*y - x) % p for x, y in zip(a, b))
        _require(a == b or c not in support, "nontrivial progression")
    _check_budget(record, p, n, len(points))
    power = record["power"]
    _require(type(power) is dict and set(power) == common, "power schema")
    dimension = _int(power["n"], 2*n, 12)
    _require(dimension % n == 0, "nonintegral tensor power")
    _check_budget(power, p, dimension, len(points)**(dimension // n))
    _check_polynomial(record, p, n)


def mutants(record):
    """Independent one-field faults, including valid residues with wrong meaning."""
    p = record["p"]
    first = record["slices"][0]
    tail = record["slices"][-1]
    term = first[2][0]
    cap = record["points"]
    line = [[0] * (record["n"] - 1) + [d] for d in range(3)] + cap[3:]
    for name, path, bad in (
        ("even-field", ("p",), 4),
        ("wrong-dimension", ("n",), 5-record["n"]),
        ("repeated-point", ("points", 1), cap[0]),
        ("progression", ("points",), line),
        ("unsorted-points", ("points",), cap[::-1]),
        ("residue", ("points", 0, 0), p),
        ("short-vector", ("points", 0), cap[0][:-1]),
        ("inflated-rank", ("rank",), record["rank"] + 1),
        ("degree", ("thresholds", 1), record["thresholds"][1] - 1),
        ("basis-count", ("counts", 2), record["counts"][2] + 1),
        ("short-bound", ("bound",), record["bound"] - 1),
        ("classical-bound", ("eg_bound",), record["eg_bound"] + 1),
        ("power-degree", ("power", "thresholds", 0), 0),
        ("power-dimension", ("power", "n"), 11),
        ("power-count", ("power", "counts", 1), 0),
        ("power-rank", ("power", "rank"), record["rank"]),
        ("power-bound", ("power", "bound"), record["bound"]),
        ("power-classical", ("power", "eg_bound"), record["eg_bound"]),
        ("missing-group", ("slices",), record["slices"][:-1]),
        ("duplicate-group", ("slices", -1), record["slices"][-2]),
        ("invalid-axis", ("slices", 0, 0), 3),
        ("empty-factor", ("slices", -1, 2), []),
        ("missing-term", ("slices", 0, 2), first[2][1:]),
        ("duplicate-term", ("slices", 0, 2, 1), term),
        ("misplaced-factor", ("slices", -1, 1), tail[1] + 1),
        ("zero-coefficient", ("slices", 0, 2, 0, 2), 0),
        ("wrong-coefficient", ("slices", 0, 2, 0, 2), p-term[2]),
        ("last-coefficient", ("slices", -1, 2, -1, 2), p-tail[2][-1][2]),
        ("large-code", ("slices", 0, 2, 0, 0), p**record["n"]),
        ("wrong-arity", ("slices", 0, 2, 0), [*term, 1]),
    ):
        copy = deepcopy(record)
        node = copy
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = deepcopy(bad)
        yield f"slice-{p}-{name}", copy
