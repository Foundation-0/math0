"""Verify interleavings, optimal bottleneck matchings and binary32 examples."""

import json
from fractions import Fraction
from functools import cache
from itertools import combinations


def _require(condition, reason):
    if not condition:
        raise ValueError(reason)


def _fields(record, names):
    _require(type(record) is dict and set(record) == set(names.split()), "wrong record fields")


def _same(actual, expected, reason):
    # JSON type distinctions matter here (e.g. true versus 1).
    _require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), reason)


@cache
def _decode(bits):
    """Nonnegative finite binary32, ordered by its unsigned bit pattern."""
    exponent, fraction = divmod(bits, 1 << 23)
    if exponent == 0:
        return Fraction(fraction, 1 << 149)
    return ((1 << 23) + fraction) * Fraction(2)**(exponent - 150)


def _nearest(x):
    """Bracket x between adjacent representable numbers and test the midpoint."""
    if x < 0:
        return -_nearest(-x)
    lo, hi = 0, 0x7f7fffff
    _require(x <= _decode(hi), "outside finite binary32 test range")
    while hi - lo > 1:
        middle = (lo + hi) // 2
        if _decode(middle) <= x:
            lo = middle
        else:
            hi = middle
    delta = 2*x - (_decode(lo) + _decode(hi))
    return _decode(lo if delta < 0 or (delta == 0 and lo % 2 == 0) else hi)


def _rounding(sources, orders, pairs, record):
    names = ("exact", "rounded", "stepwise")
    raw = sources["exact"]["points"]
    _require(type(raw) is list and len(raw) == 3 and
             all(type(p) is list and len(p) == 2 and all(type(x) is str for x in p)
                 for p in raw), "expected three planar points")
    points = [tuple(map(Fraction, p)) for p in raw]
    _same(raw, [list(map(str, p)) for p in points], "noncanonical point coordinates")
    heights = list(map(Fraction, sources["exact"]["heights"]))
    _require(len(heights) == 3 and heights[0] < heights[1] < heights[2],
             "expected three distinct, ordered vertex births")
    _require(all(x == _nearest(x) for p in points for x in p),
             "coordinates must be exactly representable")
    matrices = {name: [["0"] * 3 for _ in range(3)] for name in names}
    before = []
    for i, j in combinations(range(3), 2):
        diffs = [x-y for x, y in zip(points[i], points[j])]
        _require(all(d == _nearest(d) for d in diffs), "inexact coordinate subtraction")
        exact = sum(d*d for d in diffs)
        partial = sum(_nearest(d*d) for d in diffs)
        if i == 0:
            before.append(str(partial))
        for name, d in zip(names, (exact, _nearest(exact), _nearest(partial))):
            matrices[name][i][j] = matrices[name][j][i] = str(d)

    deaths = {"2": {}, "3": {}}
    for name in names:
        source = sources[name]
        _same(source["points"], sources["exact"]["points"], "inconsistent points")
        _same(source["heights"], sources["exact"]["heights"], "inconsistent heights")
        _same(source["distances"], matrices[name], "incorrect squared distance")
        d01, d02, d12 = (Fraction(matrices[name][a][b]) for a, b in combinations(range(3), 2))
        _require(heights[2] < min(d01, d02) <= max(d01, d02) < d12, "unexpected event order")
        _require({"exact": d02 < d01, "rounded": d01 == d02, "stepwise": d01 < d02}[name],
                 "missing order reversal or tie")
        first, second = (2, 1) if d02 < d01 else (1, 2)
        order = orders[name]
        expected = [(t, (i,)) for i, t in enumerate(heights)]
        expected.extend([(min(d01, d02), (0, first)), (max(d01, d02), (0, second)),
                         (d12, (1, 2)), (d12, (0, 1, 2))])
        _require(order == expected, "incorrect weighted filtration or tie break")
        for field in deaths:
            # Both merges are into the component born at 0.
            merges = [(a, b) for a, b in pairs[name][field] if len(order[a][1]) == 1]
            _require(sorted(merges) == sorted([(0, None), (first, 3), (second, 4)]),
                     "incorrect elder pairing")
            deaths[field][name] = first
    _same(record, {"first_dead": deaths, "sums_before_rounding": before},
          "incorrect rounding witness")


def _interleaving(sources, orders, record):
    a, b = "rips", "perturbed"
    distances = [sources[key]["distances"] for key in (a, b)]
    eps = max(abs(Fraction(x) - Fraction(y)) for u, v in zip(*distances) for x, y in zip(u, v))
    _same(record["epsilon"], str(eps), "incorrect perturbation")
    # A uniform shift bound per simplex proves both inclusion maps for
    # every real threshold and both composites are ordinary inclusions.
    times = {k: {s: t for t, s in orders[k]} for k in (a, b)}
    _require(times[a].keys() == times[b].keys(), "incompatible simplex sets")
    _require(all(abs(t - times[b][s]) <= eps for s, t in times[a].items()),
             "simplex enters outside the claimed shift")

    def count(k, t):
        return sum(value <= t for value in times[k].values())

    rows = {}
    for x, y in ((a, b), (b, a)):
        rows[x] = [[str(t), count(x, t), count(y, t + eps), count(x, t + 2*eps)]
                   for t in sorted(set(times[x].values()))]
    _same(record["interleaving"], rows, "incorrect shift counts")
    return eps


def _diagram(order, pairs, k):
    return [(order[i][0], None if j is None else order[j][0]) for i, j in pairs
            if len(order[i][1]) == k+1 and (j is None or order[i][0] < order[j][0])]


def _diagonal(bar):
    birth, death = bar
    return None if death is None else (death-birth)/2


def _distance(x, y):
    birth = abs(x[0] - y[0])
    if x[1] is None or y[1] is None:
        return birth if x[1] is y[1] else None
    return max(birth, abs(x[1] - y[1]))


def _optimum(left, right):
    """Minimax recurrence directly on bars, independent of the augmented graph."""
    @cache
    def solve(i, remaining):
        if i == len(left):
            gaps = [_diagonal(r) for r in remaining]
            return None if None in gaps else max(gaps, default=Fraction(0))
        costs = []
        for j in range(len(remaining) + 1):
            if j == len(remaining):
                gap, rest = _diagonal(left[i]), remaining
            else:
                gap = _distance(left[i], remaining[j])
                rest = remaining[:j] + remaining[j+1:]
            if gap is not None:
                tail = solve(i+1, rest)
                if tail is not None:
                    costs.append(max(gap, tail))
        return min(costs, default=None)

    return solve(0, tuple(right))


def _matching(left, right, eps, record):
    _fields(record, "cost left right matching strict_hall")
    for key, bars in (("left", left), ("right", right)):
        _same(record[key], [[str(b), None if d is None else str(d)] for b, d in bars],
              "diagram differs from persistence pairs")
    m, n = len(left), len(right)

    def cost(i, j):
        if i < m and j < n:
            return _distance(left[i], right[j])
        if i < m:
            return _diagonal(left[i]) if j == n+i else None
        if j < n:
            return _diagonal(right[j]) if i == m+j else None
        return Fraction(0)

    permutation = record["matching"]
    _require(type(permutation) is list and all(type(x) is int for x in permutation)
             and sorted(permutation) == list(range(m+n)), "invalid matching")
    costs = [cost(i, j) for i, j in enumerate(permutation)]
    _require(None not in costs, "forbidden pair in matching")
    radius = max(costs, default=Fraction(0))
    _require(str(radius) == record["cost"] and radius <= eps, "incorrect bottleneck cost")
    hall = record["strict_hall"]
    if radius == 0:
        _same(hall, [[], []], "unexpected Hall obstruction")
    else:
        _require(type(hall) is list and len(hall) == 2, "missing Hall obstruction")
        subset, neighbors = hall
        _require(type(subset) is list and all(type(i) is int and 0 <= i < m+n for i in subset)
                 and subset == sorted(set(subset)), "invalid left subset")
        reachable = {j for i in subset for j in range(m+n)
                     if (value := cost(i, j)) is not None and value < radius}
        _same(neighbors, sorted(reachable), "incorrect Hall neighbors")
        _require(len(reachable) < len(subset), "no strict Hall deficit")
    _require(radius == _optimum(left, right), "suboptimal matching")


def validate(sources, orders, pairs, comparisons):
    """Check the decoded witnesses against previously verified filtrations and pairs."""
    _fields(comparisons, "epsilon interleaving bottleneck obstruction")
    _rounding(sources, orders, pairs, comparisons["obstruction"])
    epsilon = _interleaving(sources, orders, comparisons)
    _fields(comparisons["bottleneck"], "2 3")
    for field, records in comparisons["bottleneck"].items():
        _require(type(records) is list and len(records) == 3, "expected three diagram distances")
        for k, claim in enumerate(records):
            left = _diagram(orders["rips"], pairs["rips"][field], k)
            right = _diagram(orders["perturbed"], pairs["perturbed"][field], k)
            _matching(left, right, epsilon, claim)
        _require(_diagram(orders["lower_star"], pairs["lower_star"][field], 1) == [(4, 6)],
                 "incorrect lower-star loop")
