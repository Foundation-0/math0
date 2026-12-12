"""Exact max-affine envelopes, signed ReLU sums and binary32 region changes.

Rows are (a_1,...,a_d,b) for a.x+b, with the output coefficient appended
for hidden units. The first maximizing row wins ties. Certificate builders
accept integers and Fractions. The verifier reads canonical rational strings.
"""

from fractions import Fraction
from itertools import product
import re


_MAX_DIM = 16
_MAX_TERMS = 64
_MAX_UNITS = 12
_MAX_PAIRS = 10_000
_MAX_DIGITS = 1024


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _keys(obj, *names):
    _require(type(obj) is dict and obj.keys() == set(names), "wrong object fields")


def _array(items, low, high):
    _require(type(items) is list and low <= len(items) <= high, "wrong list length")
    return items


def _parse(s):
    _require(type(s) is str and len(s) <= _MAX_DIGITS and
             re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", s), "invalid rational")
    q = Fraction(s)
    _require(str(q) == s, "noncanonical rational")
    return q


def _row(items, size):
    return tuple(map(_parse, _array(items, size, size)))


def _exact(items):
    row = tuple(items)
    _require(all(type(x) in (int, Fraction) for x in row), "expected int or Fraction")
    return tuple(map(Fraction, row))


def _text(q):
    text = str(q)
    _require(len(text) <= _MAX_DIGITS, "rational representation too large")
    return text


def _encode(row):
    return list(map(_text, row))


def _dot(a, x):
    return sum(u * v for u, v in zip(a, x, strict=True))


def _scores(terms, x):
    return [_dot(t[:-1], x) + t[-1] for t in terms]


def _witness(terms, i, key):
    """Solve (a_i-a_j).x > b_j-b_i by exact Fourier-Motzkin elimination.

    Each constraint carries the nonnegative combination of original rows
    used to obtain it. A contradiction 0 > b, b >= 0 gives a convex mixture
    of competitors with the target slope and at least its intercept.
    """
    target = terms[i]
    rows = [(tuple(x - y for x, y in zip(target[:-1], t[:-1])),
             t[-1] - target[-1], {j: Fraction(1)})
            for j, t in enumerate(terms) if i != j]
    levels = []
    budget = _MAX_PAIRS
    for dim in range(len(target) - 1, -1, -1):
        # Retain the strongest lower bound for each normalized normal.
        bounds = {}
        for a, b, weights in rows:
            scale = next((abs(v) for v in reversed(a) if v), None)
            if scale is None:
                if b >= 0:
                    total = sum(weights.values())
                    return {"mix": [[j, _text(w / total)] for j, w in sorted(weights.items())]}
                continue
            normal = tuple(v / scale for v in a)
            if normal not in bounds or bounds[normal][0] < b / scale:
                bounds[normal] = b / scale, {j: w / scale for j, w in weights.items()}
        if not dim:
            break
        signs = {1: [], -1: []}
        rows = []
        for a, (b, weights) in bounds.items():
            row = (a[:-1], b, weights)
            if a[-1]:
                signs[a[-1]].append(row)
            else:
                rows.append(row)
        levels.append(signs)
        budget -= len(signs[1]) * len(signs[-1])
        _require(budget >= 0, "elimination budget exceeded")
        for (a, b, w), (c, e, v) in product(signs[1], signs[-1]):
            weights = w.copy()
            for j, q in v.items():
                weights[j] = weights.get(j, 0) + q
            rows.append((tuple(x + y for x, y in zip(a, c)), b + e, weights))

    point = []
    for signs in reversed(levels):
        lo = max((b - _dot(a, point) for a, b, _ in signs[1]), default=None)
        hi = min((_dot(a, point) - b for a, b, _ in signs[-1]), default=None)
        if lo is not None and hi is not None:
            point.append((lo + hi) / 2)
        elif lo is not None:
            point.append(lo + 1)
        else:
            point.append(hi - 1 if hi is not None else Fraction(0))
    scores = _scores(terms, point)
    rivals = scores[:i] + scores[i + 1:]
    return {key: _encode(point), "gap": _text(scores[i] - max(rivals)) if rivals else None}


def _project(terms):
    # A common zero intercept turns the same test into linear separation.
    return sorted({t[:-1] + (Fraction(0),) for t in terms})


def _polynomial(support):
    terms = sorted(set(support))
    _require(1 <= len(terms) <= _MAX_TERMS, "invalid support size")
    slopes = _project(terms)
    return {
        "terms": [_encode(t) for t in terms],
        "upper": [_witness(terms, i, "point") for i in range(len(terms))],
        "newton": [_witness(slopes, i, "direction") for i in range(len(slopes))],
    }


def _check_witnesses(entries, terms, key):
    n = len(terms)
    for i, entry in enumerate(_array(entries, n, n)):
        if type(entry) is dict and "mix" in entry:
            _keys(entry, "mix")
            total = Fraction(0)
            mixed = [Fraction(0)] * len(terms[i])
            last = -1
            for pair in _array(entry["mix"], 1, n - 1):
                j, weight = _array(pair, 2, 2)
                _require(type(j) is int and last < j < n and j != i, "bad mixture index")
                last = j
                q = _parse(weight)
                _require(q > 0, "nonpositive weight")
                total += q
                for k, value in enumerate(terms[j]):
                    mixed[k] += q * value
            _require(total == 1 and tuple(mixed[:-1]) == terms[i][:-1]
                     and mixed[-1] >= terms[i][-1], "invalid dominating mixture")
        else:
            _keys(entry, key, "gap")
            point = _row(entry[key], len(terms[i]) - 1)
            values = _scores(terms, point)
            if n == 1:
                _require(entry["gap"] is None, "singleton has no competitor")
            else:
                gap = min(values[i] - v for j, v in enumerate(values) if i != j)
                _require(gap > 0 and gap == _parse(entry["gap"]), "invalid strict region")


def _check_polynomial(poly, dim):
    _keys(poly, "terms", "upper", "newton")
    terms = [_row(t, dim + 1) for t in _array(poly["terms"], 1, _MAX_TERMS)]
    _require(terms == sorted(set(terms)), "support must be sorted and unique")
    _check_witnesses(poly["upper"], terms, "point")
    _check_witnesses(poly["newton"], _project(terms), "direction")
    return terms


def convex(knots, values):
    """Interpolate convex 1D data, extrapolating the outermost segments."""
    xs, ys = _exact(knots), _exact(values)
    _require(2 <= len(xs) == len(ys) <= _MAX_TERMS + 1, "bad sample size")
    forms = []
    for x, y, u, v in zip(xs, ys, xs[1:], ys[1:]):
        _require(u > x, "knots must increase")
        slope = (v - y) / (u - x)
        _require(not forms or forms[-1][0] <= slope, "data are not convex")
        forms.append((slope, y - slope * x))
    return {"kind": "convex", "knots": _encode(xs), "values": _encode(ys),
            "numerator": _polynomial(forms)}


def _check_convex(record):
    _keys(record, "kind", "knots", "values", "numerator")
    n = len(_array(record["knots"], 2, _MAX_TERMS + 1))
    xs, ys = _row(record["knots"], n), _row(record["values"], n)
    terms = _check_polynomial(record["numerator"], 1)
    # A row touching both endpoints realizes the entire chord. Each other
    # affine row stays below it there. Require every supplied row to occur
    # on a chord so no extra row can take over beyond the outermost knots.
    used = set()
    previous = set()
    for k, (x, y) in enumerate(zip(xs, ys)):
        scores = [a * x + b for a, b in terms]
        _require(max(scores) == y, "incorrect knot value")
        active = {j for j, v in enumerate(scores) if v == y}
        if k:
            _require(x > xs[k - 1] and previous & active, "missing chord")
            used.update(previous & active)
        previous = active
    _require(len(used) == len(terms), "extraneous form")


def _inverse(vertices):
    # Invert the matrix with rows (x,1) by exact Gauss-Jordan elimination.
    n = len(vertices)
    rows = [list(v[:-1]) + [Fraction(1)] + [Fraction(i == j) for j in range(n)]
            for i, v in enumerate(vertices)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        _require(pivot is not None, "degenerate simplex")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def simplicial(cells):
    """Convert convex affine pieces on full-dimensional simplices.

    Each simplex contains d+1 rows (x_1,...,x_d,height). The resulting
    function extends the interpolation on their union by the maximum of
    the supporting planes. Coverage of any larger domain is unspecified.
    """
    pieces = [[_exact(v) for v in cell] for cell in cells]
    _require(1 <= len(pieces) <= _MAX_TERMS, "invalid simplex count")
    size = len(pieces[0])
    _require(2 <= size <= _MAX_DIM + 1, "invalid simplex dimension")
    support, proofs = [], []
    for vertices in pieces:
        _require(len(vertices) == size and all(len(v) == size for v in vertices),
                 "invalid simplex shape")
        inverse = _inverse(vertices)
        heights = [v[-1] for v in vertices]
        support.append(tuple(_dot(row, heights) for row in inverse))
        proofs.append({"vertices": list(map(_encode, vertices)),
                       "inverse": list(map(_encode, inverse))})
    for cell in pieces:
        for v in cell:
            _require(max(_scores(support, v[:-1])) == v[-1], "inconsistent convex pieces")
    return {"kind": "simplicial", "cells": proofs, "numerator": _polynomial(support)}


def _check_simplicial(record):
    _keys(record, "kind", "cells", "numerator")
    cells = _array(record["cells"], 1, _MAX_TERMS)
    _keys(cells[0], "vertices", "inverse")
    size = len(_array(cells[0]["vertices"], 2, _MAX_DIM + 1))
    terms = _check_polynomial(record["numerator"], size - 1)
    used = set()
    for cell in cells:
        _keys(cell, "vertices", "inverse")
        inverse = [_row(r, size) for r in _array(cell["inverse"], size, size)]
        columns = list(zip(*inverse))
        active = set(range(len(terms)))
        for i, raw in enumerate(_array(cell["vertices"], size, size)):
            vertex = _row(raw, size)
            x, y = vertex[:-1], vertex[-1]
            for j, col in enumerate(columns):
                _require(_dot((*x, 1), col) == int(i == j), "invalid simplex inverse")
            scores = _scores(terms, x)
            _require(max(scores) == y, "wrong vertex height")
            active.intersection_update(j for j, z in enumerate(scores) if z == y)
        # An affine inequality on every vertex holds throughout the simplex.
        _require(len(active) == 1, "no common supporting plane")
        used.update(active)
    _require(len(used) == len(terms), "extraneous supporting plane")


def relu(affine, units):
    """Certify affine(x) + sum c_i max(0, a_i.x + b_i) as P(x) - Q(x)."""
    base = _exact(affine)
    neurons = [_exact(u) for u in units]
    _require(2 <= len(base) <= _MAX_DIM + 1 and len(neurons) <= _MAX_UNITS
             and all(len(u) == len(base) + 1 for u in neurons), "bad network shape")
    parts = [{base}, {(Fraction(0),) * len(base)}]
    for unit in neurons:
        c = unit[-1]
        support = parts[int(c < 0)]
        extra = {tuple(t + abs(c) * v for t, v in zip(term, unit[:-1]))
                 for term in support}
        support.update(extra)
        _require(len(support) <= _MAX_TERMS, "too many terms")
    return {"kind": "relu", "affine": _encode(base), "units": [_encode(u) for u in neurons],
            "numerator": _polynomial(parts[0]), "denominator": _polynomial(parts[1])}


def _check_relu(record):
    _keys(record, "kind", "affine", "units", "numerator", "denominator")
    width = len(_array(record["affine"], 2, _MAX_DIM + 1))
    base = _row(record["affine"], width)
    units = [_row(u, width + 1) for u in _array(record["units"], 0, _MAX_UNITS)]
    for sign, name in ((1, "numerator"), (-1, "denominator")):
        terms = set(_check_polynomial(record[name], width - 1))
        origin = base if sign == 1 else (Fraction(0),) * width
        group = [u for u in units if sign * u[-1] > 0]
        # Maximizing over independent binary switches is exactly the sum
        # of positive parts. Check every switch pattern, including inactive
        # rows that would be missed by testing the function at sample points.
        seen = set()
        for switches in product((0, 1), repeat=len(group)):
            selected = [u for u, on in zip(group, switches) if on]
            term = tuple(origin[k] + sign * sum(u[-1] * u[k] for u in selected)
                         for k in range(width))
            _require(term in terms, "missing switch pattern")
            seen.add(term)
        _require(seen == terms, "extraneous switch pattern")


def round32(x):
    """Nearest binary32 value with ties to even, as an exact rational.

    Both signed zeros map to zero. Overflow is outside the finite contract.
    Rounding goes directly from the rational to the binary32 lattice.
    """
    x, = _exact((x,))
    if not x:
        return x
    exponent = abs(x.numerator).bit_length() - x.denominator.bit_length()
    if abs(x) < Fraction(2) ** exponent:
        exponent -= 1
    step = Fraction(2) ** max(-149, exponent - 23)
    result = round(x / step) * step
    _require(abs(result) < 2 ** 128, "binary32 overflow")
    return result


def _rounded_scores(terms, point):
    # Round inputs once, accumulate from left to right, then add the bias.
    # Multiplication and addition round separately.
    xs = tuple(map(round32, point))
    scores = []
    for term in terms:
        acc = Fraction(0)
        for a, x in zip(term[:-1], xs):
            acc = round32(acc + round32(round32(a) * x))
        scores.append(round32(acc + round32(term[-1])))
    return scores


def binary32(terms, point):
    """Compare strict exact classification with first-index binary32 argmax."""
    terms, point = [_exact(t) for t in terms], _exact(point)
    _require(1 <= len(point) <= _MAX_DIM and 2 <= len(terms) <= _MAX_TERMS
             and all(len(t) == len(point) + 1 for t in terms), "bad envelope shape")
    exact = _scores(terms, point)
    _require(exact.count(max(exact)) == 1, "point lies on exact boundary")
    rounded = _rounded_scores(terms, point)
    i = exact.index(max(exact))
    j = rounded.index(max(rounded))
    event = "tie" if rounded.count(rounded[j]) > 1 else "stable" if i == j else "flip"
    return {"kind": "binary32", "terms": [_encode(t) for t in terms], "point": _encode(point),
            "exact": _encode(exact), "rounded": _encode(rounded),
            "winner": i, "rounded_winner": j, "event": event}


def _check_binary32(record):
    _keys(record, "kind", "terms", "point", "exact", "rounded", "winner",
          "rounded_winner", "event")
    d = len(_array(record["point"], 1, _MAX_DIM))
    point = _row(record["point"], d)
    terms = [_row(t, d + 1) for t in _array(record["terms"], 2, _MAX_TERMS)]
    n = len(terms)
    exact = _row(record["exact"], n)
    rounded = _row(record["rounded"], n)
    _require(list(exact) == _scores(terms, point), "wrong exact scores")
    _require(list(rounded) == _rounded_scores(terms, point), "wrong binary32 scores")
    i, j = record["winner"], record["rounded_winner"]
    _require(type(i) is int and type(j) is int and 0 <= i < n and 0 <= j < n, "bad index")
    _require(all(exact[i] > v for k, v in enumerate(exact) if k != i), "wrong strict winner")
    active = [k for k, v in enumerate(rounded) if v == max(rounded)]
    _require(j == active[0], "wrong tie break")
    labels = {"tie": len(active) > 1, "flip": len(active) == 1 and i != j,
              "stable": len(active) == 1 and i == j}
    _require(type(record["event"]) is str and labels.get(record["event"]), "wrong event")


def verify(record):
    """Validate one decoded geometry record. Raise ValueError on any defect."""
    methods = {"convex": _check_convex, "simplicial": _check_simplicial,
               "relu": _check_relu, "binary32": _check_binary32}
    _require(type(record) is dict and type(record.get("kind")) is str
             and record["kind"] in methods, "unknown geometry record")
    methods[record["kind"]](record)


def records():
    """A deterministic corpus with exact conversions, ties and strict flips."""
    half = Fraction(1, 2)
    h = Fraction(1, 2 ** 24)
    return [
        convex([-3, -1, 0, 2, 5], [6, 1, 0, 1, 7]),
        convex([-2, -1, 0, 1, 3], [3, 2, 1, 1, 5]),
        convex([-1, 0, half, 1], [1, 0, half, 2]),
        simplicial([[(0, 0, 0), (i, -1, 1), (i, 1, 1)] for i in (-1, 1)] +
                   [[(0, 0, 0), (-1, j, 1), (1, j, 1)] for j in (-1, 1)]),
        simplicial([[(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (i, 0, 0, half)]
                    for i in (-1, 1)]),
        relu([1, -1], [[1, 0, 2], [3, -1, half], [-1, -1, 3]]),
        relu([0, 0, 1], [[1, 0, -1, 1], [0, 1, 0, 1], [1, 1, 2, 1]]),
        relu([0, 0, -half], [[1, 2, -1, -2], [-1, 1, 1, half],
                             [0, 1, -3, -1], [1, 0, 0, 1]]),
        relu([1, 1, -1], [[1, 0, 1, 1], [-1, 0, 1, 1], [0, 1, 0, -1]]),
        relu([1, -1, 0, 0], [[1, 2, 1, 0, half], [1, -1, 1, 0, 2],
                             [1, -2, 0, 1, -1], [1, 1, 0, 0, -half]]),
        binary32([[0, 1], [1, 0]], [1 + h]),
        binary32([[0, 0, 0], [1, 1, -1]], [1, h]),
        binary32([[0, 0, h / 2], [1, 1, -1]], [1, h]),
        binary32([[0, 0, h / 2], [1, 1, -1]], [1, 2 * h]),
        binary32([[1, 1, -1], [0, 0, 7 * h / 2]], [1, 3 * h]),
        binary32([[1, 1, -1], [0, 0, 7 * h / 2]], [1, 2 * h]),
    ]
