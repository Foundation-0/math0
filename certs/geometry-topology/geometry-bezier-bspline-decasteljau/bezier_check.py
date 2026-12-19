"""Verify Bézier data independently with polynomial maps and exact evaluation."""

from copy import deepcopy
from fractions import Fraction
from math import comb, prod


def _require(condition, name):
    if not condition:
        raise ValueError(name)


def _read(s):
    _require(type(s) is str, "rational string required")
    value = Fraction(s)
    _require(str(value) == s, "noncanonical rational")
    return value


def _matrix(rows, m, n):
    _require(type(rows) is list and len(rows) == m, "row count")
    _require(all(type(v) is list and len(v) == n for v in rows), "column count")
    return [[_read(x) for x in v] for v in rows]


def _product(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def _power_map(n):
    """Propagate arbitrary controls symbolically through n stages of affine blending.

    Row k maps the controls to the coefficient of t^k. Each input weight
    contributes (1-t) to the same index and t to the next index at each stage.
    """
    weights = [[1]]
    for size in range(2, n+2):
        new = [[0]*size for _ in range(size)]
        for k, row in enumerate(weights):
            for i, c in enumerate(row):
                new[k][i] += c
                new[k+1][i] -= c
                new[k+1][i+1] += c
        weights = new
    return weights


def _stochastic(rows):
    _require(all(min(row) >= 0 and sum(row) == 1 for row in rows), "convex weights")


def _basis(row, n):
    _require(row.keys() == {"kind", "degree", "basis", "inverse", "elevation",
                            "det", "marsden"}, "basis fields")
    m = n+1
    basis = _matrix(row["basis"], m, m)
    inv = _matrix(row["inverse"], m, m)
    step = _matrix(row["elevation"], m+1, m)
    power = _power_map(n)
    _require(list(zip(*basis)) == list(map(tuple, power)), "symbolic recurrence")
    _require([sum(v) for v in power] == [1] + [0]*n, "partition of unity")
    unit = [[int(i == j) for j in range(m)] for i in range(m)]
    _require(_product(basis, inv) == unit == _product(inv, basis), "inverse")
    _require(all(not any(v[:i]) for i, v in enumerate(basis)), "triangularity")
    diag = prod(basis[i][i] for i in range(m))
    _require(type(row["det"]) is int and
             row["det"] == diag == prod(comb(n, i) for i in range(m)) > 0,
             "determinant")

    # Coefficient of a^(n-j) t^k in sum_i b_i(t) (a-1)^i a^(n-i).
    rhs = row["marsden"]
    _require(type(rhs) is list and all(type(v) is int for v in rhs) and
             rhs == [(-1)**j * comb(n, j) for j in range(m)], "Marsden diagonal")
    for j in range(m):
        for k in range(m):
            lhs = sum((-1)**j * comb(i, j) * basis[i][k] for i in range(j, m))
            _require(lhs == (rhs[j] if j == k else 0), "Marsden coefficient")
    _stochastic(step)
    _require(_product(_power_map(n+1), step) == power + [[0]*m], "elevation map")


def _composition(n, a, h):
    # Column j is (a+h*s)^j, with coefficients in ascending powers of s.
    return [[comb(j, k) * a**(j-k) * h**k if k <= j else 0 for j in range(n+1)]
            for k in range(n+1)]


def _evaluate(power, t):
    result = [0] * len(power[0])
    for coeff in reversed(power):
        result = [t*x + c for x, c in zip(result, coeff)]
    return result


def _changes(net, affine):
    previous, count = 0, 0
    for point in net:
        value = sum(x*y for x, y in zip(point + [1], affine))
        if value:
            count += int(previous*value < 0)
            previous = value
    return count


def _curve(row, n):
    _require(row.keys() == {"kind", "degree", "control", "u", "power", "hodograph",
                            "elevated", "left", "right", "left_operator", "right_operator",
                            "grid", "samples", "forms", "variations"}, "curve fields")
    d, m = len(row["control"][0]), n+1
    _require(d > 0, "positive dimension")
    net = _matrix(row["control"], m, d)
    power = _matrix(row["power"], m, d)
    u = _read(row["u"])
    _require(0 < u < 1, "split parameter")
    transform = _power_map(n)
    _require(_product(transform, net) == power, "power coefficients")
    _require(power[0] == net[0] and _evaluate(power, 1) == net[-1], "endpoints")
    hodo = _matrix(row["hodograph"], n, d)
    if n:
        derivative = [[k*x for x in power[k]] for k in range(1, m)]
        _require(_product(_power_map(n-1), hodo) == derivative, "hodograph")
        for t, i in ((0, 0), (1, n-1)):
            slope = [n*(b-a) for a, b in zip(net[i], net[i+1])]
            _require(_evaluate(derivative, t) == slope, "endpoint derivative")
    elevated = _matrix(row["elevated"], m+1, d)
    _require(_product(_power_map(n+1), elevated) == power + [[0]*d], "elevated curve")

    grid = [_read(t) for t in row["grid"]]
    _require(type(row["grid"]) is list and len(grid) >= n+2 and
             grid == sorted(set(grid)) and grid[0] == 0 and grid[-1] == 1 and u in grid,
             "evaluation grid")
    weights = [[comb(n, i) * t**i * (1-t)**(n-i) for i in range(m)] for t in grid]
    _stochastic(weights)
    samples = _matrix(row["samples"], len(grid), d)
    _require(_product(weights, net) == samples == [_evaluate(power, t) for t in grid],
             "Bernstein evaluation and convex hull")

    for side, offset, scale in (("left", 0, u), ("right", u, 1-u)):
        op = _matrix(row[side+"_operator"], m, m)
        _stochastic(op)
        segment = _matrix(row[side], m, d)
        _require(_product(op, net) == segment, "split controls")
        subst = _composition(n, offset, scale)
        _require(_product(transform, op) == _product(subst, transform), "split operator")
        _require(_product(transform, segment) == _product(subst, power), "split powers")
        expected = [_evaluate(power, offset+scale*s) for s in grid]
        _require(_product(weights, segment) == expected, "split evaluation")

    forms = _matrix(row["forms"], d+2, d+1)
    counts = row["variations"]
    _require(type(counts) is list and len(counts) == len(forms), "section count")
    for affine, pair in zip(forms, counts):
        _require(any(affine[:-1]), "zero normal")
        control, observed = _changes(net, affine), _changes(samples, affine)
        _require(type(pair) is list and all(type(x) is int for x in pair) and
                 pair == [control, observed] and observed <= control, "sign changes")


def check(row):
    try:
        n = row["degree"]
        _require(type(n) is int and n >= 0, "degree")
        if row["kind"] == "bernstein":
            _basis(row, n)
        else:
            _require(row["kind"] == "bezier", "unknown kind")
            _curve(row, n)
    except (KeyError, IndexError, TypeError, ZeroDivisionError) as exc:
        raise ValueError("malformed certificate") from exc


def mutations(row):
    """Corrupt one cubic example of every algebraic payload."""
    if row["degree"] != 3:
        return
    if row["kind"] == "bernstein":
        paths = [("basis", 1, 2), ("inverse", 0, 1), ("det",),
                 ("elevation", 2, 2), ("marsden", 2)]
        operators = ["elevation"]
    elif row["u"] == "3/7":
        fields = ("control", "power", "hodograph", "elevated", "left", "right",
                  "left_operator", "right_operator", "samples", "variations")
        paths = [(name, 1, 0) for name in fields]
        paths.extend([("u",), ("grid", 0)])
        operators = ["left_operator", "right_operator"]
        wrong_cut = deepcopy(row)
        wrong_cut["u"] = "1/2"
        yield "different interior split", wrong_cut
        degenerate = deepcopy(row)
        degenerate["forms"][0] = ["0"] * len(row["forms"][0])
        yield "zero section normal", degenerate
    else:
        return
    for operator in operators:
        # Preserve row sums, positivity and endpoints to test the operator law.
        corrupted = deepcopy(row)
        corrupted[operator][1].reverse()
        yield "permuted " + operator, corrupted
    for path in paths:
        corrupted = deepcopy(row)
        target = corrupted
        for key in path[:-1]:
            target = target[key]
        v = target[path[-1]]
        target[path[-1]] = v+1 if type(v) is int else str(Fraction(v)+1)
        yield "corrupt " + path[0], corrupted
