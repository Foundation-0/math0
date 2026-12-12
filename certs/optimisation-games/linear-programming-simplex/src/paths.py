"""Construct simplex traces by tableau pivots and verify them with basis solves.

The objective row is A_aug^T y - c_aug. A negative entry offers improvement.
Column numbers in the certificates start at 1 and list structural variables
before slacks. Each basis lists its columns in tableau row order.
"""

from fractions import Fraction as Q
from math import comb


_CASES = {
    "beale-dantzig": ("dantzig", None),
    "beale-bland": ("bland", None),
    "beale-quarter-dantzig": ("dantzig", None),
    "beale-quarter-bland": ("bland", None),
    "klee-minty-3": ("dantzig", 3),
    "klee-minty-4": ("dantzig", 4),
    "klee-minty-5": ("dantzig", 5),
}


def _problem(name, dimension):
    if name.startswith("beale-quarter-"):
        return (
            [[Q(1, 4), Q(-8), Q(-1), Q(9)],
             [Q(1, 2), Q(-12), Q(-1, 2), Q(3)],
             [Q(0), Q(0), Q(1), Q(0)]],
            [Q(0), Q(0), Q(1)],
            [Q(3, 4), Q(-20), Q(1, 2), Q(-6)],
        )
    if dimension is None:
        return (
            [[Q(1, 2), Q(-11, 2), Q(-5, 2), Q(9)],
             [Q(1, 2), Q(-3, 2), Q(-1, 2), Q(1)],
             [Q(1), Q(0), Q(0), Q(0)]],
            [Q(0), Q(0), Q(1)],
            [Q(10), Q(-57), Q(-9), Q(-24)],
        )
    indices = range(dimension)
    A = [[Q(2 ** (i - j + 1) if i > j else int(i == j)) for j in indices]
         for i in indices]
    b = [Q(5 ** (i + 1)) for i in indices]
    c = [Q(2 ** (dimension - j - 1)) for j in indices]
    return A, b, c


def _strings(values):
    return [str(t) for t in values]


def _generate(name, rule, dimension):
    """Run Gauss-Jordan pivots until the first repeated basis or optimum."""
    A, b, c = _problem(name, dimension)
    m, n = len(b), len(c)
    basis = list(range(n, n + m))
    rows = [row + [Q(i == j) for j in range(m)] + [b[i]]
            for i, row in enumerate(A)]
    cost = [-v for v in c] + [Q(0)] * (m + 1)
    states = []
    record = dict(kind="path", name=name, rule=rule, A=list(map(_strings, A)),
                  b=_strings(b), c=_strings(c), states=states, period=0, dual=None)
    visited = {}
    for k in range(comb(m + n, m) + 1):
        x = [Q(0)] * (m + n)
        for j, row in zip(basis, rows):
            x[j] = row[-1]
        state = dict(basis=[j + 1 for j in basis], x=_strings(x[:n]),
                     objective=str(cost[-1]), reduced=_strings(cost[:-1]))
        states.append(state)
        key = tuple(sorted(basis))
        if key in visited:
            record["period"] = k - visited[key]
            return record
        visited[key] = k

        improves = [j for j, rc in enumerate(cost[:-1]) if rc < 0]
        if not improves:
            record["dual"] = _strings(cost[n:-1])
            return record
        enter = min(improves, key=cost.__getitem__) if rule == "dantzig" else improves[0]
        step, leave, r = min((row[-1] / row[enter], basis[i], i)
                             for i, row in enumerate(rows) if row[enter] > 0)
        state.update(enter=enter + 1, leave=leave + 1, step=str(step))
        pivot = [v / rows[r][enter] for v in rows[r]]
        for row in [*rows, cost]:
            if row is rows[r]:
                continue
            multiplier = row[enter]
            for j, v in enumerate(pivot):
                row[j] -= multiplier * v
        rows[r] = pivot
        basis[r] = enter
    raise ValueError("simplex exceeded the number of bases")


def records():
    """Return the canonical JSON-ready path certificates."""
    return [_generate(name, *case) for name, case in _CASES.items()]


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _solve(matrix, rhs):
    """Solve a square system by forward elimination and back substitution."""
    rows = [row + [v] for row, v in zip(matrix, rhs)]
    n = len(rows)
    for j in range(n):
        pivot = next((k for k in range(j, n) if rows[k][j]), None)
        _require(pivot is not None, "singular basis")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        for i in range(j + 1, n):
            scale = rows[i][j] / rows[j][j]
            for k in range(j, n + 1):
                rows[i][k] -= scale * rows[j][k]
    solution = [Q(0)] * n
    for i in reversed(range(n)):
        solution[i] = (rows[i][-1] - _dot(rows[i][:-1], solution)) / rows[i][i]
    return solution


def _dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def _check_move(state, basis, B, columns, basic, reduced, rule):
    """Return the next ordered basis from the revised simplex equations."""
    gains = [-r for r in reduced]
    best = max(gains)
    _require(best > 0, "extra pivot after optimum")
    if rule == "bland":
        enter = next(j for j, gain in enumerate(gains) if gain > 0)
    else:
        enter = gains.index(best)
    _require(type(state["enter"]) is int and state["enter"] == enter + 1,
             "wrong entering variable")
    direction = _solve(B, columns[enter])
    ratios = {i: basic[i] / d for i, d in enumerate(direction) if d > 0}
    _require(ratios, "unbounded pivot on bounded instance")
    step = min(ratios.values())
    tied = [i for i in ratios if ratios[i] == step]
    row = min(tied, key=basis.__getitem__)
    _require(type(state["leave"]) is int and state["leave"] == basis[row] + 1,
             "wrong leaving variable")
    _require(state["step"] == str(step), "wrong step length")
    return [enter if i == row else j for i, j in enumerate(basis)]


def verify(record):
    """Verify a trace against the specified LP without replaying its tableau."""
    keys = {"kind", "name", "rule", "A", "b", "c", "states", "period", "dual"}
    _require(type(record) is dict and record.keys() == keys, "wrong path fields")
    name = record["name"]
    _require(type(name) is str and name in _CASES, "unknown path")
    rule, dimension = _CASES[name]
    A, b, c = _problem(name, dimension)
    m, n = len(b), len(c)
    _require(record["kind"] == "path" and record["rule"] == rule, "wrong path rule")
    _require(record["A"] == list(map(_strings, A)) and
             record["b"] == _strings(b) and record["c"] == _strings(c), "wrong LP")
    cycling = dimension is None and rule == "dantzig"
    _require(type(record["period"]) is int and record["period"] == (6 if cycling else 0),
             "wrong cycle period")
    states = record["states"]
    if dimension is None:
        count = 8 if name == "beale-bland" else 7
    else:
        count = 2 ** dimension
    _require(type(states) is list and len(states) == count, "wrong trace length")

    columns = [list(col) for col in zip(*A)]
    columns.extend([Q(i == j) for i in range(m)] for j in range(m))
    costs = c + [Q(0)] * m
    start = list(range(n, n + m))
    basis = start
    seen = set()
    vertices = set()
    previous = None
    for k, state in enumerate(states):
        final = k == count - 1
        fields = {"basis", "x", "objective", "reduced"}
        if not final:
            fields.update(("enter", "leave", "step"))
        _require(type(state) is dict and state.keys() == fields, "wrong state fields")
        claim = state["basis"]
        _require(type(claim) is list and all(type(j) is int for j in claim)
                 and claim == [j + 1 for j in basis], "wrong basis")
        if cycling and final:
            _require(basis == start and len(seen) == 6, "cycle did not close")
        else:
            _require(frozenset(basis) not in seen, "premature repeat")
            seen.add(frozenset(basis))

        # Reconstruct the primal and dual basic solutions from the original LP.
        BT = [columns[j] for j in basis]
        B = [list(row) for row in zip(*BT)]
        basic = _solve(B, b)
        y = _solve(BT, [costs[j] for j in basis])
        reduced = [_dot(col, y) - w for col, w in zip(columns, costs)]
        full = [Q(0)] * (m + n)
        for j, v in zip(basis, basic):
            full[j] = v
        x = full[:n]
        value = _dot(c, x)
        _require(min(basic) >= 0 and all(_dot(row, x) + s == rhs
                 for row, s, rhs in zip(A, full[n:], b)), "infeasible basis")
        _require(state["x"] == _strings(x) and state["objective"] == str(value)
                 and state["reduced"] == _strings(reduced), "wrong basic solution")

        if cycling:
            _require(value == 0 and not any(x) and min(reduced) < 0, "invalid cycle")
        if dimension is not None:
            _require(tuple(x) not in vertices and (previous is None or value > previous),
                     "cube path failed to improve")
            vertices.add(tuple(x))
            previous = value
        if not final:
            basis = _check_move(state, basis, B, columns, basic, reduced, rule)
        elif cycling:
            _require(record["dual"] is None, "cycle cannot claim a terminal dual")
        else:
            _require(record["dual"] == _strings(y) and min(y) >= 0 and min(reduced) >= 0,
                     "invalid optimal dual")
            _require(value == _dot(b, y) and all(v * r == 0 for v, r in zip(full, reduced)),
                     "optimality check failed")


if __name__ == "__main__":
    for certificate in records():
        verify(certificate)
        print(certificate["name"], len(certificate["states"]) - 1, "pivots")
