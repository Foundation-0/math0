"""Exact checks for max c^T x subject to Ax <= b and x >= 0."""

import re
from fractions import Fraction


class Rejected(ValueError):
    """A failed certificate condition, with a stable diagnostic code."""


def require(condition, reason):
    if not condition:
        raise Rejected(reason)


def fields(obj, *keys):
    require(type(obj) is dict and set(obj) == set(keys), "fields")


def rational(token):
    """Accept reduced fractions or integers in a single wire representation."""
    require(type(token) is str and len(token) <= 512, "rational")
    require(re.fullmatch(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?", token), "rational")
    result = Fraction(token)
    require(str(result) == token, "noncanonical")
    return result


def vector(tokens, size):
    require(type(tokens) is list and len(tokens) == size, "dimension")
    return tuple(map(rational, tokens))


def problem(record):
    a, b, c = record["A"], record["b"], record["c"]
    require(type(a) is list and type(b) is list and type(c) is list, "problem")
    m, n = len(b), len(c)
    require(len(a) == m, "rows")
    return tuple(vector(row, n) for row in a), vector(b, m), vector(c, n)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), Fraction(0))


def transpose_times(a, y, n):
    return tuple(dot((row[j] for row in a), y) for j in range(n))


def primal(a, b, x):
    require(all(t >= 0 for t in x), "negative-primal")
    slack = tuple(bound - dot(row, x) for row, bound in zip(a, b, strict=True))
    require(all(t >= 0 for t in slack), "primal-infeasible")
    return slack


def dual(a, c, y):
    require(all(t >= 0 for t in y), "negative-dual")
    costs = transpose_times(a, y, len(c))
    slack = tuple(cost - target for cost, target in zip(costs, c, strict=True))
    require(all(t >= 0 for t in slack), "dual-infeasible")
    return slack


def optimal(record, a, b, c):
    x = vector(record["x"], len(c))
    y = vector(record["y"], len(b))
    p = primal(a, b, x)
    q = dual(a, c, y)
    pv, dv = dot(c, x), dot(b, y)
    # Evaluate all three identities even for feasible pairs with a gap.
    rows = tuple(s * t for s, t in zip(p, y, strict=True))
    cols = tuple(s * t for s, t in zip(q, x, strict=True))
    require(pv == dv, "duality-gap")
    require(all(t == 0 for t in rows), "row-complementarity")
    require(all(t == 0 for t in cols), "column-complementarity")
    require(rational(record["value"]) == pv, "value")


def infeasible(record, a, b, c):
    y = vector(record["y"], len(b))
    require(all(t >= 0 for t in y), "negative-farkas")
    require(all(t >= 0 for t in transpose_times(a, y, len(c))), "farkas-column")
    contradiction = dot(b, y)
    require(contradiction < 0, "farkas-bound")
    require(rational(record["contradiction"]) == contradiction, "contradiction")


def unbounded(record, a, b, c):
    x0 = vector(record["x0"], len(c))
    d = vector(record["d"], len(c))
    primal(a, b, x0)
    require(all(t >= 0 for t in d), "negative-direction")
    require(all(dot(row, d) <= 0 for row in a), "recession")
    gain = dot(c, d)
    require(gain > 0, "nonpositive-slope")
    require(rational(record["slope"]) == gain, "slope")


SCHEMAS = {
    "optimal": (optimal, ("x", "y", "value")),
    "infeasible": (infeasible, ("y", "contradiction")),
    "unbounded": (unbounded, ("x0", "d", "slope")),
}


def verify(record):
    require(type(record) is dict, "object")
    kind = record.get("kind")
    require(type(kind) is str and kind in SCHEMAS, "kind")
    check, witness = SCHEMAS[kind]
    fields(record, "name", "kind", "A", "b", "c", *witness)
    require(type(record["name"]) is str and
            re.fullmatch("[a-z][a-z0-9-]{0,79}", record["name"]), "name")
    check(record, *problem(record))
