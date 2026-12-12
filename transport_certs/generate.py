"""Deterministic witness construction and canonical emission."""

from fractions import Fraction as Q
from itertools import chain
from math import isqrt

from .solve import decompose, quantile, solve


def _component(x):
    if type(x) not in (int, Q) or abs(x.numerator) >= 10**18 or x.denominator >= 10**18:
        raise ValueError("number outside the wire format")
    return str(x)


def _encode(document):
    data = document.encode("ascii")
    if len(data) > 65536:
        raise ValueError("document too large")
    return data


def _field(name, values):
    return name + " " + " ".join(_component(x) for x in values) + "\n"


def _flat(matrix):
    return chain.from_iterable(matrix)


def _cost(c, p):
    return sum(a * b for a, b in zip(_flat(c), _flat(p), strict=True))


def _prefix(kind, mu, nu, cost, witness=None):
    plan, f, g = solve(mu, nu, cost) if witness is None else witness
    return (
        f"OT1 {kind} {len(mu)} {len(nu)}\n"
        + _field("mu", mu) + _field("nu", nu)
        + _field("cost", _flat(cost)) + _field("plan", _flat(plan))
        + _field("f", f) + _field("g", g) + _field("value", [_cost(cost, plan)])
    )


def general(mu, nu, cost):
    """Solve an input transport problem and emit a general document."""
    for axis in (mu, nu):
        if not isinstance(axis, (list, tuple)) or not 1 <= len(axis) <= 32:
            raise ValueError("dimensions outside the wire format")
    return _encode(_prefix("general", mu, nu, cost))


def decomposition(matrix):
    """Emit a decomposition of an input doubly stochastic matrix."""
    terms = decompose(matrix)
    n = len(matrix)
    doc = f"OT1 birkhoff {n} {n}\n" + _field("matrix", _flat(matrix))
    doc += _field("terms", [len(terms)])
    for weight, perm in terms:
        doc += _field("term", [weight, *perm])
    return _encode(doc)


def _line(kind):
    if kind == "concave":
        # All four distances are squares.
        x, y = [0, 9], [9, 25]
        mu = nu = [Q(1, 2)] * 2
        cost = [[isqrt(abs(a - b)) for b in y] for a in x]
    else:
        x, y = [-2, Q(-1, 2), 1, 4], [-1, Q(1, 3), 3]
        mu = [Q(k, 12) for k in (2, 3, 4, 3)]
        nu = [Q(k, 12) for k in (3, 5, 4)]
        cost = [[abs(a - b)**int(kind[-1]) for b in y] for a in x]
    ref = quantile(mu, nu)
    return (
        _prefix(kind, mu, nu, cost) + _field("x", x) + _field("y", y)
        + _field("northwest", _flat(ref)) + _field("reference", [_cost(cost, ref)])
    ).encode("ascii")


def _cycle(n):
    mu = [Q(1, n)] * n
    if n == 2:
        cost, columns = [[0, 4], [4, 0]], [1, 0]
    else:
        cost, columns = [[1, 0, 3], [3, 1, 0], [0, 3, 1]], [0, 1, 2]
    bad = [[Q(1, n) if columns[i] == j else 0 for j in range(n)] for i in range(n)]
    return (
        _prefix(f"cycle{n}", mu, mu, cost)
        + _field("bad", _flat(bad)) + _field("rows", range(n)) + _field("cols", columns)
        + _field("amount", [Q(1, n)]) + _field("drop", [_cost(cost, bad)])
    ).encode("ascii")


def _brenier():
    x = [(0, 0), (Q(1, 2), 1), (Q(7, 4), 0), (4, Q(1, 2)), (Q(1, 4), 4)]
    y = [(0, 0), (4, 0), (0, 4)]
    mu = [Q(k, 15) for k in (1, 2, 3, 4, 5)]
    cost = [[(a - u)**2 + (b - v)**2 for u, v in y] for a, b in x]
    # Design a nontrivial power diagram first. Its pushforward fixes nu.
    g = [0, 3, -1]
    adjusted = [[c - weight for c, weight in zip(row, g)] for row in cost]
    f = [min(row) for row in adjusted]
    target = [row.index(min(row)) for row in adjusted]
    plan = [[mass if j == t else 0 for j in range(len(y))] for t, mass in zip(target, mu)]
    nu = [sum(col) for col in zip(*plan)]

    def half(points, dual):
        return [Q(a * a + b * b - z, 2) for (a, b), z in zip(points, dual)]

    margin = min(Q(c - f[i], 2) for i, row in enumerate(adjusted)
                 for j, c in enumerate(row) if j != target[i])
    return (
        _prefix("brenier", mu, nu, cost, (plan, f, g))
        + _field("x", _flat(x)) + _field("y", _flat(y))
        + _field("psi", half(x, f)) + _field("conjugate", half(y, g))
        + _field("map", target) + _field("margin", [margin])
    ).encode("ascii")


def _dense(n):
    # Add signed rectangles to the barycentre. Every row and column sum
    # survives, while the small distinct perturbations break matching ties.
    a = [[100000] * n for _ in range(n)]
    for i in range(n - 1):
        for j in range(n - 1):
            d = pow(3, n * i + j, 1009)
            a[i][j] += d
            a[i][-1] -= d
            a[-1][j] -= d
            a[-1][-1] += d
    return [[Q(x, n * 100000) for x in row] for row in a]


def _sinkhorn(n, delta, r):
    mu = [Q(1, n)] * n
    cost = [[0 if i == j else delta for j in range(n)] for i in range(n)]
    kernel = [[1 if i == j else r for j in range(n)] for i in range(n)]
    z = sum(kernel[0])
    plan = [[v / (n * z) for v in row] for row in kernel]
    return (
        _prefix("sinkhorn", mu, mu, cost)
        + _field("delta", [delta]) + _field("ratio", [r])
        + _field("gibbs", _flat(plan)) + _field("bias", [_cost(cost, plan)])
        + _field("factors", [n / z] * 3) + _field("divergence", [0])
    ).encode("ascii")


def examples():
    """Reconstruct every published file from exact inputs."""
    half = Q(1, 2)
    docs = {
        "general": general(
            [Q(1, 3), half, Q(1, 6)], [Q(k, 10) for k in (1, 2, 3, 4)],
            [[Q(-2, 3), 1, Q(1, 5), 2], [1, Q(3, 7), 2, Q(1, 4)],
             [Q(1, 9), 2, 3, Q(-1, 2)]]),
        "sparse": general([0, half, half], [half, 0, half],
                          [[-2, 4, 1], [0, -3, 0], [0, 2, 0]]),
        "brenier": _brenier(),
        "impossible": (_prefix("impossible", [half] * 2, [Q(1, 3), Q(2, 3)],
                               [[0, 1], [1, 0]]) + "count 0\n").encode("ascii"),
        "gap": (_prefix("gap", [half, Q(1, 4), Q(1, 4)], [half] * 2,
                        [[1, 1], [0, 4], [4, 0]])
                + "count 2\nmap 0 1 1\nbest 3/2\ngap 1\n").encode("ascii"),
        "sinkhorn2": _sinkhorn(2, 1, Q(1, 3)),
        "sinkhorn3": _sinkhorn(3, Q(3, 2), Q(1, 4)),
    }
    docs.update({k: _line(k) for k in ("line1", "line2", "concave")})
    docs.update({f"cycle{n}": _cycle(n) for n in (2, 3)})
    docs.update({f"birkhoff{n}": decomposition(_dense(n)) for n in range(3, 9)})
    return dict(sorted(docs.items()))
