"""Generate exact rooted-tree and Runge–Kutta certificates using Neumann series."""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from math import factorial, prod
from pathlib import Path


@dataclass(frozen=True)
class Q3:
    """a + d sqrt(3). All internal operations take two field elements."""

    a: F
    d: F = F(0)

    def __post_init__(self):
        if type(self.a) is not F or type(self.d) is not F:
            raise TypeError("expected rational coordinates")

    def __add__(self, y):
        return Q3(self.a + y.a, self.d + y.d)

    def __sub__(self, y):
        return Q3(self.a - y.a, self.d - y.d)

    def __mul__(self, y):
        return Q3(self.a * y.a + 3 * self.d * y.d, self.a * y.d + self.d * y.a)

    def rational(self):
        if self.d:
            raise ValueError("stability coefficient outside Q")
        return self.a

    def encode(self):
        return [str(self.a), str(self.d)] if self.d else str(self.a)


ZERO, ONE = Q3(F(0)), Q3(F(1))


def exact(x):
    if isinstance(x, Q3):
        return x
    if type(x) in (int, F):
        return Q3(F(x))
    raise TypeError("tableau entries must be int, Fraction or Q3")


def tableau(A, b, c=None):
    """Normalize a square tableau and enforce internal consistency."""
    s = len(b)
    if not s or len(A) != s or any(len(row) != s for row in A):
        raise ValueError("incompatible stage dimensions")
    matrix = [[exact(x) for x in row] for row in A]
    nodes = [sum(row, ZERO) for row in matrix]
    if c is not None and nodes != [exact(x) for x in c]:
        raise ValueError("c must equal A times the vector of ones")
    return matrix, [exact(x) for x in b], nodes


def dot(u, v):
    return sum((x * y for x, y in zip(u, v, strict=True)), ZERO)


def apply(A, v):
    return [dot(row, v) for row in A]


# Each tuple contains a multiset of children. Encode a leaf as ().
def code(t):
    return "(" + "".join(sorted(map(code, t))) + ")"


def order(t):
    return 1 + sum(map(order, t))


def density(t):
    return order(t) * prod(map(density, t))


def symmetry(t):
    permutations = prod(map(factorial, Counter(t).values()))
    return permutations * prod(map(symmetry, t))


def trees(limit):
    if type(limit) is not int or limit < 1:
        raise ValueError("expected a positive order")
    result = [()]
    for n in range(2, limit + 1):
        level = []
        for arity in range(1, n):
            # Each of the other children consumes at least one vertex.
            allowed = [t for t in result if order(t) <= n - arity]
            level.extend(t for t in combinations_with_replacement(allowed, arity)
                         if order(t) == n)
        result.extend(sorted(level, key=code))
    return result


def elementary_weights(A, b, c, through):
    """Return Phi(t) keyed by tree code. Rational entries give Fraction values."""
    A, b, _ = tableau(A, b, c)
    branches, weights = {}, {}
    for tree in trees(through):
        v = [prod((branches[child][i] for child in tree), start=ONE)
             for i in range(len(b))]
        branches[tree] = apply(A, v)
        value = dot(b, v)
        weights[code(tree)] = value if value.d else value.a
    return weights


def denominator(series, s, degree):
    """Solve [z^k] QR = 0 for s < k <= 2s with Q(0) = 1."""
    rows = [[series[k - j] for j in range(1, degree + 1)] + [-series[k]]
            for k in range(s + 1, 2 * s + 1)]
    rank = 0
    pivots = []
    for j in range(degree):
        pivot = next((i for i in range(rank, s) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = rows[rank][j]
        rows[rank] = [x / scale for x in rows[rank]]
        for i in range(s):
            if i != rank and rows[i][j]:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[rank])]
        pivots.append(j)
        rank += 1
    if any(row[-1] for row in rows[rank:]):
        return None
    q = [F(1)] + [F(0)] * degree
    for i, j in enumerate(pivots):
        q[j + 1] = rows[i][-1]
    return q


def trim(poly):
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def stability(A, b):
    """Recover the reduced rational function from 2s+1 Neumann coefficients.

    Both true degrees are at most s. Matching through degree 2s forces
    equality by cross multiplication. The least feasible denominator degree
    excludes a common factor.
    """
    s = len(b)
    series, v = [F(1)], [ONE] * s
    for _ in range(2 * s):
        series.append(dot(b, v).rational())
        v = apply(A, v)
    for degree in range(s + 1):
        q = denominator(series, s, degree)
        if q is not None:
            p = [sum(q[j] * series[k - j] for j in range(min(k, degree) + 1))
                 for k in range(s + 1)]
            return trim(p), trim(q)
    raise ArithmeticError("no rational reconstruction")


def boundary(p, q):
    # i^j (-i)^k = (-1)^(m+k) when j+k=2m.
    e = [F(0)] * max(len(p), len(q))
    for sign, poly in ((1, q), (-1, p)):
        for j, x in enumerate(poly):
            for k, y in enumerate(poly):
                if (j + k) % 2 == 0:
                    m = (j + k) // 2
                    e[m] += sign * (-1)**(m + k) * x * y
    return trim(e)


def method(name, p, matrix, weights):
    A, b, c = tableau(matrix, weights)
    phi = elementary_weights(A, b, c, p + 1)
    failures = {order(t) for t in trees(p + 1) if phi[code(t)] != F(1, density(t))}
    if failures != {p + 1}:
        raise ValueError(f"incorrect order for {name}")
    P, Q = stability(A, b)
    limit = None
    if len(P) <= len(Q):
        limit = str(P[-1] / Q[-1]) if len(P) == len(Q) else "0"
    M = [[b[i] * A[i][j] + b[j] * A[j][i] - b[i] * b[j]
          for j in range(len(b))] for i in range(len(b))]
    return dict(name=name, p=p,
                A=[[x.encode() for x in row] for row in A],
                b=[x.encode() for x in b], c=[x.encode() for x in c],
                phi={t: exact(w).encode() for t, w in phi.items()},
                P=list(map(str, P)), Q=list(map(str, Q)),
                M=[[x.encode() for x in row] for row in M],
                E=list(map(str, boundary(P, Q))), limit=limit)


def rational_method(name, p, rows, weights):
    """Trailing zeros of each A row may be omitted."""
    b = list(map(F, weights.split()))
    matrix = []
    for row in rows:
        values = list(map(F, row.split()))
        matrix.append(values + [F(0)] * (len(b) - len(values)))
    return method(name, p, matrix, b)


def methods():
    yield rational_method("forward_euler", 1, [""], "1")
    yield rational_method("explicit_midpoint", 2, ["", "1/2"], "0 1")
    yield rational_method("heun2", 2, ["", "1"], "1/2 1/2")
    yield rational_method("kutta3", 3, ["", "1/2", "-1 2"], "1/6 2/3 1/6")
    yield rational_method("heun3", 3, ["", "1/3", "0 2/3"], "1/4 0 3/4")
    yield rational_method("rk4", 4, ["", "1/2", "0 1/2", "0 0 1"], "1/6 1/3 1/3 1/6")
    yield rational_method("rk4_38", 4, ["", "1/3", "-1/3 1", "1 -1 1"], "1/8 3/8 3/8 1/8")

    # Dormand–Prince 5(4)7M. The last row also supplies the fifth-order update.
    dp = ["", "1/5", "3/40 9/40", "44/45 -56/15 32/9",
          "19372/6561 -25360/2187 64448/6561 -212/729",
          "9017/3168 -355/33 46732/5247 49/176 -5103/18656",
          "35/384 0 500/1113 125/192 -2187/6784 11/84"]
    yield rational_method("dopri5", 5, dp, dp[-1] + " 0")
    yield rational_method("dopri4", 4, dp,
                          "5179/57600 0 7571/16695 393/640 -92097/339200 187/2100 1/40")

    yield rational_method("backward_euler", 1, ["1"], "1")
    yield rational_method("implicit_midpoint", 2, ["1/2"], "1")
    yield rational_method("trapezoidal", 2, ["", "1/2 1/2"], "1/2 1/2")
    yield rational_method("radau_iia2", 3, ["5/12 -1/12", "3/4 1/4"], "3/4 1/4")
    yield rational_method("lobatto_iiia3", 4, ["", "5/24 1/3 -1/24", "1/6 2/3 1/6"],
                          "1/6 2/3 1/6")
    a, d = F(1, 4), F(1, 6)
    yield method("gauss2", 4, [[a, Q3(a, -d)], [Q3(a, d), a]], [F(1, 2)] * 2)


def jsonl(records):
    return "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                   for row in records).encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "data")
    parser.add_argument("--check", action="store_true", help="compare bytes without writing")
    args = parser.parse_args()
    tree_rows = [dict(tree=code(t), order=order(t), gamma=density(t), sigma=symmetry(t))
                 for t in trees(6)]
    method_rows = list(methods())
    if not args.check:
        args.output.mkdir(parents=True, exist_ok=True)
    for name, rows in (("trees", tree_rows), ("methods", method_rows)):
        path = args.output / f"{name}.jsonl"
        payload = jsonl(rows)
        if args.check:
            if not path.is_file() or path.read_bytes() != payload:
                raise SystemExit(f"missing or stale {path.name}")
        else:
            path.write_bytes(payload)
    print(f"certificates {'matched' if args.check else 'written'}"
          f" trees={len(tree_rows)} methods={len(method_rows)}")


if __name__ == "__main__":
    main()
