"""Exact Max-Cut and Lovász theta witnesses on small regular graphs."""

import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import total_ordering
from itertools import combinations
from pathlib import Path

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.exact import ExactExtension, check, decode, encode, ldl, square, verify_ldl


# Monic minimal polynomials, constant coefficient first, with isolating intervals.
# The basis generator is sqrt(5) on C5 and the least adjacency eigenvalue on C7,C9.
_FIELDS = {
    "c5": ((-5, 0, 1), 2, 3),
    "c7": ((-1, -2, 1, 1), -2, Fraction(-3, 2)),
    "c9": ((1, -3, 0, 1), -2, Fraction(-3, 2)),
}


def _element(field, coefficients):
    """Keep the rational subfield in Fraction, including every exact zero."""
    c = tuple(map(Fraction, coefficients))
    check(len(c) == len(_FIELDS[field][0]) - 1, "wrong field degree")
    return _Algebraic(field, c) if any(c[1:]) else c[0]


def _at(coefficients, x):
    result = 0
    for c in reversed(coefficients):
        result = x * result + c
    return result


@total_ordering
@dataclass(frozen=True, slots=True, eq=False)
class _Algebraic(ExactExtension):
    """A nonrational element of one of the three specified real embeddings."""

    field: str
    c: tuple

    def __eq__(self, other):
        return isinstance(other, _Algebraic) and self.field == other.field and self.c == other.c

    def __lt__(self, other):
        difference = self - other
        if isinstance(difference, Fraction):
            return difference < 0
        # Interval Horner evaluation. Irreducibility guarantees that a nonzero
        # reduced polynomial cannot vanish at the root, so bisection terminates.
        p, a, b = _FIELDS[self.field]
        a, b = Fraction(a), Fraction(b)
        while True:
            lo = hi = 0
            for c in reversed(difference.c):
                ends = (lo * a, lo * b, hi * a, hi * b)
                lo, hi = min(ends) + c, max(ends) + c
            if lo > 0 or hi < 0:
                return hi < 0
            mid = (a + b) / 2
            if _at(p, mid) < 0:
                a = mid
            else:
                b = mid

    def __neg__(self):
        return _element(self.field, (-x for x in self.c))

    def __add__(self, other):
        if isinstance(other, _Algebraic):
            check(self.field == other.field, "mixed fields")
            return _element(self.field, (x + y for x, y in zip(self.c, other.c)))
        if type(other) not in (int, Fraction):
            return NotImplemented
        return _element(self.field, (self.c[0] + other, *self.c[1:]))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if type(other) in (int, Fraction):
            return _element(self.field, (x * other for x in self.c))
        if not isinstance(other, _Algebraic):
            return NotImplemented
        check(self.field == other.field, "mixed fields")
        p, _, _ = _FIELDS[self.field]
        n = len(self.c)
        c = [0] * (2 * n - 1)
        for i, x in enumerate(self.c):
            for j, y in enumerate(other.c):
                c[i + j] += x * y
        for k in range(n - 2, -1, -1):
            lead = c.pop()
            for j in range(n):
                c[k + j] -= lead * p[j]
        return _element(self.field, c)

    __rmul__ = __mul__

    def __rtruediv__(self, numerator):
        # Invert the multiplication map in the power basis over Q.
        p, _, _ = _FIELDS[self.field]
        n = len(self.c)
        columns = [self.c]
        for _ in range(1, n):
            previous = columns[-1]
            columns.append(tuple(x - previous[-1] * m
                                 for x, m in zip((0, *previous[:-1]), p)))
        rows = [[*row, Fraction(int(i == 0))] for i, row in enumerate(zip(*columns))]
        for i in range(n):
            j = next(j for j in range(i, n) if rows[j][i])
            rows[i], rows[j] = rows[j], rows[i]
            rows[i] = [x / rows[i][i] for x in rows[i]]
            for j in range(n):
                if j != i:
                    rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
        return numerator * _element(self.field, (row[-1] for row in rows))

    def __truediv__(self, other):
        if isinstance(other, _Algebraic):
            return other.__rtruediv__(self)
        if type(other) not in (int, Fraction):
            return NotImplemented
        return _element(self.field, (x / other for x in self.c))


def _pack(x):
    if isinstance(x, list):
        return [_pack(t) for t in x]
    if isinstance(x, _Algebraic):
        return [encode(t) for t in x.c]
    return encode(x)


def _read(name, value):
    if type(value) is str:
        return decode(value)
    check(name in _FIELDS and type(value) is list and
          len(value) == len(_FIELDS[name][0]) - 1, "bad field coordinates")
    x = _element(name, map(decode, value))
    check(isinstance(x, _Algebraic), "use a scalar for rationals")
    return x


_GW = ("c3", "c5", "k4", "k33", "petersen", "c7", "c9")
_THETA = ("c5", "petersen", "c7", "c9")
IDS = tuple("gw-" + g for g in _GW) + tuple("theta-" + g for g in _THETA)


def _matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def _adjacency(name):
    if name in ("c3", "c5", "c7", "c9"):
        n = int(name[1:])
        return _matrix(n, lambda i, j: int(abs(i - j) in (1, n - 1)))
    if name == "k4":
        return _matrix(4, lambda i, j: int(i != j))
    if name == "k33":
        return _matrix(6, lambda i, j: int((i < 3) != (j < 3)))
    check(name == "petersen", "unknown graph")
    pairs = list(map(set, combinations(range(5), 2)))
    return _matrix(10, lambda i, j: int(pairs[i].isdisjoint(pairs[j])))


def _edges(a):
    return [(i, j) for i, j in combinations(range(len(a)), 2) if a[i][j]]


def _correlation(name, a):
    """Return the least adjacency eigenvalue and a unit-diagonal Gram matrix."""
    n = len(a)
    if name in ("c3", "k4"):
        return -1, _matrix(n, lambda i, j: 1 if i == j else Fraction(-1, n - 1))
    if name == "k33":
        return -3, _matrix(n, lambda i, j: 1 - 2 * a[i][j])
    if name == "petersen":
        return -2, _matrix(n, lambda i, j: 1 if i == j else Fraction(1 - 5 * a[i][j], 6))
    t = -(1 + _element("c5", (0, 1))) / 2 if name == "c5" else _element(name, (0, 1, 0))
    twice_cos = [2, t]
    while len(twice_cos) < n:
        twice_cos.append(t * twice_cos[-1] - twice_cos[-2])
    return t, _matrix(n, lambda i, j: twice_cos[abs(i - j)] * Fraction(1, 2))


def _factor(a):
    lower, d = ldl(a)
    return {"L": _pack(lower), "d": _pack(d)}


def _slack(a, gw, value, y):
    n = len(a)
    if gw:
        return _matrix(n, lambda i, j: y[i] - Fraction(sum(a[i]), 4) if i == j
                       else Fraction(a[i][j], 4))
    return _matrix(n, lambda i, j: (value if i == j else y * a[i][j]) - 1)


def _example(key):
    problem, name = key.split("-")
    a = _adjacency(name)
    n = len(a)
    t, r = _correlation(name, a)
    gw = problem == "gw"
    record = {"id": key, "kind": "graph"}
    if gw:
        x = r
        y = [(sum(row) - t) * Fraction(1, 4) for row in a]
        value = sum(y)
        edges = _edges(a)
        best, mask = max((sum(((m >> i) ^ (m >> j)) & 1 for i, j in edges), m)
                         for m in range(1 << n))
        record.update(cut=[i for i in range(n) if mask & (1 << i)], max_cut=best)
    else:
        degree = sum(a[0])
        y = Fraction(n) / (degree - t)
        value = -t * y
        x = _matrix(n, lambda i, j: (degree * r[i][j] - t) * y / (n * n))
        if name == "petersen":
            stable, color = list(range(4)), [0, 1, 2, 3, 4, 3, 1, 0, 2, 4]
        else:
            stable, color = list(range(0, n - 1, 2)), [i // 2 for i in range(n)]
        record.update(stable=stable, alpha=len(stable), color=color, chi=len(set(color)))
    s = _slack(a, gw, value, y)
    record.update(x=_pack(x), y=_pack(y), value=_pack(value), x_ldl=_factor(x), s_ldl=_factor(s))
    return record


def examples():
    return [_example(key) for key in IDS]


def _vertices(items, n):
    check(type(items) is list and 0 < len(items) <= n and
          all(type(i) is int and 0 <= i < n for i in items), "bad vertex labels")
    return items


def _verify_cut(record, a, value):
    n = len(a)
    cut = _vertices(record["cut"], n)
    check(sorted(set(cut)) == cut, "cut must have distinct ordered vertices")
    edges = _edges(a)
    optimum = record["max_cut"]
    check(type(optimum) is int and optimum == sum((i in cut) != (j in cut) for i, j in edges),
          "wrong cut size")
    # Complementary cuts agree, so fix vertex zero outside the subset.
    for k in range(1, n):
        for subset in combinations(range(1, n), k):
            check(sum((i in subset) != (j in subset) for i, j in edges) <= optimum,
                  "larger cut exists")
    check(value >= optimum, "invalid Max-Cut bound")


def _verify_sandwich(record, a, value):
    n = len(a)
    stable = _vertices(record["stable"], n)
    alpha = record["alpha"]
    check(type(alpha) is int and alpha == len(stable) and sorted(set(stable)) == stable,
          "bad independent set size")
    check(all(not a[i][j] for i, j in combinations(stable, 2)), "set contains an edge")
    for subset in combinations(range(n), alpha + 1):
        check(any(a[i][j] for i, j in combinations(subset, 2)), "larger independent set exists")
    colors = _vertices(record["color"], n)
    chi = record["chi"]
    check(type(chi) is int and 1 <= chi <= n and len(colors) == n and
          set(colors) == set(range(chi)), "bad color labels")
    check(all(a[i][j] or colors[i] != colors[j] for i, j in combinations(range(n), 2)),
          "color conflict in complement")
    # Each color class is a clique in G. With no triangles its size is at most two.
    check(all(not (a[i][j] and a[j][k] and a[i][k])
              for i, j, k in combinations(range(n), 3)), "triangle found")
    check(chi == (n + 1) // 2 and alpha <= value <= chi, "invalid sandwich bounds")


def verify(record):
    """Check the claimed optimum without constructing an expected witness."""
    check(type(record) is dict and record.get("id") in IDS and record.get("kind") == "graph",
          "unknown graph certificate")
    problem, name = record["id"].split("-")
    gw = problem == "gw"
    extra = {"cut", "max_cut"} if gw else {"stable", "alpha", "color", "chi"}
    check(set(record) == {"id", "kind", "x", "y", "value", "x_ldl", "s_ldl"} | extra,
          "unexpected graph fields")
    a = _adjacency(name)
    n = len(a)

    def vector(v):
        check(type(v) is list and len(v) == n, "bad vector")
        return [_read(name, t) for t in v]

    def matrix(m):
        square(m, n)
        return list(map(vector, m))

    value = _read(name, record["value"])
    x = matrix(record["x"])
    if gw:
        y = vector(record["y"])
        check(all(x[i][i] == 1 for i in range(n)), "Max-Cut diagonal")
        check(all(t == y[0] for t in y), "expected uniform eigenvalue bound")
        primal = sum((1 - x[i][j]) * Fraction(1, 2) for i, j in _edges(a))
        check(primal == value == sum(y), "Max-Cut objectives differ")
        _verify_cut(record, a, value)
    else:
        y = _read(name, record["y"])
        check(sum(x[i][i] for i in range(n)) == 1, "theta trace")
        check(all(x[i][j] == 0 for i, j in _edges(a)), "theta edge constraint")
        check(sum(map(sum, x)) == value, "theta objectives differ")
        _verify_sandwich(record, a, value)
    s = _slack(a, gw, value, y)
    for target, proof in ((x, record["x_ldl"]), (s, record["s_ldl"])):
        check(type(proof) is dict and set(proof) == {"L", "d"}, "bad factor fields")
        verify_ldl(target, matrix(proof["L"]), vector(proof["d"]))
    for row in x:
        for column in zip(*s):
            check(sum(u * v for u, v in zip(row, column)) == 0, "nonzero graph slack product")


if __name__ == "__main__":
    for witness in examples():
        verify(witness)
        print(witness["id"], witness["value"])
