"""Finite graph witnesses and Lovász duals in the real field Q(sqrt(5))."""

from fractions import Fraction
from itertools import combinations
from typing import NamedTuple

KINDS = {"sandwich", "pentagon", "theta"}

# Each graph has a fixed vertex numbering, independent of the certificate.
# A zero first-part size denotes a cycle. The other graphs are complete bipartite.
_GRAPHS = {"c4": (4, 0), "c6": (6, 0), "k23": (5, 2), "k35": (8, 3), "c5": (5, 0)}


def _edge(i, j, order=5, split=0):
    if split:
        return (i < split) != (j < split)
    return abs(i - j) in (1, order - 1)


def _discrete(kind, name, values):
    if name not in _GRAPHS or (name == "c5") != (kind == "pentagon"):
        raise ValueError("unrecognized graph")
    size, split = _GRAPHS[name]
    if len(values) < 2 or any(x.denominator != 1 for x in values):
        raise ValueError("integer graph data required")
    order, alpha, *body = map(int, values)
    pentagon = name == "c5"
    if order != size or not 1 <= alpha <= order or len(body) != alpha + order + 5 * pentagon:
        raise ValueError("unexpected certificate dimensions")
    chosen = set(body[:alpha])
    colors = body[alpha:alpha + order]
    if len(chosen) != alpha or not chosen <= set(range(order)):
        raise ValueError("invalid vertex list")
    for i, j in combinations(range(order), 2):
        if _edge(i, j, order, split):
            if i in chosen and j in chosen:
                raise ValueError("adjacent chosen vertices")
        elif colors[i] == colors[j]:
            raise ValueError("color class is not a clique")
    if set(colors) != set(range(alpha + pentagon)):
        raise ValueError("wrong cover size")
    if pentagon:
        if alpha != 2:
            raise ValueError("unexpected pentagon independence number")
        # No triple is monochromatic in the edge/nonedge coloring of K5.
        for triple in combinations(range(order), 3):
            if len({_edge(i, j) for i, j in combinations(triple, 2)}) != 2:
                raise ValueError("pentagon upper bound failed")
        words = body[-5:]
        if any(x < 0 or x >= 25 for x in words):
            raise ValueError("invalid product vertex")
        for x, y in combinations(words, 2):
            if not any(i != j and not _edge(i, j)
                       for i, j in zip(divmod(x, 5), divmod(y, 5))):
                raise ValueError("two words are confusable")


class _Field(NamedTuple):
    a: Fraction
    b: Fraction

    def __add__(self, other):
        return _Field(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return _Field(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        a, b = self
        c, d = other
        return _Field(a * c + 5 * b * d, b * c + a * d)

    def __truediv__(self, other):
        c, d = other
        norm = c * c - 5 * d * d
        return self * _Field(c / norm, -d / norm)

    def negative(self):
        # Squaring preserves order only after resolving signs.
        a, b = self
        if b == 0:
            return a < 0
        if b > 0:
            return a < 0 and a * a > 5 * b * b
        return a <= 0 or a * a < 5 * b * b


_ZERO = _Field(Fraction(0), Fraction(0))
_ONE = _Field(Fraction(1), Fraction(0))
_FIVE = _Field(Fraction(5), Fraction(0))
_OUTER = _Field(Fraction(559017, 250000), Fraction(0))


def _theta(name, values):
    if name not in ("c5exact", "c5outer") or len(values) != 82:
        raise ValueError("bad dual record")
    t, *entries = [_Field(*values[k:k + 2]) for k in range(0, len(values), 2)]
    exact = name == "c5exact"
    if exact:
        if t.negative() or t * t != _FIVE:
            raise ValueError("expected the positive square root of five")
    elif t != _OUTER or any(x.b for x in entries) or (t * t - _FIVE).negative():
        raise ValueError("invalid rational outer bound")
    gram = [entries[i:i + 5] for i in range(0, 25, 5)]
    pivots = entries[25:30]
    if any(d.negative() for d in pivots):
        raise ValueError("negative LDL pivot")
    if sum(d != _ZERO for d in pivots) != (2 if exact else 4):
        raise ValueError("incorrect dual slack rank")
    below = iter(entries[30:])
    lower = [[next(below) if i > j else (_ONE if i == j else _ZERO)
              for j in range(5)] for i in range(5)]
    for i in range(5):
        for j in range(i):
            if pivots[j] == _ZERO and lower[i][j] != _ZERO:
                raise ValueError("nonzero multiplier for a zero pivot")
        for j in range(5):
            x = gram[i][j]
            if not _edge(i, j) and x != (_ONE if i == j else _ZERO):
                raise ValueError("invalid Gram entry")
            entry = sum((lower[i][k] * pivots[k] * lower[j][k] for k in range(5)), _ZERO)
            if t * x - _ONE != entry:
                raise ValueError("LDL residual")


def verify(kind, name, values):
    if kind == "theta":
        _theta(name, values)
    elif kind in KINDS:
        _discrete(kind, name, values)
    else:
        raise ValueError("unknown graph kind")


def _factor(t):
    """Produce the Gram matrix and an unpivoted factorization of tK-J."""
    w = (_FIVE - t) / (t + t)
    gram = [(_ONE if i == j else w if _edge(i, j) else _ZERO)
            for i in range(5) for j in range(5)]
    slack = [[t * gram[5 * i + j] - _ONE for j in range(5)] for i in range(5)]
    pivots, below = [], {}
    for k in range(5):
        d = slack[k][k]
        pivots.append(d)
        for i in range(k + 1, 5):
            f = _ZERO if d == _ZERO else slack[i][k] / d
            below[i, k] = f
            for j in range(k + 1, 5):
                slack[i][j] -= f * slack[k][j]
    fields = [t, *gram, *pivots, *(below[key] for key in sorted(below))]
    return [x for field in fields for x in field]


def records():
    for name, (n, split) in _GRAPHS.items():
        if name == "c5":
            words = [5 * i + (2 * i) % 5 for i in range(5)]
            yield ("pentagon", name, 5, 2, 0, 2, 0, 0, 1, 1, 2, *words)
        elif split:
            yield ("sandwich", name, n, n - split, *range(split, n),
                   *range(split), *range(n - split))
        else:
            yield ("sandwich", name, n, n // 2, *range(0, n, 2), *(i // 2 for i in range(n)))
    yield ("theta", "c5exact", *_factor(_Field(Fraction(0), Fraction(1))))
    yield ("theta", "c5outer", *_factor(_OUTER))
