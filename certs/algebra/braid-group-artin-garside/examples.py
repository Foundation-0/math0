"""Concrete inputs. Signed letters denote generators and their inverses."""

from itertools import combinations
from typing import NamedTuple


def inverse(w):
    return tuple(-g for g in reversed(w))


def commutator(a, b):
    return inverse(a) + inverse(b) + a + b


def delta(n):
    return tuple(g for end in range(n, 1, -1) for g in range(1, end))


def pure(i, j):
    tail = tuple(range(j - 1, i, -1))
    return tail + (i, i) + inverse(tail)


class Pair(NamedTuple):
    n: int
    kind: str
    left: tuple
    right: tuple
    equal: bool = True


def pairs():
    yield Pair(2, "abelian", (1,) * 5 + (-1,) * 3, (-1,) * 3 + (1,) * 5)
    for n in range(2, 7):
        generators = range(1, n)
        for i in generators:
            for letter in (i, -i):
                yield Pair(n, "inverse", (letter, -letter), ())
                yield Pair(n, "generator", (letter,), (), False)
            for m in (1, 2, 3, 5, 8, 13):
                yield Pair(n, "even_power", (i,) * (2 * m), (), False)
        if n == 2:
            continue
        half = delta(n)
        full = half * 2
        other = tuple(g for start in generators for g in range(start, 0, -1))
        yield Pair(n, "half", half, other)
        yield Pair(n, "full", full, tuple(generators) * n)
        decomposition = sum((pure(i, j) for j in range(2, n + 1)
                             for i in range(1, j)), ())
        yield Pair(n, "pure_factorization", full, decomposition)
        for i in generators:
            yield Pair(n, "flip", half + (i,), (n - i,) + half)
            yield Pair(n, "central", full + (i,), (i,) + full)
        for i, j in combinations(generators, 2):
            if j == i + 1:
                yield Pair(n, "adjacent", (i, j, i), (j, i, j))
                yield Pair(n, "commutator", commutator((i,), (j,)), (), False)
            else:
                yield Pair(n, "far", (i, j), (j, i))
        strands = range(1, n + 1)
        for i, j in combinations(strands, 2):
            # Transport the other endpoint using the inverse crossings.
            tail = tuple(-k for k in range(i, j - 1))
            alternative = tail + (j - 1, j - 1) + inverse(tail)
            yield Pair(n, "pure", pure(i, j), alternative)
        for i, j, k in combinations(strands, 3):
            a, b, c = pure(i, j), pure(i, k), pure(j, k)
            yield Pair(n, "pure_triple", a + b + c, b + c + a)
            yield Pair(n, "pure_triple", a + b + c, c + a + b)
            yield Pair(n, "pure_distinct", a, b, False)
        for i, j, k, l in combinations(strands, 4):
            for a, b in ((pure(i, j), pure(k, l)), (pure(i, l), pure(j, k))):
                yield Pair(n, "pure_commute", a + b, b + a)


def knots():
    yield "trefoil", 2, (1,) * 3, {-1: 1, 0: -1, 1: 1}
    yield "figure_eight", 3, (1, -2) * 2, {-1: -1, 0: 3, 1: -1}
    yield "T(2,5)", 2, (1,) * 5, {-2: 1, -1: -1, 0: 1, 1: -1, 2: 1}
    yield "T(2,7)", 2, (1,) * 7, {-3: 1, -2: -1, -1: 1, 0: -1, 1: 1, 2: -1, 3: 1}


def kernels():
    # Bigelow, Geometry & Topology 3 (1999), pp. 403-404.
    p = (-3, 2, 1, 1, 2, 4, 4, 4, 3, 2)
    q = (-4, 3, 2, -1, -1, 2, 1, 1, 2, 2, 1, 4, 4, 4, 4, 4)
    a = inverse(p) + (4,) + p
    b = inverse(q) + (4, 3, 2, 1, 1, 2, 3, 4) + q
    yield "bigelow_5", 5, a, b

    # Derived B5 pair. Both are literally conjugates of the third generator.
    h = (-4, -3) + p
    k = h + b
    yield "derived_5", 5, inverse(h) + (3,) + h, inverse(k) + (3,) + k

    r = (4, -5, -2, 1)
    s = (-4, 5, 5, 2, -1, -1)
    yield "bigelow_6", 6, inverse(r) + (3,) + r, inverse(s) + (3,) + s
