"""Exact symmetric sequences on tuples, Newton identities and normalized means."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, lcm, prod

DEGREE = 12


def direct(xs, degree):
    """Clear a common denominator before expanding subsets and multisets."""
    scale = lcm(*(x.denominator for x in xs))
    values = [int(x * scale) for x in xs]
    e, h, p = [], [], []
    for k in range(degree + 1):
        den = scale ** k
        e.append(Q(sum(prod(a) for a in combinations(values, k)), den))
        h.append(Q(sum(prod(a) for a in combinations_with_replacement(values, k)), den))
        p.append(Q(sum(x ** k for x in values), den))
    return e, h, p


def formal(xs, degree):
    """Use D(t) = product (1 - x*t), its reciprocal and logarithmic derivative."""
    d = [1] + [0] * degree
    for x in xs:
        for k in range(degree, 0, -1):
            d[k] -= x * d[k - 1]
    inv = [1]
    power = [len(xs)]
    for k in range(1, degree + 1):
        inv.append(-sum(d[j] * inv[k - j] for j in range(1, k + 1)))
        power.append(-sum(j * d[j] * inv[k - j] for j in range(1, k + 1)))
    return [(-1) ** k * c for k, c in enumerate(d)], inv, power


def identities(e, h, p, n):
    if not (len(e) == len(h) == len(p) and (e[0], h[0], p[0]) == (1, 1, n)):
        raise ValueError("incorrect constant term or length")
    for k in range(1, len(e)):
        if k > n and e[k] != 0:
            raise ValueError("elementary support")
        if k * e[k] != sum((-1) ** (i - 1) * e[k - i] * p[i] for i in range(1, k + 1)):
            raise ValueError(f"elementary Newton residual at {k}")
        if k * h[k] != sum(h[k - i] * p[i] for i in range(1, k + 1)):
            raise ValueError(f"homogeneous Newton residual at {k}")
        if sum((-1) ** i * e[i] * h[k - i] for i in range(k + 1)):
            raise ValueError(f"Wronski residual at {k}")


def means(xs, e):
    n = len(xs)
    s = [Q(e[k], comb(n, k)) for k in range(n + 1)]
    gaps = [s[k] ** 2 - s[k - 1] * s[k + 1] for k in range(1, n)]
    if any(g < 0 for g in gaps):
        raise ValueError("Newton gap")
    powers = []
    if n and min(xs) > 0:
        if min(s) <= 0:
            raise ValueError("positive means")
        powers = [s[k] ** (k + 1) - s[k + 1] ** k for k in range(1, n)]
        equal = min(xs) == max(xs)
        if any(g < 0 or (g == 0) != equal for g in gaps + powers):
            raise ValueError("strictness or equality of means")
    return gaps, powers


def examples(n):
    if not n:
        yield ()
        return
    yield (0,) * n
    yield (Q(3, 7),) * n
    yield tuple(range(1, n + 1))
    yield tuple(Q(j * j + 3, j + 2) for j in range(1, n + 1))
    yield tuple((-1) ** (j + 1) * (j + 1) for j in range(n))
    yield tuple(Q((j % 4) - 2, j + 1) for j in range(n))


def certificates():
    rows = []
    for n in range(9):
        for xs in examples(n):
            e, h, p = direct(xs, DEGREE)
            if (e, h, p) != formal(xs, DEGREE):
                raise ValueError(f"independent tuple oracles disagree for {xs}")
            identities(e, h, p, n)
            gaps, powers = means(xs, e)
            rows.append(dict(x=xs, e=e, h=h, p=p, newton_gaps=gaps, maclaurin_gaps=powers))
    return {"tuples": rows}


def mutations():
    x = (Q(1, 3), Q(4, 5), 1, 4)
    count = 0
    for j in range(3):
        for k in range(DEGREE + 1):
            seq = formal(x, DEGREE)
            seq[j][k] += Q(1, 17)
            try:
                identities(*seq, len(x))
            except ValueError:
                count += 1
            else:
                raise ValueError(f"undetected sequence fault {(j, k)}")
    for values, fake in [((1, 2), [1, 2, 5]), ((1, 2), [1, 2, 1]), ((1, 1), [1, 4, 3])]:
        try:
            means(values, fake)
        except ValueError:
            count += 1
        else:
            raise ValueError("undetected inequality fault")
    return count
