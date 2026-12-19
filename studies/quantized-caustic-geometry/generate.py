"""Emit the finite examples as canonical JSON on standard output."""

import json
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, floor


def cut(side, level, degree):
    # Volume below x + 2y + z = level, or its derivative for degree 2.
    return F(sum((-1) ** (i + j + k) * max(0, level - side * (i + 2*j + k)) ** degree
                 for i, j, k in product(range(2), repeat=3)), 2 * factorial(degree))


def support():
    values = [F(2*x - 3*y, 8) for x, y, _ in product((-1, 1), repeat=3)]
    norm_squared = F(1, 2)**2 + F(3, 4)**2
    return [str(min(values)), str(max(values)), str(max(values)**2 / norm_squared)]


def cells():
    rows = []
    for m in range(1, 9):
        offsets = Counter(x + 2*y - z - m for x, y, z in product(range(m + 1), repeat=3))
        closed = strict = dilated = 0
        section = F(0)
        for j, count in offsets.items():
            values = [2*j + a + 2*b - c for a, b, c in product((-1, 1), repeat=3)]
            if min(values) <= 0 <= max(values):
                closed += count
            if min(values) < 0 < max(values):
                strict += count
            if abs(j) <= m:
                dilated += count
            section += count * cut(1, 2 - j, 2)
        volume = cut(m, 3*m, 3) - cut(m, m, 3)
        rows.append([m, offsets[0], strict, closed, dilated, str(volume), str(section)])
    return rows


def fan():
    # For max(0, x, y), record all maximisers at the nearest box corners.
    result = []
    for x, y in [(-1, -2), (-1, -1)]:
        radius = min(-x, -y)
        ties = set()
        for dx, dy in product((-radius, radius), repeat=2):
            values = [0, x + dx, y + dy]
            winners = ''.join(str(i) for i, u in enumerate(values) if u == max(values))
            if len(winners) > 1:
                ties.add(winners)
        result.append([x, y, radius, sorted(ties)])
    return result


def walsh_sum(vector):
    a = list(vector)
    stride = 1
    while stride < len(a):
        for start in range(0, len(a), 2 * stride):
            for i in range(start, start + stride):
                j = i + stride
                a[i], a[j] = a[i] + a[j], a[i] - a[j]
        stride *= 2
    return sum(map(abs, a))


def rotations():
    rows = []
    for n in (2, 4, 8):
        for head, tail in [(1, 0), (1, 1), (2, 1), (2*n, 1)]:
            a = [head] + [tail] * (n - 1)
            total = sum(walsh_sum(s * v for s, v in zip(signs, a))
                        for signs in product((-1, 1), repeat=n))
            rows.append([n, head, tail, sum(a), walsh_sum(a), str(F(total, n * 2**n))])
    return rows


def characteristic(n, eps):
    # Expand det(u I - A) in ascending powers. A has a loop when n = 1.
    coeff = [F(0)] * (n + 1)
    for p in permutations(range(n)):
        inversions = sum(i > j for k, i in enumerate(p) for j in p[k+1:])
        poly = [F((-1) ** inversions)]
        for i, j in enumerate(p):
            entry = eps if (i, j) == (n-1, 0) else F(j == i + 1)
            poly = [u * (i == j) - entry * v for u, v in zip([0] + poly, poly + [0])]
        coeff = [x + y for x, y in zip(coeff, poly)]
    return list(map(str, coeff))


def roots():
    rows = []
    for n in range(1, 5):
        for bits, slope in [(12, 0), (13, 0), (13, 1)]:
            eps = F(1, 2**bits)
            low, high = 0, 65536
            while high - low > 1:
                mid = (low + high) // 2
                u = F(mid, 65536)
                if u**n < eps * (1 + slope*u):
                    low = mid
                else:
                    high = mid
            u = F(high, 65536)
            exact = u**n == eps * (1 + slope*u)
            # Keep open endpoints even at a dyadic root.
            rows.append([n, bits, slope, low, high + int(exact),
                         characteristic(n, eps) if not slope else None])
    return rows


def exp_interval(t):
    # Lagrange remainder, |t| <= 2 and exp(2) < 9.
    centre = sum(t**k / factorial(k) for k in range(21))
    error = 9 * abs(t)**21 / factorial(21)
    return centre - error, centre + error


def bin_index(lower, upper):
    if floor(1024 * lower) != floor(1024 * upper):
        raise ValueError("precision insufficient")
    return floor(1024 * lower)


def charts():
    h = F(1, 8)
    rational = []
    for name, f, derivative, middle in [
        ("cayley", lambda y: (1-y)/(1+y), lambda y: -2/(1+y)**2, F(7, 16)),
        ("square", lambda r: r*r, lambda r: 2*r, F(15, 32)),
    ]:
        for u in [F(1, 4), middle, F(1)]:
            error = max(abs(f(u + d) - f(u)) for d in (-h, h))
            rational.append([name, str(u), str(abs(derivative(u))), str(error/h)])
    exponential = []
    for t in [F(-1), F(-1, 32), F(0), F(1)]:
        a, b = exp_interval(t)
        c, d = exp_interval(t + h)
        exponential.append([str(t), bin_index(a, b), bin_index((c-b)/h, (d-a)/h)])
    return {"rational": rational, "exponential": exponential}


def nearest(x, step=F(1)):
    return step * floor(x/step + F(1, 2))


def rounding():
    y, step = F(1, 64), F(3, 8)

    def cayley(x):
        return (1-x)/(1+x)

    r = [[F(2, 5), F(2)], [F(0), F(1)]]

    def gram(a):
        columns = list(zip(*a))
        return [[sum(x*y for x, y in zip(u, v)) for v in columns] for u in columns]

    def rounded(matrix):
        return [[nearest(v) for v in row] for row in matrix]

    def determinant(matrix):
        (a, b), (c, d) = matrix
        return a*d - b*c

    scalar = F(7, 5)
    loss = abs(nearest(scalar)**2 - scalar**2) / abs(nearest(scalar**2) - scalar**2)
    return {"square_loss": str(loss),
            "cayley": [str(cayley(nearest(y, step))), str(nearest(cayley(y), step))],
            "gram_det": [str(determinant(gram(rounded(r)))), str(determinant(rounded(gram(r))))],
            "exp_direct": [str(nearest(x)) for x in exp_interval(F(-1))],
            "phase": [int(nearest(v) < F(1, 8) < v) for v in [F(1, 4), F(1, 16)]]}


if __name__ == "__main__":
    print(json.dumps({"support": support(), "cells": cells(), "fan": fan(), "walsh": rotations(),
                      "roots": roots(), "charts": charts(), "rounding": rounding()},
                     sort_keys=True, separators=(",", ":")))
