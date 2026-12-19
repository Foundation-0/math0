"""Exact clipping on the Paley graph's edge face."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd

N = 17
RES = {i * i % N for i in range(1, N)}


def adjacent(i, j):
    return (i - j) % N in RES


def clip(vertices, row, code):
    inside = []
    outside = []
    tight = []
    columns = {}
    for i, (point, mask) in enumerate(vertices):
        delta = sum(point[t] for t in row) - point[-1]
        if delta < 0:
            inside.append((point, mask, delta))
        elif delta > 0:
            outside.append((point, mask, delta))
        else:
            tight.append((point, mask | code))
        tags = mask
        while tags:
            flag = tags & -tags
            columns[flag] = columns.get(flag, 0) | (1 << i)
            tags -= flag
    result = tight + [(p, m) for p, m, _ in inside]
    size = len(vertices[0][0])
    for p, m, dp in outside:
        for q, n, dq in inside:
            common = m & n
            if common.bit_count() < size - 3:
                continue
            meet = -1
            todo = common
            while todo:
                flag = todo & -todo
                meet &= columns[flag]
                todo -= flag
                if meet.bit_count() == 2:
                    break
            if meet.bit_count() == 2:
                vec = [dp * b - dq * a for a, b in zip(p, q)]
                div = gcd(*vec)
                result.append((tuple(t // div for t in vec), common | code))
    return result


def face():
    labels = [0, 1] + [i for i in range(2, N) if not (adjacent(i, 0) and adjacent(i, 1))]
    # x1=1-x0. Introduce one bounded variable at a time.
    vertices = [((0, 1, 1), 1), ((1, 0, 1), 2)]
    code = 4
    for k in range(2, len(labels)):
        vertices = [
            (v[:-1] + (z, v[-1]), m | bit)
            for v, m in vertices
            for z, bit in ((0, code), (v[-1], code * 2))
        ]
        code *= 4
        nb = [i for i in range(k) if adjacent(labels[i], labels[k])]
        pairs = [(i, j) for i, j in combinations(nb, 2) if adjacent(labels[i], labels[j])]
        rows = pairs + [(i,) for i in nb if not any(i in t for t in pairs)]
        for row in rows:
            vertices = clip(vertices, row + (k,), code)
            code *= 2
    return sorted(
        tuple(vec[labels.index(i)] if i in labels else 0 for i in range(N)) + (vec[-1],)
        for vec, _ in vertices
    )


@cache
def bound(t):
    lo, hi = 0, 10000
    while hi - lo > 1:
        m = (lo + hi) // 2
        if Fraction(m, 10000) ** 7 >= t**9:
            hi = m
        else:
            lo = m
    return hi


def support(v):
    return tuple(i for i in range(N) if v[i])


def check_graph():
    # Enumerate induced paths starting with the oriented edge (0,1).
    # Every edge can be put there by translation and square multiplication.
    paths = [(0, 1)]
    sizes = []
    for length in range(3, 7):
        paths = [
            path + (v,)
            for path in paths
            for v in range(N)
            if v not in path
            and adjacent(path[-1], v)
            and adjacent(path[0], v) == (length == 6)
            and all(not adjacent(u, v) for u in path[1:-1])
        ]
        sizes.append(len(paths))
    common = [v for v in range(N) if adjacent(0, v) and adjacent(1, v)]
    if paths or not common or any(adjacent(i, j) for i, j in combinations(common, 2)):
        raise ArithmeticError("Paley parameters")
    return sizes


def powers(table):
    if not 9**9 < 17**7 or not 5**7 < 4**9:
        raise ArithmeticError("exponent order")
    groups = defaultdict(list)
    for v in table:
        s = support(v)
        if len(s) >= 9 and v[0] and v[1]:
            groups[s].append(v)
    rows = []
    for size in range(9, 15):
        count = upper = 0
        for s, points in groups.items():
            if len(s) != size:
                continue
            # Normalise a tight nonedge to (0,1). Reversing its order is
            # unnecessary since the face contains both orientations.
            choices = {((1,) * size, 3)}
            for i, j in combinations(s, 2):
                if adjacent(i, j):
                    continue
                inverse = pow(j - i, -1, N)
                order = [(u - i) * inverse % N for u in s]
                for y in groups.get(tuple(sorted(order)), ()):
                    choices.add((tuple(y[t] for t in order), y[-1]))
            for x in points:
                for nums, den in choices:
                    value = sum(
                        bound(Fraction(x[i] * a, x[-1] * den)) for i, a in zip(s, nums)
                    )
                    if value >= 10000:
                        raise ArithmeticError("power bound")
                    count += 1
                    upper = max(upper, value)
        rows.append([size, count, upper])
    return rows
