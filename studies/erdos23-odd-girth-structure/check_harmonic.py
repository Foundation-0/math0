#!/usr/bin/env python3
"""Exact interpolation checks and independent tests of the harmonic cover."""

from heapq import heappop, heappush
from itertools import combinations
from math import lcm


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def quadratics():
    expected = {
        3: (52736, 7171, 2140, 1775), 4: (13136, 2032, 8880, 1496),
        5: (47216, 7687, 1826, 1655), 6: (4304, 2512, 6736, 1664),
        8: (720, 2736, 5904, 1800), 10: (2384, 2704, 4464, 1904),
    }
    require(22**2 < 6*9**2, "sqrt(6) lower bound")
    for t in range(3, 13):
        j = (t-1)//2
        if t not in expected:
            require(6*j*j > t*t, "layer contribution")
            continue
        c = 2*j-5 + 4*(t-2*j-1)
        r, d = 6*j-t, 9*t-22*j
        require(0 < d < 18 and 0 < r <= 11+c, "linear ranges")

        def p(s):
            return 324*(s-r)**2 - d*s*(18*(s-c)-d)

        def q(s):
            return 324*(s-r)**2 - d*s*(18*(s-c-t)+d)

        def coefficients(f, b):
            # Constant, linear and quadratic coefficients in the shifted variable.
            first, second = f(b+1)-f(b), f(b+2)-f(b+1)
            a = 324-18*d
            require(second-first == 2*a and a > 0, "leading coefficient")
            return f(b), first-a

        row = coefficients(p, 20) + coefficients(q, 11+c)
        require(row == expected[t] and min(row) > 0, ("table", t, row))
        print(t, j, c, r, d, *row)


def shortest_odd(graph, lengths):
    # A shortest path between the two copies in the bipartite double cover.
    best = None
    for i in range(len(graph)):
        heap = [(0, i, 0)]
        seen = set()
        while heap:
            dist, v, bit = heappop(heap)
            if best is not None and dist >= best:
                break
            if (v, bit) in seen:
                continue
            if v == i and bit:
                best = dist
                break
            seen.add((v, bit))
            for u in graph[v]:
                heappush(heap, (dist+lengths[u]+lengths[v], u, 1-bit))
    return best


def verify(n, edges, girth=None):
    graph = [[] for _ in range(n)]
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    twice = shortest_odd(graph, [1]*n)
    if twice is None:
        return False
    g = twice//2
    require(girth is None or g == girth, "unexpected odd girth")
    if g < 5:
        return False
    for w in ([1]*n, [i*i % 13+1 for i in range(n)]):
        total = sum(w)
        deg = [sum(w[u] for u in nbr) for nbr in graph]
        scale = lcm(*(d for d in deg if d))
        units = [total*scale//d if d else 0 for d in deg]
        price = sum(w[u]*w[v]*(units[u]+units[v]) for u, v in edges)
        require(price <= total**2*scale, "cover cost")
        require(shortest_odd(graph, units) >= g*g*scale, "uncovered odd cycle")
    return True


def finite_examples():
    pairs = list(combinations(range(6), 2))
    count = 0
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        count += verify(6, edges)
    print(count, "labelled nonbipartite triangle-free graphs on six vertices")
    for g in range(5, 32, 2):
        for size, contacts in ((g, []), (3*(g-2), [0, g-2, 2*(g-2)]),
                               (g+6, [0, 2, 4, 6, 8])):
            edges = [(i, (i+1) % size) for i in range(size)]
            edges.extend((u, size) for u in contacts)
            require(verify(size+bool(contacts), edges, g), "cycle or hub")
    print("42 cycles and hub examples, each under two weightings")


if __name__ == "__main__":
    quadratics()
    finite_examples()
