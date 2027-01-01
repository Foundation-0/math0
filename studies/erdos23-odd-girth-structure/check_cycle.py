#!/usr/bin/env python3
"""Exhaust finite instances of the edge charges and two tetrahedron examples."""

from collections import deque
from itertools import product


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def check_charges(m):
    # (i,0) is E_i, (i,1) is L_i. A late cell shifts one column left.
    def col(v):
        return (v[0]-v[1]) % m

    def edges(start):
        for i, a, b in product(range(m), range(2), range(2)):
            j = (i+1) % m
            if (i == 0 and a != start) or (j == 0 and b != start):
                continue
            if a > b and i not in (m-1, 0):
                continue
            yield (i, a), (j, b)

    def side(v, seam, flip=None):
        return ((col(v)-seam-1) % m + v[1] + (v == flip)) % 2

    count = 0
    for start in range(2):
        possible = list(edges(start))
        for i in range(m):
            # There is no cut claim at AB. PA and BC use different choices at 0.
            if i == m-1 or (i == m-2 and start != 1) or (i == 0 and start != 0):
                continue
            for a, b in possible:
                if side(a, i) == side(b, i):
                    require(col(a) == i and col(b) == (i+1) % m and a[1] == b[1],
                            ("seam", start, i, a, b))
                count += 1

        for i in range(2, m-3):
            for forward, row in product(range(2), repeat=2):
                j = i + forward
                if j <= 2 or j >= m-3:
                    continue
                flipped = ((j+row) % m, row)
                for a, b in possible:
                    if side(a, i, flipped) == side(b, i, flipped):
                        if flipped in (a, b):
                            charged = (col(a) == col(b) == j or
                                       (a[1] == b[1] == row and col(a) == i+2*forward-1))
                        else:
                            charged = col(a) == i and col(b) == i+1 and a[1] == b[1] == 1-row
                        require(charged, ("flip", start, i, flipped, a, b))
                    count += 1
    print("m =", m, count, "edge and cut checks")


def check_tetrahedron(m, short):
    long = m+2-2*short
    graph = [[] for _ in range(4)]
    paths = [(i, (i+1) % 4, short) for i in range(4)] + [(0, 2, long), (1, 3, long)]
    for u, v, length in paths:
        first = len(graph)
        graph.extend([] for _ in range(length-1))
        chain = [u, *range(first, len(graph)), v]
        for a, b in zip(chain, chain[1:]):
            graph[a].append(b)
            graph[b].append(a)
    odd = len(graph)+1
    for u in range(len(graph)):
        queue = deque([u])
        dist = {u: 0}
        while queue:
            v = queue.popleft()
            for z in graph[v]:
                if z not in dist:
                    dist[z] = dist[v]+1
                    queue.append(z)
                elif dist[v] == dist[z]:
                    odd = min(odd, 2*dist[v]+1)
    require(odd == m+2, "odd girth")

    # Fix the image of 0 by rotation and propagate along three short sides.
    # A path of length L admits exactly the residues -L,-L+2,...,L.
    steps = {n: {x % m for x in range(-n, n+1, 2)} for n in (short, long)}
    count = 0
    for x, y, z in product(steps[short], repeat=3):
        labels = (0, x, x+y, x+y+z)
        if all((labels[u]-labels[v]) % m in steps[n] for u, v, n in paths):
            count += 1
    require((count > 0) == (short == 2), "tetrahedron mapping")
    print("lengths", short, short, long, "odd girth", odd, "endpoint assignments", count)


if __name__ == "__main__":
    for size in (11, 13, 17, 189):
        check_charges(size)
        check_tetrahedron(size, 2)
        check_tetrahedron(size, 3)
