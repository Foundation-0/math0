"""Finite undirected loopless multigraphs. Each pair denotes one edge."""

from collections import Counter
from itertools import combinations, product


class Graph:
    def __init__(self, name, n, edges):
        if type(n) is not int or n < 1:
            raise ValueError("expected a non-empty vertex set")
        self.name, self.n = name, n
        self.vertices = range(n)
        neighbours = [Counter() for _ in self.vertices]
        self.edges = tuple(tuple(e) for e in edges)
        for u, v in self.edges:
            if (type(u) is not int or type(v) is not int
                    or u not in self.vertices or v not in self.vertices or u == v):
                raise ValueError("invalid edge")
            neighbours[u][v] += 1
            neighbours[v][u] += 1
        seen = {0}
        stack = [0]
        while stack:
            for v in neighbours[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            raise ValueError("disconnected graph")
        self.adj = [tuple(row.items()) for row in neighbours]
        self.degree = [sum(row.values()) for row in neighbours]
        self.g = len(self.edges) - n + 1
        self.K = [d - 2 for d in self.degree]
        self.L = [[self.degree[i] if i == j else -neighbours[i][j]
                   for j in self.vertices] for i in self.vertices]

    def record(self):
        return dict(name=self.name, n=self.n, edges=list(map(list, self.edges)),
                    genus=self.g, canonical=self.K, laplacian=self.L)


def ring(n, offset=0, step=1):
    return [(offset + i, offset + (i + step) % n) for i in range(n)]


def catalogue():
    graphs = [
        Graph("point", 1, []),
        Graph("path", 6, [(i, i+1) for i in range(5)]),
        Graph("star", 6, [(0, i) for i in range(1, 6)]),
        Graph("fork", 7, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)]),
        *(Graph(f"C{n}", n, ring(n)) for n in range(3, 9)),
        Graph("double", 2, [(0, 1)] * 2),
        Graph("theta", 2, [(0, 1)] * 3),
        Graph("theta113", 4, [(0, 1)] * 2 + [(0, 2), (2, 3), (3, 1)]),
        Graph("theta223", 6, [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 1)]),
        Graph("K4", 4, combinations(range(4), 2)),
        Graph("K3,3", 6, product(range(3), range(3, 6))),
        Graph("prism", 6, ring(3) + ring(3, 3) + [(i, i+3) for i in range(3)]),
        Graph("Petersen", 10, ring(5) + ring(5, 5, 2) + [(i, i+5) for i in range(5)]),
    ]
    return {graph.name: graph for graph in graphs}
