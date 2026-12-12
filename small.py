"""Independent finite checks on all connected multigraphs of small order."""

from itertools import combinations, product

import checker
from checker import require
from graphs import Graph
import oracle


def connected(n, edges):
    # Every proper subset containing 0 must have a crossing edge.
    for bits in range(1, (1 << n)-1, 2):
        if not any(((bits >> u) ^ (bits >> v)) & 1 for u, v in edges):
            return False
    return True


def residue(graph, d):
    """Coordinates of adj(B) d modulo det(B) for orders at most three."""
    if graph.n == 1:
        return ()
    if graph.n == 2:
        return (d[1] % graph.L[1][1],)
    a, b = graph.L[1][1:]
    c, e = graph.L[2][1:]
    det = a*e - b*c
    return ((e*d[1] - b*d[2]) % det, (a*d[2] - c*d[1]) % det)


def tiny_ranks(graph, reducers):
    """Search the effective targets of each degree, without a burning test."""
    layers = [[] for _ in range(2*graph.n + 2)]
    for d in product(range(len(layers)), repeat=graph.n):
        if sum(d) < len(layers):
            layers[sum(d)].append(d)
    attainable = [{residue(graph, d) for d in layer} for layer in layers]

    def brute(d):
        for cost, removals in enumerate(layers):
            left = sum(d) - cost
            if left < 0:
                return cost - 1
            for removal in removals:
                diff = [x-y for x, y in zip(d, removal)]
                if residue(graph, diff) not in attainable[left]:
                    return cost - 1
        raise ArithmeticError("exhausted removal layers")

    checked = 0
    for d in product(range(-1, 3), repeat=graph.n):
        r = brute(d)
        for reducer in reducers:
            result = reducer.rank(list(d))
            require(checker.rank(graph, reducer.q, result) == r, "lattice rank mismatch")
            checked += 1
    return checked


def run():
    graphs = reductions = ranks = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for weights in product(range(3), repeat=len(pairs)):
            edges = [edge for edge, weight in zip(pairs, weights) for _ in range(weight)]
            if not connected(n, edges):
                continue
            graph = Graph("small", n, edges)
            graphs += 1
            checker.classes(graph, list(oracle.classes(graph)))
            reducers = [oracle.Reducer(graph, q) for q in graph.vertices]
            if n <= 3:
                ranks += tiny_ranks(graph, reducers)
            # Shift signed divisors by a principal divisor much larger than
            # the native range. Grounded scripts must differ by exactly f.
            for reducer in reducers:
                q = reducer.q
                f = [((-1)**v) * ((1 << 128) + v) for v in graph.vertices]
                f = [x-f[q] for x in f]
                for degree in (graph.g-1, graph.g):
                    d = [(v + q) % 3 - 1 for v in graph.vertices]
                    d[q] += degree - sum(d)
                    shifted = checker.fire(graph, d, f)
                    script, result, times = reducer.reduce(d)
                    require(reducer.reduce(shifted) == ([a-b for a, b in zip(script, f)], result, times),
                            "translate changed the reduced representative")
                    wins = checker.reduction(graph, q, d, dict(script=script, reduced=result, waves=times))
                    require(degree < graph.g or wins, "small threshold")
                    reductions += 2
    require(graphs == 647, "small graph coverage")
    return graphs, reductions, ranks
