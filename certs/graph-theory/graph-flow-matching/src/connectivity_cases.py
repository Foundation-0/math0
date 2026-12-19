"""Build deterministic connectivity examples independently of the verifier."""

from collections import deque
from fractions import Fraction
from itertools import combinations

if __name__ == "__main__" and __package__ is None:
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import encode


def _flow(n, graph, capacities, s, t):
    """Edmonds–Karp with equal initial residual capacity in both directions."""
    residual = [[0] * n for _ in range(n)]
    for (u, v), c in zip(graph, capacities):
        residual[u][v] = residual[v][u] = c
    value = 0
    while True:
        pred = [-1] * n
        pred[s] = s
        todo = deque([s])
        while todo and pred[t] < 0:
            u = todo.popleft()
            for v, c in enumerate(residual[u]):
                if c > 0 and pred[v] < 0:
                    pred[v] = u
                    todo.append(v)
        if pred[t] < 0:
            side = {i for i in range(n) if pred[i] >= 0}
            signed = [c - residual[u][v] for (u, v), c in zip(graph, capacities)]
            return value, side, signed
        path = []
        v = t
        while v != s:
            path.append((pred[v], v))
            v = pred[v]
        delta = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= delta
            residual[v][u] += delta
        value += delta


def _gomory_hu(n, graph, capacities):
    """Split the parent tree using minimum cuts, then solve every pair afresh."""
    parent = [0] * n
    for s in range(1, n):
        t = parent[s]
        _, side, _ = _flow(n, graph, capacities, s, t)
        # Reattach whole branches, including previously processed neighbors.
        for v in range(1, n):
            if v != s and parent[v] == t and v in side:
                parent[v] = s
        if parent[t] in side:
            parent[s], parent[t] = parent[t], s

    tree = [[v, parent[v]] for v in range(1, n)]
    weights, flows = [], []
    for s, t in tree:
        value, _, flow = _flow(n, graph, capacities, s, t)
        weights.append(encode(value))
        flows.append([encode(x) for x in flow])
    values = [encode(_flow(n, graph, capacities, s, t)[0])
              for s, t in combinations(range(n), 2)]
    return dict(kind="gomory_hu", n=n, edges=[list(e) for e in graph],
                capacities=[encode(c) for c in capacities], tree=tree,
                weights=weights, flows=flows, values=values)


def _trees():
    yield _gomory_hu(1, [], [])
    yield _gomory_hu(2, [(1, 0)], [Fraction(4, 7)])
    yield _gomory_hu(6, [(0, 2), (1, 2), (1, 3), (3, 4)], [1, 3, 0, 7])
    yield _gomory_hu(4, [(0, 1), (0, 2), (1, 2), (3, 1), (3, 2)],
                     [10**16, 1, 2, 10**16, 4])
    for n in (4, 7):
        graph = list(combinations(range(n), 2))
        yield _gomory_hu(n, graph, [1] * len(graph))
    for n in (5, 8, 11, 16):
        graph = [(u, v) for u, v in combinations(range(n), 2)
                 if u + 1 == v or (u * 7 + v * 3 + n) % 5 < 2]
        capacities = [Fraction((u + 5 * v) % 13 + 1, 2 + (u + v) % 7)
                      for u, v in graph]
        yield _gomory_hu(n, graph, capacities)


def _paths():
    # With no path, the empty separator is optimal in both modes.
    for mode in ("menger_edge", "menger_vertex"):
        yield dict(kind=mode, n=5, edges=[[0, 1], [1, 2], [3, 4]],
                   s=2, t=3, paths=[], separator=[])
    yield dict(kind="menger_edge", n=3, edges=[[0, 1], [1, 2], [0, 2]],
               s=2, t=0, paths=[[2, 0], [2, 1, 0]], separator=[[0, 2], [0, 1]])

    for k in (2, 3, 5, 8):
        # Each layer is a clique. A matching joins successive layers.
        t = 3 * k + 1
        paths = [[0, i, i + k, i + 2 * k, t] for i in range(1, k + 1)]
        graph = [[u, v] for path in paths for u, v in zip(path, path[1:])]
        for start in (1, 1 + k, 1 + 2 * k):
            graph.extend([u, v] for u, v in combinations(range(start, start + k), 2))
        yield dict(kind="menger_edge", n=t + 1, edges=graph, s=0, t=t, paths=paths,
                   separator=[[i, i + k] for i in range(1, k + 1)])
        yield dict(kind="menger_vertex", n=t + 1, edges=graph, s=0, t=t, paths=paths,
                   separator=list(range(k + 1, 2 * k + 1)))

        # A single shared hub makes the two connectivities differ.
        hub, t = k + 1, 2 * k + 2
        paths = [[0, i, hub, i + hub, t] for i in range(1, k + 1)]
        graph = [[u, v] for path in paths for u, v in zip(path, path[1:])]
        yield dict(kind="menger_edge", n=t + 1, edges=graph, s=0, t=t, paths=paths,
                   separator=[[hub, i] for i in range(1, k + 1)])
        yield dict(kind="menger_vertex", n=t + 1, edges=graph, s=0, t=t,
                   paths=paths[:1], separator=[hub])


def records():
    yield from _paths()
    yield from _trees()
