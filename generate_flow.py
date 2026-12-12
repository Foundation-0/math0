"""Emit directed networks and exact integral flow certificates as JSON lines."""

from collections import deque
from itertools import permutations
import json


def networks():
    # Digits encode capacities in row-major order, omitting the diagonal.
    for size, radix, label in ((4, 2, "unit"), (3, 3, "ternary")):
        pairs = list(permutations(range(size), 2))
        for code in range(radix ** len(pairs)):
            edges = []
            digits = code
            for u, v in pairs:
                digits, cap = divmod(digits, radix)
                if cap:
                    edges.append((u, v, cap))
            yield f"{label}-{code}", size, edges, []

    yield "series_parallel", 7, [
        (0, 1, 7), (0, 2, 3), (1, 3, 5), (2, 3, 4),
        (3, 4, 2), (3, 5, 6), (4, 6, 3), (5, 6, 7),
    ], []
    yield "layered_blocking", 11, [
        (0, 1, 4), (0, 2, 3), (0, 3, 5),
        (1, 4, 2), (1, 5, 4), (2, 4, 5), (2, 5, 2), (3, 6, 5),
        (4, 10, 3), (5, 10, 3), (5, 7, 1), (7, 10, 1),
        (6, 8, 5), (8, 9, 5), (9, 10, 5),
    ], []
    yield "bridge", 8, [
        (0, 1, 8), (0, 2, 6), (1, 3, 7), (2, 3, 9), (3, 4, 3),
        (4, 5, 8), (4, 6, 6), (5, 7, 7), (6, 7, 9), (6, 2, 4),
    ], []
    yield "diamond", 4, [
        (0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 2, 1), (1, 3, 1),
    ], []
    yield "asymmetric_pushback", 6, [
        (0, 1, 3), (0, 2, 8), (1, 3, 5), (1, 4, 7),
        (2, 3, 6), (3, 5, 3), (4, 5, 9),
    ], []
    yield "parallel_antiparallel", 4, [
        (0, 1, 3), (0, 1, 5), (1, 0, 4), (1, 2, 8), (2, 1, 3),
        (2, 3, 8), (1, 3, 2), (0, 2, 3),
    ], []
    # Start with four independent cycles, including cycles through each terminal.
    yield "circulation", 10, [
        (0, 1, 5), (1, 9, 6), (0, 2, 4), (2, 9, 4),
        (1, 3, 6), (3, 4, 4), (4, 1, 5), (5, 6, 9), (6, 5, 7),
        (0, 7, 6), (7, 0, 8), (8, 9, 8), (9, 8, 7),
    ], [[3, [5, 6, 7]], [7, [8, 9]], [2, [10, 11]], [4, [12, 13]]]
    yield "pure_circulation", 5, [
        (0, 1, 12), (1, 2, 9), (2, 3, 8), (3, 0, 7),
    ], [[5, [1, 2, 3, 4]]]
    yield "rational_face", 5, [
        (0, 1, 1), (1, 2, 1), (1, 3, 1), (2, 4, 1), (3, 4, 1),
    ], []
    for large in (2**24, 100_000_000):
        yield f"binary32_{large}", 5, [
            (0, 1, large + 1), (1, 2, large), (1, 3, 1),
            (2, 4, large), (3, 4, 1),
        ], []
    high = 2**60
    yield "wide_integers", 4, [
        (0, 1, high + 7), (0, 2, high + 3), (1, 3, high + 1),
        (2, 3, high + 6), (1, 2, 2),
    ], []


def search(size, arcs):
    """Return a shortest path of arc labels, or the exhausted search region."""
    graph = [[] for _ in range(size)]
    for u, v, label in arcs:
        graph[u].append((v, label))
    parent = {0: None}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v, label in graph[u]:
            if v in parent:
                continue
            parent[v] = u, label
            if v == size - 1:
                path = []
                while v:
                    v, label = parent[v]
                    path.append(label)
                return path[::-1], None
            queue.append(v)
    return [], sorted(parent)


def optimize(name, size, edges, initial):
    # A signed one-based label identifies the original edge and orientation
    # even when several residual arcs have the same endpoints.
    current = [0] * len(edges)
    for amount, cycle in initial:
        for label in cycle:
            current[label - 1] += amount
    trace = []
    while True:
        residual = []
        slack = {}
        for label, ((u, v, cap), used) in enumerate(zip(edges, current), 1):
            if used < cap:
                residual.append((u, v, label))
                slack[label] = cap - used
            if used:
                residual.append((v, u, -label))
                slack[-label] = used
        path, side = search(size, residual)
        if not path:
            return current, trace, side
        if name == "diamond" and not trace:
            path = [1, 2, 3]  # Prescribe a bad first choice for Ford–Fulkerson.
        delta = min(slack[label] for label in path)
        trace.append([delta, path])
        for label in path:
            current[abs(label) - 1] += delta if label > 0 else -delta


def decompose(size, edges, flow, value):
    remaining = flow.copy()
    paths = []
    while value:
        arcs = ((u, v, i) for i, (u, v, _) in enumerate(edges, 1) if remaining[i - 1])
        path, _ = search(size, arcs)
        if not path:
            raise RuntimeError("positive flow without a source-to-sink path")
        # A circulation may itself pass through both terminals.
        amount = min(value, min(remaining[i - 1] for i in path))
        paths.append([amount, path])
        value -= amount
        for i in path:
            remaining[i - 1] -= amount

    cycles = []
    while any(remaining):
        successor = {u: (i, v) for i, (u, v, _) in enumerate(edges, 1) if remaining[i - 1]}
        vertex = next(iter(successor))
        visited, walk = {}, []
        while vertex not in visited:
            visited[vertex] = len(walk)
            i, vertex = successor[vertex]
            walk.append(i)
        cycle = walk[visited[vertex]:]
        amount = min(remaining[i - 1] for i in cycle)
        cycles.append([amount, cycle])
        for i in cycle:
            remaining[i - 1] -= amount
    return paths, cycles


def certificate(name, size, edges, initial):
    flow, steps, side = optimize(name, size, edges, initial)
    value = sum(delta for delta, _ in steps)
    paths, cycles = decompose(size, edges, flow, value)
    row = dict(name=name, n=size, edges=edges, flow=flow, value=value, S=side,
               initial=initial, steps=steps, paths=paths, cycles=cycles)
    if name == "rational_face":
        # Split the unit equally between the two branches.
        row["fractional"] = [[1, 1], [1, 2], [1, 2], [1, 2], [1, 2]]
    return row


if __name__ == "__main__":
    for case in networks():
        print(json.dumps(certificate(*case), separators=(",", ":")))
