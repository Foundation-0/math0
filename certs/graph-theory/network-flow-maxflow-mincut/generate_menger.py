"""Build path packings and separating sets by integral blocking flows."""

from collections import deque
from itertools import combinations, permutations
import json


def packing(n, arcs):
    """Use skew-symmetric net flow, cancelling antiparallel units."""
    cap = [[0] * n for _ in range(n)]
    adj = [[] for _ in range(n)]
    for i, j, c in arcs:
        if not cap[j][i]:
            adj[i].append(j)
            adj[j].append(i)
        cap[i][j] = c
    net = [[0] * n for _ in range(n)]

    def send(u, limit):
        if u == n - 1:
            return limit
        while at[u] < len(adj[u]):
            v = adj[u][at[u]]
            room = cap[u][v] - net[u][v]
            if room and level[v] == level[u] + 1:
                pushed = send(v, min(room, limit))
                if pushed:
                    net[u][v] += pushed
                    net[v][u] -= pushed
                    return pushed
            at[u] += 1
        return 0

    while True:
        level = [-1] * n
        level[0] = 0
        todo = deque([0])
        while todo:
            u = todo.popleft()
            for v in adj[u]:
                if level[v] < 0 and cap[u][v] > net[u][v]:
                    level[v] = level[u] + 1
                    todo.append(v)
        if level[-1] < 0:
            break
        at = [0] * n
        while send(0, n):
            pass

    paths = []
    for _ in range(sum(net[0])):
        pred = {0: None}
        todo = deque([0])
        while n - 1 not in pred:
            u = todo.popleft()
            for v in adj[u]:
                if net[u][v] > 0 and v not in pred:
                    pred[v] = u
                    todo.append(v)
        path = [n - 1]
        while path[-1]:
            v = path[-1]
            u = pred[v]
            net[u][v] -= 1
            net[v][u] += 1
            path.append(u)
        paths.append(path[::-1])
    return paths, [i for i, d in enumerate(level) if d >= 0]


def make(name, n, directed, edges):
    links = list(edges)
    if not directed:
        links += [(v, u) for u, v in edges]
    paths, side = packing(n, [(u, v, 1) for u, v in links])
    cut = [(u, v) for u, v in links if u in side and v not in side]
    row = dict(name=name, n=n, directed=directed, edges=edges,
               edge=dict(paths=paths, source=side, cut=cut), vertex=None)
    if (0, n - 1) not in links:
        # Internal vertex i has entry 2i-1 and exit 2i. A transport
        # arc costs more than the separator of all n-2 internal vertices.
        split = [(2*i - 1, 2*i, 1) for i in range(1, n - 1)]
        split += [(2*u if u != n - 1 else 2*n - 3,
                   2*v - 1 if v else 0, n) for u, v in links]
        routes, side = packing(2*n - 2, split)
        cut = [i for i in range(1, n - 1) if 2*i - 1 in side and 2*i not in side]
        paths = [[0] + [v // 2 for v in route[2:-1:2]] + [n - 1] for route in routes]
        row['vertex'] = dict(paths=paths, source=side, cut=cut)
    return row


def graphs():
    for n, directed in [(4, True), (5, False)]:
        choices = list((permutations if directed else combinations)(range(n), 2))
        for mask in range(1 << len(choices)):
            edges = [e for i, e in enumerate(choices) if mask & (1 << i)]
            yield ('D' if directed else 'U') + str(mask), n, directed, edges

    # A single internal articulation permits many edge-disjoint paths.
    for directed in (True, False):
        edges = [(u, v) for i in range(1, 8)
                 for u, v in [(0, i), (i, 8), (8, i+8), (i+8, 16)]]
        yield 'funnel-' + ('d' if directed else 'u'), 17, directed, edges
    yield 'reroute', 6, True, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (3, 5), (4, 5)]
    yield 'wide', 30, False, [e for i in range(1, 29) for e in [(0, i), (i, 29)]]
    yield 'dense', 18, True, [(u, v) for u in range(18) for v in range(18)
                              if u != v and (u, v) != (0, 17)]


if __name__ == '__main__':
    for graph in graphs():
        print(json.dumps(make(*graph), separators=(',', ':'), sort_keys=True))
