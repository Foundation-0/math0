"""Verify matching witnesses on finite undirected simple graphs."""

import sys
from pathlib import Path

if __name__ == "__main__" and __package__ is None:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import edges, fields, integer, rational, require, vertices


_EXTRA = {
    "hall": ("left", "matching"),
    "hall_obstruction": ("left", "subset", "neighbors"),
    "konig": ("left", "matching", "cover"),
    "tutte_berge": ("matching", "barrier", "odd", "even"),
    "fractional": ("matching", "barrier", "odd", "even", "weights", "prices"),
}


def _matching_size(raw, n, graph):
    chosen = edges(raw, n)
    available = set(graph)
    used = set()
    for a, b in chosen:
        require((a, b) in available or (b, a) in available, "matching uses a nonedge")
        require(a not in used and b not in used, "matching repeats a vertex")
        used.update((a, b))
    return len(chosen)


def _bipartite(record, n, graph):
    left = vertices(record["left"], n)
    require(all((u in left) != (v in left) for u, v in graph), "edge within a part")
    if record["kind"] == "hall_obstruction":
        subset = vertices(record["subset"], n)
        require(subset <= left, "Hall subset outside left part")
        neighbors = {v for u, v in graph if u in subset}
        neighbors.update(u for u, v in graph if v in subset)
        require(vertices(record["neighbors"], n) == neighbors, "incorrect neighborhood")
        require(len(neighbors) < len(subset), "no Hall deficiency")
        return

    size = _matching_size(record["matching"], n, graph)
    if record["kind"] == "hall":
        require(2 * size == n, "matching is not perfect")
    else:
        cover = vertices(record["cover"], n)
        require(all(u in cover or v in cover for u, v in graph), "uncovered edge")
        require(len(cover) == size, "matching and cover sizes differ")


def _components(n, graph, barrier):
    adj = [[] for _ in range(n)]
    for a, b in graph:
        adj[a].append(b)
        adj[b].append(a)
    unseen = set(range(n)) - barrier
    while unseen:
        stack = [unseen.pop()]
        component = []
        while stack:
            u = stack.pop()
            component.append(u)
            for v in adj[u]:
                if v in unseen:
                    unseen.remove(v)
                    stack.append(v)
        yield frozenset(component)


def _tutte_berge(record, n, graph, size):
    barrier = vertices(record["barrier"], n)
    groups = {"odd": set(), "even": set()}
    for component in _components(n, graph, barrier):
        groups["odd" if len(component) % 2 else "even"].add(component)
    for parity, expected in groups.items():
        claimed = record[parity]
        require(type(claimed) is list and len(claimed) == len(expected),
                f"wrong {parity} component count")
        require({frozenset(vertices(c, n)) for c in claimed} == expected,
                f"wrong {parity} components")
    require(2 * size == n + len(barrier) - len(groups["odd"]), "Tutte bound is loose")


def _fractional(record, n, graph):
    # Degree relaxation of maximum cardinality matching and its vertex-price dual.
    weights, prices = record["weights"], record["prices"]
    require(type(weights) is list and len(weights) == len(graph), "wrong weight count")
    require(type(prices) is list and len(prices) == n, "wrong price count")
    x = [rational(v) for v in weights]
    y = [rational(v) for v in prices]
    require(all(v >= 0 for v in x), "negative edge weight")
    require(all(v >= 0 for v in y), "negative vertex price")
    degree = [0] * n
    for (a, b), weight in zip(graph, x):
        degree[a] += weight
        degree[b] += weight
        require(y[a] + y[b] >= 1, "dual misses an edge")
    require(all(v <= 1 for v in degree), "fractional degree exceeds one")
    require(sum(x) == sum(y), "fractional duality gap")


def verify(record):
    """Check the graph, feasible witnesses and the exact optimality or obstruction claim."""
    require(type(record) is dict, "expected a matching record")
    kind = record.get("kind")
    require(type(kind) is str and kind in _EXTRA, "unknown matching kind")
    fields(record, "kind", "n", "edges", *_EXTRA[kind])
    n = integer(record["n"], 0, 200_000)
    graph = edges(record["edges"], n)
    if "left" in record:
        _bipartite(record, n, graph)
    else:
        size = _matching_size(record["matching"], n, graph)
        _tutte_berge(record, n, graph, size)
        if kind == "fractional":
            _fractional(record, n, graph)
