"""Cut and path certificates for simple undirected graphs."""

if __name__ == "__main__" and __package__ is None:
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import edges, fields, integer, rational, require, vertices


def _reachable(pairs, source):
    adjacency = {}
    for u, v in pairs:
        adjacency.setdefault(u, []).append(v)
        adjacency.setdefault(v, []).append(u)
    seen = {source}
    todo = [source]
    while todo:
        for v in adjacency.get(todo.pop(), ()):
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def _edge(u, v):
    return (u, v) if u < v else (v, u)


def _menger(r, vertex_mode):
    fields(r, "kind", "n", "edges", "s", "t", "paths", "separator")
    n = integer(r["n"], 2, 200_000)
    graph = {_edge(u, v) for u, v in edges(r["edges"], n)}
    s = integer(r["s"], 0, n - 1)
    t = integer(r["t"], 0, n - 1)
    require(s != t, "distinct terminals required")
    if vertex_mode:
        require(_edge(s, t) not in graph, "vertex mode needs nonadjacent terminals")
        separator = vertices(r["separator"], n)
        require(s not in separator and t not in separator, "terminal in separator")
        remaining = ((u, v) for u, v in graph if u not in separator and v not in separator)
    else:
        separator = {_edge(u, v) for u, v in edges(r["separator"], n)}
        require(separator <= graph, "separator contains a nonedge")
        remaining = graph - separator
    require(t not in _reachable(remaining, s), "separator leaves a path")

    paths = r["paths"]
    require(type(paths) is list and len(paths) == len(separator), "Menger gap")
    used = set()
    for path in paths:
        vertices(path, n)  # Enforces a simple path.
        require(len(path) >= 2 and path[0] == s and path[-1] == t, "wrong path terminals")
        links = {_edge(u, v) for u, v in zip(path, path[1:])}
        require(links <= graph, "path contains a nonedge")
        resources = set(path[1:-1]) if vertex_mode else links
        require(used.isdisjoint(resources), "paths overlap")
        used.update(resources)


def _vector(items, length):
    require(type(items) is list and len(items) == length, "wrong vector length")
    return [rational(x) for x in items]


def _gomory_hu(r):
    fields(r, "kind", "n", "edges", "capacities", "tree", "weights", "flows", "values")
    n = integer(r["n"], 1, 2048)
    graph = edges(r["edges"], n)
    cap = _vector(r["capacities"], len(graph))
    require(all(c >= 0 for c in cap), "negative capacity")
    tree = edges(r["tree"], n)
    require(len(tree) == n - 1 and len(_reachable(tree, 0)) == n, "not a spanning tree")
    weights = _vector(r["weights"], n - 1)
    flows = r["flows"]
    require(type(flows) is list and len(flows) == n - 1, "missing tree edge flow")

    adjacency = [[] for _ in range(n)]
    for (s, t), weight, row in zip(tree, weights, flows):
        # Check the specific cut induced by deleting this edge, even on ties.
        side = _reachable((e for e in tree if e != (s, t)), s)
        cut = sum(c for (u, v), c in zip(graph, cap) if (u in side) != (v in side))
        require(cut == weight, "wrong fundamental cut value")

        # One signed flow per undirected graph edge, positive in listed order.
        balance = [0] * n
        for (u, v), c, f in zip(graph, cap, _vector(row, len(graph))):
            require(abs(f) <= c, "undirected flow exceeds capacity")
            balance[u] += f
            balance[v] -= f
        balance[s] -= weight
        balance[t] += weight
        require(not any(balance), "invalid tree edge flow balance")
        adjacency[s].append((t, weight))
        adjacency[t].append((s, weight))

    # Any separating cut crosses a tree path edge and must carry that
    # edge's flow value. A lightest edge supplies the matching upper bound.
    values = _vector(r["values"], n * (n - 1) // 2)
    index = 0
    for s in range(n - 1):
        minimum = [None] * n
        todo = [(s, None)]
        while todo:
            u, parent = todo.pop()
            for v, weight in adjacency[u]:
                if v != parent:
                    minimum[v] = weight if u == s else min(minimum[u], weight)
                    todo.append((v, u))
        for t in range(s + 1, n):
            require(values[index] == minimum[t], "wrong pair minimum")
            index += 1


def verify(record):
    """Check a path packing and separator, or a cut tree with lower bounds."""
    require(type(record) is dict, "record must be an object")
    kind = record.get("kind")
    if kind == "gomory_hu":
        _gomory_hu(record)
    else:
        require(kind in ("menger_edge", "menger_vertex"), "unknown connectivity kind")
        _menger(record, kind == "menger_vertex")
