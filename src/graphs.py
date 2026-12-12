"""Exact certificates for directed graphs with an edge u → v in row u, column v.

Constructors take triples (u, v, w) with integer or Fraction weights. The
verifier checks supplied witnesses without calling the constructors.
"""

import heapq
import re
from collections import deque
from fractions import Fraction

MAX_VERTICES = 64
MAX_POWER = 256
MAX_RATIONAL_CHARS = 2048
FIELDS = {
    "star": {"potential", "tree", "dist", "parent"},
    "negative": {"cycle", "weight"},
    "karp": {"dp", "mean", "cycle", "potential"},
    "eigen": {"value", "vector", "cycle", "period", "transient"},
}


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _size(n):
    _require(type(n) is int and 1 <= n <= MAX_VERTICES, "invalid vertex count")


def _vertex(v, n):
    _require(type(v) is int and 0 <= v < n, "invalid vertex")
    return v


def _graph(n, edges):
    _size(n)
    result = {}
    for u, v, w in edges:
        key = (_vertex(u, n), _vertex(v, n))
        _require(key not in result, "parallel edge")
        _require(type(w) in (int, Fraction), "expected an integer or Fraction")
        result[key] = Fraction(w)
    return [(u, v, result[u, v]) for u, v in sorted(result)]


def _encode(q):
    text = str(q)
    _require(len(text) <= MAX_RATIONAL_CHARS, "rational representation too large")
    return text


def _record(kind, n, edges, **witness):
    return {"kind": kind, "n": n, "edges": [[u, v, _encode(w)] for u, v, w in edges],
            **witness}


def _strings(row):
    return [None if x is None else _encode(x) for x in row]


def _bellman(n, edges, source=None):
    # Initializing all labels to zero adds a virtual source with zero arcs.
    labels = [Fraction(0) if source is None or source == v else None for v in range(n)]
    pred = [None] * n
    for _ in range(n):
        changed = None
        for u, v, w in edges:
            if labels[u] is None:
                continue
            candidate = labels[u] + w
            if labels[v] is None or candidate < labels[v]:
                labels[v], pred[v], changed = candidate, u, v
        if changed is None:
            return labels, pred, None

    # Following n predecessors enters a circuit even after a long tail.
    for _ in range(n):
        changed = pred[changed]
    cycle = [changed]
    while pred[cycle[-1]] != changed:
        cycle.append(pred[cycle[-1]])
    cycle.append(changed)
    return labels, pred, cycle[::-1]


def star(n, edges):
    """Build a Johnson certificate and min-plus closure, or a negative circuit."""
    edges = _graph(n, edges)
    pi, tree, cycle = _bellman(n, edges)
    if cycle:
        weights = {(u, v): w for u, v, w in edges}
        weight = sum(weights[e] for e in zip(cycle, cycle[1:]))
        return _record("negative", n, edges, cycle=cycle, weight=_encode(weight))

    outgoing = [[] for _ in range(n)]
    for u, v, w in edges:
        outgoing[u].append((v, w + pi[u] - pi[v]))
    dist, parent = [], []
    for source in range(n):
        labels, pred = [None] * n, [None] * n
        labels[source] = Fraction(0)
        queue = [(labels[source], source)]
        while queue:
            cost, u = heapq.heappop(queue)
            if labels[u] != cost:
                continue
            for v, delta in outgoing[u]:
                if labels[v] is None or cost + delta < labels[v]:
                    labels[v], pred[v] = cost + delta, u
                    heapq.heappush(queue, (labels[v], v))
        dist.append(_strings([None if d is None else d - pi[source] + pi[v]
                              for v, d in enumerate(labels)]))
        parent.append(pred)
    return _record("star", n, edges, potential=_strings(pi), tree=tree,
                   dist=dist, parent=parent)


def _tight_cycle(n, edges, pi):
    # A back edge in the subgraph of zero reduced costs closes an optimum.
    arcs = [[] for _ in range(n)]
    for u, v, w in edges:
        if pi[u] + w == pi[v]:
            arcs[u].append(v)
    path, visited = [], set()

    def visit(u):
        if u in path:
            return path[path.index(u):] + [u]
        if u not in visited:
            visited.add(u)
            path.append(u)
            for v in arcs[u]:
                cycle = visit(v)
                if cycle:
                    return cycle
            path.pop()
        return None

    for v in range(n):
        cycle = visit(v)
        if cycle:
            return cycle
    raise ValueError("no tight circuit")


def _minimum_mean(n, edges):
    dp = [[Fraction(0)] * n]
    for _ in range(n):
        row = [None] * n
        for u, v, w in edges:
            cost = dp[-1][u]
            if cost is not None and (row[v] is None or cost + w < row[v]):
                row[v] = cost + w
        dp.append(row)

    bounds = [max((last - dp[k][v]) / (n - k)
                  for k in range(n) if dp[k][v] is not None)
              for v, last in enumerate(dp[n]) if last is not None]
    _require(bounds, "graph has no circuit")
    mean = min(bounds)
    reduced = [(u, v, w - mean) for u, v, w in edges]
    pi, _, negative = _bellman(n, reduced)
    _require(negative is None, "negative shifted circuit")
    return dp, mean, pi, _tight_cycle(n, reduced, pi)


def karp(n, edges):
    """Certify the minimum mean over all components using a free starting vertex."""
    edges = _graph(n, edges)
    dp, mean, pi, cycle = _minimum_mean(n, edges)
    return _record("karp", n, edges, dp=list(map(_strings, dp)),
                   mean=_encode(mean), potential=_strings(pi), cycle=cycle)


def _identity(n):
    return [[Fraction(0) if i == j else None for j in range(n)] for i in range(n)]


def _period(n, edges, value):
    # Left multiply by the normalized matrix. The first repeated power
    # determines the least transient and the least period.
    arcs = [(u, v, w - value) for u, v, w in edges]
    power = _identity(n)
    seen = {}
    for step in range(MAX_POWER + 1):
        key = tuple(map(tuple, power))
        if key in seen:
            return seen[key], step - seen[key]
        if step == MAX_POWER:
            break
        seen[key] = step
        nxt = [[None] * n for _ in range(n)]
        for u, v, w in arcs:
            for j, x in enumerate(power[v]):
                if x is not None and (nxt[u][j] is None or x + w > nxt[u][j]):
                    nxt[u][j] = x + w
        power = nxt
    raise ValueError("no repeat within power limit")


def eigen(n, edges):
    """Construct a max-plus right eigenvector and certify periodic matrix powers.

    Every vertex must reach the selected critical circuit. Normalized powers
    must repeat by MAX_POWER. These are limits of this certificate format.
    """
    edges = _graph(n, edges)
    _, mean, _, cycle = _minimum_mean(n, [(u, v, -w) for u, v, w in edges])
    value = -mean
    reversed_costs = [(v, u, value - w) for u, v, w in edges]
    labels, _, _ = _bellman(n, reversed_costs, cycle[0])
    _require(None not in labels, "unreachable critical circuit")
    transient, period = _period(n, edges, value)
    return _record("eigen", n, edges, value=_encode(value),
                   vector=[_encode(-x) for x in labels], cycle=cycle, transient=transient, period=period)


# Witness verification

def _rational(x):
    _require(type(x) is str and len(x) <= MAX_RATIONAL_CHARS and
             re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x), "invalid rational")
    q = Fraction(x)
    _require(str(q) == x, "noncanonical rational")
    return q


def _array(raw, size):
    _require(type(raw) is list and len(raw) == size, "invalid array length or type")
    return raw


def _row(raw, n, *, nullable=False):
    return [None if nullable and x is None else _rational(x) for x in _array(raw, n)]


def _circuit(raw, n, weights):
    _require(type(raw) is list and 2 <= len(raw) <= n + 1, "invalid circuit length")
    cycle = [_vertex(v, n) for v in raw]
    _require(cycle[0] == cycle[-1] and len(set(cycle)) == len(cycle) - 1,
             "expected a simple closed circuit")
    total = Fraction(0)
    for arc in zip(cycle, cycle[1:]):
        _require(arc in weights, "missing circuit edge")
        total += weights[arc]
    return total


def _check_tree(weights, labels, parent, source=None):
    # Feasibility gives lower bounds. Tight, rooted paths attain them.
    n = len(labels)
    _array(parent, n)
    if source is None:
        _require(all(x <= 0 for x in labels), "virtual source constraint")
    else:
        _require(labels[source] == 0, "nonzero source distance")
    for (u, v), w in weights.items():
        if labels[u] is not None:
            _require(labels[v] is not None and labels[v] <= labels[u] + w,
                     "infeasible edge")
    for v, cost in enumerate(labels):
        root = cost == 0 if source is None else v == source
        if cost is None or root:
            _require(parent[v] is None, "unexpected predecessor")
        else:
            p = _vertex(parent[v], n)
            _require((p, v) in weights and labels[p] is not None and
                     labels[p] + weights[p, v] == cost, "predecessor edge not tight")
    for v in range(n):
        seen = set()
        while parent[v] is not None:
            _require(v not in seen, "predecessor loop")
            seen.add(v)
            v = parent[v]


def _check_star(record, n, weights):
    _check_tree(weights, _row(record["potential"], n), record["tree"])
    dist = [_row(row, n, nullable=True) for row in _array(record["dist"], n)]
    parents = _array(record["parent"], n)
    for u, row in enumerate(dist):
        _check_tree(weights, row, parents[u], u)
        outgoing = [(k, w) for (v, k), w in weights.items() if u == v]
        for j in range(n):
            candidates = [w + dist[k][j] for k, w in outgoing if dist[k][j] is not None]
            if u == j:
                candidates.append(Fraction(0))
            _require(row[j] == min(candidates, default=None), "Kleene identity")


def _check_karp(record, n, weights, total):
    dp = [_row(row, n, nullable=True) for row in _array(record["dp"], n + 1)]
    mean = _rational(record["mean"])
    pi = _row(record["potential"], n)
    _require(total == mean * (len(record["cycle"]) - 1), "circuit misses mean")
    _require(dp[0] == [0] * n, "initial costs")
    bounds = []
    for v in range(n):
        incoming = [(u, w) for (u, j), w in weights.items() if j == v]
        for prev, curr in zip(dp, dp[1:]):
            costs = (prev[u] + w for u, w in incoming if prev[u] is not None)
            _require(curr[v] == min(costs, default=None), "invalid exact-length cost")
        reduced = [row[v] - k * mean for k, row in enumerate(dp[:-1])
                   if row[v] is not None]
        _require(pi[v] == min(reduced), "shifted source potential")
        if dp[n][v] is not None:
            ratios = [(dp[n][v] - row[v]) / (n - k)
                      for k, row in enumerate(dp[:-1]) if row[v] is not None]
            bounds.append(max(ratios))
    _require(min(bounds, default=None) == mean, "Karp formula")
    for (u, v), w in weights.items():
        _require(w - mean + pi[u] - pi[v] >= 0, "negative shifted edge")


def _check_period(record, n, weights, value):
    t, p = record["transient"], record["period"]
    _require(type(t) is int and type(p) is int and t >= 0 and p > 0 and
             t + p <= MAX_POWER, "invalid power indices")
    incoming = [[] for _ in range(n)]
    for (u, v), w in weights.items():
        incoming[v].append((u, w))
    # Independently right multiply by the original matrix and normalize
    # after each power. A single return suffices by associativity. Exclude
    # shorter returns at t and a return one step before t for minimality.
    power = _identity(n)
    before = anchor = None
    for step in range(t + p + 1):
        normalized = [[None if x is None else x - step * value for x in row]
                      for row in power]
        if step == t - 1:
            before = normalized
        if step == t:
            anchor = normalized
        if step == t + p - 1 and t:
            _require(before != normalized, "nonminimal transient")
        if step > t:
            _require((anchor == normalized) == (step == t + p), "incorrect period")
        if step < t + p:
            power = [[max((row[u] + w for u, w in arcs if row[u] is not None),
                          default=None) for arcs in incoming] for row in power]


def _check_eigen(record, n, weights, total):
    value = _rational(record["value"])
    x = _row(record["vector"], n)
    cycle = record["cycle"]
    _require(total == value * (len(cycle) - 1), "noncritical circuit")
    _require(x[cycle[0]] == 0, "unnormalized eigenvector")
    tight = [[] for _ in range(n)]
    for (u, v), w in weights.items():
        _require(w + x[v] <= value + x[u], "eigenvalue bound")
        if w + x[v] == value + x[u]:
            tight[v].append(u)
    for u, v in zip(cycle, cycle[1:]):
        _require(u in tight[v], "slack circuit edge")
    # Tight paths to the circuit give equality in every row.
    reached = {cycle[0]}
    queue = deque(reached)
    while queue:
        for u in tight[queue.popleft()]:
            if u not in reached:
                reached.add(u)
                queue.append(u)
    _require(len(reached) == n, "missing tight path")
    _check_period(record, n, weights, value)


def verify(record):
    """Validate a graph certificate, raising ValueError on any invalid witness."""
    _require(type(record) is dict, "expected object")
    kind = record.get("kind")
    _require(type(kind) is str and kind in FIELDS, "unknown graph certificate")
    _require(record.keys() == {"kind", "n", "edges"} | FIELDS[kind], "wrong fields")
    n, edges = record["n"], record["edges"]
    _size(n)
    _require(type(edges) is list and len(edges) <= n * n, "invalid edges")
    weights = {}
    last = (-1, -1)
    for edge in edges:
        u, v, w = _array(edge, 3)
        key = (_vertex(u, n), _vertex(v, n))
        _require(last < key, "unordered or duplicate edge")
        weights[key] = _rational(w)
        last = key
    if kind == "star":
        _check_star(record, n, weights)
    else:
        total = _circuit(record["cycle"], n, weights)
        if kind == "negative":
            _require(total == _rational(record["weight"]) and total < 0,
                     "invalid negative circuit")
        elif kind == "karp":
            _check_karp(record, n, weights, total)
        else:
            _check_eigen(record, n, weights, total)


def records():
    """Small reproducible examples, including ties and disconnected graphs."""
    q = Fraction
    triangle = [(0, 1, q(-1, 2)), (1, 2, 1), (2, 0, 1)]
    loop = triangle + [(2, 2, 2)]
    sparse = [(0, 1, -2), (1, 2, q(1, 3)), (2, 1, 0), (3, 4, -1)]
    zero = [(0, 1, -2), (1, 0, 2), (1, 2, q(4, 5)), (2, 2, 0),
            (2, 3, 3), (0, 3, q(9, 5)), (3, 0, -1)]
    bad = [(0, 0, 4), (0, 1, 0), (1, 2, q(1, 2)), (2, 3, q(-7, 3)),
           (3, 1, q(2, 3)), (3, 4, -3), (4, 5, 1)]
    disconnected = [(0, 1, 2), (1, 0, 1), (2, 3, -1), (3, 2, q(1, 3))]
    transient = [(0, 1, 1), (1, 0, 2), (1, 2, -1), (2, 1, q(1, 2)),
                 (2, 2, 1), (2, 3, 1), (3, 0, -1)]
    return [
        star(3, loop), star(6, sparse), star(4, zero), star(1, []),
        star(1, [(0, 0, q(-1, 2))]), star(6, bad), star(4, disconnected),
        karp(3, loop), karp(6, sparse), karp(4, zero), karp(6, bad),
        karp(4, disconnected), karp(1, [(0, 0, q(1, 7))]),
        eigen(3, triangle), eigen(4, transient), eigen(1, [(0, 0, q(-1, 7))]),
        eigen(3, [(0, 1, -2), (1, 0, 0), (1, 2, 0), (2, 0, -1)]),
    ]
