"""Edge curvature from triangular incidences and exact transport witnesses.

The producer solves an integer-capacity minimum-cost flow. Its output certifies
the continuous rational LP by a full-vertex Kantorovich potential. Verification
requires only distances, marginal sums and weak duality.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import lcm

from .core import require


def _distances(g):
    """Unit graph metric, one breadth-first search per source."""
    metric = []
    for x in range(len(g)):
        queue = deque([x])
        d = [-1] * len(g)
        d[x] = 0
        while queue:
            a = queue.popleft()
            for b in g[a]:
                if d[b] == -1:
                    d[b] = d[a] + 1
                    queue.append(b)
        require(-1 not in d, "disconnected graph")
        metric.append(d)
    return metric


def _walk(g, center, lazy):
    """Positive masses in vertex order, for idleness 0 or 1/2."""
    m = Fraction(1, (1 + int(lazy)) * len(g[center]))
    weights = {x: m for x in g[center]}
    if lazy:
        weights[center] = Fraction(1, 2)
    return dict(sorted(weights.items()))


def _shortest(n, arcs, source=None):
    """Bellman–Ford. An absent source gives all vertices an initial label 0."""
    dist = [0] * n
    if source is not None:
        dist = [None] * n
        dist[source] = 0
    prev = [None] * n
    for _ in range(n):
        changed = False
        for a, b, cost in arcs:
            if dist[a] is None:
                continue
            z = dist[a] + cost
            if dist[b] is None or dist[b] > z:
                dist[b], prev[b] = z, a
                changed = True
        if not changed:
            return dist, prev
    raise ValueError("negative cycle in transport constraints")


def _plan(d, mu, nu):
    """Successive shortest augmentations on a complete bipartite network."""
    mass = lcm(*(p.denominator for p in (*mu.values(), *nu.values())))
    rows = {x: i for i, x in enumerate(mu)}
    cols = {y: j for j, y in enumerate(nu, len(mu))}
    source = len(rows) + len(cols)
    sink = source + 1
    cap = {}
    cost = {}

    def link(a, b, capacity, price):
        cap[a, b], cap[b, a] = capacity, 0
        cost[a, b], cost[b, a] = price, -price

    for x, i in rows.items():
        link(source, i, (mass * mu[x]).numerator, 0)
        for y, j in cols.items():
            link(i, j, mass, d[x][y])
    for y, j in cols.items():
        link(j, sink, (mass * nu[y]).numerator, 0)

    remaining = mass
    while remaining:
        arcs = [(a, b, cost[a, b]) for (a, b), c in cap.items() if c]
        _, prev = _shortest(sink + 1, arcs, source)
        path = []
        b = sink
        while b != source:
            a = prev[b]
            require(a is not None and len(path) <= sink, "invalid augmenting path")
            path.append((a, b))
            b = a
        sent = min(cap[e] for e in path)
        for a, b in path:
            cap[a, b] -= sent
            cap[b, a] += sent
        remaining -= sent
    return {(x, y): Fraction(cap[j, i], mass)
            for x, i in rows.items() for y, j in cols.items()}


def _potential(g, d, pi, u, v, lazy):
    # An arc (a,b,c) imposes phi[b] <= phi[a]+c. Positive transport
    # entries must be tight. For the lazy walk impose tightness on u->v
    # as well, so the potential works all the way to idleness one.
    arcs = [(x, y, 1) for x, neighbors in enumerate(g) for y in neighbors]
    arcs.extend((x, y, -d[x][y]) for (x, y), mass in pi.items() if mass)
    if lazy:
        arcs.append((u, v, -1))
    phi, _ = _shortest(len(g), arcs)
    return [p - phi[v] for p in phi]


def _edges(g, faces):
    counts = Counter(e for face in faces for e in combinations(face, 2))
    for u, neighbors in enumerate(g):
        for v in neighbors:
            if u < v:
                t = counts[u, v]
                yield u, v, t, 4 - len(neighbors) - len(g[v]) + 3 * t


def generate(g, faces) -> tuple[str, Fraction]:
    """Serialize the two LPs per edge and return the minimum scaled curvature."""
    d = _distances(g)
    lines = []
    scaled = []
    for u, v, t, forman in _edges(g, faces):
        lines.append(f"{u} {v} {t} {forman}")
        for lazy in (False, True):
            pi = _plan(d, _walk(g, u, lazy), _walk(g, v, lazy))
            phi = _potential(g, d, pi, u, v, lazy)
            w = sum(p * d[x][y] for (x, y), p in pi.items())
            lines.append(" ".join(map(str, (w, 1 - w, *phi, *pi.values()))))
            if lazy:
                scaled.append(2 * (1 - w))
    return "\n".join(lines) + "\n", min(scaled)


def _verify_lp(g, d, u, v, lazy, r):
    mu, nu = _walk(g, u, lazy), _walk(g, v, lazy)
    w, kappa = r.rational(), r.rational()
    phi = [r.rational() for _ in g]
    require(phi[v] == 0, "potential gauge")
    if lazy:
        require(phi[u] == 1, "idleness extension")
    for x, y in combinations(range(len(g)), 2):
        require(abs(phi[x] - phi[y]) <= d[x][y], "Lipschitz constraint")
    dual = (sum(m * phi[x] for x, m in mu.items())
            - sum(m * phi[y] for y, m in nu.items()))

    cols = dict.fromkeys(nu, Fraction())
    primal = Fraction()
    for x, target in mu.items():
        row = Fraction()
        for y in nu:
            p = r.rational()
            require(p >= 0, "negative coupling")
            row += p
            cols[y] += p
            primal += p * d[x][y]
        require(row == target, "source marginal")
    require(cols == nu, "destination marginal")
    require(primal == dual == w, "transport duality gap")
    require(kappa == 1 - w, "Ollivier curvature")
    return kappa


def verify(g, faces, r):
    """Certify two walks and pass the stronger contraction to the gap check."""
    d = _distances(g)
    values = []
    for u, v, t, forman in _edges(g, faces):
        require((r.integer(), r.integer()) == (u, v), "edge order")
        require(r.integer() == t, "incident triangle count")
        require(r.integer() == forman, "augmented Forman curvature")
        ordinary = _verify_lp(g, d, u, v, False, r)
        bound = 2 * _verify_lp(g, d, u, v, True, r)
        require(bound >= ordinary, "idleness concavity")
        values.append((forman, ordinary, bound))
    return tuple(map(min, zip(*values)))
