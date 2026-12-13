"""Independent exact certificate checker. No constructor is used here."""

import re
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from math import gcd

MAX_BYTES = 65536
_NUMBER = re.compile(r"(0|-?[1-9][0-9]{0,17})(?:/([1-9][0-9]{0,17}))?")
_NATURAL = re.compile(r"0|[1-9][0-9]{0,17}")


class Invalid(ValueError):
    """Malformed document or failed certificate condition."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def number(token):
    match = _NUMBER.fullmatch(token)
    require(match is not None, "invalid rational")
    a, b = match.groups()
    if b is None:
        return Q(int(a))
    a, b = int(a), int(b)
    require(b > 1 and gcd(a, b) == 1, "unreduced rational")
    return Q(a, b)


def natural(token, low, high):
    require(_NATURAL.fullmatch(token), "expected a natural number")
    value = int(token)
    require(low <= value <= high, "integer outside its domain")
    return value


class Reader:
    def __init__(self, data):
        require(type(data) is bytes and 0 < len(data) <= MAX_BYTES, "document size or type")
        require(data.isascii() and data.endswith(b"\n"), "expected LF-terminated ASCII")
        self.lines = iter(data[:-1].decode("ascii").split("\n"))

    def tokens(self, name, count):
        fields = next(self.lines, "").split(" ")
        require(len(fields) == count + 1 and fields[0] == name, "expected " + name)
        return fields[1:]

    def vector(self, name, count):
        return [number(t) for t in self.tokens(name, count)]

    def scalar(self, name):
        return self.vector(name, 1)[0]

    def matrix(self, name, m, n):
        flat = self.vector(name, m * n)
        return [flat[k:k + n] for k in range(0, m * n, n)]

    def indices(self, name, count, bound):
        return [natural(t, 0, bound - 1) for t in self.tokens(name, count)]


def pairing(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def objective(cost, plan):
    return sum(pairing(c, p) for c, p in zip(cost, plan, strict=True))


def coupling(mu, nu, plan):
    for i, row in enumerate(plan):
        for j, mass in enumerate(row):
            require(mass >= 0, "negative mass")
        require(sum(row) == mu[i], "row mismatch")
    require([sum(col) for col in zip(*plan)] == nu, "column mismatch")


def monotone(cost, plan):
    """Bellman–Ford on the bipartite residual network, from a free source.

    A forward edge buys a pair. A reverse edge refunds a supported pair.
    A strict decrease on pass |V| detects a negative closed walk.
    """
    m, n = len(plan), len(plan[0])
    edges = []
    for i, row in enumerate(cost):
        for j, price in enumerate(row):
            edges.append((i, m + j, price))
            if plan[i][j] > 0:
                edges.append((m + j, i, -price))
    distance = [Q(0)] * (m + n)
    for _ in distance:
        changed = False
        for u, v, weight in edges:
            candidate = distance[u] + weight
            if candidate < distance[v]:
                distance[v] = candidate
                changed = True
        if not changed:
            return True
    return False


def optimal(mu, nu, cost, plan, f, g, value):
    for marginal in (mu, nu):
        require(min(marginal) >= 0 and sum(marginal) == 1, "invalid probability")
    coupling(mu, nu, plan)
    for i, row in enumerate(plan):
        for j, mass in enumerate(row):
            require(f[i] + g[j] <= cost[i][j], "dual infeasible")
            if mass > 0:
                require(f[i] + g[j] == cost[i][j], "support slack")
    require(objective(cost, plan) == value, "wrong primal")
    require(pairing(f, mu) + pairing(g, nu) == value, "wrong dual")
    require(monotone(cost, plan), "improving cycle")


def line(reader, kind, mu, nu, cost, value):
    m, n = len(mu), len(nu)
    x = reader.vector("x", m)
    y = reader.vector("y", n)
    for axis in (x, y):
        require(all(a < b for a, b in zip(axis, axis[1:])), "unsorted coordinates")
    reference = reader.matrix("northwest", m, n)
    # Intersection lengths of quantile intervals, including zero-length ones.
    a = list(accumulate(mu, initial=Q(0)))
    b = list(accumulate(nu, initial=Q(0)))
    for i in range(m):
        for j in range(n):
            d, c = abs(x[i] - y[j]), cost[i][j]
            if kind == "concave":
                require(c >= 0 and c * c == d, "incorrect root")
            else:
                require(c == (d if kind == "line1" else d * d), "incorrect line cost")
            mass = max(0, min(a[i + 1], b[j + 1]) - max(a[i], b[j]))
            require(mass == reference[i][j], "incorrect interval intersection")
    benchmark = reader.scalar("reference")
    require(objective(cost, reference) == benchmark, "wrong quantile cost")
    if kind == "concave":
        require(benchmark > value, "missing strict counterexample")
    else:
        require(benchmark == value, "quantile not optimal")


def exchange(reader, length, mu, nu, cost, plan, value):
    m, n = len(mu), len(nu)
    bad = reader.matrix("bad", m, n)
    coupling(mu, nu, bad)
    rows = reader.indices("rows", length, m)
    cols = reader.indices("cols", length, n)
    require(len(set(rows)) == len(set(cols)) == length, "repeated index")
    amount = reader.scalar("amount")
    drop = reader.scalar("drop")
    require(amount > 0 and drop > 0, "nonpositive move")
    require(objective(cost, bad) == value + drop, "wrong decrease")
    require(not monotone(cost, bad), "no negative cycle")
    if length == 3:
        support = [(i, j) for i in range(m) for j in range(n) if bad[i][j]]
        for i, j in support:
            for k, l in support:
                require(cost[i][j] + cost[k][l] <= cost[i][l] + cost[k][j],
                        "also admits a two-pair improvement")
    for k, i in enumerate(rows):
        bad[i][cols[k]] -= amount
        bad[i][cols[(k + 1) % length]] += amount
    require(bad == plan, "wrong cycle move")


def proper_crossing(a, b, c, d):
    """Solve a + t(b-a) = c + u(d-c) for two interior parameters."""
    def difference(p, q):
        return (p[0] - q[0], p[1] - q[1])

    def cross(p, q):
        return p[0] * q[1] - p[1] * q[0]

    v, w, h = difference(b, a), difference(d, c), difference(c, a)
    det = cross(v, w)
    if not det:
        return False
    return 0 < Q(cross(h, w), det) < 1 and 0 < Q(cross(h, v), det) < 1


def brenier(reader, mu, nu, cost, plan, f, g):
    m, n = len(mu), len(nu)
    require(n >= 2 and min(mu + nu) > 0, "degenerate power diagram")
    x = reader.matrix("x", m, 2)
    y = reader.matrix("y", n, 2)
    psi = reader.vector("psi", m)
    conjugate = reader.vector("conjugate", n)
    target = reader.indices("map", m, n)
    for points, full, convex in ((x, f, psi), (y, g, conjugate)):
        for k, p in enumerate(points):
            require(2 * convex[k] == pairing(p, p) - full[k], "incorrect half-cost scaling")
    off_map = []
    for i, p in enumerate(x):
        for j, q in enumerate(y):
            require(sum((u - v)**2 for u, v in zip(p, q)) == cost[i][j],
                    "wrong squared distance")
            slack = psi[i] + conjugate[j] - pairing(p, q)
            if j == target[i]:
                require(slack == 0 and plan[i][j] == mu[i], "wrong active cell")
            else:
                require(slack > 0 and plan[i][j] == 0, "tie or split")
                off_map.append(slack)
    require(reader.scalar("margin") == min(off_map), "wrong cell margin")
    for i, k in combinations(range(m), 2):
        require(not proper_crossing(x[i], y[target[i]], x[k], y[target[k]]),
                "transverse intersection")


def maps(reader, kind, mu, nu, cost, value):
    m, n = len(mu), len(nu)
    require(max(m, n) <= 6 and min(mu + nu) > 0, "invalid map dimensions")
    # Count labelled maps, including distinct maps of equally weighted atoms.
    feasible = {}
    for assignment in product(range(n), repeat=m):
        totals = [Q(0)] * n
        for i, j in enumerate(assignment):
            totals[j] += mu[i]
        if totals == nu:
            feasible[assignment] = sum(mu[i] * cost[i][j] for i, j in enumerate(assignment))
    count = natural(reader.tokens("count", 1)[0], 0, n**m)
    require(count == len(feasible), "wrong number of maps")
    if kind == "impossible":
        require(count == 0, "map exists")
    else:
        mapping = tuple(reader.indices("map", m, n))
        best, gap = reader.scalar("best"), reader.scalar("gap")
        require(mapping in feasible and feasible[mapping] == best == min(feasible.values()),
                "wrong best deterministic map")
        require(gap == best - value and gap > 0, "wrong splitting advantage")


def sinkhorn(reader, mu, nu, cost, value):
    n = len(mu)
    require(n in (2, 3) and mu == nu == [Q(1, n)] * n, "expected uniform self-comparison")
    delta, r = reader.scalar("delta"), reader.scalar("ratio")
    require(delta > 0 and 0 < r < 1 and value == 0, "invalid Gibbs parameters")
    gibbs = reader.matrix("gibbs", n, n)
    coupling(mu, nu, gibbs)
    z = 1 + (n - 1) * r
    for i in range(n):
        for j in range(n):
            require(cost[i][j] == (0 if i == j else delta), "wrong symmetric cost")
            require(gibbs[i][j] * (n * z) == (1 if i == j else r), "wrong Gibbs mass")
    bias = reader.scalar("bias")
    require(bias > 0 and bias == objective(cost, gibbs) - value == delta * (n - 1) * r / z,
            "incorrect linear bias")
    cross, first, second = reader.vector("factors", 3)
    require(cross == first == second == n / z > 1, "wrong KL objective")
    require(cross * cross == first * second and reader.scalar("divergence") == 0,
            "failed self-cancellation")


def birkhoff(reader, m, n):
    require(3 <= m == n <= 8, "invalid decomposition order")
    matrix = reader.matrix("matrix", n, n)
    coupling([Q(1)] * n, [Q(1)] * n, matrix)
    count = natural(reader.tokens("terms", 1)[0], 1, (n - 1)**2 + 1)
    seen = set()
    total = Q(0)
    residual = [row.copy() for row in matrix]
    for _ in range(count):
        weight, *indices = reader.tokens("term", n + 1)
        weight = number(weight)
        require(weight > 0, "nonpositive term")
        permutation = tuple(natural(t, 0, n - 1) for t in indices)
        require(len(set(permutation)) == n and permutation not in seen, "invalid permutation")
        seen.add(permutation)
        total += weight
        for i, j in enumerate(permutation):
            residual[i][j] -= weight
    require(total == 1 and all(not any(row) for row in residual), "incorrect decomposition")
    return count


def verify(data: bytes) -> str:
    """Validate one complete wire document or raise Invalid."""
    reader = Reader(data)
    kind, rows, cols = reader.tokens("OT1", 3)
    m, n = natural(rows, 1, 32), natural(cols, 1, 32)
    if kind == "birkhoff":
        value = birkhoff(reader, m, n)
    else:
        mu = reader.vector("mu", m)
        nu = reader.vector("nu", n)
        cost = reader.matrix("cost", m, n)
        plan = reader.matrix("plan", m, n)
        f, g = reader.vector("f", m), reader.vector("g", n)
        value = reader.scalar("value")
        optimal(mu, nu, cost, plan, f, g, value)
        if kind in ("line1", "line2", "concave"):
            line(reader, kind, mu, nu, cost, value)
        elif kind in ("cycle2", "cycle3"):
            exchange(reader, int(kind[-1]), mu, nu, cost, plan, value)
        elif kind == "brenier":
            brenier(reader, mu, nu, cost, plan, f, g)
        elif kind in ("impossible", "gap"):
            maps(reader, kind, mu, nu, cost, value)
        elif kind == "sinkhorn":
            sinkhorn(reader, mu, nu, cost, value)
        else:
            require(kind == "general", "unknown kind")
    require(next(reader.lines, None) is None, "trailing data")
    return f"OK {kind} {value}"
