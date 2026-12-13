"""Exact two-dimensional filtrations, interleavings and diagram matchings."""

from fractions import Fraction
from itertools import combinations


def _rn(x):
    """Round a nonnegative rational in the fixtures to normal binary32 or zero."""
    if x == 0:
        return Fraction(0)
    if x < 0 or not Fraction(2)**-126 <= x < Fraction(2)**127:
        raise ValueError("outside rounding example range")
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Fraction(2)**exponent:
        exponent -= 1
    unit = Fraction(2)**(exponent - 23)
    return round(x / unit) * unit  # Fraction rounds halfway cases to even.


POINTS = [(Fraction(x, 32768), Fraction(y, 32768))
          for x, y in [(0, 0), (-19048, -26663), (32495, 4221)]]


def _distance(i, j, mode):
    deltas = [abs(x-y) for x, y in zip(POINTS[i], POINTS[j])]
    if any(_rn(x) != x for x in deltas):
        raise ValueError("inexact coordinate difference")
    total = sum(_rn(x*x) if mode == "stepwise" else x*x for x in deltas)
    return total, total if mode == "exact" else _rn(total)


def _matrix(size, value):
    matrix = [["0"] * size for _ in range(size)]
    for i, j in combinations(range(size), 2):
        matrix[i][j] = matrix[j][i] = str(value(i, j))
    return matrix


def sources():
    # Two quadrilaterals share edge 23. In the perturbation, diagonal 24
    # arrives before edge 25, so the second loop never has positive lifetime.
    base = {
        (0, 1): "1", (0, 2): "31/20", (0, 3): "23/20", (0, 4): "7/4", (0, 5): "19/10",
        (1, 2): "21/20", (1, 3): "7/4", (1, 4): "37/20", (1, 5): "39/20",
        (2, 3): "11/10", (2, 4): "27/20", (2, 5): "13/10",
        (3, 4): "6/5", (3, 5): "9/5", (4, 5): "5/4",
    }
    changed = base | {(0, 1): "51/50", (0, 2): "8/5", (0, 3): "6/5", (2, 4): "51/40"}
    out = {
        "rips": dict(kind="rips", distances=_matrix(6, lambda i, j: base[i, j])),
        "perturbed": dict(kind="rips", distances=_matrix(6, lambda i, j: changed[i, j])),
        "wide": dict(kind="rips", distances=_matrix(15, lambda i, j: 2 if i == 0 else 1)),
        "lower_star": dict(kind="lower_star", heights=["0", "3", "1", "4", "2", "6"],
                           facets=[sorted((i, (i+1) % 5, 5)) for i in range(5)]),
    }
    for mode in ("exact", "rounded", "stepwise"):
        out[mode] = dict(kind="weighted", heights=["0", "1/4", "1/2"],
                         points=[[str(x), str(y)] for x, y in POINTS],
                         distances=_matrix(3, lambda i, j: _distance(i, j, mode)[1]))
    return out


def cases():
    result = {}
    for name, data in sources().items():
        heights = list(map(Fraction, data.get("heights", [])))
        d = [[Fraction(x) for x in row] for row in data.get("distances", [])]
        if data["kind"] == "lower_star":
            simplices = {s for f in data["facets"] for size in (1, 2, 3)
                         for s in combinations(f, size)}
        else:
            vertices = range(len(d))
            if data["kind"] == "rips":
                for i, j in combinations(vertices, 2):
                    if d[i][j] <= 0 or any(d[i][j] > d[i][k] + d[k][j] for k in vertices):
                        raise ValueError("invalid metric")
            simplices = [s for size in (1, 2, 3) for s in combinations(vertices, size)]
        order = []
        for s in simplices:
            times = [heights[i] for i in s] if heights else [Fraction(0)]
            if d:
                times.extend(d[i][j] for i, j in combinations(s, 2))
            order.append((max(times), s))
        result[name] = sorted(order, key=lambda x: (x[0], len(x[1]), x[1]))
    return result


def _inclusions(a, b, epsilon):
    # Between consecutive source thresholds K_t is constant and the target
    # at t+epsilon can only grow. All maps are identity on vertex labels.
    witness = []
    for t in sorted({u for u, _ in a}):
        first = {s for u, s in a if u <= t}
        middle = {s for u, s in b if u <= t+epsilon}
        last = {s for u, s in a if u <= t+2*epsilon}
        if not first <= middle <= last:
            raise ValueError("interleaving failed")
        witness.append([str(t), len(first), len(middle), len(last)])
    return witness


def _bars(order, pairs, dim):
    bars = []
    for i, j in pairs:
        birth, simplex = order[i]
        death = None if j is None else order[j][0]
        if len(simplex) == dim+1 and birth != death:
            bars.append((birth, death))
    return bars


def _costs(left, right):
    """Bipartite assignment with a diagonal copy of each opposite bar."""
    m, n = len(left), len(right)
    edges = [{} for _ in range(m+n)]
    for i, (x, y) in enumerate(left):
        for j, (u, v) in enumerate(right):
            if y is None and v is None:
                edges[i][j] = abs(x-u)
            elif y is not None and v is not None:
                edges[i][j] = max(abs(x-u), abs(y-v))
        if y is not None:
            edges[i][n+i] = (y-x)/2
    for j, (u, v) in enumerate(right):
        if v is not None:
            edges[m+j][j] = (v-u)/2
        edges[m+j].update((n+i, Fraction(0)) for i in range(m))
    return edges


def _assign(graph):
    """Find a perfect matching, or a Hall deficit from a failed augmentation."""
    owner = {}
    seen = set()

    def extend(i):
        if i in seen:
            return False
        seen.add(i)
        for j in graph[i]:
            if j not in owner or extend(owner[j]):
                owner[j] = i
                return True
        return False

    for i in range(len(graph)):
        seen.clear()
        if not extend(i):
            neighbors = {j for u in seen for j in graph[u]}
            if len(neighbors) >= len(seen):
                raise ValueError("invalid matching obstruction")
            return None, [sorted(seen), sorted(neighbors)]
    return [j for j, i in sorted(owner.items(), key=lambda p: p[1])], None


def _match(left, right):
    def encode(bars):
        return [[str(b), None if d is None else str(d)] for b, d in bars]

    edges = _costs(left, right)
    hall = [[], []]
    for radius in sorted({Fraction(0)} | {x for row in edges for x in row.values()}):
        graph = [[j for j, x in row.items() if x <= radius] for row in edges]
        matching, obstruction = _assign(graph)
        if matching is not None:
            # At a positive optimum, the preceding graph contains precisely
            # the edges of cost strictly less than the current radius.
            return dict(cost=str(radius), left=encode(left), right=encode(right),
                        matching=matching, strict_hall=hall)
        hall = obstruction
    raise ValueError("essential multiplicities disagree")


def _obstruction(orders, pairs):
    exact, rounded, step = (orders[key] for key in ("exact", "rounded", "stepwise"))
    if not (exact[3][0] < exact[4][0] and rounded[3][0] == rounded[4][0]
            and step[3][0] < step[4][0] and exact[3][1] == (0, 2)
            and rounded[3][1] == step[3][1] == (0, 1)):
        raise ValueError("missing binary32 tie or arithmetic reversal")
    first_dead = {}
    for p in ("2", "3"):
        first_dead[p] = {}
        for name in ("exact", "rounded", "stepwise"):
            deaths = [(j, i) for i, j in pairs[name][p] if j is not None and i < 3]
            j, i = min(deaths)
            if j != 3 or i != (2 if name == "exact" else 1):
                raise ValueError("incorrect first component pairing")
            first_dead[p][name] = i
    sums = [str(_distance(0, j, "stepwise")[0]) for j in (1, 2)]
    return dict(first_dead=first_dead, sums_before_rounding=sums)


def certify(orders, pairs):
    a, b = orders["rips"], orders["perturbed"]
    d = {s: t for t, s in a if len(s) == 2}
    epsilon = max(abs(t-d[s]) for t, s in b if len(s) == 2)
    inclusions = dict(rips=_inclusions(a, b, epsilon), perturbed=_inclusions(b, a, epsilon))
    costs = {}
    for p in ("2", "3"):
        costs[p] = [_match(_bars(a, pairs["rips"][p], k), _bars(b, pairs["perturbed"][p], k))
                    for k in range(3)]
        if any(Fraction(record["cost"]) > epsilon for record in costs[p]):
            raise ValueError("stability bound exceeded")
        lower = _bars(orders["lower_star"], pairs["lower_star"][p], 1)
        if lower != [(Fraction(4), Fraction(6))]:
            raise ValueError("unexpected cone filling time")
    return dict(epsilon=str(epsilon), interleaving=inclusions, bottleneck=costs,
                obstruction=_obstruction(orders, pairs))
