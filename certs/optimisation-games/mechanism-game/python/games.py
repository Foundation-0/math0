"""Two-player certificates and their rational examples."""

from fractions import Fraction as F
from itertools import combinations, product

from common import require


def _transpose(matrix):
    return tuple(zip(*matrix))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _mix(r, n):
    p = tuple(r.q() for _ in range(n))
    require(min(p) >= 0, "negative probability")
    require(sum(p) == 1, "probability mass")
    return p


def _allocations():
    return [(i, j, 5 - i - j) for i in range(6) for j in range(6 - i)]


def _minimax(a, x, y, value):
    for col, weight in zip(_transpose(a), y):
        low = _dot(x, col)
        require(low >= value, "minimax column guarantee")
        require(not weight or low == value, "column slack on support")
    for row, weight in zip(a, x):
        high = _dot(y, row)
        require(high <= value, "minimax row bound")
        require(not weight or high == value, "row slack on support")


def _best_response(a, x, y):
    rewards = [_dot(row, y) for row in a]
    gain = _dot(x, rewards)
    for p, reward in zip(x, rewards):
        require(reward <= gain, "profitable unilateral deviation")
        require(not p or reward == gain, "suboptimal support")
    return gain


def _nash(a, bt, x, y):
    return _best_response(a, x, y) + _best_response(bt, y, x)


def _unique_solution(normals, k):
    # Active homogeneous constraints meet the normalization hyperplane.
    rows = [[F(1)] * (k + 1)] + [[*row, F(0)] for row in normals]
    for i in range(k):
        pivot = next((j for j in range(i, k) if rows[j][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(k):
            if j != i:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    return tuple(row[-1] for row in rows)


def _vertices(a, best, support):
    # Find mixes on support making every action in best optimal.
    k = len(support)
    normals = [tuple(F(i == j) for j in support) for i in support]
    normals += [tuple(a[i][j] - row[j] for j in support)
                for i in best for row in a if row != a[i]]
    vertices = set()
    for active in combinations(normals, k - 1):
        point = _unique_solution(active, k)
        if point and all(_dot(row, point) >= 0 for row in normals):
            vertices.add(point)
    if not all(any(p[j] > 0 for p in vertices) for j in range(k)):
        return set()
    return {tuple(p[support.index(i)] if i in support else F(0)
                  for i in range(len(a[0]))) for p in vertices}


def _supports(n):
    return [s for k in range(1, n + 1) for s in combinations(range(n), k)]


def _all_nash(r, a, bt):
    m, n = len(a), len(bt)
    count = r.integer(1, (2**m - 1) * (2**n - 1))
    listed = set()
    welfare = []
    for _ in range(count):
        x, y = _mix(r, m), _mix(r, n)
        require((x, y) not in listed, "repeated equilibrium")
        listed.add((x, y))
        welfare.append(_nash(a, bt, x, y))
    for s, t in product(_supports(m), _supports(n)):
        xs = _vertices(bt, t, s)
        ys = _vertices(a, s, t)
        if xs and ys:
            require(len(xs) == len(ys) == 1, "infinite equilibrium set")
            require((xs.pop(), ys.pop()) in listed, "missing equilibrium")
    return max(welfare)


def _obedience(a, joint):
    for row, p in zip(a, joint):
        for other in a:
            require(_dot(row, p) >= _dot(other, p), "disobeying recommendation")
    return sum(_dot(row, p) for row, p in zip(a, joint))


def _ce(r, a, bt):
    m, n = len(a), len(bt)
    p = _mix(r, m * n)
    joint = [p[i:i + n] for i in range(0, len(p), n)]
    welfare = _obedience(a, joint) + _obedience(bt, _transpose(joint))
    require(welfare == r.q(), "correlated welfare")
    return welfare


def _farkas(r, a):
    chosen = r.integer(1, (1 << len(a)) - 1)
    support = r.integer(1, (1 << len(a[0])) - 1)
    coeffs = [F(0)] * len(a[0])
    for _ in range(r.integer(1, len(a)**2)):
        i = r.integer(0, len(a) - 1)
        d = r.integer(0, len(a) - 1)
        weight = r.q()
        require(chosen & (1 << i) and weight > 0, "invalid Farkas term")
        for j in range(len(coeffs)):
            coeffs[j] += weight * (a[i][j] - a[d][j])
    for j, c in enumerate(coeffs):
        if support & (1 << j):
            require(c < 0, "missing Farkas contradiction")


def verify(kind, r):
    small = kind in ("all-nash", "ce", "farkas")
    m = r.integer(1, 3 if small else 32)
    n = r.integer(1, 3 if small else 32)

    def matrix():
        return tuple(tuple(r.q() for _ in range(n)) for _ in range(m))

    a = matrix()
    if kind in ("minimax", "blotto"):
        if kind == "blotto":
            choices = _allocations()
            require(m == n == len(choices), "Blotto dimensions")
            for i, left in enumerate(choices):
                for j, right in enumerate(choices):
                    score = sum((u > v) - (u < v) for u, v in zip(left, right))
                    require(a[i][j] == score, "Blotto payoff")
        _minimax(a, _mix(r, m), _mix(r, n), r.q())
        return

    bt = _transpose(matrix())
    if kind == "nash":
        _nash(a, bt, _mix(r, m), _mix(r, n))
    elif kind == "all-nash":
        _all_nash(r, a, bt)
    elif kind == "ce":
        ceiling = _all_nash(r, a, bt)
        require(_ce(r, a, bt) > ceiling, "no strict welfare advantage")
    elif kind == "irrational":
        left, right, y = _mix(r, m), _mix(r, m), _mix(r, n)
        require(left != right, "constant Nash segment")
        _nash(a, bt, left, y)
        _nash(a, bt, right, y)
        _ce(r, a, bt)
    elif kind == "dominance":
        for pay in (a, bt):
            loser = r.integer(0, len(pay) - 1)
            winner = r.integer(0, len(pay) - 1)
            require(all(x < y for x, y in zip(pay[loser], pay[winner])),
                    "dominance is not strict")
    elif kind == "farkas":
        _farkas(r, (a, bt)[r.integer(0, 1)])
    else:
        raise ValueError("unknown game kind")


def records():
    def zero(name, a, x, y, value, kind="minimax"):
        return (kind, name, len(x), len(y), *(u for row in a for u in row), *x, *y, value)

    half = [F(1, 2)] * 2
    thirds = [F(1, 3)] * 3
    yield zero("matching-pennies", [[1, -1], [-1, 1]], half, half, 0)
    yield zero("rps", [[0, -1, 1], [1, 0, -1], [-1, 1, 0]], thirds, thirds, 0)
    w = [F(i, 6) for i in (3, 2, 1)]
    skew = [[0, -1, 2], [1, 0, -3], [-2, 3, 0]]
    yield zero("asymmetric-rps", [[u + F(2, 5) for u in row] for row in skew],
               w, w, F(2, 5))
    yield zero("inspection", [[-1, 2], [0, -2]], [F(2, 5), F(3, 5)],
               [F(4, 5), F(1, 5)], F(-2, 5))
    choices = _allocations()
    a = [[sum((u > v) - (v > u) for u, v in zip(s, t))
          for t in choices] for s in choices]
    weights = {(0, 2, 3): F(1, 12), (1, 1, 3): F(1, 6)}
    w = [weights.get(tuple(sorted(s)), 0) for s in choices]
    yield zero("colonel-blotto", a, w, w, 0, "blotto")
    x, y = (1, 2, 3, 4, 5, 6), (5, 1, 4, 2, 3, 7)
    shifts = (13, -2, 1, -7, -4, -1)
    a = [[F(shifts[(i - j) % 6], u * v) - F(3, 7)
          for j, v in enumerate(y)] for i, u in enumerate(x)]
    yield zero("skewed-six", a, [F(i, sum(x)) for i in x],
               [F(i, sum(y)) for i in y], F(-3, 7))

    p, q1 = F(1, 3), F(2, 3)
    yield ("all-nash", "battle-of-the-sexes", 2, 2, 2, 0, 0, 1, 1, 0, 0, 2,
           3, 1, 0, 1, 0, 0, 1, 0, 1, q1, p, p, q1)
    yield ("all-nash", "hawk-dove", 2, 2, -2, 4, 0, 2, -2, 0, 4, 2,
           3, 1, 0, 0, 1, 0, 1, 1, 0, *half, *half)
    pd = (2, 2, 3, 0, 5, 1, 3, 5, 0, 1)
    yield ("all-nash", "prisoners-dilemma", *pd, 1, 0, 1, 0, 1)
    yield ("dominance", "defection", *pd, 0, 1, 0, 1)
    yield ("all-nash", "shapley-fictitious-play", 3, 3, 0, 0, 1, 1, 0, 0, 0, 1, 0,
           0, 1, 0, 0, 0, 1, 1, 0, 0, 1, *thirds, *thirds)
    yield ("ce", "chicken", 2, 2, 6, 2, 7, 0, 6, 7, 2, 0,
           3, 1, 0, 0, 1, 0, 1, 1, 0, q1, p, q1, p, *thirds, 0, 10)
    tied = (3, 2, 1, 0, 1, 0, 0, 2, 1, 0, 1, 0, 0, 1)
    yield ("nash", "degenerate", *tied, *half, 0, 1, 0)
    yield ("irrational", "nash-segment", *tied, 1, 0, 0, 0, 1, 0, 1, 0,
           p, 0, p, 0, 0, p, F(7, 3))
    yield ("farkas", "infeasible-support", 3, 2, 1, 1, 3, 0, 0, 3,
           2, 1, 0, 2, 1, 0, 0, 7, 3, 2, 0, 1, half[0], 0, 2, half[1])
