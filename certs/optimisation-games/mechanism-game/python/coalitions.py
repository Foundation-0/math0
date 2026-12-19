"""Finite TU games and social choice on three alternatives."""

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial

from common import require


def _core_slacks(x, v):
    full = len(v) - 1
    require(sum(x) == v[full], "inefficient allocation")
    return [
        sum(pay for i, pay in enumerate(x) if s & (1 << i)) - v[s]
        for s in range(1, full)
    ]


def _shapley(n, v, phi):
    totals = [F(0)] * n
    for order in permutations(range(n)):
        prefix = 0
        for i in order:
            after = prefix | (1 << i)
            totals[i] += v[after] - v[prefix]
            prefix = after
    for i in range(n):
        require(totals[i] == factorial(n) * phi[i], "permutation sum")
        bit = 1 << i
        without = [s for s in range(len(v)) if not (s & bit)]
        if all(v[s | bit] - v[s] == v[bit] for s in without):
            require(phi[i] == v[bit], "dummy payoff")
        for j in range(i):
            other = 1 << j
            if all(v[s | bit] == v[s | other] for s in without if not (s & other)):
                require(phi[i] == phi[j], "symmetric payoffs")


def _balanced(r, n, v):
    full = len(v) - 1
    masses = [F(0)] * (full + 1)
    previous = 0
    value = F(0)
    for _ in range(r.integer(1, full - 1)):
        s = r.integer(previous + 1, full - 1)
        weight = r.q()
        require(weight > 0, "nonpositive balance weight")
        value += weight * v[s]
        masses[s] = weight
        previous = s
    # Check the lowest remaining bit and marginalize it out.
    while len(masses) > 1:
        even, odd = masses[::2], masses[1::2]
        require(sum(odd) == 1, "unbalanced collection")
        masses = [a + b for a, b in zip(even, odd)]
    require(value == r.q(), "weighted worth")
    require(value > v[full], "no strict core obstruction")


def _tu(r):
    n = r.integer(3, 5)
    full = (1 << n) - 1
    v = [r.q() for _ in range(full + 1)]
    require(v[0] == 0, "nonzero empty coalition")
    phi = [r.q() for _ in range(n)]
    _shapley(n, v, phi)
    least = min(_core_slacks(phi, v))
    require(1 + (least > 0) - (least < 0) == r.integer(0, 2), "Shapley core status")
    if r.integer(0, 1):
        for a in range(full + 1):
            for b in range(a):
                require(v[a] + v[b] <= v[a & b] + v[a | b], "supermodularity")
    if r.integer(0, 1):
        _balanced(r, n, v)
    else:
        allocation = [r.q() for _ in range(n)]
        require(min(_core_slacks(allocation, v)) >= 0, "blocking coalition")


_RANKINGS = tuple(permutations(range(3)))
_EDGES = ((0, 1), (1, 2), (2, 0))


def _arrow(n):
    """Bit k in each outcome says whether profile k favors this edge."""
    full = (1 << n) - 1
    base = 1 << (full - 1)
    columns = [[0] * (full + 1) for _ in _EDGES]
    for k, prof in enumerate(product(_RANKINGS, repeat=n)):
        for edge, (a, b) in enumerate(_EDGES):
            mask = sum(1 << i for i, order in enumerate(prof) if order.index(a) < order.index(b))
            columns[edge][mask] |= 1 << k

    outcomes = []
    for column in columns:
        outcomes.append([
            column[full] | sum(column[m] for m in range(1, full) if code & (1 << (m - 1)))
            for code in range(base)
        ])
    all_profiles = (1 << (6 ** n)) - 1
    table = [0] * (base ** 3 if n == 2 else 1 + 6 ** n)
    survivors = []
    for code, (a, b, c) in enumerate(product(*outcomes)):
        cycles = (a & b & c) | (all_profiles ^ (a | b | c))
        first = (cycles & -cycles).bit_length()
        if not first:
            survivors.append(code)
        if n == 2:
            table[code] = first
        else:
            table[first] += 1
    dictators = []
    for i in range(n):
        f = sum(1 << (m - 1) for m in range(1, full) if m & (1 << i))
        dictators.append(f * (base * base + base + 1))
    require(survivors == sorted(dictators), "Arrow classification")
    return table, survivors


def _check_arrow(r):
    n = r.integer(2, 3)
    table, survivors = _arrow(n)
    limit = 36 if n == 2 else 1 << 18
    for count in table:
        require(r.integer(0, limit) == count, "Arrow cycle table")
    rules = 64 if n == 2 else 1 << 18
    for code in survivors:
        require(r.integer(0, rules - 1) == code, "dictator code")


def _ranking(r):
    rank = tuple(r.integer(0, 2) for _ in range(3))
    require(rank in _RANKINGS, "invalid ranking")
    return rank


def _condorcet(r):
    profile = [_ranking(r) for _ in range(3)]
    for a, b in _EDGES:
        margin = sum(1 if p.index(a) < p.index(b) else -1 for p in profile)
        require(margin == r.integer(1, 3), "majority cycle margin")


def _iia(r):
    a, b = r.integer(0, 2), r.integer(0, 2)
    require(a != b, "same alternative")
    votes, decisions = [], []
    for _ in range(2):
        profile = [_ranking(r) for _ in range(2)]
        order = _ranking(r)
        scores = [sum(2 - p.index(x) for p in profile) for x in order]
        require(scores[0] > scores[1] > scores[2], "strict Borda order")
        votes.append([p.index(a) < p.index(b) for p in profile])
        decisions.append(order.index(a) < order.index(b))
    require(votes[0] == votes[1], "individual comparison changed")
    require(decisions[0] != decisions[1], "social comparison unchanged")


def verify(kind, r):
    {"tu": _tu, "arrow": _check_arrow, "condorcet": _condorcet, "iia": _iia}[kind](r)


def _game(name, worth, phi, status, convex, allocation=None, obstruction=None):
    values = [worth(s) for s in range(1 << len(phi))]
    head = ("tu", name, len(phi), *values, *phi, status, convex)
    if obstruction:
        return (*head, 1, len(obstruction), *sum(obstruction, ()),
                sum(values[s] * weight for s, weight in obstruction))
    return (*head, 0, *(phi if allocation is None else allocation))


def records():
    costs = (0, 1, 3, 6, 10)
    yield _game("airport", lambda s: -costs[s.bit_length()],
                [F(-1, 4), F(-11, 12), F(-29, 12), F(-77, 12)], 2, 1)

    def gloves(s):
        return min((s & 3).bit_count(), (s >> 2).bit_count())

    yield _game("glove", gloves, [F(1, 2)] * 4, 1, 0)
    yield _game("glove-bonus", lambda s: gloves(s) + (s == 15), [F(3, 4)] * 4, 2, 0)
    yield _game("glove-asymmetric", gloves, [F(1, 6), F(1, 6), F(2, 3)], 0, 0, [0, 0, 1])
    yield _game("dummy", lambda s: F(3, 2) * (s & 1) + 6 * (s & 6 == 6) + 3 * (s & 14 == 14),
                [F(3, 2), 4, 4, 1, 0], 1, 1)
    yield _game("majority", lambda s: int(s.bit_count() >= 2), [F(1, 3)] * 3, 0, 0,
                obstruction=[(s, F(1, 2)) for s in (3, 5, 6)])
    yield _game("apex", lambda s: int((s & 1 and s > 1) or s == 14),
                [F(1, 2)] + [F(1, 6)] * 3, 0, 0,
                obstruction=[(s, F(1, 3)) for s in (3, 5, 9)] + [(14, F(2, 3))])

    def weighted(s):
        return int(sum(w for i, w in enumerate((3, 2, 2, 1, 1)) if s & (1 << i)) >= 5)

    yield _game("weighted-voting", weighted, [F(2, 5)] + [F(7, 30)] * 2 + [F(1, 15)] * 2,
                0, 0, obstruction=[(31 - (1 << i), F(1, 4)) for i in reversed(range(5))])
    yield "condorcet", "majority-cycle", 0, 1, 2, 1, 2, 0, 2, 0, 1, 1, 1, 1
    yield ("iia", "borda", 0, 1,
           0, 2, 1, 1, 0, 2, 0, 1, 2,
           0, 1, 2, 1, 2, 0, 1, 0, 2)
    for n in (2, 3):
        table, survivors = _arrow(n)
        yield "arrow", f"arrow-{n}", n, *table, *survivors
