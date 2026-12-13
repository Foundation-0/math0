"""Check exact game certificates without calling the balance or minimax solvers."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial

import core
import dividends
import permutations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(raw):
    require(type(raw) is str, "rational must be a string")
    try:
        value = Q(raw)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational") from exc
    require(raw == str(value), "noncanonical rational")
    return value


def vector(raw, size):
    require(type(raw) is list and len(raw) == size, "wrong vector shape")
    return tuple(map(rational, raw))


def check_balance(v, certificate):
    n = core.dimension(v)
    require(type(certificate) is dict and set(certificate) == {"weights", "cover", "gap", "core"},
            "balance fields")
    weights = vector(certificate["weights"], len(v))
    require(weights[0] == weights[-1] == 0 and min(weights) >= 0, "dual support or sign")
    for i in range(n):
        require(sum(w for s, w in enumerate(weights) if s & (1 << i)) == 1, "unbalanced")
    bound = sum(w * a for w, a in zip(weights, v))
    cover = vector(certificate["cover"], n)
    require(max(core.excesses(v, cover)[1:-1]) <= 0, "infeasible cover")
    require(sum(cover) == bound, "dual and covering costs differ")
    require(rational(certificate["gap"]) == bound - v[-1], "wrong gap")
    if certificate["core"] is None:
        require(bound > v[-1], "empty core needs strict surplus")
        return None
    x = vector(certificate["core"], n)
    require(bound <= v[-1] and core.member(v, x), "invalid core point")
    return x


def check_axioms(v, phi, counts):
    require(sum(phi) == v[-1], "efficiency")
    players = range(len(phi))
    for i in players:
        bit = 1 << i
        if all(v[s | bit] == a for s, a in enumerate(v) if not s & bit):
            require(phi[i] == 0, "null player")
            counts["null_players"] += 1
    for i, j in combinations(players, 2):
        a, b = 1 << i, 1 << j
        if all(v[s | a] == v[s | b] for s in range(len(v)) if not s & (a | b)):
            require(phi[i] == phi[j], "symmetry")
            counts["symmetries"] += 1


def check_additivity(group, counts):
    for (v, x), (w, y) in combinations_with_replacement(group, 2):
        combined = tuple(a + b for a, b in zip(v, w))
        expected = tuple(a + b for a, b in zip(x, y))
        require(permutations.average(combined) == expected, "permutation additivity")
        require(dividends.decompose(combined)[1] == expected, "dividend additivity")
        counts["additive_pairs"] += 1


class CornerCheck:
    """Check every prefix equality and every proper coalition in integer units."""

    def __init__(self, v):
        self.table, self.scale = core.integers(v)
        self.orders = set()

    def __call__(self, order, m, scale):
        require(scale == self.scale and order not in self.orders, "corner scale or duplicate")
        require(sorted(order) == list(range(len(m))), "invalid player order")
        self.orders.add(order)
        paid = core.subset_sums(m)
        prefix = 0
        for i in order:
            prefix |= 1 << i
            require(paid[prefix] == self.table[prefix], "prefix is not tight")
        for s in range(1, len(paid) - 1):
            if paid[s] < self.table[s]:
                raise ValueError(f"blocking mask {s} at order {order}")


def check_game(row, counts):
    require(type(row) is dict and set(row) == {
        "name", "family", "params", "v", "dividends", "phi", "phi_excess",
        "supermodular", "balance"}, "game fields")
    require(type(row["v"]) is list, "game table")
    v = vector(row["v"], len(row["v"]))
    n = core.dimension(v)
    phi = vector(row["phi"], n)
    delta = vector(row["dividends"], len(v))
    check_axioms(v, phi, counts)
    convex = core.violations(v) == 0
    counts["ordered_pairs"] += len(v)**2
    require(row["supermodular"] is convex, "supermodularity")
    visit = CornerCheck(v) if convex else None
    require(permutations.average(v, visit) == phi, "permutation average")
    require(dividends.decompose(v) == (delta, phi), "dividend result")
    # Inverse zeta transform checked in the opposite direction by adding
    # the unanimity coefficients of subsets back into the game table.
    recovered = list(delta)
    for i in range(n):
        for s in range(len(v)):
            if s >> i & 1:
                recovered[s] += recovered[s ^ (1 << i)]
    require(tuple(recovered) == v, "dividend reconstruction")
    e = core.excesses(v, phi)
    require(e == vector(row["phi_excess"], len(v)), "coalition excess")
    in_core = core.member(v, phi)
    if convex:
        require(len(visit.orders) == factorial(n) and in_core, "convex core theorem")
        counts["convex"] += 1
        counts["corners"] += len(visit.orders)
        counts["corner_inequalities"] += len(visit.orders) * (len(v) - 2)
        counts["tight_prefixes"] += len(visit.orders) * (n - 1)

    x = check_balance(v, row["balance"])
    require(x is not None or not in_core, "conflicting certificates")
    counts["nonempty" if x is not None else "empty"] += 1
    counts["phi_outside_nonempty"] += int(x is not None and not in_core)
    counts["games"] += 1
    counts["permutations"] += factorial(n)
    return v, phi, x
