"""Deterministic game families. Bit i represents player i + 1."""

from fractions import Fraction as Q
from itertools import combinations


def tree_cost(members, edges):
    """Prim's algorithm with source 0, player i at node i+1."""
    tree = {0}
    todo = {i + 1 for i in members}
    total = 0
    while todo:
        cost, node = min((edges[min(i, j), max(i, j)], j) for i in tree for j in todo)
        total += cost
        tree.add(node)
        todo.remove(node)
    return Q(total, 7)


def games():
    for n in range(3, 7):
        grand = (1 << n) - 1
        sets = [tuple(i for i in range(n) if mask >> i & 1) for mask in range(grand + 1)]

        def instance(family, function, *, tag="", params=None, lex=False):
            return (f"{family}-{n}{tag}", family, params or {},
                    tuple(Q(function(s, group)) for s, group in enumerate(sets)), lex)

        # A complete basis of all normalized TU games at this n.
        for target in range(1, grand + 1):
            yield instance("unanimity", lambda s, _: s & target == target,
                           tag=f"-{target}", params={"target": target})

        yield instance("majority", lambda _, group: len(group) > n // 2, lex=n <= 4)
        weights = list(range(n, 0, -1))
        quota = sum(weights) // 2 + 1
        yield instance("weighted", lambda _, group: sum(weights[i] for i in group) >= quota,
                       params={"weights": weights, "quota": quota}, lex=n <= 4)
        yield instance("apex", lambda s, group: len(group) + (n - 3) * (s & 1) >= n - 1,
                       lex=n == 4)
        for left in range(1, n // 2 + 1):
            left_mask = (1 << left) - 1
            yield instance("glove", lambda s, _: min((s & left_mask).bit_count(),
                                                     (s & ~left_mask).bit_count()),
                           params={"left": left}, tag=f"-{left}", lex=n <= 4)

        # Cost games are negated to use the payoff convention everywhere.
        runways = [3, 5, 5, 8, 13, 17][:n]
        yield instance("airport", lambda _, group: -Q(max((runways[i] for i in group),
                                                          default=0), 3),
                       params={"thirds": runways})
        edges = {(a, b): 1 + ((a + 3) * (b + 5) + 3 * a * a) % 23
                 for a, b in combinations(range(n + 1), 2)}
        yield instance("tree", lambda _, group: -tree_cost(group, edges),
                       params={"sevenths": [[a, b, w] for (a, b), w in edges.items()]})

        def convex(_, group):
            linear = sum((-1) ** i * (i + 1) for i in group)
            pairs = sum((i + 1) * (j + 2) for i, j in combinations(group, 2))
            return Q(linear, 3) + Q(pairs, 5) + Q(max(0, len(group) - 2) ** 2, 7)

        yield instance("convex", convex)
        # Strictly increasing marginals even with a negative triple dividend.
        yield instance("signed", lambda s, group: Q(len(group) * (len(group) - 1), 2)
                       - Q((s & 7) == 7, 3))
        yield instance("nonmonotone", lambda s, _: (s & 3 == 1) + (s >> 2).bit_count())
        yield instance("unit-demand", lambda s, _: s != 0)

        if n <= 4:
            debts = [100, 200, 300] if n == 3 else [40, 70, 100, 120]
            for estate in ([100, 200, 300] if n == 3 else [160]):
                yield instance("bankruptcy", lambda _, group: max(
                    0, estate - sum(debts[i] for i in range(n) if i not in group)),
                    params={"claims": debts, "estate": estate}, tag=f"-{estate}", lex=True)
