"""Exact simplex on the balanced-collection polytope. No feasibility oracle."""

from fractions import Fraction as Q


def solve(v):
    """Return an optimal cover, balanced dual and (if possible) core point.

    Starting basis = singleton incidence columns. Maintain B^-1 by row
    operations, use Bland's rule for degenerate pivots. Grand coalition
    excluded from both linear programs.
    """
    grand = len(v) - 1
    n = grand.bit_length()
    if (n < 2 or grand != (1 << n) - 1 or v[0] != 0
            or any(type(x) not in (int, Q) for x in v)):
        raise ValueError("invalid game")
    players = range(n)
    basis = [1 << i for i in players]
    inverse = [[Q(i == j) for j in players] for i in players]
    proper = range(1, grand)
    while True:
        prices = [sum(v[basis[j]] * inverse[j][i] for j in players)
                  for i in players]
        basic = [sum(row) for row in inverse]
        entering = next((s for s in proper
                         if v[s] > sum(prices[i] for i in players if s >> i & 1)), None)
        if entering is None:
            break
        column = [sum(row[i] for i in players if entering >> i & 1)
                  for row in inverse]
        _, _, r = min((basic[j] / column[j], basis[j], j)
                      for j in players if column[j] > 0)
        inverse[r] = [a / column[r] for a in inverse[r]]
        for j in players:
            if j != r and column[j]:
                inverse[j] = [a - column[j] * b for a, b in zip(inverse[j], inverse[r])]
        basis[r] = entering

    weights = [Q(0)] * len(v)
    for mask, amount in zip(basis, basic):
        weights[mask] = amount
    slack = v[-1] - sum(prices)
    x = None if slack < 0 else [prices[0] + slack, *prices[1:]]
    return {"cover": list(map(str, prices)), "weights": list(map(str, weights)),
            "gap": str(-slack), "core": None if x is None else list(map(str, x))}
