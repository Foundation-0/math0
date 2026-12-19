"""Concrete consequences beyond the general certificate checks."""

from fractions import Fraction as Q

from certificates import require, vector


def majority(v, phi, dual, e):
    # A > B > C > A under the three strict preference rankings.
    ranks = ("ABC", "BCA", "CAB")
    winners = [sum(1 << i for i, order in enumerate(ranks) if order.index(a) < order.index(b))
               for a, b in ("AB", "BC", "CA")]
    require(sorted(winners) == [3, 5, 6] and all(v[s] == 1 for s in winners),
            "Condorcet cycle")
    weights = vector(dual["weights"], 8)
    require(all(weights[s] == Q(1, 2) for s in winners)
            and sum(weights[s] * v[s] for s in winners) == Q(3, 2) > v[7] == 1,
            "majority obstruction")
    # Each player occurs twice, so the sum of pair excesses is 3 - 2x(N)
    # identically. In fact each pair excess equals the omitted player's share.
    for i in range(3):
        complement = 7 ^ (1 << i)
        require(sum((s >> i) & 1 for s in winners) == 2 and v[complement] == v[7],
                "majority incidence identity")
    require((sum(v[s] for s in winners) - 2 * v[7]) / 3 == Q(1, 3)
            and phi == (Q(1, 3),) * 3 and all(e[s] == Q(1, 3) for s in winners),
            "sharp blocking bound")


def check(row, v, phi, x):
    family = row["family"]
    n = len(phi)
    grand = len(v) - 1
    e = vector(row["phi_excess"], len(v))
    if row["name"] == "majority-3":
        majority(v, phi, row["balance"], e)
    if family == "unanimity":
        mask = row["params"]["target"]
        require(phi == tuple(Q((mask >> i) & 1, mask.bit_count()) for i in range(n)),
                "unanimity payoff")
    if family in {"unanimity", "airport", "convex", "signed", "bankruptcy"}:
        require(row["supermodular"], "expected a convex game")
    if family == "signed":
        require(row["dividends"][7] == "-1/3", "negative triple term")
    if family == "glove" and row["params"]["left"] == 1:
        # Singleton floors and all-but-one ceilings pin every right share.
        for i in range(1, n):
            bit = 1 << i
            require(v[bit] == v[-1] - v[grand ^ bit] == 0, "glove core bounds")
        require(x == (1,) + (0,) * (n - 1), "glove core point")
        require(v[3] + v[5] > v[1] + v[7] and not row["supermodular"], "glove witness")
        require(phi == (Q(n - 1, n),) + (Q(1, n * (n - 1)),) * (n - 1)
                and e[3] == Q(n - 2, n * (n - 1)) > 0, "glove deficit")
    if row["name"] == "glove-4-2":
        require(not row["supermodular"] and max(e) == 0, "nonconvex with Shapley in core")
    if family in {"nonmonotone", "unit-demand"}:
        require(v[3] < v[1] + v[2] and phi[0] < v[1] and x is None,
                "superadditivity and individual rationality failures")
        if family == "nonmonotone":
            require(v[3] < v[1] and phi[1] == Q(-1, 2), "negative share")
        else:
            require(all(v[s] <= v[s | (1 << i)] for s in range(len(v)) for i in range(n)),
                    "monotone counterexample")


def known_nucleoli():
    return {
        "majority-3": (Q(1, 3),) * 3,
        "majority-4": (Q(1, 4),) * 4,
        "apex-4": (Q(2, 5),) + (Q(1, 5),) * 3,
        "weighted-3": (1, 0, 0),
        "weighted-4": (Q(1, 3),) * 3 + (0,),
        "glove-3-1": (1, 0, 0),
        "glove-4-1": (1, 0, 0, 0),
        "glove-4-2": (Q(1, 2),) * 4,
        "bankruptcy-3-100": (Q(100, 3),) * 3,
        "bankruptcy-3-200": (50, 75, 75),
        "bankruptcy-3-300": (50, 100, 150),
        "bankruptcy-4-160": (20, 35, 50, 55),
    }
