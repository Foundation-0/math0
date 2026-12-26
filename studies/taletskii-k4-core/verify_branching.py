"""Exact upper bounds on the pivot costs from BRANCHING.md."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement

LO, HI = Q(11892, 10000), Q(11893, 10000)


def require(test, label):
    if not test:
        raise ValueError(label)


def margin(leaves, row):
    """Return a rational lower bound for the margin at t = 2^(1/4)."""
    p = LO ** (leaves + 1) - 1
    goal = p + LO ** (leaves + 1) / 2**leaves
    g = sum({"O": 1, "L": 2, "B": 2, "C": 3}[kind] for kind in row)
    scale = LO ** (-g)
    outside = max(0, row.count("O") - 1)
    if row in ("O", "OL", "OB"):
        outside = 1
    h = row.count("B")
    # Combined no-neighbor and B contributions, net of p times singleton terms.
    penalty = max(scale * (1 + h) * HI**2 / 2,
                  scale + h * max(scale - p * (4 / HI**2 - 2), scale * (HI**2 - 1)))
    for kind in row:
        if kind == "O":
            penalty += max(0, scale / LO**outside - p)
        elif kind == "L":
            penalty += max(0, scale - p / 2)
        elif kind == "C":
            penalty += scale
    if row in ("OO", "OL"):
        # Maximize over q_u,q_v in [0,1], with a deduction for both.
        lam = Q(1) if row == "OO" else Q(1, 2)
        u = scale / LO - p
        v = scale / (LO if row == "OO" else 1) - p * lam
        penalty = scale + max(0, u, v, u + v - p * lam)
    return goal - penalty


def verify():
    require(LO**4 < 2 < HI**4, "root enclosure")
    require(Q(4, 3) < LO**2, "isolated edge")
    require(3 + 2*HI**2 < 6 and HI**2 < 2, "OOB triangle")
    require(Q(7, 1) == 2 * Q(7, 2), "OOL equality")
    # Adjacent OL with both neighbors reaching outside the triangle.
    s = LO**(-3)
    p = LO - 1
    require(s + max(0, s / LO - p) + max(0, s / LO - p/2) < p + LO,
            "adjacent OL")
    for leaves, types, degrees in ((0, "OLBC", range(6)), (1, "LBC", range(2, 6))):
        count = 0
        for d in degrees:
            bounds = [(margin(leaves, "".join(row)), "".join(row))
                      for row in combinations_with_replacement(types, d)]
            gap, worst = min(bounds)
            count += len(bounds)
            require(gap > 0, (leaves, worst, gap))
            print(f"l={leaves}, d={d}, worst={worst or 'empty'}, margin >= {gap * 10000 // 1}/10000")
        print(f"{count} rows verified for l={leaves}")
    for leaves, price in enumerate((0, 2, 2, 1, 0)):
        if leaves:
            activity = Q(1, 2**leaves)
            require(HI**(-price) >= activity, "activity direction")
            require(1 + LO**(-price) < LO**leaves * (1 + activity), "leaf price")
    print("Four leaf prices verified")
    require(7**4 > 2**3 * 4**4, "triangle obstruction")


if __name__ == "__main__":
    verify()
