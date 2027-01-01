"""Exact bounds for the triangle and low-neighbor criterion in CREDITS.md."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def lower(w):
    """Lower bound for 2^(w/4) by integer bisection."""
    exponent = Q(w) / 4
    scale = 100000
    n, d = exponent.numerator, exponent.denominator
    target = (1 << n) * scale**d
    low, high = 0, 4*scale
    while high - low > 1:
        mid = (low + high) // 2
        if mid**d <= target:
            low = mid
        else:
            high = mid
    require(low**d <= target < high**d, w)
    return Q(low, scale)


T = lower(1)
UP = T + Q(1, 100000)
B = Q(49, 25)
PRICE = dict(O=T, L=lower(2), B=lower(B), C=lower(Q(23, 8)), T=lower(Q(36, 25)), R=lower(Q(5, 4)))


def entropy():
    # Types C with c+l >= 13 are covered by the analytic tail.
    count = 0
    for total in range(2, 13):
        for c in range(1, total+1):
            ell = total - c
            w = B if total == 2 else Q(6*total+5, 8)
            if c == 1 and ell == 1:
                continue  # L unchanged
            for d in range(c+5-ell):
                patterns = 2**d + sum(comb(d, i) for i in range(c+1))
                # Strict entropy comparison. All log terms are base two.
                # a = d+1-log2(patterns). Multiply by 28*(d+1)*denom(w).
                scale = 28 * (d+1) * w.denominator
                excess = max(d-6, 0)
                left = 2**(scale + (excess-d-1)*(scale//7) + ell*(scale//(d+1)))
                left *= patterns**(scale//7)
                right = 2**(w.numerator*(scale//(4*w.denominator)))
                right *= (2**ell + d+1)**(scale//(d+1))
                require(left < right, (c, ell, d))
                count += 1
    require(4 + Q(4*11, 7) < Q(6*13+5, 8), "tail")
    print(f"Verified {count} strict entropy comparisons and the tail")


def margin(pivot, row):
    b = PRICE[pivot]
    p = b-1
    goal = p + (b/2 if pivot == "L" else b)
    scale = Q(1)
    for neighbor in row:
        scale /= PRICE[neighbor]
    outside = 0
    if pivot == "O":
        outside = max(0, row.count("O") - 1)
        if row in ("O", "OL", "OB"):
            outside = 1
    h = row.count("B")
    cost = max(scale * (1+h) * UP**2 / 2,
               scale + h * max(scale - p*(4/UP**2 - 2), scale*(UP**2 - 1)))
    for kind in row:
        if kind in ("O", "R"):
            cost += max(0, scale/T**outside - p)
        elif kind == "L":
            cost += max(0, scale-p/2)
        elif kind == "C":
            cost += scale
    if pivot == "O" and row in ("OO", "OL"):
        lam = Q(1) if row == "OO" else Q(1, 2)
        u = scale/T - p
        v = scale/(T if row == "OO" else 1) - p*lam
        cost = scale + max(0, u, v, u+v-p*lam)
    return goal-cost


def verify():
    entropy()
    # B is cheaper by 1/25 in the adjacent OB case.
    require(3+2*UP**2 < 6*PRICE["B"]/UP**2 and UP**2 < 2*PRICE["B"]/UP**2,
            "OOB")
    for pivot, choices, first in [("R", "RLBC", 0), ("T", "OLBC", 0), ("O", "OLBC", 0), ("L", "LBC", 2)]:
        rows = ["".join(row) for d in range(first, 6)
                for row in combinations_with_replacement(choices, d)]
        gap, row = min((margin(pivot, row), row) for row in rows)
        require(gap > 0, (pivot, row))
        print(f"Pivot {pivot}, {len(rows)} rows, worst {row}, margin >= {gap*10000//1}/10000")
    for ell, beta in enumerate([0, Q(2, 3), Q(5, 7), Q(1, 3), 0]):
        if ell:
            require(2/(1+Q(2)**(-ell)) < lower(ell+beta), "leaf")
    print("Four leaf costs verified")


if __name__ == "__main__":
    verify()
