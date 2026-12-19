"""Coefficient oracle A. Only the three-term relations enter here."""

from fractions import Fraction as Q


def family(kind, n, alpha=0, beta=0):
    """Return degrees 0 to n inclusive, constant term first in each tuple."""
    if kind not in ("T", "U", "P", "J") or n < 0:
        raise ValueError("invalid family or degree")
    if min(alpha, beta) < 0 or (kind != "J" and (alpha or beta)):
        raise ValueError("nonnegative parameters belong to J only")
    rows = [(Q(1),)]
    if not n:
        return tuple(rows)
    s = alpha + beta
    if kind == "J":
        rows.append((Q(alpha - beta, 2), Q(s + 2, 2)))
    else:
        rows.append((Q(0), Q(2 if kind == "U" else 1)))
    for k in range(1, n):
        # d p_{k+1} = (a x + b) p_k - c p_{k-1}.
        if kind in ("T", "U"):
            a, b, c, d = 2, 0, 1, 1
        elif kind == "P":
            a, b, c, d = 2*k + 1, 0, k, k + 1
        else:
            t = 2*k + s
            a = (t + 1) * t * (t + 2)
            b = (t + 1) * (alpha**2 - beta**2)
            c = 2 * (k + alpha) * (k + beta) * (t + 2)
            d = 2 * (k + 1) * (k + 1 + s) * t
        next_row = [Q(0)] * (k + 2)
        for j, value in enumerate(rows[-1]):
            next_row[j + 1] += a * value
            next_row[j] += b * value
        for j, value in enumerate(rows[-2]):
            next_row[j] -= c * value
        rows.append(tuple(value / d for value in next_row))
    return tuple(rows)
