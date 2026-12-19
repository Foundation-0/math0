"""Strict half-plane and disk tests. All polynomials run constant term first."""

from fractions import Fraction as F
from math import comb, gcd, lcm


def routh_table(coefficients):
    """Rows in descending powers, stopping at the first nonpositive pivot."""
    a = tuple(coefficients)
    if len(a) < 2 or not a[-1] or any(type(c) not in (F, int) for c in a):
        raise ValueError("expected a nonconstant exact polynomial")
    a = [F(c) if a[-1] > 0 else -F(c) for c in reversed(a)]
    rows = [tuple(a[::2]), tuple(a[1::2])]
    while len(rows) < len(a) and rows[-1][0] > 0:
        top, bottom = rows[-2:]
        scale = top[0] / bottom[0]
        padded = bottom + (F(0),)
        rows.append(tuple(top[j] - scale * padded[j] for j in range(1, len(top))))
    return tuple(rows)


def routh(coefficients):
    """Strict Routh test. A zero pivot precludes strict stability."""
    rows = routh_table(coefficients)
    return all(row[0] > 0 for row in rows)


def bareiss(matrix):
    """Integer determinant with exact pivot divisions and row exchanges."""
    a = [list(row) for row in matrix]
    n = len(a)
    if any(len(row) != n or any(type(x) is not int for x in row) for row in a):
        raise ValueError("expected a square integer matrix")
    if not n:
        return 1
    divisor = parity = 1
    for j in range(n - 1):
        if a[j][j] == 0:
            swap = next((i for i in range(j + 1, n) if a[i][j]), None)
            if swap is None:
                return 0
            a[j], a[swap] = a[swap], a[j]
            parity = -parity
        pivot = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                q, r = divmod(a[i][k] * pivot - a[i][j] * a[j][k], divisor)
                if r:
                    raise ArithmeticError("inexact Bareiss division")
                a[i][k] = q
        divisor = pivot
    return parity * a[-1][-1]


def hurwitz_minors(coefficients, *, odd=False):
    """Leading determinants of the Hurwitz matrix after leading-sign correction."""
    a = tuple(coefficients)
    if len(a) <= 1 or any(type(x) not in (int, F) for x in a) or a[-1] == 0:
        raise ValueError("invalid Hurwitz polynomial")
    scale = lcm(*(x.denominator for x in a))
    n = len(a) - 1
    # H_ij = b_(2j-i) in one-based indices and descending coefficients b.
    b = [int(x * scale) * (1 if a[-1] > 0 else -1) for x in a[::-1]]
    h = [[b[2*j-i] if 0 <= 2*j-i <= n else 0 for j in range(1, n+1)]
         for i in range(1, n+1)]
    return tuple(F(bareiss(row[:k] for row in h[:k]), scale**k)
                 for k in range(1, n+1, 2 if odd else 1))


def lienard_chipart(coefficients):
    """Independent coefficient and odd-minor positivity test."""
    a = tuple(coefficients)
    determinants = hurwitz_minors(a, odd=True)
    return all(x * a[-1] > 0 for x in a) and all(det > 0 for det in determinants)


def hurwitz(coefficients):
    """Cross-check the two strict continuous-time decisions."""
    a = tuple(coefficients)
    stable = routh(a)
    if stable != lienard_chipart(a):
        raise ArithmeticError("continuous-time decisions disagree")
    return stable


def jury_table(coefficients):
    """Jury–Marden forward rows. The partner of each row is its reversal."""
    a = tuple(coefficients)
    if len(a) < 2 or any(type(x) not in (int, F) for x in a) or not a[-1]:
        raise ValueError("invalid Jury polynomial")
    scale = lcm(*(x.denominator for x in a))
    row = tuple(int(x * scale) for x in a)
    rows = []
    while len(row) > 1:
        rows.append(row)
        if abs(row[0]) >= abs(row[-1]):
            break
        # Coefficients of (lead*p - constant*reverse(p))/z.
        raw = [row[-1] * x - row[0] * y for x, y in zip(row[1:], row[-2::-1], strict=True)]
        content = gcd(*raw)
        row = tuple(x // content for x in raw)
    return tuple(rows)


def jury(coefficients):
    rows = jury_table(coefficients)
    return all(abs(row[0]) < abs(row[-1]) for row in rows)


def cayley_polynomial(coefficients):
    """Expand (1-s)^n p((1+s)/(1-s)) by the binomial theorem."""
    a = tuple(coefficients)
    if len(a) <= 1 or any(type(c) not in (int, F) for c in a) or a[-1] == 0:
        raise ValueError("invalid Cayley polynomial")
    n = len(a) - 1
    result = [F(0)] * (n + 1)
    for k, coefficient in enumerate(a):
        for i in range(k + 1):
            for j in range(n - k + 1):
                result[i+j] += coefficient * comb(k, i) * comb(n-k, j) * (-1)**j
    return tuple(result)


def cayley(coefficients):
    b = cayley_polynomial(coefficients)
    return bool(b[-1]) and hurwitz(b)


def schur(coefficients):
    """Cross-check strict discrete-time decisions, including a pole at −1."""
    a = tuple(coefficients)
    stable = jury(a)
    if stable != cayley(a):
        raise ArithmeticError("discrete-time decisions disagree")
    return stable
