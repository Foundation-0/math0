"""Unnormalized Gegenbauer basis, exact triangular conversion and sign proofs."""

from fractions import Fraction as Q
from math import gcd


def gegenbauer(dimension, degree):
    """Return C_0 through C_degree in ascending monomial order."""
    if dimension < 3 or degree < 1:
        raise ValueError("invalid dimension or degree")
    alpha = Q(dimension - 2, 2)
    rows = [[Q(1)], [Q(0), 2 * alpha]]
    for k in range(2, degree + 1):
        # k C_k = 2(k+alpha-1)t C_{k-1} - (k+2alpha-2) C_{k-2}
        p = [Q(0)] + [2 * (k + alpha - 1) * x / k for x in rows[-1]]
        for i, x in enumerate(rows[-2]):
            p[i] -= (k + 2 * alpha - 2) * x / k
        rows.append(p)
    return rows


def expand(poly, basis):
    """Back-substitute from the leading coefficient."""
    residual = list(poly)
    result = [Q(0)] * len(poly)
    for k in reversed(range(len(poly))):
        result[k] = Q(residual[k], basis[k][k])
        for i, x in enumerate(basis[k]):
            residual[i] -= x * result[k]
    if any(residual):
        raise ValueError("incomplete Gegenbauer expansion")
    return result


def factors(d):
    if d not in (8, 24):
        raise ValueError("unknown sharp dimension")
    interior = [Q(-1, 2), Q(0)]
    if d == 24:
        interior += [Q(-1, 4), Q(1, 4)]
    return [Q(-1), Q(1, 2)] + 2 * interior


def construct(d):
    """Generate a witness from its contact constraints, without assuming the bound."""
    poly = [Q(1)]
    for root in factors(d):
        poly = [b - root * a for a, b in zip(poly + [0], [0] + poly)]
    coeff = expand(poly, gegenbauer(d, len(poly) - 1))
    return [x / coeff[0] for x in coeff]


def evaluate(poly, t):
    value = Q(0)
    for c in reversed(poly):
        value = t * value + c
    return value


def verify_polynomial(d, pairs):
    """Check a supplied expansion, including exact root multiplicities."""
    roots = factors(d)
    if len(pairs) != len(roots) + 1:
        raise ValueError("polynomial degree")
    coeff = []
    for num, den in pairs:
        if den <= 0 or gcd(num, den) != 1:
            raise ValueError("unreduced coefficient")
        coeff.append(Q(num, den))
    if coeff[0] != 1 or min(coeff) < 0:
        raise ValueError("Gegenbauer normalization or positivity")
    poly = [Q(0)] * len(coeff)
    for c, row in zip(coeff, gegenbauer(d, len(roots))):
        for j, x in enumerate(row):
            poly[j] += x * c
    if any(evaluate(poly, t) > 0 for t in set(roots)):
        raise ValueError("positive at a contact angle")
    quotient = poly.copy()
    for t in roots:
        # Synthetic division proves divisibility in Q[t], including double roots.
        carry = quotient.pop()
        for i in reversed(range(len(quotient))):
            quotient[i], carry = carry, quotient[i] + t * carry
        if carry:
            raise ValueError("factorization remainder")
    if len(quotient) != 1 or quotient[0] <= 0:
        raise ValueError("nonpositive leading factor")
    bound = evaluate(poly, Q(1))
    if bound != {8: 240, 24: 196560}[d]:
        raise ValueError("unexpected upper bound")
    return {
        "bound": int(bound),
        "gegenbauer": list(map(str, coeff)),
        "monomial": list(map(str, poly)),
        "factors": list(map(str, sorted(roots))),
        "leading": str(quotient[0]),
    }
