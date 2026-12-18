"""Expand the intensity and product tests over the rationals."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial as fac
import json
from pathlib import Path


def load():
    return json.loads(Path(__file__).with_name("rows.json").read_text(encoding="utf-8"))


def laguerre(i):
    # Coefficient of s^j in the monic polynomial of degree i.
    row = [Q(1)]
    for j in range(i, 0, -1):
        row.append(-row[-1] * j * (2*j - 1) / (4*(i-j+1)))
    return row[::-1]


@cache
def power_sum(n):
    """s^n + v^n in S=s+v and V=sv, indexed by the power of V."""
    if n < 2:
        return (2 - n,)
    a = list(power_sum(n-1))
    if n % 2 == 0:
        a.append(0)
    for i, x in enumerate(power_sum(n-2), 1):
        a[i] -= x
    return tuple(a)


@cache
def product(i, j):
    # Represent 2*4^(i+j)*P_ij in S and V, with integral coefficients.
    coeff = defaultdict(int)
    for a, x in enumerate(laguerre(i)):
        for b, y in enumerate(laguerre(j)):
            weight = x*y*4**(i+j)
            if weight.denominator != 1:
                raise AssertionError("uncleared Laguerre denominator")
            for h, c in enumerate(power_sum(abs(a-b))):
                coeff[abs(a-b)-2*h, min(a, b)+h] += c * weight.numerator
    return [(a, i, c) for (a, i), c in coeff.items() if c]


def expand(rows):
    strict = list(combinations(range(9), 2))
    positions = {1: [(i, i) for i in range(8)] + strict, -1: strict,
                 0: list(combinations_with_replacement(range(6), 2))[:-1]}
    denom = 10**32
    means = Q()
    grams = defaultdict(int)
    for row, sign in zip(rows, [1, 1, -1, -1, 0], strict=True):
        coords = {}
        for (i, j), v in zip(positions[sign], row, strict=True):
            if type(v) is not int:
                raise AssertionError("nonintegral input")
            coords[i, j] = v
            if sign and i != j:
                coords[j, i] = sign*v
        if sign:
            means += sum(Q(v*fac(2*i), 16**i*denom) for (i, j), v in coords.items() if i == j)**2
        for (i, j), x in coords.items():
            for (k, l), y in coords.items():
                left, right = ((i, l), (j, k)) if sign else ((i, j), (k, l))
                key = tuple(sorted((tuple(sorted(left)), tuple(sorted(right)))))
                grams[key] += x*y

    ell = defaultdict(int)
    # Clear the scales of both polynomials and the powers of two in the moment recurrence.
    facts = [fac(i) for i in range(33)]
    for ((i, j), (k, l)), w in grams.items():
        for a, h, u in product(i, j):
            for b, g, v in product(k, l):
                z = 2*(g+h)
                ell[min(g, h), max(g, h)] += (u*v*w*(facts[z+a+b]//facts[z])) << (
                    96 - 2*(i+j+k+l) - a - b)
    return [str(means), [[i, j, str(Q(value, (denom * 2**49)**2))]
                         for (i, j), value in sorted(ell.items()) if value]]


def bound(expansion):
    B = Q(expansion[0])
    coeff = {(i, j): Q(c) for i, j, c in expansion[1]}
    error = sum(abs(c)*4*(fac(i)*fac(j))**2*2**(i+j)
                for (i, j), c in coeff.items() if i+j)
    D = coeff[0, 0]+error
    if not (0 < D and B*1000000 > 1093768*D):
        raise AssertionError("moment bound")
    return B, D, error
