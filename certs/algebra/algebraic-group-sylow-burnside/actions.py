"""Construct colour-action certificates from coordinates and cycle decompositions."""

from collections import Counter
from itertools import permutations, product
from math import gcd
from sys import float_info


def polygon(n, dihedral):
    return [tuple((a * i + b) % n for i in range(n))
            for a in ((1, -1) if dihedral else (1,))
            for b in range(n)]


def sign(p):
    inversions = sum(i > j for position, i in enumerate(p) for j in p[position + 1:])
    return (-1) ** inversions


def cube():
    """Determinant +1 signed permutations on the normals +x,-x,+y,-y,+z,-z."""
    for axes in permutations(range(3)):
        for signs in product((1, -1), repeat=3):
            if sign(axes) * signs[0] * signs[1] * signs[2] == 1:
                yield tuple(2 * axes[i] + int(signs[i] * s < 0)
                            for i in range(3) for s in (1, -1))


def cycle_type(p):
    unseen = set(range(len(p)))
    lengths = []
    while unseen:
        i = min(unseen)
        length = 0
        while i in unseen:
            unseen.remove(i)
            length += 1
            i = p[i]
        lengths.append(length)
    return tuple(sorted(lengths))


def action(name, permutations_on_sites):
    perms = sorted(permutations_on_sites)
    types = [cycle_type(p) for p in perms]
    terms = sorted(Counter(types).items())
    counts = []
    for k in range(2, 6):
        fixed = [k ** len(lengths) for lengths in types]
        numerator = sum(m * k ** len(lengths) for lengths, m in terms)
        orbits, remainder = divmod(numerator, len(perms))
        if remainder or numerator != sum(fixed):
            raise ArithmeticError(f"{name} inconsistent cycle index")
        counts.append({"k": k, "fixed": fixed, "orbits": orbits})
    return {
        "name": name,
        "degree": len(perms[0]),
        "perms": [list(p) for p in perms],
        "cycle_index": [{"lengths": list(t), "count": m} for t, m in terms],
        "counts": counts,
    }


def precision_case(dihedral):
    """Two deliberately inexact evaluations, stored as integer-valued readings."""
    shape = (float_info.radix, float_info.mant_dig, float_info.max_exp, float_info.rounds)
    if shape != (2, 53, 1024, 1):
        raise ArithmeticError("binary64 round-to-nearest required")
    cycles = [gcd(24, shift) for shift in range(24)]
    if dihedral:
        # i -> shift - i fixes two opposite vertices for even shift, none for odd.
        cycles.extend([13, 12] * 12)
    terms = [6 ** c for c in cycles]
    numerator = sum(terms)
    order = len(terms)
    orbits, remainder = divmod(numerator, order)
    if remainder:
        raise ArithmeticError("invalid orbit count")
    averaged = int(float(numerator) / order)
    accumulator = 0.0
    for term in terms:
        accumulator += float(term)
    sequential = int(accumulator / order)
    return {
        "name": "D24" if dihedral else "C24",
        "k": 6, "numerator": numerator, "orbits": orbits,
        "binary64": averaged, "error": averaged - orbits,
        "sequential": sequential, "sequential_error": sequential - orbits,
    }


def datasets():
    actions = [action(f"{family}{n}", polygon(n, family == "D"))
               for family in ("C", "D") for n in range(3, 9)]
    actions.append(action("cube", cube()))
    actions.append(action("tetrahedron", (p for p in permutations(range(4)) if sign(p) == 1)))
    return {"actions": actions, "precision": [precision_case(False), precision_case(True)]}
