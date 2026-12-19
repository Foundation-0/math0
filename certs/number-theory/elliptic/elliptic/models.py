"""Integral Weierstrass models and exact invariants."""

from fractions import Fraction
from typing import NamedTuple


CURVES = {
    "11a1": (0, -1, 1, -10, -20),
    "32a1": (0, 0, 0, 4, 0),
    "32a2": (0, 0, 0, -1, 0),
    "27a1": (0, 0, 1, 0, -7),
    "36a1": (0, 0, 0, 0, 1),
    "37a1": (0, 0, 1, -1, 0),
    "389a1": (0, 1, 1, -2, 0),
    "5077a1": (0, 0, 1, -7, 6),
}


def require(condition, message="certificate failed"):
    if not condition:
        raise ValueError(message)


class Invariants(NamedTuple):
    b2: int
    b4: int
    b6: int
    b8: int
    c4: int
    c6: int
    delta: int

    @property
    def j(self):
        return Fraction(self.c4**3, self.delta)


def invariants(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1**2 + 4 * a2
    b4 = a1 * a3 + 2 * a4
    b6 = a3**2 + 4 * a6
    b8 = a1**2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3**2 - a4**2
    c4 = b2**2 - 24 * b4
    c6 = -b2**3 + 36 * b2 * b4 - 216 * b6
    delta = -b2**2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    require(4 * b8 == b2 * b6 - b4**2, "inconsistent b8")
    require(c4**3 - c6**2 == 1728 * delta, "discriminant identity")
    require(delta != 0, "singular model")
    return Invariants(b2, b4, b6, b8, c4, c6, delta)


def rows():
    for name, a in CURVES.items():
        inv = invariants(a)
        data = (*a, *inv, inv.j.numerator, inv.j.denominator)
        yield f"model {name} " + " ".join(map(str, data))
