"""The fixed inputs against which the public certificate bank is checked."""

from fractions import Fraction
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import contrasts, persistence


POWERS = (55, 80, 120)
STABILITY = ("rips", "cubical")
FIELDS = ("F2", "Q")


def ill_conditioned(power):
    return [1, 2, 2], [[[0, 0]], contrasts.matrix(power)]


def two_faces(matrix):
    (a, b), (c, d) = matrix
    cell = persistence.Cell
    return [cell("v", 0, 0), cell("a", 1, Fraction(1, 3)), cell("b", 1, 1),
            cell("x", 2, 2, (("a", a), ("b", c))),
            cell("y", 2, 3, (("a", b), ("b", d)))]


def filtrations():
    delta = Fraction(1, 8)
    cell = persistence.Cell
    square = [(0, 0), (1, 0), (1, 1), (0, 1)]
    moved = [(0, 0), (1, 0), (1 + delta, 1), (0, 1)]
    families = {
        "rips": persistence.rips(square),
        "rips_changed": persistence.rips(moved),
        "cubical": persistence.cubical([[0, 1, 0], [1, 4, 1], [0, 1, 0]]),
        "cubical_changed": persistence.cubical([[delta, 1, 0], [1, 4 - delta, 1],
                                                [0, 1 + delta, 0]]),
        "rp2": [cell("v", 0, 0), cell("a", 1, 1), cell("x", 2, 2, (("a", 2),))],
        "rational": two_faces([[Fraction(2, 3), Fraction(1, 5)],
                               [Fraction(-1, 3), Fraction(1, 7)]]),
    }
    for p in POWERS:
        families[f"large{p}"] = two_faces(contrasts.matrix(p))
    return families
