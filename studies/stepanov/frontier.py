"""Generate and independently check the curve and Diophantine comparisons."""

from fractions import Fraction
from math import isqrt

import curvecheck
import curves
import indices
import pade
import padecheck
from field import Field


def annotate(row):
    """Translate bounds on x-coordinates into projective point intervals."""
    q, g, b = row["q"], row["g"], row["branches"]
    cover = 2 if row["kind"] == "square" else row["p"]
    groups = [("raw", "baseline"), ("plain", "unshifted"), ("best", "optimized")]
    if "kernel" in row:
        groups.append(("kernel", "before_split"))
    for group, label in groups:
        first, *rest = row[group]
        lower = max(0, q - b - sum(w["bound"] for w in rest))
        row[label] = [1 + b + cover * x for x in (lower, first["bound"])]

    # First two ranges of Oesterlé's explicit formula.
    if 2 * g**2 > q * (q - 1)**2:
        raise ValueError("outside the two implemented Oesterlé ranges")
    weil = isqrt(4 * g**2 * q)
    serre = g * isqrt(4 * q)
    row["weil"] = [q + 1 - weil, q + 1 + weil]
    row["serre"] = [q + 1 - serre, q + 1 + serre]
    disc = g**2 + 4 * g * q * (q - 1 + 2 * g)
    row["ihara"] = q + 1 + (isqrt(disc) - g) // 2
    row["oesterle"] = min(row["weil"][1], row["ihara"])
    width = row["optimized"][1] - row["optimized"][0]
    row["width_ratios"] = [str(Fraction(width, 2 * r)) for r in (weil, serre)]
    return row


def checked_sweep():
    rows = curves.sweep()
    for row in rows:
        annotate(row)
        orders = {}
        row["count"] = curvecheck.verify(row, orders)
        row["orders"] = orders
        curvecheck.check_comparisons(row)
    measures = pade.sweep()
    for row in measures:
        row["convergent64"] = padecheck.verify(row)
    thresholds = [
        [k, sign, str(t), pade.crossover(k, sign, t, grid=False), pade.crossover(k, sign, t)]
        for k, sign, targets in ((3, -1, (3, Fraction(5, 2))), (4, 1, (4, 3, Fraction(5, 2))))
        for t in targets
    ]
    index = indices.dyson()
    padecheck.verify_dyson(index)
    joint = indices.simultaneous()
    padecheck.verify_simultaneous(joint)
    collapse = []
    for p in sorted({r["p"] for r in rows}):
        field = Field(p)
        xp = [0] * p + [1]
        ordinary = xp
        for _ in range(p):
            ordinary = field.hasse(ordinary, 1)
        hasse = field.hasse(xp, p)
        if ordinary != [0] or hasse != [1]:
            raise ArithmeticError("incorrect characteristic-p derivatives")
        collapse.append([p, ordinary[0], hasse[0]])
    return dict(curves=rows, measures=measures, thresholds=thresholds,
                dyson=index, simultaneous=joint, collapse=collapse)
