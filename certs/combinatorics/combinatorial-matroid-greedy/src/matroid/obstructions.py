"""Small field obstructions, with ground elements indexing columns from zero."""

from fractions import Fraction
from itertools import combinations, product
from struct import pack, unpack

if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "matroid"

from .core import linear_rank, require


U24_COLUMNS = ((1, 0), (0, 1), (1, 1), (1, -1))
FANO_COLUMNS = (
    (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1),
)
FANO_DUAL_COLUMNS = (
    (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1),
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
)
NON_PAPPUS_LINES = (
    (0, 1, 2), (3, 4, 5),
    (0, 4, 6), (1, 3, 6),
    (0, 5, 7), (2, 3, 7),
    (1, 5, 8), (2, 4, 8),
)


def _u24():
    # Every rank-two representation can be written in a basis of its span.
    # Count labeled matrices, including zero vectors in the search space.
    searches = []
    for p, expected in ((2, 0), (3, 384)):
        found = tested = 0
        vectors = tuple(product(range(p), repeat=2))
        for cols in product(vectors, repeat=4):
            tested += 1
            found += all((a * d - b * c) % p for (a, b), (c, d) in combinations(cols, 2))
        require((tested, found) == (p**8, expected), "U24 enumeration failed")
        searches.append({"p": p, "tested": tested, "representations": found})

    for p in (3, 0):
        for mask in range(16):
            require(linear_rank(U24_COLUMNS, p, mask) == min(mask.bit_count(), 2),
                    "incorrect U24 witness")
    return {"kind": "obstruction", "name": "U24", "searches": searches,
            "columns_F3_and_Q": list(map(list, U24_COLUMNS))}


def _cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _meet(a, b, c, d):
    """Homogeneous intersection of projective lines ab and cd."""
    return _cross(_cross(a, b), _cross(c, d))


def _fano():
    cols = FANO_COLUMNS
    require(len(cols) == 7 and set(cols) == set(product(range(2), repeat=3)) - {(0, 0, 0)},
            "incomplete binary projective plane")
    ranks = [linear_rank(cols, 2, m) for m in range(128)]
    lines = {t for t in combinations(range(7), 3)
             if ranks[sum(1 << i for i in t)] == 2}
    require(lines == {(0, 1, 3), (2, 3, 6), (0, 2, 4), (1, 4, 6),
                      (1, 2, 5), (0, 5, 6), (3, 4, 5)}, "incorrect Fano lines")

    # Every triple of 0,1,2,6 is independent. Send 0,1,2 to the coordinate
    # points, then scale axes to send 6 (all coordinates nonzero) to (1,1,1).
    # Six lines force the remaining points up to nonzero column scalings.
    a, b, c, q = cols[0], cols[1], cols[2], cols[6]
    forced = (_meet(a, b, q, c), _meet(a, c, b, q), _meet(b, c, q, a))
    require(forced == cols[3:6], "incorrect Fano frame")
    det = _dot(forced[0], _cross(forced[1], forced[2]))
    require(det == -2, "Fano characteristic obstruction failed")
    primal = {
        "kind": "obstruction", "name": "F7", "columns_F2": list(map(list, cols)),
        "lines": list(map(list, sorted(lines))), "forced_line": [3, 4, 5],
        "determinants": {"F2": det % 2, "F3": det % 3, "F5": det % 5, "Q": det},
    }

    # These row spaces are mutual annihilators. Over any field, the
    # annihilator of a representation of the dual would represent F7.
    dual = FANO_DUAL_COLUMNS
    require(len(dual) == 7, "incorrect dual size")
    require(all(_dot(u, v) % 2 == 0 for u in zip(*cols) for v in zip(*dual)),
            "nonorthogonal Fano matrices")
    for m in range(128):
        require(linear_rank(dual, 2, m) == m.bit_count() + ranks[127 ^ m] - 3,
                "Fano complement rank mismatch")
    return primal, {"kind": "obstruction", "name": "F7-dual",
                    "columns_F2": list(map(list, dual)), "rank_masks": 128,
                    "annihilator": "F7", "required_characteristic": 2}


def _pappus_points(x, y):
    # No three of 0,1,3,4 lie on a line. Normalize these four as above.
    # Point 2 on 01 differs from 1, and point 5 on 34 differs from 3,
    # so their respective first coordinates can each be scaled to one.
    a, b, c = (1, 0, 0), (0, 1, 0), (1, x, 0)
    d, e, f = (0, 0, 1), (1, 1, 1), (1, 1, y)
    meets = (_meet(a, e, b, d), _meet(a, f, c, d), _meet(c, e, b, f))
    # Each meet has a unit coordinate, even after reduction to any field.
    require(meets == ((0, 1, 1), (1, x, x * y), (1, x + y - x * y, y)), "invalid meets")
    return (a, b, c, d, e, f) + meets


def _non_pappus():
    """Prove the extra incidence by exact polynomial interpolation.

    Each point is of degree at most one in each variable, hence every
    triple determinant has degree at most three in each. Four distinct
    integer samples per axis suffice over Q. A zero polynomial there has
    zero integer coefficients, so the identity survives in every field.
    """
    axis = (2, 3, 4, 5)
    triples = tuple(combinations(range(9), 3))
    forced = set(triples)
    for x, y in product(axis, repeat=2):
        points = _pappus_points(x, y)
        for i, j, k in triples:
            if _dot(points[i], _cross(points[j], points[k])):
                forced.discard((i, j, k))
    extra = (6, 7, 8)
    lines = set(NON_PAPPUS_LINES)
    require(len(lines) == 8 and extra not in lines and forced == lines | {extra},
            "Non-Pappus incidence obstruction failed")
    return {"kind": "obstruction", "name": "Non-Pappus",
            "lines": list(map(list, sorted(lines))), "forced_basis_on_line": list(extra),
            "frame": [0, 1, 3, 4], "degree_bounds": [3, 3], "axis": list(axis),
            "determinants_checked": len(triples) * len(axis)**2}


def _binary32(value):
    return unpack(">f", pack(">f", value))[0]


def _drift():
    # No input rounding. The division is dyadic and the product fits in
    # binary64 exactly before the explicit binary32 rounding step.
    cols = ((8192, 8191), (8193, 8192))
    (a, c), (b, d) = cols
    require(all(_binary32(x) == x for col in cols for x in col), "rounded input")
    pivot = d - Fraction(c, a) * b
    rounded = _binary32(d - _binary32(_binary32(c / a) * b))
    rank = linear_rank(cols, 0, 3)
    require(rank == 2 and pivot == Fraction(1, 8192) and rounded == 0,
            "binary32 rank collapse failed")
    return {"kind": "obstruction", "name": "binary32",
            "columns": list(map(list, cols)), "determinant": a * d - b * c,
            "exact_second_pivot": str(pivot), "binary32_second_pivot": int(rounded),
            "rational_rank": rank, "binary32_rank": 1 + int(rounded != 0)}


def obstruction_records():
    """Recompute the field witnesses and the negative numerical control."""
    return [_u24(), *_fano(), _non_pappus(), _drift()]


if __name__ == "__main__":
    import json

    print(json.dumps(obstruction_records(), sort_keys=True))
