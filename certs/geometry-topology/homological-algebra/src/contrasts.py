"""Two-cell integer boundaries whose distinct entries coalesce in binary64."""

import math
import sys
from fractions import Fraction


def matrix(power):
    n = 2 ** power
    return [[n, n], [n, n + 2]]


def _ranks(a, b, c, d):
    # A Givens rotation of the first column gives the two QR diagonals.
    r = math.hypot(a, c)
    qr = (r, abs((a / r) * d - (c / r) * b))
    # For a real 2x2 matrix the sum and absolute difference of these norms
    # equal twice the singular values, in descending order.
    u = math.hypot(a + d, c - b)
    v = math.hypot(a - d, c + b)
    sv = ((u + v) / 2, abs(u - v) / 2)
    cutoff = 2 * sys.float_info.epsilon * sv[0]
    return sum(x > cutoff for x in qr), sum(x > cutoff for x in sv)


def observe(power):
    if sys.float_info.mant_dig != 53 or sys.float_info.radix != 2:
        raise RuntimeError("requires binary64")
    (a, b), (c, d) = matrix(power)
    x, y, z, w = map(float, (a, b, c, d))
    qr, svd = _ranks(x, y, z, w)
    # Reduce the second face against the first one at its bottom entry.
    residual = y - (w / z) * x
    return {"det": a * d - b * c, "rounded_increment": int(w - z),
            "qr_rank": qr, "svd_rank": svd, "float_low": [2, 1 if residual else -1],
            "exact_residual": str(b - Fraction(d, c) * a)}


def verify(power, observation, integral, rational):
    """Tie the measured contrast to separately verified integral and Q proofs."""
    n = 1 << power
    expected = {"det": 2 * n, "rounded_increment": 0, "qr_rank": 1, "svd_rank": 1,
                "float_low": [2, -1], "exact_residual": "-2"}
    if (type(observation) is not dict or observation != expected or
            any(type(observation[k]) is not type(v) for k, v in expected.items()) or
            any(type(i) is not int for i in observation["float_low"]) or
            observation != observe(power)):
        raise ValueError("rank contrast")
    if (integral["betti"] != [1, 0, 0] or integral["torsion"] != [[], [2, n], []]
            or rational["low"] != [-1, -1, -1, 2, 1]):
        raise ValueError("incorrect exact rank or torsion")
