"""Exact certificates for a threshold applied to rounded singular values.

Start from the Smith bases of each degree-q attaching map. Add M times
the penultimate column to the last, then c times the final pivot row to
the first zero row. Both operations are integral changes of basis. The
nontrivial singular values now come from the displayed three-by-two block.
"""

from fractions import Fraction


def _value(word):
    """Decode a positive normal binary32 word as a dyadic rational."""
    exponent, mantissa = divmod(word, 1 << 23)
    return ((1 << 23) + mantissa) * Fraction(2) ** (exponent - 150)


def _nearest(compare):
    """compare(x) has the sign of target - x. Search in positive word order."""
    low, high = 1 << 23, (255 << 23) - 1
    if compare(_value(low)) <= 0 or compare(_value(high)) >= 0:
        raise ValueError("expected a positive normal result in the interior")
    while high - low > 1:
        middle = (low + high) // 2
        if compare(_value(middle)) > 0:
            low = middle
        else:
            high = middle
    side = compare((_value(low) + _value(high)) / 2)
    return high if side > 0 or (side == 0 and high % 2 == 0) else low


def _record(q, m, c):
    rows, cols = 12 * q + 3, 9 * q
    block = [[1, m], [0, q], [0, q * c]]
    determinant = q * q * (1 + c * c)
    trace = 1 + m * m + determinant

    # The characteristic polynomial of the Gram block at x squared.
    # Its value at 1 is -m squared, separating the two positive roots.
    def polynomial(x):
        return x ** 4 - trace * x * x + determinant

    small = _nearest(lambda x: polynomial(x) if x < 1 else -1)
    large = _nearest(lambda x: -polynomial(x) if x > 1 else 1)
    tolerance = Fraction(rows, 1 << 23) * _value(large)
    threshold = _nearest(lambda x: tolerance - x)
    unit = 127 << 23
    rank = sum(w > threshold for w in [small, large] + [unit] * (cols - 2))
    return {
        "complex": f"moore_{q}",
        "shape": [rows, cols],
        "smith": [1] * (cols - 1) + [q],
        "column_shear": m,
        "row_shear": c,
        "block": block,
        "trace": trace,
        "det_gram_block": determinant,
        "sigma_min_bits": small,
        "sigma_max_bits": large,
        "threshold_bits": threshold,
        "rank_exact": cols,
        "nullity_exact": 0,
        "rank_f2": cols - 1 + q % 2,
        "nullity_f2": 1 - q % 2,
        "rank_binary32": rank,
        "nullity_binary32": cols - rank,
    }


def records():
    # To find such shears, increase c and choose the largest positive M
    # with (1 + M² + D)² < D (r + 1/r)², D = q² (1 + c²), r = rows / 2²³.
    # This puts the exact ratio just above r. Keep a pair if the rounded
    # smallest singular value coincides with the rounded threshold.
    return [_record(2, 33386, 1815), _record(3, 11485, 205), _record(6, 27246, 1181)]
