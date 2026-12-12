"""Check the Smith equivalences and rounding cells without computing an SVD."""

from fractions import Fraction


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _match(actual, expected, field):
    """JSON integers must be genuine integers, including inside matrices."""
    _require(type(actual) is type(expected) and actual == expected, field)
    if type(expected) is list:
        for a, b in zip(actual, expected):
            _match(a, b, field)


def _rank_mod_two(matrix):
    pivots = {}
    for row in matrix:
        bits = sum((x % 2) << i for i, x in enumerate(row))
        while bits:
            pivot = bits.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = bits
                break
            bits ^= pivots[pivot]
    return len(pivots)


def _cell(word):
    """Return the two rounding midpoints and the represented number."""
    _require(type(word) is int and 1 << 23 < word < (255 << 23) - 1,
             "expected an interior positive normal binary32 word")

    def exact(w):
        significand = (w & 0x7fffff) | 0x800000
        return Fraction(significand, 1 << 23) * Fraction(2) ** ((w >> 23) - 127)

    centre = exact(word)
    return (exact(word - 1) + centre) / 2, centre, (centre + exact(word + 1)) / 2


def _verify_one(record, q):
    keys = {
        "complex", "shape", "smith", "column_shear", "row_shear", "block",
        "trace", "det_gram_block", "sigma_min_bits", "sigma_max_bits",
        "threshold_bits", "rank_exact", "nullity_exact", "rank_f2",
        "nullity_f2", "rank_binary32", "nullity_binary32",
    }
    _require(type(record) is dict and record.keys() == keys, "spectral fields")
    rows, cols = 12 * q + 3, 9 * q
    _match(record["complex"], f"moore_{q}", "attaching map")
    _match(record["shape"], [rows, cols], "boundary dimensions")
    smith = [1] * (cols - 1) + [q]
    _match(record["smith"], smith, "Smith factors")

    # Rebuild the whole rectangular matrix by elementary operations.
    # Their inverses subtract the same multiples in reverse order.
    m, c = record["column_shear"], record["row_shear"]
    _require(all(type(x) is int and 0 < x < 1 << 24 for x in (m, c)), "shears")
    matrix = [[d if i == j else 0 for j, d in enumerate(smith)] for i in range(rows)]
    for row in matrix:
        row[-1] += m * row[-2]
    for j in range(cols):
        matrix[cols][j] += c * matrix[cols - 1][j]
    _require(all(abs(x) < 1 << 24 for row in matrix for x in row), "inexact input")
    block = [row[-2:] for row in matrix[cols - 2:cols + 1]]
    _match(record["block"], block, "changed basis")
    rank = _rank_mod_two(matrix)
    _match(record["rank_f2"], rank, "binary field rank")
    _match(record["nullity_f2"], cols - rank, "binary field nullity")
    _require(rank == sum(x % 2 for x in smith), "binary field Smith rank")
    _match(record["rank_exact"], cols, "integer rank")
    _match(record["nullity_exact"], 0, "integer nullity")

    a = sum(x * x for x, _ in block)
    b = sum(x * y for x, y in block)
    d = sum(y * y for _, y in block)
    trace, det = a + d, a * d - b * b
    _match(record["trace"], trace, "Gram trace")
    _match(record["det_gram_block"], det, "Gram determinant")

    def p(x):
        return (a - x * x) * (d - x * x) - b * b

    # Two strict sign changes isolate both positive roots in open
    # rounding cells. No tie at a rounding midpoint needs resolving.
    lo, small, hi = _cell(record["sigma_min_bits"])
    _require(hi < 1 and p(lo) > 0 > p(hi), "small singular value")
    lo, large, hi = _cell(record["sigma_max_bits"])
    _require(1 < lo and p(lo) < 0 < p(hi), "large singular value")

    # For s = sigma_min / sigma_max, trace/sqrt(det) = s + 1/s.
    # This decreases strictly for 0 < s < 1. Thus the inequality below
    # proves s > r, so the unrounded threshold preserves full rank.
    r = Fraction(max(rows, cols), 1 << 23)
    _require(trace ** 2 < det * (r + 1 / r) ** 2, "exact threshold comparison")
    lo, threshold, hi = _cell(record["threshold_bits"])
    _require(lo < r * large < hi, "rounded threshold")
    _require(small == threshold < 1 < large, "binary32 rank threshold tie")
    _match(record["rank_binary32"], cols - 1, "threshold rank")
    _match(record["nullity_binary32"], 1, "threshold nullity")


def verify(records):
    _require(type(records) is list and len(records) == 3, "spectral coverage")
    for record, q in zip(records, (2, 3, 6)):
        _verify_one(record, q)
