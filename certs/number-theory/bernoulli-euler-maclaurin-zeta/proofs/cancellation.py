"""Finite binary rounding witnesses for the alternating binomial formula.

The coefficient of t^n/n! in (1 - exp(t))^k is sum_j (-1)^j C(k,j) j^n.
Summing with weight 1/(k+1) gives t/(exp(t)-1), since k > n contributes
nothing to this coefficient. Both loops run upwards with a fresh inner sum.
Round j^n/(k+1) once from the exact rational, then round the product with
the signed binomial coefficient and each addition separately. Scaling first
keeps the binary32 witness finite. These are results for this order alone.
"""

from fractions import Fraction
from math import comb

# Total bits, significand bits including the leading one, exponent bias, last n.
_FORMATS = ((32, 24, 127, 26), (64, 53, 1023, 36))


def _nearest(x, p, bias):
    """Choose the nearest normal number, using even significands at ties."""
    if x == 0:
        return Fraction()
    a, b = abs(x).as_integer_ratio()
    e = a.bit_length() - b.bit_length()
    if a << max(0, -e) < b << max(0, e):
        e -= 1
    step = Fraction(2) ** (e - p + 1)
    y = round(x / step) * step
    if e < 1 - bias or abs(y) >= 1 << (bias + 1):
        raise ValueError("value outside the normal range")
    return y


def _replay_round(x, p, bias):
    """Independent integer replay. Divide at the bit position of the ulp."""
    if not x:
        return Fraction()
    a, b = abs(x).as_integer_ratio()
    # For a/b < 1, count the bits of ceil(b/a) - 1.
    e = (a // b).bit_length() - 1 if a >= b else -((b - 1) // a).bit_length()
    shift = p - 1 - e
    divisor = b << max(0, -shift)
    q, r = divmod(a << max(0, shift), divisor)
    if 2 * r > divisor or (2 * r == divisor and q % 2):
        q += 1
    if e < 1 - bias or e + (q == 1 << p) > bias:
        raise ValueError("non-normal replay")
    y = Fraction(q << max(0, -shift), 1 << max(0, shift))
    return -y if x < 0 else y


def _bits(x, width, p, bias):
    """Encode the non-zero result and confirm that it is exactly representable."""
    a, b = abs(x).as_integer_ratio()
    e = a.bit_length() - b.bit_length()  # The denominator is a power of two.
    significand = abs(x) * Fraction(2) ** (p - 1 - e)
    implicit = 1 << (p - 1)
    if (not 1 - bias <= e <= bias or significand.denominator != 1
            or not implicit <= significand < 2 * implicit):
        raise ValueError("invalid binary result")
    word = ((x < 0) << (width - 1)) | ((e + bias) << (p - 1)) | (int(significand) - implicit)
    return f"0x{word:0{width // 4}x}"


def _row(n, fmt, bernoulli, rounder):
    width, p, bias, _ = fmt

    def rnd(x):
        return rounder(x, p, bias)

    total = exact = magnitude = Fraction()
    for k in range(n + 1):
        inner = Fraction()
        for j in range(k + 1):
            coefficient = (-1)**j * comb(k, j)
            if abs(coefficient) >= 1 << p:
                raise ValueError("binomial coefficient needs rounding")
            power = Fraction(j**n, k + 1)
            term = coefficient * power
            exact += term
            magnitude += abs(term)
            inner = rnd(inner + rnd(coefficient * rnd(power)))
        total = rnd(total + inner)

    if exact != bernoulli[n] or exact == 0:
        raise ValueError("alternating sum disagrees with the Bernoulli oracle")
    return {
        "format": f"binary{width}",
        "n": n,
        "exact": str(exact),
        "rounded": str(total),
        "bits": _bits(total, width, p, bias),
        "condition": str(magnitude / abs(exact)),
        "relative_error": str(abs((total - exact) / exact)),
        "sign_flip": total * exact < 0,
    }


def build(bernoulli):
    """Include all even degrees up to each witness, including successful cases."""
    return [_row(n, fmt, bernoulli, _nearest)
            for fmt in _FORMATS for n in range(2, fmt[-1] + 1, 2)]


def verify(rows, bernoulli):
    """Replay every rounded operation and require catastrophic terminal errors."""
    if type(rows) is not list or len(rows) != sum(fmt[-1] // 2 for fmt in _FORMATS):
        raise ValueError("wrong cancellation coverage")
    it = iter(rows)
    for fmt in _FORMATS:
        for n in range(2, fmt[-1] + 1, 2):
            row = next(it)
            expected = _row(n, fmt, bernoulli, _replay_round)
            if row != expected or any(type(row[k]) is not type(v) for k, v in expected.items()):
                raise ValueError(f"invalid binary{fmt[0]} witness at n={n}")
            if n == fmt[-1] and (not row["sign_flip"] or Fraction(row["relative_error"]) < 1):
                raise ValueError("missing catastrophic cancellation")
