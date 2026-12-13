"""Close-pole cancellation with exact bounds and correctly rounded exponentials."""

from fractions import Fraction as Q
from math import factorial


def _binary32(x):
    """Round a nonnegative rational to zero or a positive normal binary32."""
    if x == 0:
        return Q(0), "00000000"
    if not Q(2) ** -126 <= x < Q(2) ** 128:
        raise ValueError("outside the normal range of this witness")
    power = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2) ** power:
        power -= 1
    unit = Q(2) ** (power - 23)
    significand = round(x / unit)  # Fraction rounds ties to even.
    # A significand of 2^24 carries into the biased exponent.
    bits = ((power + 127) << 23) + significand - (1 << 23)
    if bits >= 0x7F800000:
        raise ValueError("binary32 overflow")
    return significand * unit, f"{bits:08x}"


def _bounds(x, offset=0):
    """Bracket exp(-x) or, at offset 1, (1-exp(-x))/x."""
    if not 0 < x < 1 or offset not in (0, 1):
        raise ValueError("invalid alternating series")
    # Terms decrease. The odd partial sum lies below the even one.
    low = sum((-x) ** k / factorial(k + offset) for k in range(10))
    return low, low + x**10 / factorial(10 + offset)


def _rounded_interval(low, high):
    value = _binary32(low)
    if low > high or value != _binary32(high):
        raise ValueError("interval does not certify one rounded value")
    return value


def _rn(x):
    return _binary32(x)[0]


def certificate():
    """Prove cancellation for both exact and rounded exponential arguments."""
    gap, t = Q(1, 100000), Q(1, 1024)
    residue = 1 / gap
    a, b = _bounds(t)
    c, d = _bounds((1 + gap) * t)
    left, exp_bits = _rounded_interval(a, b)
    right, _ = _rounded_interval(c, d)
    rate = _rn(1 + _rn(gap))
    right32, _ = _rounded_interval(*_bounds(_rn(rate * t)))
    if not (rate == _rn(1 + gap) and left == right == right32):
        raise ValueError("exponential rounding mismatch")
    naive, naive_bits = _binary32(_rn(residue) * _rn(left - right32))

    # Bound the same response by direct subtraction and by the divided
    # difference t exp(-t) sum_k (-gap*t)^k/(k+1)!.
    u, v = _bounds(gap * t, 1)
    low, high = "0.0009756092864296183810030", "0.0009756092864296183810031"
    if not (
        naive
        == 0
        < Q(low)
        <= residue * (a - d)
        <= t * a * u
        <= t * b * v
        <= residue * (b - c)
        <= Q(high)
    ):
        raise ValueError("failed to enclose the nonzero response")
    reference, correct_bits = _rounded_interval(Q(low), Q(high))

    # Even the first two terms of the correction suffice at this t.
    z = _rn(_rn(gap) * t)
    stable, stable_bits = _binary32(_rn(t * left) * _rn(1 - _rn(z / 2)))
    if stable != reference:
        raise ValueError("rounded Taylor result misses the reference")
    return {
        "gap": str(gap),
        "t": str(t),
        "residues": [str(residue), str(-residue)],
        "common_exp_bits": exp_bits,
        "naive_bits": naive_bits,
        "response_bounds": [low, high],
        "correct_bits": correct_bits,
        "taylor_bits": stable_bits,
    }


def verify(record):
    """Recompute all fields, including both rational endpoint checks."""
    if record != certificate():
        raise ValueError("incorrect cancellation certificate")
