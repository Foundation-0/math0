"""Exact box and one-parameter tests."""
from fractions import Fraction as F

from .polynomial import hurwitz


def _bounds(lo, hi):
    if len(lo) != len(hi) or len(lo) < 2:
        raise ValueError("interval dimensions")
    if any(type(x) not in (int, F) for row in (lo, hi) for x in row):
        raise ValueError("non-rational endpoint")
    if any(not 0 < l <= u for l, u in zip(lo, hi, strict=True)):
        raise ValueError("expected positive ordered intervals")


def corners(lo, hi):
    """Lift real/imaginary extrema at positive frequency to four polynomials."""
    _bounds(lo, hi)
    def corner(real_high, imag_high):
        # Signs of (i*omega)^k reverse in each successive pair.
        values = []
        for k, (low, high) in enumerate(zip(lo, hi, strict=True)):
            maximize = imag_high if k % 2 else real_high
            use_high = bool(maximize) != bool(k & 2)
            values.append(high if use_high else low)
        return tuple(values)
    return tuple(corner(x, y) for x, y in ((0, 0), (1, 1), (1, 0), (0, 1)))


def kharitonov(lo, hi):
    """Return four strict verdicts. Their conjunction certifies the whole box."""
    return tuple(hurwitz(a) for a in corners(lo, hi))


def imaginary_parts(coefficients, omega_squared):
    """Pair (Re p(iw), Im p(iw)/w), including irrational w with rational w²."""
    a = tuple(coefficients)
    if type(omega_squared) not in (int, F) or omega_squared <= 0:
        raise ValueError("invalid squared frequency")
    if len(a) < 2 or any(type(x) not in (int, F) for x in a) or not a[-1]:
        raise ValueError("invalid polynomial")
    return tuple(sum(x * (-omega_squared)**j for j, x in enumerate(a[offset::2]))
                 for offset in (0, 1))


def segment_minimum(lo, hi):
    """Return (minimum Delta_2, minimizing t) on a positive cubic segment."""
    _bounds(lo, hi)
    if len(lo) != 4:
        raise ValueError("cubic segment required")
    da, db, dc, dd = (y-x for x, y in zip(lo, hi, strict=True))
    a, b, c, d = lo
    quadratic = db*dc - da*dd
    linear = b*dc + c*db - a*dd - d*da
    constant = b*c - a*d
    points = [F(0), F(1)]
    if quadratic > 0:
        stationary = -F(linear) / (2 * quadratic)
        if 0 < stationary < 1:
            points.append(stationary)
    return min((constant + t * (linear + t * quadratic), t) for t in points)
