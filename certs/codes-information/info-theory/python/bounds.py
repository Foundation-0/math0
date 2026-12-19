"""Outward rounding of logarithms. All grids are powers of two."""
from fractions import Fraction as F

_SCALE = 1 << 48
_GRID = 1 << 32


def _down(x, unit=_SCALE):
    return F(x * unit // 1, unit)


def _up(x, unit=_SCALE):
    return -_down(-x, unit)


def ln_unit(x):
    """Enclose ln(x) for 1 <= x <= 2 with 16 odd powers and a tail."""
    if not 1 <= x <= 2:
        raise ValueError("range reduction")
    t = (F(x) - 1) / (x + 1)
    low, high = _down(t), _up(t)
    sq_low, sq_high = _down(low * low), _up(high * high)
    left = right = F(0)
    for j in range(1, 32, 2):
        left += _down(2 * low / j)
        right += _up(2 * high / j)
        low, high = _down(low * sq_low), _up(high * sq_high)
    return left, right + F(1, _SCALE)


LN2 = ln_unit(2)


def log_bounds(x):
    """Return exact dyadic lower and upper bounds for log2(x)."""
    x = F(x)
    if x <= 0:
        raise ValueError("nonpositive log argument")
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    m = x / F(2) ** exponent
    if m < 1:
        m *= 2
        exponent -= 1
    if m == 1:
        return F(exponent), F(exponent)
    lo, hi = ln_unit(m)
    return exponent + _down(lo / LN2[1], _GRID), exponent + _up(hi / LN2[0], _GRID)
