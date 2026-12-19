"""Exact rounding experiments in the common normal range of binary32 and bf16."""

from fractions import Fraction


def nearest(x, precision):
    """Round one normal number to 8 or 24 significant bits, ties to even."""
    if type(x) not in (int, Fraction) or type(precision) is not int or precision not in (8, 24):
        raise ValueError("expected an exact value and 8 or 24 significant bits")
    if x == 0:
        return Fraction(0)
    a = abs(Fraction(x))
    exponent = a.numerator.bit_length() - a.denominator.bit_length()
    if a < Fraction(2) ** exponent:
        exponent -= 1
    if not -126 <= exponent <= 127:
        raise ValueError("outside the normal range")
    step = Fraction(2) ** (exponent + 1 - precision)
    whole, rem = divmod(a, step)
    if 2 * rem > step or (2 * rem == step and whole % 2):
        whole += 1
    result = whole * step
    if result >= 2**128:
        raise ValueError("overflow")
    return -result if x < 0 else result


def contrast(precision, p, reward):
    """Verify a sign reversal on a two-leaf tree and ten rounded additions."""
    if type(p) not in (int, Fraction) or not 0 < p < 1:
        raise ValueError("invalid rare-event probability")
    if type(reward) is not int or reward <= 0 or nearest(reward, precision) != reward:
        raise ValueError("reward must be exactly representable")
    win = nearest(p, precision)
    lose = nearest(1 - p, precision)
    exact = p * reward - (1 - p)
    approximate = nearest(nearest(win * reward, precision) - lose, precision)
    tenth = nearest(Fraction(1, 10), precision)
    total = Fraction()
    for _ in range(10):
        total = nearest(total + tenth, precision)
    if not approximate < 0 < exact or win + lose == 1 or total == 1:
        raise ValueError("missing rounding obstruction")
    return {"exact": exact, "rounded": approximate, "mass": win + lose, "tenths": total}
