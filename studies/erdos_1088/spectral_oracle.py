"""Spectral data for the stability argument in the Hamming quotient."""

from collections import Counter
from fractions import Fraction


def check():
    linear = [65535, 43690, 52428, 61680, 65280]
    lines = [w for w in range(32768) if all((a & w).bit_count() % 2 == 0 for a in linear)]
    a, b = [[w for w in lines if min(w.bit_count(), 16 - w.bit_count()) == t] for t in (4, 6)]
    if (len(lines), len(a), len(b)) != (1024, 140, 448):
        raise AssertionError("Neighbour counts")
    affine = [0]
    for x in linear:
        affine += [x ^ y for y in affine]
    frequencies = [x for x in range(65536) if x.bit_count() % 2 == 0 and min(x ^ y for y in affine) == x]

    def spectrum(x, layer):
        return sum((-1)**((x & w).bit_count() % 2) for w in layer)

    count = Counter((spectrum(x, a), spectrum(x, b)) for x in frequencies)
    if count != {(140, 448): 1, (28, 0): 120, (-4, 0): 840, (12, -64): 35, (-20, 64): 28}:
        raise AssertionError("Joint spectrum")
    neighbourhoods = [{y for y in b if (x ^ y).bit_count() == 8} for x in a]
    if any(len(n) != 192 for n in neighbourhoods):
        raise AssertionError("Left degrees")
    if any(sum(y in n for n in neighbourhoods) != 60 for y in b):
        raise AssertionError("Right degrees")
    for n in neighbourhoods:
        norm = sum(abs(Fraction(len(n & m), 192 * 60) - Fraction(1, 140)) for m in neighbourhoods)
        if norm != Fraction(9, 70):
            raise AssertionError("Centred two-step matrix")
    return count


if __name__ == '__main__':
    print(check())
