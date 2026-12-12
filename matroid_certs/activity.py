"""Cori–Las Vergnas activity expansion using only a family of bases."""

from collections import Counter


def activities(n, bases):
    """Count minima of fundamental cuts and fundamental circuits.

    An exchange between i inside and j outside certifies inactivity of
    whichever is greater. Loop and coloop bits survive every comparison.
    """
    family = frozenset(bases)
    spectrum = Counter()
    for basis in family:
        active = (1 << n) - 1
        for i in range(n):
            if basis & (1 << i):
                for j in range(n):
                    if not basis & (1 << j):
                        swap = basis ^ (1 << i) ^ (1 << j)
                        if swap in family:
                            active &= ~(1 << max(i, j))
        spectrum[(active & basis).bit_count(), (active & ~basis).bit_count()] += 1
    return dict(spectrum)
