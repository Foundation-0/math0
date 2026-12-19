"""Rational obstructions and norm multipliers on three affine charts.

Each entry gives (target, sparse functional, norm exponent, weighted squares).
Exponents in a key are in x, y, z order, with the last homogeneous coordinate
set to one. Unlisted functional values vanish. All three norm exponents are 1.
"""

from fractions import Fraction


def _motzkin():
    p = {(4, 2): 1, (2, 4): 1, (2, 2): -3, (0, 0): 1}
    # Sign symmetry splits the degree-three moment basis by parity.
    # The blocks on (1,x²,y²) and (x,x³,xy²) both have rank two.
    moments = {
        (0, 0): 4,
        (2, 0): 6, (0, 2): 6,
        (4, 0): 13, (0, 4): 13, (2, 2): 5,
        (6, 0): 69, (0, 6): 69, (4, 2): 5, (2, 4): 5,
    }
    # After the first three squares the residual is x²y²(a² + ab + b²)
    # for a = x² - 1 and b = y² - 1. Diagonalize in a ± b.
    squares = [
        (1, {(2, 2): 1, (0, 0): -1}),
        (1, {(1, 2): 1, (1, 0): -1}),
        (1, {(2, 1): 1, (0, 1): -1}),
        (Fraction(1, 4), {(3, 1): 1, (1, 3): -1}),
        (Fraction(3, 4), {(3, 1): 1, (1, 3): 1, (1, 1): -2}),
    ]
    return p, moments, 1, squares


def _robinson():
    # Write X = x², Y = y², Z = z² before setting z = 1.
    # Symmetric moments on X³, X²Y, XYZ are A, B, C. The odd-x block
    # on (x³,xy²,xz²) is singular at A(B+C) = 2B², with A+C < 2B.
    cubes = ((6, 0), (0, 6), (0, 0))
    mixed = ((4, 2), (2, 4), (4, 0), (0, 4), (2, 0), (0, 2))
    p = {**dict.fromkeys(cubes, 1), **dict.fromkeys(mixed, -1), (2, 2): 3}
    moments = {**dict.fromkeys(cubes, 8), **dict.fromkeys(mixed, 6), (2, 2): 3}
    # Cycle xy(X-Y) and h_X - h_Y with h_X = X² + YZ.
    half = Fraction(1, 2)
    squares = [
        (1, {(3, 1): 1, (1, 3): -1}),
        (1, {(0, 3): 1, (0, 1): -1}),
        (1, {(1, 0): 1, (3, 0): -1}),
        (half, {(4, 0): 1, (0, 2): 1, (0, 4): -1, (2, 0): -1}),
        (half, {(0, 4): 1, (2, 0): 1, (0, 0): -1, (2, 2): -1}),
        (half, {(0, 0): 1, (2, 2): 1, (4, 0): -1, (0, 2): -1}),
    ]
    return p, moments, 1, squares


def _choi_lam():
    # The three complementary pairs (xy,z), (yz,x), (zx,y) have
    # constant moment blocks. The remaining block is on (1,x²,y²,z²).
    pairs = ((2, 2, 0), (0, 2, 2), (2, 0, 2))
    p = {**dict.fromkeys(pairs, 1), (0, 0, 0): 1, (1, 1, 1): -4}
    moments = {
        **dict.fromkeys(pairs, 2), (0, 0, 0): 1, (1, 1, 1): 2,
        (2, 0, 0): 2, (0, 2, 0): 2, (0, 0, 2): 2,
        (4, 0, 0): 8, (0, 4, 0): 8, (0, 0, 4): 8,
    }
    squares = [(1, {(0, 0, 0): 1, (1, 1, 1): -1})]
    # In the block (xy²,xz²,x,yz) the vector of ones is a forced
    # kernel vector at x=y=z=1. Split off xy²-xz² and complete squares.
    block = [
        (Fraction(1, 3), {(1, 2, 0): 1, (1, 0, 2): -1}),
        (Fraction(1, 6), {(1, 2, 0): 2, (1, 0, 2): 2, (1, 0, 0): -1, (0, 1, 1): -3}),
        (Fraction(5, 6), {(1, 0, 0): 1, (0, 1, 1): -1}),
    ]
    for shift in range(3):
        for weight, q in block:
            squares.append((weight, {a[shift:] + a[:shift]: c for a, c in q.items()}))
    return p, moments, 1, squares


def classics():
    """Return fresh copies of the three paired certificates."""
    return {
        "motzkin": _motzkin(),
        "robinson": _robinson(),
        "choi-lam": _choi_lam(),
    }
