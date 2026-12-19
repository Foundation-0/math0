"""Exact forward dispersion examples. See SPECTRA.md for conventions."""

from fractions import Fraction as F

from .algebra import rational


def poles(gap, atoms):
    """Five scaled right-cut moments for (mass squared, pole weight) pairs."""
    gap = rational(gap)
    if gap <= 0:
        raise ValueError("the squared mass gap must be positive")
    h = [F(0)] * 5
    for mu, weight in atoms:
        mu, weight = rational(mu), rational(weight)
        if mu < gap or weight < 0:
            raise ValueError("pole outside the gap or negative residue weight")
        for i in range(5):
            h[i] += weight * gap**i / mu**(i + 3)
    return tuple(h)


def crossed(h):
    """Scaled coefficients of A_R(s) + A_R(-s) from orders two through six."""
    if len(h) != 5:
        raise ValueError("expected five moments")
    return tuple((1 + (-1)**i) * rational(x) for i, x in enumerate(h))


def veneziano_spins(n):
    """Return the P_0, P_2, P_4 coefficients at the first four massive poles."""
    if type(n) is not int or not 1 <= n <= 4:
        raise ValueError("expected a level from 1 through 4")

    # Ascending coefficients in z = cos(theta) of R_n(n(z-1)/2).
    p = [F(1)]
    for k in range(1, n + 1):
        q = [F(0)] * (k + 1)
        for i, value in enumerate(p):
            q[i] += value * F(2*k - n, 2*k)
            q[i + 1] += value * F(n, 2*k)
        p = q
    # Add the reflected residue. Odd powers cancel.
    p.extend([F(0)] * (5 - len(p)))
    c0, c2, c4 = 2*p[0], 2*p[2], 2*p[4]
    spin4 = F(8, 35) * c4
    spin2 = F(2, 3) * (c2 + F(30, 8) * spin4)
    spin0 = c0 + spin2/2 - F(3, 8) * spin4
    return spin0, spin2, spin4


def spectra():
    """Map names to (squared gap, grid size, right moments, crossed moments)."""
    cases = {}

    def add(name, h, gap=1, grid=0, a=None):
        h = tuple(map(rational, h))
        a = crossed(h) if a is None else tuple(map(rational, a))
        cases[name] = (rational(gap), grid, h, a)

    add("scalar", poles(4, [(4, 8)]), gap=4, grid=4)
    spins = [(n, 2*(n - 1)) for n in range(1, 5)]
    add("regge", poles(1, [(n, 2*j + 1) for n, j in spins]), grid=12)

    levels = []
    for n in range(1, 5):
        weights = veneziano_spins(n)
        if min(weights) < 0 or sum(weights) != 1:
            raise ArithmeticError("inconsistent partial-wave decomposition")
        levels.append((n, sum(weights)))
    add("veneziano", poles(1, levels), grid=12)

    add("continuum", [F(1, i + 2) for i in range(5)])
    # Unit moment weights on the four nonzero grid points.
    gap = F(3, 2)
    atoms = [(F(6, j), F(6, j)**3) for j in range(1, 5)]
    add("grid-facet", poles(gap, atoms), gap=gap, grid=4)
    add("zero", (0,) * 5, grid=4)
    add("infinity", (1, 0, 0, 0, 0), grid=4)

    add("bad-crossing-odd", (1,) * 5, a=(2, 1, 2, 0, 2))
    add("bad-crossing-even", (1,) * 5, a=(2, 0, 2, 0, 1))
    add("bad-leading", (-1, 0, 0, 0, 0))
    add("bad-gap", (1, 2, 4, 8, 16))
    add("bad-slope", [F(-1, 2)**i for i in range(5)])
    add("bad-hankel", (64, 32, 8, 4, 2))
    add("bad-hankel-four", (1000, 500, 300, 200, 137))
    add("bad-shift", (100, 40, 30, 20, 19))
    add("bad-localizer", [99*F(1, 2)**i + F(3, 2)**i for i in range(5)])

    # Positive continuum measures incompatible with the stated finite grid.
    add("bad-grid", [F(1, 3)**i for i in range(5)], grid=4)
    add("bad-full-grid", [F(1, 3)**i + F(3, 4)**i for i in range(5)], grid=4)
    return cases
