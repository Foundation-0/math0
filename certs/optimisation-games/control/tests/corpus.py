"""Generate witnesses independently of the certificate parser and C program."""
from fractions import Fraction as F
from itertools import product
from math import comb

from control_certs import jury, routh
from plants import plants


def line(tag, *parts):
    return " ".join((tag, *map(str, parts)))


def polynomial(tag, coefficients, stable):
    return line(tag, len(coefficients) - 1, *coefficients, int(stable))


def degrees(n):
    # (1+s)^n and 2 z^n − 1. The latter has |z|^n = 1/2.
    a = [comb(n, k) for k in range(n+1)]
    b = [-1] + [0] * (n-1) + [2]
    return polynomial("CT", a, True), polynomial("DT", b, True)


def examples():
    for n in range(1, 11):
        yield from degrees(n)
        yield polynomial("CT", [(-1)**i * comb(n, i) for i in range(n+1)], False)
        yield polynomial("DT", [1] + [0] * (n-1) + [-1], False)
    for n in range(2, 7):
        # Denominator clearing and negative rescaling cannot change the roots.
        yield polynomial("CT", [F(-comb(n, k), 3) for k in range(n+1)], True)
        yield polynomial("DT", [comb(n, k) * (-2)**k for k in range(n+1)], True)
    yield "CT 4 1 1 1 1 1 0"
    yield "CT 6 1 4 7 8 7 4 1 0"
    yield "DT 3 0 0 0 1 1"
    yield "DT 2 0 1 1 0"
    yield "DT 2 1/2 -1 1 1"

    # K3 = (a0 high, a1 low, a2 low, a3 high). Delta2 determines
    # all sixteen signs by monotonicity for these positive cubics.
    yield "BOX 3 1 2 2 1 3/2 3 3 2 1 1 1 1 16 0 0"
    yield "BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 15 3 1"
    yield "BOX 3 1 2 2 1 5/2 3 3 2 1 1 0 1 15 0 0"
    yield "BOX 3 1 2 1 1/2 2 3 2 1 1 1 0 1 15 3 2"
    yield "BOX 4 10 40 60 40 10 11 41 61 41 11 1 1 1 1 32 0 0"
    yield "BOX 5 10 50 100 100 50 10 11 51 101 101 51 11 1 1 1 1 64 0 0"
    yield "SEG 1 2 2 1 5 3 3 9/8 383/128 1 1 0 1"
    yield "DIP 1 5/4 5/4 1 19/2 13/4 13/4 1 -13/64 1 0 0 1"

    r = 2**16
    for sign in (1, -1):
        d = F(sign, 2**39)
        yield line("EDGE", d, r**3, r*r+r*d, r+d, 1, r**3, r*r, r, 1, int(d > 0))
    for c, sign in ((4, 1), (5, -1)):
        delta = F(sign, 2**55)
        rounded = -F(sign, 2**52)
        stored = (c+rounded)/3
        # Shifted companion. Round the derivative to spacing 2^-49, then
        # round the Newton correction magnitude to spacing 2^-108.
        derivative = round((9+stored) * 2**49) * 8
        correction = round(F(2**108, derivative))
        yield line("FLIP", c, (c+delta)/3, stored, delta, rounded, derivative, correction)

    # Fully controlled double integrator, then a mode at +1 that survives
    # every gain. The output in the second case still observes both modes.
    yield "SYS 2 1 1 0 1 0 0 0 1 1 0 0 0 2 2 2 2 2 2"
    yield "SYS 2 1 1 1 2 0 -1 1 -1 1 0 1 -1 1 2 1 2 2 2"
    yield "OBSTRUCT 2 1 1 2 0 -1 1 -1 1 1 1"
    yield "OBSTRUCT 2 1 1 2 0 -1 1 -1 1 -1/2 -1/2"
    yield "SYS 2 1 1 1/2 0 0 -2/3 1 1 1 0 -2/3 1/2 2 1 2 1 2 2"
    yield "PLACE 2 0 1 0 0 0 1 2 3 1 2 3"
    yield "CARE 2 1 0 1 0 0 0 1 1 0 0 2 1 2 1 1 2 1 2 2 3/2"
    yield "DARE 2 1 1 1/2 0 1/2 1 1 9/7 11/14 11/14 25/14 1 2 1 1 2 3/7 3/7 2 3/2"
    yield "BRL 2 1 1 -2 1 0 -1 0 1 1 0 1 1 0 0 1 1 1 3 2/3"
    yield "CARE 2 2 0 1 -1 0 2 2 0 2 62/3 52/3 52/3 50/3 2 1 1 2 2 1 1 2 2/3 -2/3 8/3 10/3 2 3/2"
    yield "DARE 2 2 1 1 1 0 1 0 0 1 7/5 1/5 1/5 34/15 1 0 0 1 3 1 1 3 4/5 11/15 4/5 1/15 3 8/3"
    yield "BRL 2 1 1 -2 1 -1 -2 1 1 1 -1 3/2 2 1 1 2 2 3/2 5 4/5"
    # Sharp scalar bound 1, certified with only 2^-60 slack.
    gamma = 1 + F(1, 2**60)
    yield line("BRL", 1, 1, 1, -1, 1, 1, gamma, 1, 1, 1 - 1/gamma**2)
    yield from plants()


def grid():
    """Complete low-degree grid. The second decision procedure checks each label."""
    for n in range(1, 5):
        for row in product(range(-2, 3), repeat=n):
            for lead in (1, 2):
                a = row + (lead,)
                yield polynomial("CT", a, routh(a))
                yield polynomial("DT", a, jury(a))


def encode(rows):
    return "".join(s + "\n" for s in rows).encode("ascii")
