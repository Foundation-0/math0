"""Exact integer check of the constant arithmetic in README.md.

Standard library only; integers and Fractions, no floats, no bare asserts.
Run:  python3 -I -B check_constant.py   (also -I -O -B and -I -B -W error; output is identical)

The estimate is 1024*(x^-2 + 2*x^-3) <= 1/64 with d = x^4, which is equivalent to
x^3 >= 65536*(x + 2) for x > 0.
"""
from fractions import Fraction


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def gap(x):
    return x**3 - 65536 * (x + 2)


def main():
    require(gap(256) == -131072, "gap at 256")
    require(gap(257) == 769, "gap at 257")
    # gap is increasing for x >= 148 (derivative 3x^2 - 65536 > 0), so 257 is the least integer that works.
    require(all(gap(x) < 0 for x in range(1, 257)), "no smaller integer works")
    require(all(gap(x) > 0 for x in range(257, 2000)), "257 and above work")
    for x in (256, 257):
        lhs = 1024 * (Fraction(1, x**2) + Fraction(2, x**3))
        require((lhs <= Fraction(1, 64)) == (gap(x) >= 0), "equivalence at %d" % x)
    d = 257**4
    c = 88 * d
    require(d == 4362470401, "d")
    require(c == 383897395288, "C")
    require(4 * c == 1535589581152, "C prime")
    old = 2**43
    require(old == 8796093022208, "2^43")
    require(old // c == 22 and old % c != 0, "reduction factor between 22 and 23")
    print("gap(256) =", gap(256))
    print("gap(257) =", gap(257))
    print("d = 257^4 =", d)
    print("C = 88 d =", c)
    print("C' = 4C =", 4 * c)
    print("2^43 / C = %s (between 22 and 23)" % Fraction(old, c))


main()
