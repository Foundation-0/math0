"""Scaled integers, recursive dyadic cells indexed from the lower left."""
from math import gcd


def fmt(p, q):
    k = gcd(p, q)
    return str(p//k) + '/' + str(q//k)


def polynomial(a):
    # Multiply the strengthened high-rank allowance by lcm(18,28,144,27) = 3024.
    return 60*a*a - 3507*a - 18704


def linear_checks():
    if (7*7*15*48 != 35*6*6*28 or 50 < 48 or 2**6 < 8*(6+2)):
        raise ValueError("square completion or rank logarithms")
    # Positive coefficients on shifting a by 64 suffice.
    for f in [polynomial, lambda a: 18*a*a - 315*a - 2240,
              lambda a: a-56, lambda a: 4*a*a - 243*a - 288,
              lambda a: 8*a*a - 250*a - 640, lambda a: 3*a-32]:
        b, c, d = (f(a) for a in (64, 65, 66))
        if b <= 0 or c < b or d - c < c - b:
            raise ArithmeticError(f)
    return fmt(polynomial(64), 3024)


def cover(version):
    units = 5 << 17
    denominator = 27*56*units**3
    least = denominator
    count = deepest = 0
    strips = 4 if version == 0 else 16
    size = units//(64*strips)

    def visit(i, j, layer):
        nonlocal least, count, deepest
        if layer > 16:
            raise ArithmeticError("subdivision depth")
        pitch = units >> layer
        a = 3*pitch*i//5
        u = pitch*j
        if a+u > units:
            return
        b = a + 3*pitch//5
        v = min(u+pitch, units-a)
        rest = units-a-u
        tower = 28*b*(units-a)*units
        worst = 0
        # Scale every cubic term by 56 times the cube of the units.
        for lo in range(0, units//64, size):
            if lo > v:
                break
            hi = min(v, lo+size)
            q = b*(b+hi)
            lifts = 28*rest*(q + v*(v-lo) + min(b,v)*max(0,rest-lo))
            idx = 7*hi*((33-16*version)*units - 24*a + 16*v + 64*hi) + 2*version*units**2
            bound = max(0, min(28*(q-2*u*lo), idx))
            rooted = 7*(units+16*hi)*hi*hi + (v-lo)*bound + lifts
            fixed = 14*((13-8*version)*units+8*hi)*hi**2 + 2*version*hi*units**2
            worst = max(worst, min(tower, rooted) + fixed)
        slack = 112*units**3 - 27*worst
        if slack > 0:
            least = min(least, slack)
            deepest = max(deepest, layer)
            count += 1
            return
        for offset in range(4):
            visit(2*i + offset%2, 2*j + offset//2, layer+1)

    visit(0, 0, 0)
    if least <= 0 or count == 0:
        raise ValueError("cover")
    return count, deepest, fmt(least, denominator)


if __name__ == '__main__':
    print("growth high gain at 64", linear_checks())
    print("v5 rectangles", *cover(0))
    print("quadratic rectangles", *cover(1))
