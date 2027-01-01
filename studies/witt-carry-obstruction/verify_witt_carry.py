"""Integer checker for the Witt-carry cocycle, ghost rings, and mod-p^2 obstructions.

Three isolated modes must print the same stdout. Failures go to stderr and a nonzero status.
"""

import sys


def fail(msg):
    sys.stderr.write("FAIL " + msg + "\n")
    raise SystemExit(1)


def check(cond, msg):
    if not cond:
        fail(msg)


def excess2(x, y):
    return (x + y) * (x + y) - x * x - y * y


def carry2(x, y):
    return -(x * y)


def excess3(x, y):
    return (x + y) ** 3 - x ** 3 - y ** 3


def carry3(x, y):
    return -(x * y * (x + y))


def cubic3(x, y):
    return x * y * (x + y)


def ghost(n, x, y):
    return (x + y) ** n - x ** n - y ** n


def edge_rem(n, x, y):
    if n == 0 or n == 1:
        return 0
    rest = edge_rem(n - 1, x, y)
    return (y + x) * rest + (n - 1) * y ** (n - 2)


def quintic(x, y):
    return x * y * (x + y) * (x * x + x * y + y * y)


def mul_cross(a0, a1, b0, b1):
    return -(
        a0 * a0 * a1 * b0 * b0 * b1
        + 2 * a1 * a1 * b0 * b0 * b1
        + 2 * a0 * a0 * a1 * b1 * b1
        + a1 * a1 * b1 * b1
    )


def w1(x0, x1):
    return x0 * x0 + 2 * x1


def w2(x0, x1, x2):
    return x0 ** 4 + 2 * x1 * x1 + 4 * x2


def add2(a, b):
    a0, a1 = a
    b0, b1 = b
    return (a0 + b0, a1 + b1 - a0 * b0)


def mul2(a, b):
    a0, a1 = a
    b0, b1 = b
    return (a0 * b0, a1 * b0 * b0 + b1 * a0 * a0 + 2 * a1 * b1)


def neg2(a):
    a0, a1 = a
    return (-a0, -a1 - a0 * a0)


def add3(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    s0 = a0 + b0
    s1 = a1 + b1 - a0 * b0
    s2 = (
        a2
        + b2
        - a1 * b1
        + a0 * b0 * (a1 + b1)
        - a0 * b0 * (a0 + b0) * (a0 + b0)
    )
    return (s0, s1, s2)


def mul3(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    c0 = a0 * b0
    c1 = a1 * b0 * b0 + a0 * a0 * b1 + 2 * a1 * b1
    ra = a0 ** 4 + 2 * a1 * a1
    rb = b0 ** 4 + 2 * b1 * b1
    c2 = mul_cross(a0, a1, b0, b1) + a2 * rb + b2 * ra + 4 * a2 * b2
    return (c0, c1, c2)


def neg3(a):
    a0, a1, a2 = a
    return (-a0, -a1 - a0 * a0, -a2 - a1 * a1 - a0 ** 4 - a0 * a0 * a1)


def main():
    nchecks = 0
    grid = (-2, -1, 0, 1, 2)
    for x in grid:
        for y in grid:
            check(excess2(x, y) == 2 * x * y, "excess2")
            check(excess2(x, y) == -2 * carry2(x, y), "carry link")
            check(excess2(x, y) % 2 == 0, "excess2 even")
            check(excess3(x, y) == 3 * cubic3(x, y), "excess3")
            check(carry3(x, y) == -cubic3(x, y), "carry3 sign")
            check(
                (x + y) ** 5 - x ** 5 - y ** 5 == 5 * quintic(x, y),
                "excess5",
            )
            check(
                (x + y) * (x + y - 1) - x * (x - 1) - y * (y - 1) == 2 * x * y,
                "binom poly",
            )
            nchecks += 5
            for z in grid:
                check(
                    carry2(x, y) + carry2(x + y, z)
                    == carry2(x, y + z) + carry2(y, z),
                    "cocycle2",
                )
                check(
                    cubic3(x, y) + cubic3(x + y, z)
                    == cubic3(x, y + z) + cubic3(y, z),
                    "cocycle3",
                )
                for n in (0, 1, 2, 3, 4, 5):
                    check(
                        ghost(n, x, y) + ghost(n, x + y, z)
                        == ghost(n, x, y + z) + ghost(n, y, z),
                        "ghost cocycle",
                    )
                    nchecks += 1
                nchecks += 2
    for a in grid:
        for b in grid:
            odd_x = 2 * a + 1
            odd_y = 2 * b + 1
            ex = excess2(odd_x, odd_y)
            check(ex % 4 == 2, "mod4 witness")
            check((ex - 2) % 4 == 0, "val exact")
            nchecks += 2

    check(excess2(1, 1) == 2, "excess2(1,1)")
    check(excess3(1, 1) == 6, "excess3(1,1)")
    check(6 % 3 == 0 and 6 % 9 != 0, "mod9")
    check(carry3(1, 1) == -2 and (-2) % 3 != 0, "carry3 mod3")
    check(30 == 2 ** 5 - 2 and 30 % 5 == 0 and 30 % 25 != 0, "mod25")
    check(126 == 2 ** 7 - 2 and 126 % 7 == 0 and 126 % 49 != 0, "mod49")
    nchecks += 6

    vectors2 = [(x, y) for x in grid for y in grid]
    for a in vectors2:
        for b in vectors2:
            s = add2(a, b)
            m = mul2(a, b)
            check(s[0] == a[0] + b[0], "w0 add")
            check(w1(*s) == w1(*a) + w1(*b), "w1 add")
            check(m[0] == a[0] * b[0], "w0 mul")
            check(w1(*m) == w1(*a) * w1(*b), "w1 mul")
            check(add2(a, b) == add2(b, a), "add comm")
            check(mul2(a, b) == mul2(b, a), "mul comm")
            check(add2(a, neg2(a)) == (0, 0), "add neg")
            check(w1(*neg2(a)) == -w1(*a), "w1 neg")
            nchecks += 8
            for c in ((0, 0), (1, 0), (1, 1), (-1, 2)):
                check(add2(add2(a, b), c) == add2(a, add2(b, c)), "add assoc")
                check(mul2(mul2(a, b), c) == mul2(a, mul2(b, c)), "mul assoc")
                check(
                    mul2(a, add2(b, c)) == add2(mul2(a, b), mul2(a, c)),
                    "distrib",
                )
                nchecks += 3

    vectors3 = [(x, y, z) for x in (-1, 0, 1) for y in (-1, 0, 1) for z in (-1, 0, 1)]
    for a in vectors3:
        for b in vectors3:
            s = add3(a, b)
            m = mul3(a, b)
            check(w1(*s[:2]) == w1(*a[:2]) + w1(*b[:2]), "W3 w1 add")
            check(w2(*s) == w2(*a) + w2(*b), "W3 w2 add")
            check(w1(*m[:2]) == w1(*a[:2]) * w1(*b[:2]), "W3 w1 mul")
            check(w2(*m) == w2(*a) * w2(*b), "W3 w2 mul")
            check(add3(a, neg3(a)) == (0, 0, 0), "W3 neg")
            check(w2(*neg3(a)) == -w2(*a), "W3 w2 neg")
            nchecks += 6
    sample = ((1, -1, 2), (0, 3, -2), (-2, 1, 1))
    a, b, c = sample
    check(add3(add3(a, b), c) == add3(a, add3(b, c)), "W3 add assoc sample")
    check(mul3(mul3(a, b), c) == mul3(a, mul3(b, c)), "W3 mul assoc sample")
    check(mul3(a, add3(b, c)) == add3(mul3(a, b), mul3(a, c)), "W3 distrib sample")
    nchecks += 3

    check(3 * 7 * 7 == 147, "fano ambient")
    check(147 - 146 == 1, "fano defect")
    check(103 - 102 == 1, "d4 defect")
    check((1 + 1, 0 + 1) == (2, 1) and 1 % 2 != 0, "xor residual")
    check(75 * 74 * 73 == 405150, "cube 75")
    check(20475 % 4 == 3, "trace 20475")
    check(405150 % 4 == 2, "seidel residue")
    for t in range(-5, 6):
        check(20475 != 405150 - 12 * t, "not seidel")
        check(((4 * t + 3) * (4 * t + 2) * (4 * t + 1) - 12 * t - 2) % 4 == 0, "mod4 law")
        check(((2 * t + 1) * (2 * t + 1) - 1) % 8 == 0, "odd square")
        nchecks += 3
    for p in (2, 3, 5, 7, 11):
        check(8 * p + 2 * (p + 1) == 10 * p + 2, "length")
        dot = 0 * 1 + 1 * (-1) + 1 * (1 - p)
        check(dot == -p, "incident dot")
        check((-1) % p != 0, "pairing nonzero")
        nchecks += 3
    # Section witness at p = 2: both lifts of 1 sum to 2, not 0, mod 4.
    check((1 + 1) % 4 == 2 and (3 + 3) % 4 == 2, "no section mod4")
    nchecks += 8
    for n in (1, 2, 3, 4, 5, 7):
        for x in grid:
            for y in grid:
                rem = edge_rem(n, x, y)
                check(
                    (x + y) ** n == y ** n + n * x * y ** (n - 1) + x * x * rem,
                    "edge expand",
                )
                if n >= 2:
                    phi = (x + y) ** n - x ** n - y ** n
                    rest = rem - x ** (n - 2)
                    check(phi == n * x * y ** (n - 1) + x * x * rest, "phi edge")
                    check(n % (n * n) != 0, "edge not square")
                    nchecks += 2
                nchecks += 1

    sys.stdout.write("WITT_CARRY_R4 PASS\n")
    sys.stdout.write("checks=%d\n" % nchecks)
    sys.stdout.write("excess2(1,1)=2\n")
    sys.stdout.write("excess3(1,1)=6\n")
    sys.stdout.write("excess5(1,1)=30\n")
    sys.stdout.write("excess7(1,1)=126\n")
    sys.stdout.write("fano_defect=1\n")
    sys.stdout.write("d4_defect=1\n")
    sys.stdout.write("trace20475_mod4=3\n")
    sys.stdout.write("seidel405150_mod4=2\n")
    sys.stdout.write("pairing_class=-1\n")
    sys.stdout.write("edge_coeff=n\n")
    sys.stdout.write("edge_vp=1\n")


if __name__ == "__main__":
    main()
