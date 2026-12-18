"""Gap oracle A. Exact fractions and integer-valued polynomial interpolation."""

from math import comb
from functools import lru_cache
from fractions import Fraction as F


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


# 4 atanh(1/3), truncation and an absolute majorant on its tail
L = sum((F(4, i * 3**i) for i in range(1, 601, 2)), F(0))
U = L + F(5, 3**601)
check(F(4, 3) < L < U < F(7, 5), "logarithm")


def small(p, j, a, w, g):
    passed = 0
    for ell in range(76):
        T = p**ell
        if p * T < 201 or 2 * ell + j < 1:
            continue
        d = p ** (2 * ell + j)
        u = (1 + a * w * g * T) / 3
        if (u * d).denominator != 1:
            continue
        v = u + F(1, 2)
        lo = max(201, T + 1, int(L * v - F(25, 201)))
        hi = min(p * T, int(U * v + F(25, 201)))
        for k in range(lo, hi + 1):
            if k * k >= 16 * d or not 2 * k < 3 * u - 1 < F(9 * k, 4):
                continue
            if k < L * v - F(25, k) or k > U * v + F(25, k):
                continue
            passed += 1
            check(k < 10000, ("unhandled length", p, j, a, k))
            for i in range(1, k + 1):
                y = 2 * (int(u * d) - i) + k + 1
                x = y + 2 * d
                if x**k >= 4 * y**k:
                    continue
                check(
                    (x * x - (k - 1) ** 2) ** k < 16 * (y * y - (k - 1) ** 2) ** k,
                    ("needs checking", p, j, a, k, i),
                )
    return passed


def options():
    for p in range(2, 80):
        if any(p % d == 0 for d in range(2, p)):
            continue
        w = F(4 if p == 2 else 1, 3 if p == 3 else 1)
        for j in range(-3, 10):
            g = F(p) ** j
            if g <= F(1, 16):
                continue
            for a in range(1, 109):
                if (
                    a * a * w * w * g >= 81
                    or (p % 3 == 1 and a % 3 != 2)
                    or (p != 3 and a % 3 == 0)
                ):
                    continue
                low = max(1, F(4, 9) * g * a * w)
                high = min(p, g * a * w / 2)
                if low >= high:
                    continue
                yield p, j, a, w, g


@lru_cache(None)
def poly(p, b):
    m = p**b
    v = [0]
    for i in range(b):
        v.append((v[-1] + sum(pow(i * p + a, -1, m) for a in range(1, p))) % m)
    c = []
    while v:
        c.append(v[0])
        v = [(y - x) % m for x, y in zip(v, v[1:])]
    return c


def non(p, z, b):
    m = p**b
    t, r = divmod(z, p)
    return (
        sum(c * comb(t, i) for i, c in enumerate(poly(p, b)))
        + sum(pow(t * p + a, -1, m) for a in range(1, r + 1))
    ) % m


def tree(p, j, a, w, g):
    # ell >= 76. The 3/T allowance bounds |k/T-K|.
    C = a * w * g / 3
    if C * U + F(3, p**76) < 1 or C * L - F(3, p**76) >= p:
        return 0
    if (p, j, a) in ((11, 1, 2), (3, -1, 40)):
        check(100 * g < 11 * (C * L - F(3, p**76)) ** 2, "strong gap")
        return 0
    target = 3 * a * w / 4
    depth = 55
    M = p**depth
    goal = target.numerator * pow(target.denominator, -1, M) % M
    states = [(0, 0, 0)]
    for h in range(1, depth + 1):
        scale = p ** (h - 1)
        lower = (C * L - F(3, p**76)) * scale
        upper = (C * U + F(3, p**76)) * scale
        new = []
        for l, r, last in states:
            # l+r equals floor(k/unit) or one less, for unit=p^(ell-h+1)
            for value in range(int(lower) - 1, int(upper) + 1):
                digit = value - p * (l + r)
                for i in range(max(0, digit - p + 1), min(p, digit + 1)):
                    x, y = p * l + i, p * r + digit - i
                    nxt = last + scale * (
                        non(p, y, depth - h + 1) - non(p, x, depth - h + 1)
                    )
                    if (nxt - goal) % (scale * p) == 0:
                        new.append((x, y, nxt % M))
        if not new:
            return h
        states = new
    raise ArithmeticError(("tree survived", p, j, a, len(states)))


def test():
    checks = 0
    for p in (2, 3, 5, 11, 79):
        for b in (1, 2, 3, 6, 14):
            M = p**b
            value = 0
            for x in range(0, 4097):
                if x % p:
                    value = (value + pow(x, -1, M)) % M
                if x in (0, 1, p - 1, p, p + 1, 4096):
                    est = non(p, x, b)
                    check(value == est, "harmonic check")
                    check((value + 1) % M != est, "mutated harmonic sum")
                    checks += 1
    return checks


if __name__ == "__main__":
    print("negative harmonic controls", test())
    cases = small_count = 0
    depths = {}
    for args in options():
        cases += 1
        small_count += small(*args)
        level = tree(*args)
        depths[level] = depths.get(level, 0) + 1
    print("parameter triples", cases, "short-list lengths", small_count)
    print("extinction levels", sorted(depths.items()))
    print("PASS prime-power gaps")
