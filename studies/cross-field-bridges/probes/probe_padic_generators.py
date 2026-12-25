#!/usr/bin/env python3
"""Bridge B3: exact 2-adic orbit laws and full-period congruential generators.

Source statements (studies/nested-nonlinear-2adic-determinants, math0 pull
request 216, theorem `gap`; studies/grand-convergence-universal-obstructions,
pull request 231, the threshold r_0(2) = 2 against r_0(p) = 1 for odd p).
With B(x) = 1 + x + x^2, P any integer polynomial and
    F(x) = x + 4 (B(x) + 2 P(x)),
every orbit x_{j+1} = F(x_j) satisfies v_2(x_{j+m} - x_j) = 2 + v_2(m).

Map.  Reduce the orbit modulo 2^k.  The law says x_{j+m} = x_j mod 2^k exactly
when 2^(k-2) divides m.  So the generator x -> F(x) mod 2^k has period exactly
2^(k-2) from every seed and visits every residue congruent to the seed mod 4
once per period: it is a full-period nonlinear congruential generator on each
class mod 4.  On the class x0 + 4y the map is y -> y + B(x0 + 4y) + 2P(x0 + 4y),
which modulo 8 is the linear generator y -> 5y + c with c odd.  Multiplier
congruent to 1 mod 4 and odd increment are the Hull-Dobell conditions (1962)
for a full-period linear congruential generator modulo a power of two.
With step 2 in place of 4 the induced multiplier is 3 mod 4, the Hull-Dobell
condition fails, and so does the full period: the same boundary the source
finds for its determinant law at step 2.  For an odd prime p the condition is
only multiplier = 1 mod p, which matches the source threshold r_0(p) = 1.

The period statement itself is covered by known theory of ergodic maps on the
2-adic integers (Anashin, arXiv:0710.1418).

This file tests the period statement by direct cycle detection, with no
valuation arithmetic and no code from the studies.  Integers only.
"""
import sys


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def poly(coeffs, x, mod):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % mod
    return acc


def make_map(step, pcoeffs, mod):
    def F(x):
        b = (1 + x + x * x) % mod
        return (x + step * (b + 2 * poly(pcoeffs, x, mod))) % mod
    return F


def period(F, seed):
    x = F(seed)
    n = 1
    while x != seed:
        x = F(x)
        n += 1
    return n


def orbit_set(F, seed):
    out = {seed}
    x = F(seed)
    while x != seed:
        out.add(x)
        x = F(x)
    return out


def odd_prime_map(p, a0, c, mod):
    # G(x) = a0 + c (x - x^p) with p not dividing a0, c: the class singled out
    # by the source for odd primes; F(x) = x + p G(x).
    def F(x):
        return (x + p * (a0 + c * (x - pow(x, p, mod)))) % mod
    return F


def main():
    checks = 0
    polys = [[0], [1], [3, 1], [0, 0, 5], [7, 2, 0, 1], [1, 1, 1, 1, 1], [9, 0, 4, 0, 0, 6]]
    # 1. step 4: period exactly 2^(k-2) from every seed, orbit = class mod 4
    for k in range(3, 15):
        mod = 1 << k
        for pc in polys:
            F = make_map(4, pc, mod)
            for seed in (0, 1, 2, 3, 5, 10, 123, 4095):
                seed %= mod
                if period(F, seed) != mod // 4:
                    fail("step 4 period at k=%d P=%r seed=%d" % (k, pc, seed))
                checks += 1
    for k in (6, 9, 12):
        mod = 1 << k
        for pc in polys[:4]:
            F = make_map(4, pc, mod)
            for seed in range(4):
                want = set(range(seed, mod, 4))
                if orbit_set(F, seed) != want:
                    fail("step 4 orbit is not the class mod 4, k=%d" % k)
                checks += 1
    # 2. the induced map on a class is y -> 5y + c (mod 8) with c odd
    for pc in polys:
        for x0 in range(4):
            F = make_map(4, pc, 1 << 7)
            for y in range(8):
                img = (F((x0 + 4 * y) % 128) - x0) // 4 % 8
                c = (F(x0) - x0) // 4 % 8
                if c % 2 != 1 or img != (5 * y + c) % 8:
                    fail("mod 8 reduction, P=%r x0=%d y=%d" % (pc, x0, y))
                checks += 1
    # 3. control, step 2: full period 2^(k-1) on a class mod 2 must FAIL
    short = 0
    total = 0
    for k in range(4, 13):
        mod = 1 << k
        for pc in polys:
            F = make_map(2, pc, mod)
            for seed in (0, 1, 2, 3):
                total += 1
                if period(F, seed) < mod // 2:
                    short += 1
    if short != total:
        fail("step 2 control: %d of %d orbits are short" % (short, total))
    checks += 1
    # 4. odd primes: step p already gives full period p^(k-1) on a class mod p
    for p in (3, 5, 7):
        for k in (2, 3, 4):
            mod = p ** k
            for a0 in (1, 2):
                for c in (1, p - 1):
                    F = odd_prime_map(p, a0, c, mod)
                    for seed in range(p):
                        if period(F, seed) != mod // p:
                            fail("odd prime period p=%d k=%d" % (p, k))
                        checks += 1
    # 5. control: a polynomial outside the source class.  G = 1 + x + x^3
    #    has a root mod 3, so x -> x + 3 G(x) has a fixed point mod 9.
    def Fbad(x):
        return (x + 3 * (1 + x + x ** 3)) % 9
    if period(Fbad, 1) != 1:
        fail("control with a root mod 3 was expected to be a fixed point")
    checks += 1
    print("step 4: period 2^(k-2) for k=3..14, %d polynomials, 8 seeds each" % len(polys))
    print("step 2 control: %d of %d orbits shorter than 2^(k-1)" % (short, total))
    print("PASS checks=%d" % checks)


if __name__ == "__main__":
    main()
