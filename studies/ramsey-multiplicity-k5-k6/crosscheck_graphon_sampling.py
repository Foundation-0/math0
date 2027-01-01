"""Seeded sampling cross-check of the 512-part (K5) and 2048-part (K6) graphons.

Standard library only; integer arithmetic only (no floating point, no bare
`assert`); the generator is a hand-written splitmix64, so the sample stream does
not depend on the Python version.  Run with `python3 -I -B`.

What it checks.  The orbit histogram in `verify_ramsey_k5_k6.py` is derived from
Hamming weights only, so the Jordan-Wigner phase never enters `count()`.  This
script instead evaluates the graphon directly from its edge rule (including the
phase) on random vertex tuples.  At r = 0 and r = 1/2 every edge density is 0 or 1,
so the colouring is deterministic, and the number of monochromatic n-tuples among
N iid uniform tuples is Binomial(N, P_n(r)) with P_n the certified polynomial.
The check accepts iff (hits - N P)^2 <= 25 N P (1 - P) (a 5-sigma test, exact
rational arithmetic).  At r = 0 the special edges are always red, so only the r = 1/2
runs involve the phase.

What it does NOT show.  It is a statistical consistency check at a precision of a
few percent (K5) or about ten percent (K6) of P_n.  It does not replace an exact
count, and the sample is too small to detect a small change of the polynomial.
"""
from fractions import Fraction as F

MASK = (1 << 64) - 1
P5 = [7459, -3220, 5010, -770, 185, 0, 40, 0, 0, 0]
P6 = [801256, -175500, 320700, -30420, 12420, 1002, 2640, 0, 240, 320]


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def splitmix(state):
    while True:
        state = (state + 0x9E3779B97F4A7C15) & MASK
        z = state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        yield z ^ (z >> 31)


POP = [bin(x).count("1") for x in range(16)]
QF = [1 if POP[x] in (1, 2) else 0 for x in range(16)]


def monochromatic(vs, half):
    """1 iff the sampled vertices form a monochromatic clique.  Edges with
    dw != 0 and |dv| in {0, 2, 3, 4} follow the rule of the README; the special
    edges (dw = 0, |dv| = 1) have blue density 2r when a xor a' equals the phase
    and 0 otherwise, so at r = 0 they are always red and at r = 1/2 they are blue
    iff the phase test holds and red otherwise."""
    ok_red = ok_blue = True
    for i, (ui, vi, wi, ai) in enumerate(vs):
        for uj, vj, wj, aj in vs[:i]:
            dw, dv = wi ^ wj, vi ^ vj
            if dw:
                if QF[dv] ^ (POP[(ui ^ uj) & dw] & 1):
                    ok_blue = False
                else:
                    ok_red = False
            else:
                p = POP[dv]
                if p == 2:
                    ok_blue = False
                elif p != 1:
                    ok_red = False
                else:
                    bit = dv.bit_length() - 1
                    phase = POP[vi & ((1 << bit) - 1)] & 1
                    if half and (ai ^ aj) == phase:
                        ok_red = False
                    else:
                        ok_blue = False
            if not (ok_red or ok_blue):
                return 0
    return 1


def sample(n, N, seed, half):
    """Count monochromatic n-tuples among N iid uniform vertex tuples."""
    L = 1 << (n - 3)
    gen = splitmix(seed)
    hits = 0
    for _ in range(N):
        vs = []
        for _ in range(n):
            z = next(gen)
            vs.append((z & (L - 1), (z >> 8) & 15, (z >> 16) & (L - 1), (z >> 24) & 1))
        hits += monochromatic(vs, half)
    return hits


def poly(coeffs, r, k):
    return sum(c * r ** j for j, c in enumerate(coeffs)) / F(1 << k)


def test(name, n, N, seed, half, coeffs, k):
    r = F(1, 2) if half else F(0)
    P = poly(coeffs, r, k)
    hits = sample(n, N, seed, half)
    dev = (hits - N * P) ** 2
    bound = 25 * N * P * (1 - P)
    check(dev <= bound, "sampling check failed: " + name)
    print(name, "N", N, "hits", hits, "expected", round(N * P), "ok")


test("K5 r=0", 5, 3000000, 1, False, P5, 22)
test("K5 r=1/2", 5, 3000000, 2, True, P5, 22)
test("K6 r=0", 6, 6000000, 3, False, P6, 34)
test("K6 r=1/2", 6, 6000000, 4, True, P6, 34)
print("PASS sampling cross-check")
