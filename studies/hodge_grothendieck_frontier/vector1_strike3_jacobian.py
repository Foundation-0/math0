#!/usr/bin/env python3
"""Exact differential ranks for the Strike-3 dataset and Q8.

Along a single coordinate direction only one input changes. Each of the seven
dataset arguments is then affine in the coordinate, since star is bilinear.
The cubic polarization has directional degree at most three. H8 has
multidegree (3,3,2), and pairing G8 with C gives Q8 multidegree (3,3,3).
Four interpolation nodes therefore suffice for either differential.

Uses explore_strike3.py and rank_strike3.py, sealed in SHA256SUMS.txt.
"""
import os
import random
import sys
from fractions import Fraction
sys.path.append(os.path.dirname(os.path.abspath(__file__)))

import explore_strike3 as E      # J3(O) ops: mk, unit, ONE, Q8, star, cup3, A1, B1, C1
import rank_strike3 as R         # coords, uncoords, jacobian, rank_frac, dataset_full, poly_interp

CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))
    if not cond:
        raise ValueError("FAIL: " + name)


def build_JD(A, B, C):
    """Exact 84x81 Jacobian of the dataset at (A,B,C). Directional degree bound three."""
    return R.jacobian(R.coords(A, B, C), R.dataset_full, 3)


def build_dQ8(A, B, C):
    """Exact 1x81 differential row of Q8 at (A,B,C). Directional degree bound three."""
    return R.jacobian(R.coords(A, B, C), lambda A, B, C: (E.Q8(A, B, C),), 3)[0]


def main():
    e = E.unit
    # T1 = companion study A Thm 5(b) exceptional triple
    A1, B1, C1 = E.A1, E.B1, E.C1
    JT1 = build_JD(A1, B1, C1)
    rT1 = R.rank_frac(JT1)
    check("rank J_D(T1) = 29", rT1 == 29)
    dT1 = build_dQ8(A1, B1, C1)
    check("dQ8 in row span at T1 (rank stays 29)", R.rank_frac(JT1 + [dT1]) == 29)
    print("T1: rank J_D = %d, rank(J_D + dQ8) = %d (local determination)"
          % (rT1, R.rank_frac(JT1 + [dT1])))

    # p0 = companion study B collision stratum point
    A0 = E.mk((1, 0, -1))
    B0 = E.mk((0, 0, 0), e(0), e(0), e(1))
    C0 = E.mk((0, 0, 0), e(2), e(4), e(6))
    check("Q8(p0) = 0", E.Q8(A0, B0, C0) == 0)
    J0 = build_JD(A0, B0, C0)
    r0 = R.rank_frac(J0)
    check("rank J_D(p0) = 28 (rank drop)", r0 == 28)
    d0 = build_dQ8(A0, B0, C0)
    r0e = R.rank_frac(J0 + [d0])
    check("dQ8 ESCAPES row span at p0 (rank 28 -> 29)", r0e == 29)
    print("p0: rank J_D = %d, rank(J_D + dQ8) = %d (escape)" % (r0, r0e))

    # exact linear slopes along the escaping single-coordinate directions
    p0c = R.coords(A0, B0, C0)
    for j, slope in ((60, Fraction(4)), (70, Fraction(4)), (80, Fraction(-4))):
        ts = [Fraction(t) for t in range(10)]
        ys = []
        for t in ts:
            p = list(p0c)
            p[j] += t
            A, B, C = R.uncoords(p)
            ys.append(E.Q8(A, B, C))
        std = R.poly_interp_coeffs(ts, ys)
        check("Q8(p0 + t e%d) = %s t exactly" % (j, slope),
              std[0] == 0 and std[1] == slope and all(std[k] == 0 for k in range(2, 10)))
        print("Q8(p0 + t e%d) = %s t (exact, degree-9 interpolation)" % (j, slope))

    # second generic point (seeded) - rank 29 is generic
    rng = random.Random(20261231)

    def rnd():
        return E.mk([Fraction(rng.randint(-1, 1)) for _ in range(3)],
                    [Fraction(rng.randint(-1, 1)) for _ in range(8)],
                    [Fraction(rng.randint(-1, 1)) for _ in range(8)],
                    [Fraction(rng.randint(-1, 1)) for _ in range(8)])
    Ag, Bg, Cg = rnd(), rnd(), rnd()
    Jg = build_JD(Ag, Bg, Cg)
    check("rank J_D = 29 at seeded generic point", R.rank_frac(Jg) == 29)
    dg = build_dQ8(Ag, Bg, Cg)
    check("dQ8 in row span at seeded generic point", R.rank_frac(Jg + [dg]) == 29)
    print("generic(seed 20261231): rank J_D = 29, dQ8 in row span")

    npass = sum(1 for _, ok in CHECKS if ok)
    print("SUMMARY: %d PASS, %d FAIL" % (npass, len(CHECKS) - npass))
    if npass != len(CHECKS):
        raise ValueError("failures present")
    print("RESULT: ALL CHECKS PASS")


if __name__ == "__main__":
    main()
