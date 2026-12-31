#!/usr/bin/env python3
"""Search specified symmetric pairs for equal datasets and unequal Q8 squares.
The main verifier separately proves the three-direction parity identity by
polynomial interpolation. The mixed-direction searches here are finite.
Each unordered pair {p0+v, p0-v} is evaluated once: v and -v give the same
pair, so sign duplicates are skipped and distinct pairs are counted. Every
equal-dataset pair is reported, not only those with unequal squares.
"""
import os
import sys
from fractions import Fraction
from itertools import product
sys.path.append(os.path.dirname(os.path.abspath(__file__)))

import explore_strike3 as E
import rank_strike3 as R

CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))
    if not cond:
        raise ValueError("FAIL: " + name)


def main():
    e = E.unit
    A0 = E.mk((1, 0, -1))
    B0 = E.mk((0, 0, 0), e(0), e(0), e(1))
    C0 = E.mk((0, 0, 0), e(2), e(4), e(6))
    p0 = R.coords(A0, B0, C0)
    Q0 = E.Q8(A0, B0, C0)
    check("Q8(p0) = 0", Q0 == 0)

    def evaluate(v):
        """Return (D(p0+v), D(p0-v), Q8(p0+v), Q8(p0-v)) exactly."""
        pp = [p0[i] + v[i] for i in range(81)]
        pm = [p0[i] - v[i] for i in range(81)]
        Ap, Bp, Cp = R.uncoords(pp)
        Am, Bm, Cm = R.uncoords(pm)
        return (R.dataset_full(Ap, Bp, Cp), R.dataset_full(Am, Bm, Cm),
                E.Q8(Ap, Bp, Cp), E.Q8(Am, Bm, Cm))

    def unit_vec(j, c=Fraction(1)):
        v = [Fraction(0)] * 81
        v[j] = c
        return v

    # Coordinates used by the two finite mixed-direction searches.
    quad_coords = [6, 16, 26, 33, 34, 37, 40, 43, 45, 49, 51, 53, 60, 70, 80]

    found = []
    seen_pairs = set()

    def hunt(tag, v, st):
        """Evaluate the symmetric pair (p0+v, p0-v) once per distinct pair.

        v and -v give the same unordered pair, so sign duplicates are skipped.
        Records kill-gate candidates and per-stage collision statistics.
        """
        key = min(tuple(v), tuple(-x for x in v))
        st["iters"] += 1
        if key in seen_pairs:
            st["dupes"] += 1
            return
        seen_pairs.add(key)
        Dp, Dm, Qp, Qm = evaluate(v)
        st["pairs"] += 1
        if Dp == Dm:
            st["collisions"] += 1
            if Qp ** 2 != Qm ** 2:
                found.append((tag, Qp, Qm))
                print("KILL GATE CANDIDATE: %s: dataset collides, Q8 = %s vs %s, Q8^2 = %s vs %s"
                      % (tag, Qp, Qm, Qp ** 2, Qm ** 2))

    def report(stage, st):
        print("%s: %d candidates, %d distinct pairs evaluated (%d sign duplicates skipped), "
              "%d equal-dataset pairs, %d kill candidates"
              % (stage, st["iters"], st["pairs"], st["dupes"], st["collisions"], len(found)))

    # Stage 1: v in span{e60,e70,e80} with small integer coefficients. These
    # pairs are already settled by the three-direction parity identity.
    st1 = {"iters": 0, "pairs": 0, "dupes": 0, "collisions": 0}
    for t1, t2, t3 in product(range(-2, 3), repeat=3):
        if (t1, t2, t3) == (0, 0, 0):
            continue
        v = [Fraction(0)] * 81
        v[60] = Fraction(t1)
        v[70] = Fraction(t2)
        v[80] = Fraction(t3)
        hunt("span3 v=(%d,%d,%d)" % (t1, t2, t3), v, st1)
    report("stage 1", st1)

    # Stage 2: v = e60 + c*e_j for the other quadratic coords (cross terms may
    # give Q8 an even part while dataset stays even)
    st2 = {"iters": 0, "pairs": 0, "dupes": 0, "collisions": 0}
    for j in quad_coords:
        if j in (60, 70, 80):
            continue
        for c in (Fraction(1), Fraction(-1), Fraction(2), Fraction(-2), Fraction(1, 2), Fraction(-1, 2)):
            v = unit_vec(60)
            v[j] += c
            hunt("e60+%s e%d" % (c, j), v, st2)
    report("stage 2", st2)

    # Stage 3: pairs within span{e60,e70,e80} PLUS one extra quadratic coord
    st3 = {"iters": 0, "pairs": 0, "dupes": 0, "collisions": 0}
    for j in quad_coords:
        if j in (60, 70, 80):
            continue
        for (t1, t2, t3) in ((1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1), (1, -1, 0), (1, 0, -1)):
            for c in (Fraction(1), Fraction(-1)):
                v = [Fraction(0)] * 81
                v[60] = Fraction(t1)
                v[70] = Fraction(t2)
                v[80] = Fraction(t3)
                v[j] += c
                hunt("span3+e%d v=(%d,%d,%d)+%s e%d" % (j, t1, t2, t3, c, j), v, st3)
    report("stage 3", st3)
    print("total: %d distinct pairs evaluated, %d equal-dataset pairs, %d kill candidates"
          % (len(seen_pairs), st1["collisions"] + st2["collisions"] + st3["collisions"], len(found)))

    # diagnosis: is Q8 even/odd structured in the 3-span? print Q8(p0+v) and
    # Q8(p0-v) for a few v to see the even part
    print("\ndiagnosis - Q8(p0+v) vs Q8(p0-v) for small v in span{e60,e70,e80}:")
    for (t1, t2, t3) in ((1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1), (2, 1, 0), (1, 2, 0)):
        v = [Fraction(0)] * 81
        v[60] = Fraction(t1)
        v[70] = Fraction(t2)
        v[80] = Fraction(t3)
        Dp, Dm, Qp, Qm = evaluate(v)
        print("  v=(%d,%d,%d): D collides=%s, Q8+=%s, Q8-=%s, Q8+^2=%s, Q8-^2=%s, equal-squares=%s"
              % (t1, t2, t3, Dp == Dm, Qp, Qm, Qp ** 2, Qm ** 2, Qp ** 2 == Qm ** 2))

    npass = sum(1 for _, ok in CHECKS if ok)
    print("\nSUMMARY: %d PASS, %d FAIL; kill-gate candidates found: %d" % (npass, len(CHECKS) - npass, len(found)))
    if found:
        print("RESULT: KILL GATE CANDIDATE(S) FOUND - verify and seal")
        for f in found:
            print("  ", f)
        raise ValueError("distinct-Q8^2 collision in tested family")
    else:
        print("RESULT: no distinct-Q8^2 collision found in tested families")


if __name__ == "__main__":
    main()
