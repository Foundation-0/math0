#!/usr/bin/env python3
"""Bridge B2: three-support Davenport constants and circuits of two-row
integer programs.

Source statement (studies/rectangular-davenport-spectrum, math0 pull request
208).  For 2 <= m <= n and the box B = [-m,m] x [-n,n] in Z^2,
    D3(B) = 4mn - delta(m,n),
    delta(m,n) = min{ i*j : i,j >= 1, gcd(i,m) = gcd(j,n) = gcd(2m-i,2n-j) = 1 },
where D3 is the largest length of a minimal zero-sum sequence supported on
exactly three distinct vectors of B.

Map.  Take an integer matrix A with two rows whose columns lie in B.  A
circuit of A is a nonzero integer kernel vector with coprime entries and
minimal support.  For three pairwise non-parallel columns u, v, w the circuit
is (det(v,w), -det(u,w), det(u,v)) / g with g the gcd, and its 1-norm is the
length of the corresponding minimal zero-sum sequence (replace a column by its
negative, which is again in B, whenever its coefficient is negative).  Hence

    max 1-norm of a circuit of any two-row matrix with columns in B
        = max( D3(B), largest circuit on two parallel columns ),

and the source statement gives the exact value 4mn - delta(m,n).  Circuit
norms control step lengths in circuit-augmentation algorithms for integer
programs.  The general link is published: Kuhlmann, Oertel and Wengiel
(arXiv:2611.14140) state that the Davenport constant of a symmetric set is
the largest 1-norm of a Graver basis element.  What the source adds is the
exact value on three columns for unequal row bounds.

This file recomputes the maximum directly in circuit language, by brute force
over all triples of columns, with no code from the study's verifier.
"""
import sys
from math import gcd


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def delta(m, n):
    best = None
    for i in range(1, 2 * m + 1):
        if gcd(i, m) != 1:
            continue
        for j in range(1, 2 * n + 1):
            if gcd(j, n) == 1 and gcd(2 * m - i, 2 * n - j) == 1:
                if best is None or i * j < best:
                    best = i * j
    return best


def max_circuit(m, n):
    """Largest 1-norm of a circuit over all two-row matrices with columns in
    the box, split by support size 3 and support size 2."""
    pts = [(x, y) for x in range(-m, m + 1) for y in range(-n, n + 1) if (x, y) != (0, 0)]
    # one representative per pair {v, -v}: circuits are defined up to column sign
    half = [p for p in pts if p > (0, 0)]
    best3 = 0
    best2 = 0
    L = len(half)
    for a in range(L):
        ux, uy = half[a]
        for b in range(a + 1, L):
            vx, vy = half[b]
            d3 = ux * vy - uy * vx
            if d3 == 0:
                # parallel columns: circuit (|v|/g, |u|/g) along the common line
                gu = gcd(abs(ux), abs(uy))
                gv = gcd(abs(vx), abs(vy))
                s = (gu + gv) // gcd(gu, gv)
                if s > best2:
                    best2 = s
                continue
            for c in range(b + 1, L):
                wx, wy = half[c]
                d1 = vx * wy - vy * wx
                d2 = ux * wy - uy * wx
                if d1 == 0 or d2 == 0:
                    continue
                g = gcd(gcd(abs(d1), abs(d2)), abs(d3))
                s = (abs(d1) + abs(d2) + abs(d3)) // g
                if s > best3:
                    best3 = s
    return best3, best2


def main():
    checks = 0
    rows = []
    for m in range(2, 6):
        for n in range(m, 7):
            b3, b2 = max_circuit(m, n)
            want = 4 * m * n - delta(m, n)
            if b3 != want:
                fail("m=%d n=%d circuit max %d, statement %d" % (m, n, b3, want))
            if b2 > 4 * m * n - 2 * m:
                fail("parallel circuits exceed the collinear ceiling at m=%d n=%d" % (m, n))
            hadamard = 3 * 2 * m * n      # three minors, each at most 2mn
            steinitz = (4 * n + 1) ** 2   # (2*rows*Delta + 1)^rows with Delta = n
            rows.append((m, n, b3, hadamard, steinitz))
            checks += 2
    # negative controls: the formula with delta replaced by a wrong value
    # must disagree somewhere
    bad = 0
    for m in range(2, 6):
        for n in range(m, 7):
            b3, _ = max_circuit(m, n)
            if b3 != 4 * m * n - 1:
                bad += 1
    if bad == 0:
        fail("control: ceiling 4mn-1 would fit every case")
    b3, _ = max_circuit(3, 3)
    if b3 == 4 * 9 - 1:
        fail("control: the square 3x3 reaches 4mn-1")
    checks += 2
    print("m n  max-circuit-1-norm  bound-from-minors(6mn)  steinitz-type-bound((4n+1)^2)")
    for r in rows:
        print("%d %d  %d  %d  %d" % r)
    print("PASS checks=%d" % checks)


if __name__ == "__main__":
    main()
