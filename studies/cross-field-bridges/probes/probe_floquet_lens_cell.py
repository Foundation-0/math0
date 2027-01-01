#!/usr/bin/env python3
"""Bridge B5: the two-arc shear trace law and stability of periodic
focusing cells.

Source statement (studies/spectral-online-conservation, math0 pull request
258).  For 2x2 matrices A, B of determinant one and H_s = [[1,0],[s,1]], the
loop M_s = H_{-s} A H_s B has trace
    T(s) = T0 + L s - bA bB s^2,
    T0 = tr(AB),  L = bA (B11 - B22) + (A22 - A11) bB,  bA = A12, bB = B12,
and both roots of z^2 - T z + 1 lie on the unit circle exactly when T^2 <= 4.
With s = k v/(u+v), u > 0, v >= 0, the roots stay on the circle for every
pitch exactly when, for e = +1 and e = -1,
    alpha >= 0, gamma >= 0, (beta >= 0 or beta^2 <= 4 alpha gamma),
    alpha = 2 + e T0, beta = 2 alpha + e L k, gamma = alpha + e L k - e bA bB k^2.

Map.  In ray-transfer (ABCD) optics and in linear beam dynamics a thin lens
of focal length f is [[1,0],[-1/f,1]] = H_{-1/f}, and a drift of length d is
[[1,d],[0,1]].  A periodic cell is stable (rays stay bounded) exactly when
|trace| <= 2.  So M_s is a cell made of two arbitrary lossless sections with a
focusing and a defocusing thin lens of equal strength s between them, and the
source statement is an exact stability test over a whole range of lens
strength.  With both sections equal to a drift of length d this is the
alternating-gradient (FODO) cell, and the law gives T(s) = 2 - d^2 s^2, hence
the textbook condition |s d| <= 2, that is f >= d/2.

This file checks the trace law, the FODO special case and the range test with
exact rational arithmetic.  The range test is checked against an independent
criterion: the exact minimum of each quadratic on the interval.  No code from
the study.
"""
import sys
from fractions import Fraction as Fr


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def mul(X, Y):
    return ((X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]),
            (X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]))


def H(s):
    return ((Fr(1), Fr(0)), (s, Fr(1)))


def drift(d):
    return ((Fr(1), d), (Fr(0), Fr(1)))


class Lcg:
    """Small deterministic generator so that runs are reproducible."""
    def __init__(self, seed):
        self.x = seed

    def next(self, lo, hi):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return lo + (self.x >> 33) % (hi - lo + 1)


def unimodular(rng):
    # product of elementary matrices with small rational entries: det = 1
    M = ((Fr(1), Fr(0)), (Fr(0), Fr(1)))
    for _ in range(3):
        a = Fr(rng.next(-6, 6), rng.next(1, 4))
        b = Fr(rng.next(-6, 6), rng.next(1, 4))
        M = mul(M, ((Fr(1), a), (Fr(0), Fr(1))))
        M = mul(M, ((Fr(1), Fr(0)), (b, Fr(1))))
    return M


def trace_law(A, B, s):
    T0 = mul(A, B)[0][0] + mul(A, B)[1][1]
    L = A[0][1] * (B[0][0] - B[1][1]) + (A[1][1] - A[0][0]) * B[0][1]
    return T0 + L * s - A[0][1] * B[0][1] * s * s


def passes(A, B, k):
    T0 = mul(A, B)[0][0] + mul(A, B)[1][1]
    L = A[0][1] * (B[0][0] - B[1][1]) + (A[1][1] - A[0][0]) * B[0][1]
    bb = A[0][1] * B[0][1]
    for e in (1, -1):
        alpha = 2 + e * T0
        beta = 2 * alpha + e * L * k
        gamma = alpha + e * L * k - e * bb * k * k
        if not (alpha >= 0 and gamma >= 0 and (beta >= 0 or beta * beta <= 4 * alpha * gamma)):
            return False
    return True


def stable_on_range(A, B, k):
    """Independent criterion: 2 + e T(s) >= 0 on the closed interval between
    0 and k, by evaluating at the end points and at the vertex if inside."""
    lo, hi = (Fr(0), k) if k >= 0 else (k, Fr(0))
    T0 = mul(A, B)[0][0] + mul(A, B)[1][1]
    L = A[0][1] * (B[0][0] - B[1][1]) + (A[1][1] - A[0][0]) * B[0][1]
    bb = A[0][1] * B[0][1]
    pts = [lo, hi]
    if bb != 0:
        vertex = L / (2 * bb)
        if lo < vertex < hi:
            pts.append(vertex)
    for s in pts:
        T = T0 + L * s - bb * s * s
        if T > 2 or T < -2:
            return False
    return True


def main():
    checks = 0
    rng = Lcg(20261219)
    # 1. trace law on random rational unimodular pairs
    for _ in range(400):
        A, B = unimodular(rng), unimodular(rng)
        s = Fr(rng.next(-9, 9), rng.next(1, 7))
        M = mul(mul(mul(H(-s), A), H(s)), B)
        if M[0][0] * M[1][1] - M[0][1] * M[1][0] != 1:
            fail("determinant")
        if M[0][0] + M[1][1] != trace_law(A, B, s):
            fail("trace law")
        checks += 1
    # 2. FODO cell: two equal drifts, T = 2 - d^2 s^2, stable iff |s d| <= 2
    for dn in range(1, 8):
        for sn in range(-12, 13):
            d, s = Fr(dn, 3), Fr(sn, 4)
            M = mul(mul(mul(H(-s), drift(d)), H(s)), drift(d))
            T = M[0][0] + M[1][1]
            if T != 2 - d * d * s * s:
                fail("FODO trace")
            if (T * T <= 4) != (abs(s * d) <= 2):
                fail("FODO stability")
            checks += 1
    # 3. the range test against the independent criterion
    agree = stable = 0
    for _ in range(3000):
        A, B = unimodular(rng), unimodular(rng)
        k = Fr(rng.next(-8, 8), rng.next(1, 5))
        a, b = passes(A, B, k), stable_on_range(A, B, k)
        if a != b:
            fail("range test disagrees, k=%s" % k)
        agree += 1
        stable += 1 if a else 0
        checks += 1
    if stable == 0 or stable == agree:
        fail("range test sample is one-sided")
    # 4. the source example: T(s) = 1/4 + 16 s (1 - s)
    def J(t):
        return ((t, Fr(-1)), (Fr(1), Fr(0)))
    A = mul(mul(mul(J(Fr(4)), J(Fr(1, 4))), J(Fr(4))), J(Fr(0)))
    B = mul(mul(J(Fr(6)), J(Fr(-1, 2))), J(Fr(-21, 8)))
    for sn in range(0, 9):
        s = Fr(sn, 8)
        if trace_law(A, B, s) != Fr(1, 4) + 16 * s * (1 - s):
            fail("source example")
        checks += 1
    # 5. control: a wrong sign in the quadratic term must be caught
    A, B = drift(Fr(1)), drift(Fr(1))
    s = Fr(3)
    M = mul(mul(mul(H(-s), A), H(s)), B)
    if M[0][0] + M[1][1] == 2 + s * s:
        fail("control not rejected")
    checks += 1
    print("range test: %d cases, %d stable" % (agree, stable))
    print("PASS checks=%d" % checks)


if __name__ == "__main__":
    main()
