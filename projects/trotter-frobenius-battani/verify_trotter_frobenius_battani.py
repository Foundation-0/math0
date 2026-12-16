#!/usr/bin/env python3
"""Exact matrix, walk and chord checks over the integers and rationals."""
import json
import hashlib
from fractions import Fraction as F
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE / "TROTTER_FROBENIUS_BATTANI_CERT.json"
CHECKS = []


def check(name, cond):
    CHECKS.append({"name": name, "passed": bool(cond)})


# ---------- exact matrix helpers (Fraction entries) ----------
def mm(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)]


def ma(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A))] for i in range(len(A))]


def ms(A, s):
    return [[A[i][j] * s for j in range(len(A))] for i in range(len(A))]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def comm(A, B):
    AB, BA = mm(A, B), mm(B, A)
    return [[AB[i][j] - BA[i][j] for j in range(len(A))] for i in range(len(A))]


def mat(offset, k, n):  # deterministic exact matrix, no RNG
    return [[F(((r * 3 + c * 13 + k * 5 + offset) % 7) - 3, 1 + (r + c) % 3)
             for c in range(n)] for r in range(n)]


def prod(mats, n=2):
    R = eye(n)
    for M in mats:
        R = mm(R, M)
    return R


def is_zero(M):
    return all(v == 0 for row in M for v in row)


# ---------- Pillar 1: telescoping + centered Trotter defect ----------
def pillar1():
    for n in (2, 3):
        for r in range(2, 7):
            Us = [mat(0, k, n) for k in range(r)]
            Vs = [mat(1, k, n) for k in range(r)]
            Es = [ma(Us[k], ms(Vs[k], F(-1))) for k in range(r)]
            lhs = ma(prod(Us, n), ms(prod(Vs, n), F(-1)))
            rhs = [[F(0)] * n for _ in range(n)]
            for k in range(r):
                term = mm(mm(prod(Vs[:k], n), Es[k]), prod(Vs[k + 1:], n))
                rhs = ma(rhs, term)
            for a in range(r):
                for b in range(a + 1, r):
                    mid = prod(Vs[a + 1:b], n) if b > a + 1 else eye(n)
                    term = mm(mm(mm(prod(Vs[:a], n), Es[a]), mm(mid, Es[b])),
                              prod(Us[b + 1:], n))
                    rhs = ma(rhs, term)
            check(f"telescoping r={r} n={n}", lhs == rhs)
    # Strang vs asymmetric splitting (Taylor truncation through h^3)
    def pmul(P, Q, d=3):
        R = [[[F(0)] * 2 for _ in range(2)] for _ in range(d + 1)]
        for i in range(d + 1):
            for j in range(d + 1 - i):
                R[i + j] = ma(R[i + j], mm(P[i], Q[j]))
        return R

    def exp_trunc(M):
        M2, M3 = mm(M, M), mm(mm(M, M), M)
        return [eye(2), M, ms(M2, F(1, 2)), ms(M3, F(1, 6))]
    def strang_defect(A, B):
        E1, E2 = exp_trunc(ms(A, F(1, 2))), exp_trunc(B)
        S2 = pmul(pmul(E1, E2), E1)
        EAB = exp_trunc(ma(A, B))
        return [ma(S2[i], ms(EAB[i], F(-1))) for i in range(4)]

    def cubic_formula(A, B):
        cAB = comm(A, B)
        return ms(ma(ms(comm(A, cAB), F(-1)), ms(comm(B, cAB), F(-2))), F(1, 24))

    # Several integer 2x2 pairs (deterministic, no RNG), not a single witness.
    pairs = [([[F(0), F(1)], [F(0), F(0)]], [[F(0), F(0)], [F(1), F(0)]])]
    pairs += [(mat(2, j, 2), mat(5, j + 1, 2)) for j in range(6)]
    for idx, (A, B) in enumerate(pairs):
        D2 = strang_defect(A, B)
        check(f"strang h^1,h^2 defect vanish pair {idx}",
              is_zero(D2[1]) and is_zero(D2[2]))
        check(f"strang h^3 cubic formula pair {idx}", D2[3] == cubic_formula(A, B))
    A, B = pairs[0]
    check("witness noncommuting", not is_zero(comm(A, B)))
    S1 = pmul(exp_trunc(A), exp_trunc(B))
    EAB = exp_trunc(ma(A, B))
    D1 = [ma(S1[i], ms(EAB[i], F(-1))) for i in range(4)]
    check("asym h^2 == (1/2)[A,B]", D1[2] == ms(comm(A, B), F(1, 2)))
    # Negative control: a perturbed cubic coefficient must be rejected.
    A, B = pairs[1]
    check("negative control: wrong cubic coefficient rejected",
          strang_defect(A, B)[3] != ma(cubic_formula(A, B), eye(2)))


# ---------- Pillar 2: char-0 vs F2 Frobenius walk separation ----------
def jmat(n):
    return [[F(int((j - i) % n in (0, 1, n - 1))) for j in range(n)]
            for i in range(n)]


def mpow(M, k):
    R = eye(len(M))
    for _ in range(k):
        R = mm(R, M)
    return R


def pillar2():
    for n in (33, 35):
        J = jmat(n)
        for m in range(5):
            k = 2 ** m
            Jk = mpow(J, k)
            row_sum = sum(Jk[0][j] * F(1) for j in range(n))
            check(f"char0 walk n={n} k={k}", row_sum == F(3 ** k))
            check(f"char0 total n={n} k={k}",
                  sum(sum(row) for row in Jk) == F(n * 3 ** k))
            Jk2 = [[int(v) % 2 for v in row] for row in Jk]
            w = sum(Jk2[0])
            check(f"F2 row weight n={n} k={k}", w == 3)
    tri = [(a, b, 16 - a - b) for a in range(17) for b in range(17 - a)]
    ok = all((comb(16, a) * comb(16 - a, b)) % 2 ==
             int((a, b, 16 - a - b) in {(16, 0, 0), (0, 16, 0), (0, 0, 16)})
             for a, b, c in tri)
    check("trinomial parity Frobenius collapse k=16", ok)
    check("3^16 == 43046721", 3 ** 16 == 43046721)


# ---------- Pillar 3: Al-Battani chord / Chebyshev (exact polys over Q) ----------
def padd_p(P, Q):
    n = max(len(P), len(Q))
    return [(P[i] if i < len(P) else F(0)) + (Q[i] if i < len(Q) else F(0))
            for i in range(n)]


def pmul_p(P, Q):
    R = [F(0)] * (len(P) + len(Q) - 1)
    for i, a in enumerate(P):
        for j, b in enumerate(Q):
            R[i + j] += a * b
    return R


def pscale(P, s):
    return [c * s for c in P]


def ptrim(P):
    while len(P) > 1 and P[-1] == 0:
        P = P[:-1]
    return P


def peval(P, x):
    r = F(0)
    for c in reversed(P):
        r = r * x + c
    return r


def pillar3():
    x = [F(0), F(1)]  # variable
    T = [[F(1)], [F(0), F(1)]]        # T_0, T_1(c)
    U = [[F(1)], [F(0), F(2)]]        # U_0, U_1(c) = 2c
    for m in range(2, 13):
        T.append(padd_p(pmul_p([F(0), F(2)], T[-1]), pscale(T[-2], F(-1))))
        U.append(padd_p(pmul_p([F(0), F(2)], U[-1]), pscale(U[-2], F(-1))))
    one_minus_c2 = [F(1), F(0), F(-1)]
    for m in range(1, 13):
        lhs = padd_p(pmul_p(T[m], T[m]),
                     pmul_p(one_minus_c2, pmul_p(U[m - 1], U[m - 1])))
        check(f"Pell T_m^2+(1-c^2)U^2=1 m={m}", ptrim(lhs) == [F(1)])
    for t in (F(1, 2), F(1, 3), F(2, 3), F(1, 5), F(3, 4)):
        c = (1 - t * t) / (1 + t * t)
        s = 2 * t / (1 + t * t)
        check(f"pythagorean t={t}", c * c + s * s == 1)
        for m in range(1, 13):
            check(f"Pell numeric t={t} m={m}",
                  peval(T[m], c) ** 2 + (1 - c * c) * peval(U[m - 1], c) ** 2 == 1)
    # chord identities as exact polys in c=cos(theta/2), R=1
    cos_th = padd_p(pscale(pmul_p(x, x), F(2)), [F(-1)])        # cos th = 2c^2-1
    crd_th = pscale(padd_p([F(1)], pscale(cos_th, F(-1))), F(2))  # 2(1-cos th)
    cos_pi_th = pscale(cos_th, F(-1))                          # cos(pi-th) = -cos th
    crd_pi = pscale(padd_p([F(1)], pscale(cos_pi_th, F(-1))), F(2))
    check("chord-squared crd^2(th)=2R^2(1-cos th)", crd_th == [F(4), F(0), F(-4)])
    check("supplementary crd^2(th)+crd^2(pi-th)=4R^2",
          ptrim(padd_p(crd_th, crd_pi)) == [F(4)])
    # bisection: (2R^2-crd^2(th/2))^2 = R^2(4R^2-crd^2(th)); crd^2(th/2)=2(1-c)
    crd_half = pscale(padd_p([F(1)], pscale(x, F(-1))), F(2))
    two_minus_half = padd_p([F(2)], pscale(crd_half, F(-1)))
    lhs_b = pmul_p(two_minus_half, two_minus_half)
    rhs_b = padd_p([F(4)], pscale(crd_th, F(-1)))
    check("bisection rationalized identity", lhs_b == rhs_b)


pillar1()
pillar2()
pillar3()
all_passed = all(c["passed"] for c in CHECKS)
cert = {
    "arithmetic": "exact Z/Q (fractions.Fraction, int)",
    "pillars": ["trotter_defect", "frobenius_walk", "battani_chord"],
    "all_checks_passed": all_passed,
    "checks": CHECKS,
}
CERT.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
digest = hashlib.sha256(CERT.read_bytes()).hexdigest()
print(f"checks={len(CHECKS)} passed={sum(c['passed'] for c in CHECKS)} "
      f"failures={sum(not c['passed'] for c in CHECKS)} sha256={digest}")
if not all_passed:
    raise SystemExit(1)
