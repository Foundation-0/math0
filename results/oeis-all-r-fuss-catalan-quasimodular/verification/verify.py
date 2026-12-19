#!/usr/bin/env python3
"""Independent exact-arithmetic cross-check of the repository's mathematical claims.

Run:  python3 -I -B verification/verify.py   (about 20 seconds, standard library only)

The Lean development proves its theorems inside the formal algebra Q[E2, E4, E6] and leaves the
bridge to Hanna's bivariate power series (q-series evaluation, Jacobi's identity, coefficient
extraction) unformalised.  This script tests that bridge, and re-derives every numerical claim
of the theorem statements by a separate computation that shares no code with the Lean proofs.

Nothing here is a proof.  Section B is a finite check of an identity between power series
(all coefficients up to the stated truncation orders, exactly, over Q); sections C-F re-verify
identities that Lean proves in full.
"""
import os
import random
import sys
import time
from fractions import Fraction as Fr
from math import factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hanna  # noqa: E402
import qm  # noqa: E402
from qm import (ONE, E2, E4, E6, E12, Delta, Sigma1, Sigma3, Sigma5, add, betaK,  # noqa: E402
                fussCatalan, masterFormula, monos, mul, psiCoeff, smul, sub, tSigma1,
                t2Sigma1, tSigma3, theta, weight, wproj)

HERE = os.path.dirname(os.path.abspath(__file__))
FAILED = []
T0 = time.time()
RNG = random.Random(20260101)


def check(label, ok):
    print(f"  [{'ok' if ok else 'FAIL'}] {label}   ({time.time() - T0:.1f}s)")
    if not ok:
        FAILED.append(label)


def lin(*terms):
    acc = {}
    for c, p in terms:
        acc = add(acc, smul(c, p))
    return acc


def euler_cube(N):
    """(q; q)_infinity^3 mod q^N."""
    eul = [Fr(1)] + [Fr(0)] * (N - 1)
    for n in range(1, N):
        for i in range(N - 1, n - 1, -1):
            eul[i] -= eul[i - n]
    return qm.qs_mul(qm.qs_mul(eul, eul, N), eul, N)


def qs_theta(f):
    return [n * c for n, c in enumerate(f)]


# ---------------------------------------------------------------------------------------------
print("A. Hanna's equation solved directly; OEIS triangles")


def read_triangle(name):
    with open(os.path.join(HERE, "data", name), encoding="utf-8") as fh:
        return [[int(t) for t in line.split()] for line in fh if not line.startswith("#")]


for name, r in (("A355350.txt", 0), ("A355360.txt", 1)):
    rows = read_triangle(name)
    n_max = len(rows) - 1
    B, _ = hanna.solve_hanna(Fr(r), n_max, n_max)
    got = [[(1 if n == 0 and k == 0 else 0) + B.c[k][n] for k in range(n + 1)]
           for n in range(n_max + 1)]
    check(f"direct solution at r = {r} reproduces OEIS {name[:-4]} rows 0..{n_max} "
          f"({sum(map(len, rows))} terms)", got == rows)

# ---------------------------------------------------------------------------------------------
print("B. The unformalised bridge:  A_r(x, y) = sum_k F_{r,k}(x) * (x y / (x; x)^3)^k")

K, EXTRA = 13, 10
N = K + EXTRA
ev = qm.QEval(N + 1)
J0 = euler_cube(N + 1)
RS = [Fr(0), Fr(1), Fr(2), Fr(3), Fr(-1), Fr(-2), Fr(1, 2), Fr(-3, 2), Fr(5, 3),
      Fr(-1, 2) - Fr(1, 6), Fr(-1, 2) - Fr(1, 13)]
for r in RS:
    B, th = hanna.solve_hanna(r, K, N)
    ok = th[1] == J0                      # Jacobi: sum (-1)^m (2m+1) x^(m(m+1)/2) = (x; x)^3
    Jk = [Fr(1)] + [Fr(0)] * N
    for k in range(1, K + 1):
        Jk = qm.qs_mul(Jk, J0, N + 1)
        lhs = qm.qs_mul(B.c[k], Jk, N + 1)                       # [y^k] A_r  *  (x; x)^(3k)
        rhs = [Fr(0)] * k + ev(masterFormula(r, k))[:N + 1 - k]  # x^k * F_{r,k}(x)
        ok = ok and lhs == rhs
    check(f"r = {str(r):>6}: columns 1..{K} of A_r equal x^k F_(r,k) / (x; x)^(3k) mod x^{N + 1}", ok)

# negative control: the comparison above must be able to fail.  Shift beta_k by 1/1000 at r = 1;
# column 1 does not involve beta, every other column must now disagree.
B, _ = hanna.solve_hanna(Fr(1), K, N)
Jk, bad = [Fr(1)] + [Fr(0)] * N, []
for k in range(1, K + 1):
    Jk = qm.qs_mul(Jk, J0, N + 1)
    b = betaK(Fr(1), k) + Fr(1, 1000)
    Fk = lin(*[(b ** (k - 1 - 2 * j) / (k * factorial(k - 1 - 2 * j)), psiCoeff(k, j))
               for j in range((k - 1) // 2 + 1)])
    if qm.qs_mul(B.c[k], Jk, N + 1) != [Fr(0)] * k + ev(Fk)[:N + 1 - k]:
        bad.append(k)
check("negative control: perturbing beta_k by 1/1000 breaks every column 2..13 (and only those)",
      bad == list(range(2, K + 1)))

# the three classical inputs of the bridge, on q-series
NQ = 40
evq = qm.QEval(NQ)
e2, e4, e6 = qm.eisenstein(NQ)
m2 = lambda f, g: qm.qs_mul(f, g, NQ)  # noqa: E731
check("Ramanujan's system holds for the Eisenstein q-series (mod q^40)",
      qs_theta(e2) == [(a - b) / 12 for a, b in zip(m2(e2, e2), e4)]
      and qs_theta(e4) == [(a - b) / 3 for a, b in zip(m2(e2, e4), e6)]
      and qs_theta(e6) == [(a - b) / 2 for a, b in zip(m2(e2, e6), m2(e4, e4))])
ok = True
for _ in range(25):
    p = qm.clean({(RNG.randint(0, 3), RNG.randint(0, 2), RNG.randint(0, 2)):
                  Fr(RNG.randint(-9, 9), RNG.randint(1, 7)) for _ in range(5)})
    ok = ok and evq(theta(p)) == qs_theta(evq(p))
check("evaluation Q[E2,E4,E6] -> Q[[q]] intertwines QPoly.theta with q d/dq (25 random elements)", ok)

J = []
for m in range(8):
    s = [Fr(0)] * NQ
    n = 0
    while n * (n + 1) // 2 < NQ:
        s[n * (n + 1) // 2] += (-1) ** n * (2 * n + 1) ** (2 * m + 1)
        n += 1
    J.append(s)
j0 = euler_cube(NQ)
check("J_0 = (q; q)^3 and 8 theta J_0 = (E2 - 1) J_0  (hypothesis of Theorem 2b)",
      J[0] == j0 and [8 * v for v in qs_theta(j0)] == m2([e2[0] - 1] + e2[1:], j0))
check("J_{m+1} = 8 theta J_m + J_m and J_m = c_m(E2,E4,E6) * J_0 for m <= 7  (Theorem 2b on q-series)",
      all(J[m + 1] == [8 * a + b for a, b in zip(qs_theta(J[m]), J[m])] for m in range(7))
      and all(J[m] == m2(evq(qm.cLadder(m)), j0) for m in range(8)))

# Theta(e^u) = J_0 * g_0(u): coefficientwise in u
NU = 10
h_even = [qm.hQM(n // 2) if n % 2 == 0 else {} for n in range(NU)]
exp_half = [smul(Fr(-1, 2) ** n / factorial(n), ONE) for n in range(NU)]
g0 = [{}] + qm.ps_mul(exp_half, h_even, NU)[:NU - 1]
ok = True
for n in range(NU):
    s = [Fr(0)] * NQ
    m = 0
    while m * (m + 1) // 2 < NQ:
        for mm in (m, -1 - m):
            s[m * (m + 1) // 2] += Fr((-1) ** (mm % 2) * mm ** n, factorial(n))
        m += 1
    ok = ok and s == m2(evq(g0[n]), j0)
check("sum_m (-1)^m q^(m(m+1)/2) e^(m u) = (q; q)^3 * g_0(u)  mod (u^10, q^40)", ok)

# ---------------------------------------------------------------------------------------------
print("C. Theorem 1 over R = Q: Lagrange flow, group law, spectral-gap threshold law")


def us_mul(f, g, n):
    out = [Fr(0)] * n
    for i, a in enumerate(f[:n]):
        if a:
            for j, b in enumerate(g[:n - i]):
                out[i + j] += a * b
    return out


def us_rpow(r, f, n):
    """f^r via the binomial series in (f - 1); requires f[0] = 1."""
    d = [Fr(0)] + list(f[1:n])
    out, pw = [Fr(0)] * n, [Fr(1)] + [Fr(0)] * (n - 1)
    for j in range(n):
        c = hanna.gbinom(r, j)
        out = [a + c * b for a, b in zip(out, pw)]
        pw = us_mul(pw, d, n)
    return out


def us_comp(f, g, n):
    out, pw = [Fr(0)] * n, [Fr(1)] + [Fr(0)] * (n - 1)
    for j in range(n):
        out = [a + f[j] * b for a, b in zip(out, pw)]
        pw = us_mul(pw, g, n)
    return out


def flow(r, phi, n):
    F = [Fr(1)] + [Fr(0)] * (n - 1)
    for _ in range(n):
        F = us_comp(phi, [Fr(0)] + us_rpow(r, F, n)[:n - 1], n)
    return F


def neg_binom(a, n):
    return qm.binomQ(Fr(a) + n - 1, n) if n else Fr(1)


ok_gap, ok_grp = True, True
for _ in range(40):
    g = RNG.randint(1, 4)
    n = 2 * g + 1
    r = Fr(RNG.randint(-6, 6), RNG.randint(1, 4))
    E = [Fr(0)] * g + [Fr(RNG.randint(-5, 5), RNG.randint(1, 3)) for _ in range(n - g)]
    phi = [1 + E[i] for i in range(n)]
    F = flow(r, phi, n)
    for k in range(1, n):
        conv = sum(neg_binom(r * k, i) * E[k - i] for i in range(k + 1))
        if k < g:
            want = fussCatalan(r, k)
        elif k < 2 * g:
            want = fussCatalan(r, k) + conv
        else:
            want = fussCatalan(r, k) + conv + g * r * E[g] ** 2
        ok_gap = ok_gap and F[k] == want
    s = Fr(RNG.randint(-4, 4), RNG.randint(1, 3))
    ok_grp = ok_grp and flow(r + s, phi, n) == flow(r, flow(s, phi, n), n)
check("threshold law (pure Fuss-Catalan / linear / + g r E_g^2 at k = 2g), 40 random (g, r, E)", ok_gap)
check("group law F_(r+s) = Flow_r(F_s), 40 random (r, s, Phi)", ok_grp)

# ---------------------------------------------------------------------------------------------
print("D. Theorem 2: seed, Master Formula, weights, critical line")

ok = True
for _ in range(200):
    p = qm.clean({(RNG.randint(0, 4), RNG.randint(0, 3), RNG.randint(0, 3)):
                  Fr(RNG.randint(-9, 9), RNG.randint(1, 7)) for _ in range(6)})
    support = {(a + da, b + db, c + dc) for (a, b, c) in p
               for da in (-1, 0, 1) for db in (-1, 0, 1, 2) for dc in (-1, 0, 1)
               if a + da >= 0 and b + db >= 0 and c + dc >= 0}
    ok = ok and qm.theta_pull(p, support) == theta(p)
check("the coefficient formula of the Lean definition QPoly.theta equals the Leibniz-rule derivation "
      "(200 random polynomials)", ok)

NS = 8
Phi = [masterFormula(0, n) for n in range(NS)]
comp, pw = [{} for _ in range(NS)], [ONE] + [{} for _ in range(NS - 1)]
for j in range(NS):
    comp = [add(c, mul(Phi[j], p)) for c, p in zip(comp, pw)]
    pw = qm.ps_mul(pw, g0[:NS], NS)
check("Phi(g_0(u)) = e^u with Phi_n = F_{0,n}, as an identity in Q[E2,E4,E6][[u]] mod u^8",
      all(comp[n] == smul(Fr(1, factorial(n)), ONE) for n in range(NS)))
check("Psi_{k,j} is homogeneous of weight 2j for k <= 15",
      all(weight(m) == 2 * j for k in range(1, 16) for j in range((k - 1) // 2 + 1)
          for m in psiCoeff(k, j)))
ok = True
for k in range(1, 15):
    rc = Fr(-1, 2) - Fr(1, k)
    F = masterFormula(rc, k)
    ok = ok and betaK(rc, k) == 0
    ok = ok and (F == {} if k % 2 == 0 else F == smul(Fr(1, k), psiCoeff(k, (k - 1) // 2)))
check("F_{r,k} at q = 0 (E2 = E4 = E6 = 1) is the Fuss-Catalan number C_k(r): the main diagonal (k <= 13)",
      all(sum(masterFormula(r, k).values(), Fr(0)) == fussCatalan(r, k)
          for r in RS for k in range(14)))
check("critical line r = -1/2 - 1/k: even columns vanish, odd columns are pure top weight (k <= 14)", ok)

# ---------------------------------------------------------------------------------------------
print("E. Theorem 3: closed forms, Burgers completion, Sigma_1 law, spectral gap")

RPTS = sorted({Fr(n, d) for n in range(-9, 10) for d in (1, 2, 3, 7)})  # 57 points >> degree in r
ok_cols, ok_roots = True, True
for r in RPTS:
    b, fc = (lambda k: betaK(r, k)), (lambda k: fussCatalan(r, k))
    expected = {
        1: ONE,
        2: lin((fc(2), ONE)),
        3: lin((fc(3), ONE), (1, Sigma1)),
        4: lin((fc(4), ONE), (b(4), Sigma1)),
        5: lin((fc(5), ONE), (Fr(1, 2) * b(5) ** 2, Sigma1), (Fr(-5, 4), tSigma1), (Fr(9, 8), Sigma3)),
        6: lin((fc(6), ONE), (Fr(1, 6) * b(6) ** 3, Sigma1), (Fr(-3, 2) * b(6), tSigma1),
               (Fr(4, 3) * b(6), Sigma3)),
        7: lin((fc(7), ONE), (Fr(1, 24) * b(7) ** 4, Sigma1), (Fr(-7, 8) * b(7) ** 2, tSigma1),
               (Fr(37, 48) * b(7) ** 2, Sigma3), (Fr(49, 48), t2Sigma1), (Fr(-259, 192), tSigma3),
               (Fr(45, 128), Sigma5)),
        8: lin((fc(8), ONE), (Fr(1, 120) * b(8) ** 5, Sigma1), (Fr(-1, 3) * b(8) ** 3, tSigma1),
               (Fr(7, 24) * b(8) ** 3, Sigma3), (Fr(4, 3) * b(8), t2Sigma1), (Fr(-7, 4) * b(8), tSigma3),
               (Fr(9, 20) * b(8), Sigma5)),
    }
    ok_cols = ok_cols and all(masterFormula(r, k) == e for k, e in expected.items())
    ok_roots = ok_roots and Fr(1, 2) * b(5) ** 2 == Fr(1, 8) * (10 * r + 7) ** 2 \
        and Fr(1, 6) * b(6) ** 3 == Fr(4, 3) * (3 * r + 2) ** 3
check(f"columns 1..8 closed forms (Theorems 3a, 3b) at {len(RPTS)} rational r", ok_cols)
check("Sigma_1-coefficients at k = 5, 6 (Theorem 3d)", ok_roots)
check("Fuss-Catalan roots r = s/k - 1 for 0 <= s < k - 1, and no root at s = k - 1 (k < 30)",
      all(fussCatalan(Fr(s, k) - 1, k) == 0 for k in range(1, 30) for s in range(k - 1))
      and all(fussCatalan(Fr(k - 1, k) - 1, k) != 0 for k in range(1, 30)))
ok = True
for k in range(1, 16):
    roots = {Fr(s, k) - 1 for s in range(k - 1)}
    for r in RPTS + [Fr(s, k) - 1 for s in range(-2, k + 3)]:
        ok = ok and ((fussCatalan(r, k) == 0) == (r in roots))
check("C_k(r) = 0 iff r = s/k - 1 with 0 <= s < k - 1, on a grid of r (Theorem 3d)", ok)
check("Sigma_1^2 = Sigma_1/12 - theta(Sigma_1)/2 + 5 Sigma_3/12 (Theorem 3c, first part)",
      mul(Sigma1, Sigma1) == lin((Fr(1, 12), Sigma1), (Fr(-1, 2), tSigma1), (Fr(5, 12), Sigma3)))
E = [sub(masterFormula(0, n), ONE) for n in range(7)]      # (1 - u)^(-1) has all coefficients 1
check("spectral gap of the seed: E_0 = E_1 = E_2 = 0 and E_3 = Sigma_1 != 0 (Theorem 3f)",
      E[0] == {} and E[1] == {} and E[2] == {} and E[3] == Sigma1 and Sigma1 != {})
ok = True
for r in RPTS:
    conv = {}
    for i in range(7):
        conv = add(conv, smul(neg_binom(r * 6, i), E[6 - i]))
    lhs = add(conv, smul(3 * r, mul(Sigma1, Sigma1)))
    b6 = betaK(r, 6)
    ok = ok and lhs == lin((Fr(1, 6) * b6 ** 3, Sigma1), (Fr(-3, 2) * b6, tSigma1), (Fr(4, 3) * b6, Sigma3))
    ok = ok and masterFormula(r, 6) == add(smul(fussCatalan(r, 6), ONE), lhs)
check("k = 6 Burgers cube completion and threshold law at g = 3 (Theorems 3c, 3f)", ok)
ok = all(psiCoeff(k, 1) == smul(Fr(-k, 24), E2) for k in range(1, 16))
w2 = wproj(2, Sigma1)
for r in RPTS[::6]:
    for k in range(3, 14):
        ok = ok and wproj(2, masterFormula(r, k)) == smul(betaK(r, k) ** (k - 3) / factorial(k - 3), w2)
check("Psi_{k,1} = -(k/24) E2 and Sigma_1-coefficient beta_k^(k-3)/(k-3)! for 3 <= k <= 13 (Theorem 3e)", ok)

# ---------------------------------------------------------------------------------------------
print("F. Theorem 4: the k = 13 Ramanujan Delta onset")

check("columns k <= 12 have weight <= 10 (Theorem 4d)",
      all(weight(m) <= 10 for r in RPTS[::8] for k in range(13) for m in masterFormula(r, k)))
W = wproj(12, masterFormula(Fr(7, 5), 13))
check("weight-12 slice of column 13 is (1/13) Psi_{13,6}, the same for every r (Theorem 4d)",
      W == smul(Fr(1, 13), psiCoeff(13, 6)) and all(wproj(12, masterFormula(r, 13)) == W for r in RPTS[::5]))
M12, M10 = monos(12), monos(10)
vec = lambda p: [p.get(m, Fr(0)) for m in M12]  # noqa: E731
basis10 = [{m: Fr(1)} for m in M10]
x1, rank1, det1 = qm.solve_exact([vec(E12), vec(Delta)] + [vec(theta(p)) for p in basis10], vec(W))
x2, rank2, det2 = qm.solve_exact([vec(E12), vec(Delta)] + [vec(mul(E2, p)) for p in basis10], vec(W))
check(f"Q E12 + Q Delta + theta(M~10) is a direct sum filling the 7-dimensional weight-12 space "
      f"(det = {det1}) (Theorem 4c)", len(M12) == 7 and len(M10) == 5 and rank1 == 7 and det1 != 0)
check(f"Q E12 + Q Delta + E2 * M~10 is a direct sum filling the 7-dimensional weight-12 space "
      f"(det = {det2}) (Theorem 4c)", rank2 == 7 and det2 != 0)
check(f"decomposition 1: E12-coefficient {x1[0]}, Delta-coefficient {x1[1]} (Theorem 4a)",
      x1[0] == Fr(231, 54525952) and x1[1] == Fr(-109967, 150450048000))
check(f"decomposition 2: E12-coefficient {x2[0]}, Delta-coefficient {x2[1]} (Theorem 4b)",
      x2[0] == Fr(162443, 86082335539200) and x2[1] == Fr(32539, 40120012800))

check("consistency: the E12-coefficient of decomposition 1 is the value of the slice at q = 0 "
      "(Delta and theta(P) vanish there)", sum(W.values(), Fr(0)) == x1[0])

# q-series meaning of E12 and Delta, and the tau(n) reading of decomposition 1
NT = 30
evt = qm.QEval(NT)
eta24 = [Fr(1)] + [Fr(0)] * (NT - 1)
for _ in range(24):
    for n in range(1, NT):
        for i in range(NT - 1, n - 1, -1):
            eta24[i] -= eta24[i - n]
tau = [Fr(0)] + eta24[:NT - 1]
e12 = [Fr(1)] + [Fr(65520, 691) * qm.sigma(11, n) for n in range(1, NT)]
check("Delta = q prod (1 - q^n)^24 = sum tau(n) q^n and E12 = 1 + (65520/691) sum sigma_11(n) q^n (mod q^30)",
      evt(Delta) == tau and evt(E12) == e12 and tau[1:6] == [1, -24, 252, -1472, 4830])
P = {m: c for m, c in zip(M10, x1[2:]) if c}
slice_q = evt(W)
want = [x1[0] * a + x1[1] * b + c for a, b, c in zip(e12, tau, qs_theta(evt(P)))]
check("q-expansion of the weight-12 slice = (231/54525952) E12 - (109967/150450048000) sum tau(n) q^n "
      "+ q d/dq(weight-10 part)", slice_q == want)

# ---------------------------------------------------------------------------------------------
print()
if FAILED:
    print(f"{len(FAILED)} CHECK(S) FAILED:")
    for f in FAILED:
        print("   -", f)
    sys.exit(1)
print(f"All checks passed in {time.time() - T0:.1f}s.")
