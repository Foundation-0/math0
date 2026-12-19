#!/usr/bin/env python3
"""Exact checks behind the finite claims of docs/FUTURE_BACK_UNLOCKS.md other than the minor scan.

Uses only the standard library and exact integer or rational arithmetic. Exits with status 1
if any check fails. Checks:

  sturm      Phi_m(x) = sum_j C(m-j, j) x^(m-j) has exactly floor(m/2) distinct roots in
             (-4, 0), for m = 2..62 (Sturm sequence over the rationals).
  tp2        the 2-row example (1,1,2),(2,3,7) has all 2x2 minors >= 0 but 3^2 < 2*7.
  common     A_{k,m}^2 >= A_{k-1,m} A_{k+1,m} at the shift s = k+3, for 2 <= k <= 30 and
             0 <= m <= k+1, where A_{r,m} = sum_j C(r+2-j, j) C(s-r-2+j, r-m); each A is also
             compared with the m-th forward difference of b_{n,r} at n = s.
  expansion  c_{k,m} = sum_i (-1)^(m-i) C(m,i) Delta_k(s+i), s = k+3, is >= 0 for
             0 <= m <= 2k, vanishes for 2k < m <= 2k+3, reproduces Delta_k(n) on
             s <= n <= s+2k+5, and Delta_k(n) >= 0 for 2 <= n <= k+2, for 1 <= k <= 60.
             c_{6,0} = 0 is reported.
  shift      J = M^{-1} M' with M[r][c] = b_{ceil(3r/2)+1, c} and M'[r] = M[r+1] (the rows of
             the same sequence advanced by one index), 0 <= r, c <= 20, has 109 negative entries.
"""
import sys
from fractions import Fraction as F
from math import comb

FAILED = []


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + (": " + detail if detail else ""))
    if not ok:
        FAILED.append(name)


def C(a, k):
    return comb(a, k) if 0 <= k <= a else 0


def b(n, k):
    if k < 0:
        return 0
    return sum(C(k + 2 - j, j) * C(n - k - 2 + j, k) for j in range(0, k + 2))


# ---- Sturm counts -------------------------------------------------------------------------
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def pdiv_rem(a, d):
    a = a[:]
    while len(a) >= len(d) and a:
        f = a[-1] / d[-1]
        sh = len(a) - len(d)
        for i, c in enumerate(d):
            a[sh + i] -= f * c
        trim(a)
    return a


def peval(p, x):
    v = F(0)
    for c in reversed(p):
        v = v * x + c
    return v


def pderiv(p):
    return [i * c for i, c in enumerate(p)][1:]


def sign_changes(vals):
    s = [v for v in vals if v != 0]
    return sum(1 for x, y in zip(s, s[1:]) if (x > 0) != (y > 0))


def roots_in_open_interval(p, lo, hi):
    """Distinct real roots of p in (lo, hi), assuming p(lo), p(hi) != 0 after gcd reduction."""
    p = trim([F(c) for c in p])
    g = p
    q = pderiv(p)
    while q:
        g, q = q, pdiv_rem(g, q)
    g = [c / g[-1] for c in g]
    sqfree = _exact_div(p, g)
    seq = [sqfree, pderiv(sqfree)]
    while True:
        r = pdiv_rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    assert peval(sqfree, F(lo)) != 0 and peval(sqfree, F(hi)) != 0
    return sign_changes([peval(s, F(lo)) for s in seq]) - sign_changes([peval(s, F(hi)) for s in seq])


def _exact_div(a, d):
    a = a[:]
    out = [F(0)] * (len(a) - len(d) + 1)
    while len(a) >= len(d) and a:
        f = a[-1] / d[-1]
        sh = len(a) - len(d)
        out[sh] = f
        for i, c in enumerate(d):
            a[sh + i] -= f * c
        trim(a)
    assert not a
    return out


def phi(m):
    p = [F(0)] * (m + 1)
    for j in range(0, m // 2 + 1):
        p[m - j] += comb(m - j, j)
    return trim(p)


def run_sturm():
    bad = []
    for m in range(2, 63):
        p = phi(m)
        low = next(i for i, c in enumerate(p) if c != 0)
        p = p[low:]  # strip the root at 0; the claim concerns the nonzero roots
        if roots_in_open_interval(p, -4, 0) != m // 2 or len(p) - 1 != m // 2:
            bad.append(m)
    check("sturm:Phi_m roots in (-4,0) = floor(m/2), m=2..62", not bad, f"bad m: {bad}" if bad else "")


# ---- TP2 example ---------------------------------------------------------------------------
def run_tp2():
    rows = [(1, 1, 2), (2, 3, 7)]
    minors = [rows[0][i] * rows[1][j] - rows[0][j] * rows[1][i] for i in range(3) for j in range(i + 1, 3)]
    check("tp2:array_TP2_but_row_not_LC", all(x >= 0 for x in minors) and 3 * 3 < 2 * 7,
          f"2x2 minors {minors}; 3^2=9 < 2*7=14")


# ---- common origin -------------------------------------------------------------------------
def A(r, m, s):
    if r < 0:
        return 0
    return sum(C(r + 2 - j, j) * C(s - r - 2 + j, r - m) for j in range(0, r + 3))


def run_common():
    fails, diffs = 0, 0
    for k in range(2, 31):
        s = k + 3
        for m in range(0, k + 2):
            for r in (k - 1, k, k + 1):
                fd = sum((-1) ** (m - i) * comb(m, i) * b(s + i, r) for i in range(m + 1))
                if fd != A(r, m, s):
                    diffs += 1
            if A(k, m, s) ** 2 < A(k - 1, m, s) * A(k + 1, m, s):
                fails += 1
    check("common:A_k^2 >= A_{k-1} A_{k+1}, 2<=k<=30", fails == 0, f"{fails} failures")
    check("common:Vandermonde form equals forward differences", diffs == 0, f"{diffs} mismatches")


# ---- expansion -----------------------------------------------------------------------------
def delta(k, n):
    return b(n, k) ** 2 - b(n, k - 1) * b(n, k + 1)


def run_expansion():
    neg = bad_zero = bad_repro = bad_head = 0
    for k in range(1, 61):
        s = k + 3
        c = [sum((-1) ** (m - i) * comb(m, i) * delta(k, s + i) for i in range(m + 1)) for m in range(0, 2 * k + 4)]
        neg += sum(1 for m in range(0, 2 * k + 1) if c[m] < 0)
        bad_zero += sum(1 for m in range(2 * k + 1, 2 * k + 4) if c[m] != 0)
        for n in range(s, s + 2 * k + 6):
            if sum(c[m] * comb(n - s, m) for m in range(0, 2 * k + 1)) != delta(k, n):
                bad_repro += 1
        bad_head += sum(1 for n in range(2, k + 3) if delta(k, n) < 0)
        if k == 6:
            c60 = c[0]
    check("expansion:c_{k,m}>=0, 1<=k<=60", neg == 0, f"{neg} negative coefficients")
    check("expansion:degree 2k (higher differences vanish)", bad_zero == 0, f"{bad_zero} nonzero")
    check("expansion:reproduces Delta_k(n) past the shift", bad_repro == 0, f"{bad_repro} mismatches")
    check("expansion:Delta_k(n)>=0 for 2<=n<=k+2", bad_head == 0, f"{bad_head} negative")
    check("expansion:c_{6,0}=0", c60 == 0, f"c_6,0={c60}")


# ---- shifted production matrix --------------------------------------------------------------
def run_shift():
    N = 21
    ceil32 = lambda r: (3 * r + 1) // 2
    seq = [[b(ceil32(r) + 1, c) for c in range(N)] for r in range(N + 1)]
    M, Mp = seq[:N], seq[1:]
    A_ = [[F(x) for x in M[i]] + [F(x) for x in Mp[i]] for i in range(N)]
    for i in range(N):
        p = next((r for r in range(i, N) if A_[r][i] != 0), None)
        if p is None:
            check("shift:M invertible", False)
            return
        A_[i], A_[p] = A_[p], A_[i]
        piv = A_[i][i]
        A_[i] = [x / piv for x in A_[i]]
        for r in range(N):
            if r != i and A_[r][i] != 0:
                f = A_[r][i]
                A_[r] = [x - f * y for x, y in zip(A_[r], A_[i])]
    J = [row[N:] for row in A_]
    neg = sum(1 for row in J for x in row if x < 0)
    check("shift:J=M^-1 M' has 109 negative entries", neg == 109, f"{neg} negative entries")


def main():
    run_sturm()
    run_tp2()
    run_common()
    run_expansion()
    run_shift()
    print("ALL_CHECKS_PASSED" if not FAILED else "FAILED: " + ", ".join(FAILED))
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
