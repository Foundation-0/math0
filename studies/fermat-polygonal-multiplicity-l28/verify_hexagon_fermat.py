#!/usr/bin/env python3
# verify_hexagon_fermat.py
#
# Independent exact-Z audit of "Fermat's Exact Polygonal Multiplicity Problem"
# (hexagonmath.org/2612.04215v1, Howe/Huffman/Kohlmeyer/Kruer, v1 Dec 2026),
# a paper flagged "primarily AI-generated, no human understanding" with no
# public code.  This verifier shares zero code with the paper (none exists).
#
# Arithmetic purity: Python int + math.isqrt + math.gcd only.  No floats, no
# external libraries, no shared code.  R4 discipline: runs clean and identically
# under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`;
# ZERO bare `assert` statements (all checks are explicit if/else via check()).
#
# Paper conventions (extracted from the PDF text, section 1):
#   T_r = r(r-1)/2,  P_s(r) = r + (s-2)*T_r,  s >= 3, r >= 2,
#   A(N) = #{(s,r) : P_s(r) = N}  for N >= 3.
# Note r >= 2 (NOT r >= 3): P_s(2) = s, so every N >= 3 is N-gonal (index 2).
#
# Usage: python3 verify_hexagon_fermat.py [X3] [X2]
#   X3 = big brute-force sieve bound for L(k) audit   (default 40000000)
#   X2 = CRT class / density empirical bound          (default 10000000)

import sys
import os
import math
import ast
from array import array
from functools import lru_cache

BASE = os.path.dirname(os.path.abspath(__file__))
FAILED = []
NCHECK = [0]


def check(name, cond, detail=""):
    NCHECK[0] += 1
    tag = "PASS" if cond else "FAIL"
    if not cond:
        FAILED.append(name)
    line = "[" + tag + "] " + name
    if detail:
        line += " :: " + str(detail)
    print(line, flush=True)


# ---------------------------------------------------------------- exact math
def T(r):
    return r * (r - 1) // 2


def P(s, r):
    return r + (s - 2) * T(r)


def occ_div(N, r):
    # Lemma 2.1 divisor form (r >= 2): r occurs for N iff
    #   r(r+1) <= 2N,  r | 2N,  (r-1) | 2(N-1).
    return (r * (r + 1) <= 2 * N and (2 * N) % r == 0
            and (2 * (N - 1)) % (r - 1) == 0)


def occ_def(N, r):
    # Lemma 2.1 progression form: N >= r + T_r and N ≡ r (mod T_r).
    t = T(r)
    return N >= r + t and (N - r) % t == 0


def occurring(N):
    # all indices r >= 2 occurring for N, by exact divisor enumeration
    res = []
    r = 2
    while r * (r + 1) <= 2 * N:
        if occ_div(N, r):
            res.append(r)
        r += 1
    return res


def A_of(N):
    return len(occurring(N))


def s_of(N, r):
    # the unique s with P(s,r) = N when r occurs for N
    return 2 + (N - r) // T(r)


def tau(m):
    return sum(1 for d in range(1, m + 1) if m % d == 0)


def odd_part(m):
    while m % 2 == 0:
        m //= 2
    return m


def v2(m):
    c = 0
    while m % 2 == 0:
        m //= 2
        c += 1
    return c


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


# exact rationals as reduced pairs (num, den), den > 0
def rnew(n, d):
    if d < 0:
        n, d = -n, -d
    g = math.gcd(abs(n), d)
    return (n // g, d // g)


def radd(a, b):
    return rnew(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def rsub(a, b):
    return rnew(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def rmul(a, b):
    return rnew(a[0] * b[0], a[1] * b[1])


def req(a, b):
    return a[0] * b[1] == b[0] * a[1]


def rge(a, b):
    return a[0] * b[1] >= b[0] * a[1]


def sieve_A(X):
    # Exact A(n) for all 3 <= n <= X via the progression sieve:
    # r occurs for n iff n = r + j*T_r for some j >= 1 (Lemma 2.1).
    # Returns array counts with A(n) = counts[n] + 1 (the r = 2 progression
    # hits every n >= 3 and is accounted by the +1 offset).
    # Safe for X <= 2*10^9: A(n)-1 <= isqrt(2n) < 65535 = max uint16.
    if math.isqrt(2 * X) + 2 >= 65535:
        raise ValueError("X too large for uint16 counts")
    counts = array("H", bytes(2 * (X + 1)))
    r = 3
    while True:
        t = r * (r - 1) // 2
        start = r + t
        if start > X:
            break
        for pos in range(start, X + 1, t):
            counts[pos] += 1
        r += 1
    return counts


def load_bfile(fname):
    d = {}
    with open(os.path.join(BASE, fname)) as f:
        for line in f:
            parts = line.split()
            if len(parts) == 2:
                try:
                    d[int(parts[0])] = int(parts[1])
                except ValueError:
                    pass
    return d


# ------------------------------------------------------------------ section 0
def section0(a177025):
    print("=== S0: conventions, Lemma 2.1, OEIS A177025 cross-check ===")
    check("S0.convention.P_s_2_eq_s", all(P(s, 2) == s for s in range(3, 60)),
          "P_s(2)=s for s=3..59 (r>=2 convention: every N>=3 is N-gonal)")
    check("S0.convention.example_15", P(15, 2) == 15 and P(6, 3) == 15
          and P(3, 5) == 15, "paper Example 2.2: 15 = P_15(2) = P_6(3) = P_3(5)")
    check("S0.convention.example_256", P(256, 2) == 256 and P(44, 4) == 256
          and P(4, 16) == 256, "paper Example 2.2: 256 = P_256(2) = P_44(4) = P_4(16)")

    # Lemma 2.1: occ_def <=> occ_div, exhaustive N in 3..3000, r in 2..80,
    # plus exact witness s whenever an index occurs.
    bad = 0
    for N in range(3, 3001):
        for r in range(2, 81):
            if occ_def(N, r) != occ_div(N, r):
                bad += 1
            if occ_def(N, r):
                s = s_of(N, r)
                if not (s >= 3 and P(s, r) == N):
                    bad += 1
    check("S0.lemma21_equivalence_exhaustive", bad == 0,
          "N=3..3000 x r=2..80, bad=" + str(bad))

    # reverse direction: P(s,r) = N with s>=3, r>=2 implies occ_div (small exhaustive)
    bad = 0
    for N in range(3, 301):
        for r in range(2, 31):
            for s in range(3, 301):
                if P(s, r) == N and not occ_div(N, r):
                    bad += 1
    check("S0.lemma21_reverse_direction", bad == 0,
          "N,r,s <= 300 exhaustive, bad=" + str(bad))

    # A(N) counts (s,r) pairs; s is unique per occurring r, so
    # #pairs == #occurring indices (verified directly, N <= 1000)
    bad = 0
    for N in range(3, 1001):
        occ = occurring(N)
        pairs = 0
        for r in occ:
            for s in range(3, N + 1):
                if P(s, r) == N:
                    pairs += 1
        if pairs != len(occ):
            bad += 1
    check("S0.paircount_eq_occcount", bad == 0, "N=3..1000, bad=" + str(bad))

    # OEIS A177025 b-file (number of polygonal representations), n = 3..10000
    mism = []
    for n, v in sorted(a177025.items()):
        if A_of(n) != v:
            mism.append((n, v, A_of(n)))
    check("S0.A177025_crosscheck", not mism,
          "n=3.." + str(max(a177025)) + " mismatches=" + str(mism[:5]))


# ------------------------------------------------------------------ section 1
def section1(a177025):
    print("=== S1 (Test 1): A(2^m) = tau(m)-1  and  A(2^m+1) = tau(u), m = 1..20 ===")
    print("--- A(2^m) vs tau(m)-1 (paper Theorem 1.1, stated for m >= 2) ---")
    for m in range(1, 21):
        N = 1 << m
        occ = occurring(N)
        A = len(occ)
        wbad = sum(1 for r in occ
                   if not (s_of(N, r) >= 3 and P(s_of(N, r), r) == N))
        pred = sorted((1 << d) for d in range(1, m) if m % d == 0)
        set_ok = (occ == pred)
        iff_bad = 0
        for d in range(1, m + 1):
            lhs = (((1 << (m - d)) - 1) % ((1 << d) - 1)) == 0
            rhs = (m % d == 0)
            if lhs != rhs:
                iff_bad += 1
        if m >= 2:
            formula = "A=" + str(A) + " tau(m)-1=" + str(tau(m) - 1)
            fok = (A == tau(m) - 1)
        else:
            formula = "A(2)=" + str(A) + " (N=2 outside paper domain N>=3; tau(1)-1=0)"
            fok = None
        extra = ""
        if N in a177025:
            extra = " A177025=" + str(a177025[N]) + (" OK" if a177025[N] == A else " MISMATCH")
        print("  m=" + str(m) + " N=2^" + str(m) + " " + formula
              + " formula_ok=" + str(fok) + " idxset_ok=" + str(set_ok)
              + " core_iff_bad=" + str(iff_bad) + " witness_bad=" + str(wbad) + extra)
        check("S1.A2pow_m" + str(m) + "_witnesses", wbad == 0)
        check("S1.A2pow_m" + str(m) + "_idxset", set_ok,
              "occurring == {2^d : d|m, 1<=d<m}")
        check("S1.A2pow_m" + str(m) + "_core_iff", iff_bad == 0,
              "(2^d-1)|(2^(m-d)-1) <=> d|m for all d=1..m")
        if m >= 2:
            check("S1.A2pow_m" + str(m) + "_formula", fok, formula)
        if N in a177025:
            check("S1.A2pow_m" + str(m) + "_vs_A177025", a177025[N] == A)
    # Fermat 1641 corollary: A(2^(2^k)) = k
    for k in range(1, 5):
        m = 1 << k
        if m > 20:
            break
        A = A_of(1 << m)
        check("S1.fermat_k" + str(k), A == k,
              "A(2^(2^" + str(k) + ")) = A(2^" + str(m) + ") = " + str(A) + " (want " + str(k) + ")")

    print("--- A(2^m + 1) vs tau(u), u = odd part of m (paper Theorem 2.3, m >= 1) ---")
    for m in range(1, 21):
        N = (1 << m) + 1
        occ = occurring(N)
        A = len(occ)
        u = odd_part(m)
        wbad = sum(1 for r in occ
                   if not (s_of(N, r) >= 3 and P(s_of(N, r), r) == N))
        qs = [q for q in range(1, m + 1) if m % q == 0 and q % 2 == 1 and q > 1]
        pred = sorted([2] + [(1 << (m // q)) + 1 for q in qs])
        set_ok = (occ == pred)
        pow2_bad = 0
        for r in occ:
            if r > 2:
                x = r - 1
                if (x & (x - 1)) != 0 or ((1 << (m + 1)) % x) != 0:
                    pow2_bad += 1
        extra = ""
        if N in a177025:
            extra = " A177025=" + str(a177025[N]) + (" OK" if a177025[N] == A else " MISMATCH")
        print("  m=" + str(m) + " N=2^" + str(m) + "+1 A=" + str(A)
              + " tau(u)=" + str(tau(u)) + " (u=" + str(u) + ")"
              + " formula_ok=" + str(A == tau(u)) + " idxset_ok=" + str(set_ok)
              + " r-1_pow2_bad=" + str(pow2_bad) + " witness_bad=" + str(wbad) + extra)
        check("S1.A2pow1_m" + str(m) + "_formula", A == tau(u),
              "A=" + str(A) + " tau(u)=" + str(tau(u)))
        check("S1.A2pow1_m" + str(m) + "_idxset", set_ok,
              "occurring == {2} + {2^(m/q)+1 : q|m odd, q>1}")
        check("S1.A2pow1_m" + str(m) + "_pow2", pow2_bad == 0,
              "every occurring r>2 has r-1 a power of 2 dividing 2^(m+1)")
        check("S1.A2pow1_m" + str(m) + "_witnesses", wbad == 0)
        if N in a177025:
            check("S1.A2pow1_m" + str(m) + "_vs_A177025", a177025[N] == A)
    print("  edge notes: m=1 gives N=2 (outside A's domain N>=3) for Thm 1.1;")
    print("  Thm 2.3 covers m>=1 and holds at m=1 (A(3)=1=tau(1)).")


# ------------------------------------------------------------------ section 2
def section2(X2):
    print("=== S2 (Test 2): CRT multi-clock synchronizer, k=3 (kill gate P3) ===")
    k = 3
    M = 1
    for d in range(1, k + 1):
        M = M * ((1 << d) - 1) // math.gcd(M, (1 << d) - 1)
    D = (1 << k) * M
    check("S2.M_eq_21", M == 21, "M=lcm(1,3,7)=" + str(M))
    check("S2.D_eq_168", D == 168, "D=2^k*M=" + str(D))

    # CRT class: N ≡ 2^(k-1) (mod 2^k), N ≡ 1 (mod M)
    sols = [n for n in range(1, D + 1)
            if n % (1 << k) == (1 << (k - 1)) and n % M == 1 % M]
    check("S2.CRT_unique_class", len(sols) == 1, "solutions mod D: " + str(sols))
    c = sols[0]
    check("S2.class_eq_148", c == 148, "class N ≡ " + str(c) + " (mod " + str(D) + ")")

    # every class member n in [c, X2]: paper's (3.2) implications + exact witnesses
    bad = 0
    tested = 0
    Adist = {}
    n = c
    while n <= X2:
        tested += 1
        for d in range(1, k + 1):
            r = 1 << d
            if (n - r) % (1 << (d - 1)) != 0:
                bad += 1
            if (n - r) % ((1 << d) - 1) != 0:
                bad += 1
            if (n - r) % T(r) != 0:
                bad += 1
        if v2(2 * n) != k:
            bad += 1
        for r in (2, 4, 8):
            if not occ_div(n, r):
                bad += 1
            else:
                s = s_of(n, r)
                if not (s >= 3 and P(s, r) == n):
                    bad += 1
        n += D
    check("S2.class_members_congruences_and_witnesses", bad == 0,
          "tested=" + str(tested) + " class members up to " + str(X2) + ", bad=" + str(bad))

    # distribution of A(n) over class members (shows class alone does not fix A=3)
    counts2 = sieve_A(X2)
    n = c
    while n <= X2:
        a = counts2[n] + 1
        Adist[a] = Adist.get(a, 0) + 1
        n += D
    print("  A(n) distribution over class members up to " + str(X2) + ": "
          + str(dict(sorted(Adist.items()))))

    # ---- exact density lower-bound chain (paper Theorem 3.1 proof) ----
    Y = 16 * D * D
    sY = math.isqrt(Y)
    check("S2.Y_perfect_square", sY * sY == Y and sY == 4 * D,
          "Y=16D^2=" + str(Y) + " sqrt(Y)=" + str(sY) + "=4D")
    lhs = rsub(rnew(1, D * sY), rnew(2, Y))
    rhs = rnew(1, 8 * D * D)
    check("S2.density_bound_identity", req(lhs, rhs),
          "1/(D*sqrt(Y)) - 2/Y == 1/(8D^2) exactly: " + str(lhs) + " vs " + str(rhs))
    check("S2.density_bound_value_225792", req(rhs, rnew(1, 225792)),
          "1/(8D^2) = 1/" + str(8 * D * D))
    bad = sum(1 for j in range(3, Y + 1, 2) if (j - 1) * (j - 1) < j * (j - 2))
    check("S2.per_term_ineq", bad == 0,
          "(1-1/j)^2 >= (j-2)/j for all odd j=3.." + str(Y) + ", bad=" + str(bad))
    # Y = 16D^2 is even, so the odd j run 3..Y-1 and the product telescopes
    # to 1/(Y-1) -- exactly as the paper states ("telescopes to 1/(Y-1)").
    num, den = 1, 1
    for j in range(3, Y + 1, 2):
        num *= (j - 2)
        den *= j
        g = math.gcd(num, den)
        num //= g
        den //= g
    last_odd = Y if Y % 2 == 1 else Y - 1
    check("S2.telescoping_product", (num, den) == (1, last_odd),
          "prod_{odd j=3..Y} (j-2)/j = " + str(num) + "/" + str(den)
          + " (want 1/" + str(last_odd) + "; paper: 1/(Y-1))")
    check("S2.telescoping_implies_sqrt_bound", rge(rnew(1, last_odd), rnew(1, Y)),
          "1/(Y-1) >= 1/Y, so (prod(1-1/j))^2 >= 1/Y and prod >= 1/sqrt(Y)")

    # small-scale concrete validation of the product-comparison steps, Y0 = 1001
    Y0 = 1001
    podd = (1, 1)
    for j in range(3, Y0 + 1, 2):
        podd = rmul(podd, rnew(j - 1, j))
    pprime = (1, 1)
    for p in range(3, Y0 + 1, 2):
        if is_prime(p) and M % p != 0:
            pprime = rmul(pprime, rnew(p - 1, p))
    check("S2.smallscale_primeprod_ge_oddjprod", rge(pprime, podd),
          "Y0=" + str(Y0) + ": prod_primes(1-1/p) >= prod_odd_j(1-1/j) exactly")
    check("S2.smallscale_squared_ge_reciprocal", rge(rmul(podd, podd), rnew(1, Y0)),
          "Y0=" + str(Y0) + ": (prod_odd_j(1-1/j))^2 >= 1/Y0 exactly")

    # (3.1) tail bound, exact telescoping identity + empirical count
    for (Yy, RR) in [(1000, 5000), (21, 1000), (167, 10000)]:
        acc = (0, 1)
        for r in range(Yy + 1, RR + 1):
            acc = radd(acc, rnew(2, r * (r - 1)))
        check("S2.telescoping_sum_" + str(Yy) + "_" + str(RR),
              req(acc, rsub(rnew(2, Yy), rnew(2, RR))),
              "sum_{r=Y+1..R} 2/(r(r-1)) == 2/Y - 2/R")
    X31 = 1000000
    Ytail = 1000
    mark = array("H", bytes(2 * (X31 + 1)))
    r = Ytail + 1
    while True:
        t = r * (r - 1) // 2
        start = r + t
        if start > X31:
            break
        for pos in range(start, X31 + 1, t):
            mark[pos] = 1
        r += 1
    ntail = sum(mark[3:])
    check("S2.tail_bound_3_1_empirical", ntail <= 2 * X31 // Ytail,
          "#{n<=1e6 : some occurring r>1000} = " + str(ntail)
          + " <= 2X/Y = " + str(2 * X31 // Ytail))

    # empirical densities at X2 (theoretical bound proven exactly above)
    n3 = counts2.count(2)  # A(n) = 3  <=>  counts[n] = 2 (n >= 3 automatic)
    n3set = sum(1 for n in range(64, X2 + 1, 84) if counts2[n] == 2)
    check("S2.empirical_density_A_eq_3", n3 * 225792 >= X2,
          "count(A(n)=3, n<=" + str(X2) + ") = " + str(n3)
          + " >= X2/225792 = " + str(X2 // 225792))
    check("S2.empirical_density_idxset_248", n3set * 225792 >= X2,
          "count(idxset={2,4,8}, n<=" + str(X2) + ") = " + str(n3set)
          + " (n ≡ 64 mod 84 <=> {2,4,8} all occur; A(n)=3)")
    # congruence proof that the CRT class forces {2,4,8}: class 148 mod 168
    # implies n ≡ 64 (mod 84), which is exactly '{2,4,8} all occur' (n >= 36).
    ok_cong = (148 % 84 == 64) and (168 % 84 == 0) and (64 % 6 == 4) and (64 % 28 == 8)
    check("S2.class_forces_idxset_congruence", ok_cong,
          "148 mod 84 = 64, 168 mod 84 = 0; n≡64 mod 84 <=> n≡4 mod 6 and n≡8 mod 28")


# ------------------------------------------------------------------ section 3
def section3(X3, a063778):
    print("=== S3 (Test 3): L(28) = 14,189,300,403,201 audit ===")
    H = 14189300403201
    fH = factorize(H)
    expected = {3: 3, 7: 2, 11: 2, 19: 1, 23: 1, 43: 1, 53: 1, 89: 1}
    check("S3.factor_H_matches_paper", fH == expected, str(fH))
    check("S3.H_factors_prime", all(is_prime(p) for p in fH), str(sorted(fH)))
    f2H = factorize(2 * H)
    check("S3.factor_2H", f2H == {2: 1, **expected}, str(f2H))

    R = (math.isqrt(8 * H + 1) - 1) // 2
    while R * (R + 1) // 2 > H:
        R -= 1
    while (R + 1) * (R + 2) // 2 <= H:
        R += 1
    check("S3.R_eq_5327156", R == 5327156,
          "largest r with r+T_r <= H is R=" + str(R))

    # Method A: divisor enumeration of 2H (paper's suggested check)
    divs = [1]
    for p, e in sorted(f2H.items()):
        divs = [d * (p ** i) for d in divs for i in range(e + 1)]
    occA = sorted(r for r in divs if r >= 2 and occ_div(H, r))
    # Method B: independent linear scan r = 2..R
    occB = []
    for r in range(2, R + 1):
        if occ_div(H, r):
            occB.append(r)
    paper_list = [2, 3, 6, 9, 11, 14, 18, 21, 27, 33, 53, 66, 69, 86, 129, 161,
                  171, 198, 209, 378, 513, 726, 801, 1089, 1161, 10241, 45657, 140481]
    check("S3.two_methods_agree", occA == occB,
          "|divisor-enum|=" + str(len(occA)) + " |linear-scan|=" + str(len(occB)))
    check("S3.A_H_eq_28", len(occA) == 28, "A(H) = " + str(len(occA)))
    check("S3.index_list_matches_paper", occA == paper_list,
          "occurring indices == paper's 28-index list")
    wbad = 0
    print("  exact witnesses (s, r) with P(s,r) = H:")
    for r in occA:
        s = s_of(H, r)
        ok = (s >= 3 and P(s, r) == H)
        if not ok:
            wbad += 1
        print("    H = P(" + str(s) + ", " + str(r) + ")   verified=" + str(ok))
    check("S3.all_28_witnesses_exact", wbad == 0, "bad=" + str(wbad))
    ell_H = sum(1 for r in occA if r <= 80)
    occ_ge81 = sum(1 for r in occA if r >= 81)
    check("S3.ell_H_eq_13", ell_H == 13, "occurring indices in [2,80]: " + str(ell_H))
    check("S3.occ_ge_81_eq_15", occ_ge81 == 15, "occurring indices >= 81: " + str(occ_ge81))

    # ---- Lemma 5.2: gcd-compatibility graph on {2..80}, max clique 19 ----
    S = list(range(2, 81))
    nS = len(S)

    def compat(r, t):
        return (r - t) % math.gcd(T(r), T(t)) == 0

    adjmask = [0] * nS
    for i, r in enumerate(S):
        for j, t in enumerate(S):
            if r != t and compat(r, t):
                adjmask[i] |= 1 << j

    @lru_cache(maxsize=None)
    def cc(mask, j):
        # paper's recurrence c(S,j) = c(S',j) + c(S_r,j-1), bitmask version
        if j == 0:
            return 1
        if mask == 0 or j > mask.bit_count():
            return 0
        lb = mask & (-mask)
        i = lb.bit_length() - 1
        rest = mask ^ lb
        return cc(rest, j) + cc(rest & adjmask[i], j - 1)

    full = (1 << nS) - 1
    c19 = cc(full, 19)
    c20 = cc(full, 20)
    check("S3.lemma52_c19_eq_94", c19 == 94, "c(S,19) = " + str(c19))
    check("S3.lemma52_c20_eq_0", c20 == 0, "c(S,20) = " + str(c20))

    # independent cross-check: Bron-Kerbosch with pivoting
    adj = [set() for _ in range(nS)]
    for i in range(nS):
        for j in range(nS):
            if i != j and (adjmask[i] >> j) & 1:
                adj[i].add(j)
    best = [0]
    cnt = [0]

    def bk(R, Pc, X):
        if not Pc and not X:
            if len(R) > best[0]:
                best[0] = len(R)
                cnt[0] = 1
            elif len(R) == best[0]:
                cnt[0] += 1
            return
        if len(R) + len(Pc) < best[0]:
            return
        u = max(Pc | X, key=lambda v: len(Pc & adj[v]), default=None)
        for v in list(Pc - (adj[u] if u is not None else set())):
            bk(R | {v}, Pc & adj[v], X & adj[v])
            Pc = Pc - {v}
            X = X | {v}

    sys.setrecursionlimit(100000)
    bk(set(), set(range(nS)), set())
    check("S3.bk_max_clique_eq_19", best[0] == 19, "Bron-Kerbosch max clique = " + str(best[0]))
    check("S3.bk_max_clique_count_eq_94", cnt[0] == 94,
          "Bron-Kerbosch #max cliques = " + str(cnt[0]))

    # occurring index sets are pairwise compatible (cliques), empirical n <= 20000
    bad = 0
    for n in range(3, 20001):
        occ = occurring(n)
        for i in range(len(occ)):
            for j in range(i + 1, len(occ)):
                if not compat(occ[i], occ[j]):
                    bad += 1
    check("S3.occurring_sets_pairwise_compatible", bad == 0,
          "n=3..20000, bad=" + str(bad))

    # ---- brute-force sieve up to X3: L(k) vs OEIS A063778 ----
    print("--- big exact sieve up to X3 = " + str(X3) + " ---")
    counts = sieve_A(X3)
    maxc = max(counts)
    check("S3.no_A_ge_28_below_X3", maxc + 1 < 28,
          "max A(n) for n<=" + str(X3) + " is " + str(maxc + 1)
          + " at n=" + str(counts.index(maxc)))
    # minimal n with A(n) = k, for every k that occurs
    Lmine = {}
    for k in range(1, maxc + 2):
        try:
            Lmine[k] = counts.index(k - 1, 3)
        except ValueError:
            pass
    mism = []
    for k in range(1, 16):
        if k in a063778 and a063778[k] <= X3:
            if Lmine.get(k) != a063778[k]:
                mism.append((k, Lmine.get(k), a063778[k]))
    check("S3.Lk_matches_OEIS_k1_15", not mism,
          "minimal n with A(n)=k vs OEIS A063778, k=1..15, mismatches=" + str(mism))
    reached = [k for k in sorted(Lmine) if k in a063778 and a063778[k] <= X3]
    extra_mism = [(k, Lmine[k], a063778[k]) for k in reached if Lmine[k] != a063778[k]]
    check("S3.Lk_matches_OEIS_all_reached", not extra_mism,
          "k reached with L(k)<=" + str(X3) + ": " + str(reached)
          + " mismatches=" + str(extra_mism))
    print("  L(k) verified minimal for k = " + str(reached))
    # every OEIS A063778 value k=1..27 is an exact witness A(L(k)) = k
    wbad = []
    for k in sorted(a063778):
        if A_of(a063778[k]) != k:
            wbad.append((k, a063778[k], A_of(a063778[k])))
    check("S3.OEIS_Lk_are_exact_witnesses_k1_27", not wbad,
          "A(L_OEIS(k)) == k for all k=1.." + str(max(a063778)) + ", bad=" + str(wbad))
    # empirical densities at X3
    n3 = counts.count(2)
    n3set = sum(1 for n in range(64, X3 + 1, 84) if counts[n] == 2)
    check("S3.empirical_density_A_eq_3_at_X3", n3 * 225792 >= X3,
          "count(A(n)=3, n<=" + str(X3) + ") = " + str(n3))
    check("S3.empirical_density_idxset_at_X3", n3set * 225792 >= X3,
          "count(idxset={2,4,8}, n<=" + str(X3) + ") = " + str(n3set))

    # ---- small-scale validation of the paper's group-accumulation filter ----
    print("--- group-filter method validation at H' = 300,000 ---")
    Hp = 300000
    Rp = (math.isqrt(8 * Hp + 1) - 1) // 2
    while Rp * (Rp + 1) // 2 > Hp:
        Rp -= 1
    while (Rp + 1) * (Rp + 2) // 2 <= Hp:
        Rp += 1
    cntp = sieve_A(Hp)
    thr = max(cntp) + 1
    NG = (Hp - 3) // 16 + 1
    C = array("i", bytes(4 * NG))
    r = 81
    while True:
        t = r * (r - 1) // 2
        start = r + t
        if start > Hp:
            break
        for pos in range(start, Hp + 1, t):
            C[(pos - 3) // 16] += 1
        r += 1
    # cross-check C_g for ALL groups via the per-group closed form
    # C_g = sum_{r=81..Rp} (F_r(b_g) - F_r(a_g - 1)), F_r(x) = max(0, floor((x-r)/T_r))
    badc = 0
    for g in range(NG):
        a = 16 * g + 3
        b = min(Hp, 16 * g + 18)
        s = 0
        for r in range(81, Rp + 1):
            t = r * (r - 1) // 2
            s += max(0, (b - r) // t) - max(0, (a - 1 - r) // t)
        if s != C[g]:
            badc += 1
    check("S3.groupfilter_C_closed_form_agrees", badc == 0,
          "all " + str(NG) + " groups, bad=" + str(badc))
    ell = array("H", bytes(2 * (Hp + 1)))
    for r in range(2, 81):
        t = r * (r - 1) // 2
        start = r + t
        if start > Hp:
            break
        for pos in range(start, Hp + 1, t):
            ell[pos] += 1
    false_neg = 0
    ncand = 0
    for n in range(3, Hp + 1):
        g = (n - 3) // 16
        cand = (C[g] >= thr - 19) and (ell[n] + C[g] >= thr)
        if cand:
            ncand += 1
        if cntp[n] + 1 >= thr and not cand:
            false_neg += 1
    check("S3.groupfilter_no_false_negatives", false_neg == 0,
          "threshold=" + str(thr) + " candidates=" + str(ncand)
          + " false_negatives=" + str(false_neg)
          + " (filter: C_g >= thr-19 and ell(n)+C_g >= thr)")

    # ---- Table 1 internal consistency ----
    total_groups = (H - 3) // 16 + 1
    check("S3.table1_total_groups", total_groups == 886831275200,
          "floor((H-3)/16)+1 = " + str(total_groups))
    step = (1 << 36) // 16  # h/16 = 2^32
    rows = [(0, 52, 23817, 1, 0), (52, 104, 23712, 0, 0),
            (104, 156, 23760, 0, 0), (156, 207, 23048, 1, 1)]
    sumG = sum(r[2] for r in rows)
    sumT = sum(r[3] for r in rows)
    sumA = sum(r[4] for r in rows)
    check("S3.table1_column_sums", (sumG, sumT, sumA) == (94337, 2, 1),
          "groups=" + str(sumG) + " tested=" + str(sumT) + " A>=28=" + str(sumA))
    bounds = [r[0] * step for r in rows] + [rows[-1][1] * step]
    okpart = bounds[0] == 0 and all(bounds[i] < bounds[i + 1] for i in range(len(bounds) - 1))
    check("S3.table1_rows_cover_range", okpart and bounds[-2] < total_groups <= bounds[-1],
          "rows partition [0," + str(bounds[-1]) + "); total_groups=" + str(total_groups))
    gH = (H - 3) // 16
    check("S3.table1_H_in_last_row", rows[-1][0] * step <= gH < rows[-1][1] * step,
          "g(H) = " + str(gH))
    check("S3.table1_H_would_be_retained",
          occ_ge81 >= 9 and ell_H + occ_ge81 >= 28,
          "C_{g(H)} >= " + str(occ_ge81) + " >= 9 and ell(H)+C >= "
          + str(ell_H + occ_ge81) + " >= 28")


# ------------------------------------------------------------------ section 1b
def section1b():
    # Complete enumeration for m <= 64 by divisors, no formula assumed:
    #   N = 2^m   : r | 2N = 2^(m+1)          => r = 2^j
    #   N = 2^m+1 : r-1 | 2(N-1) = 2^(m+1)    => r = 2^j + 1
    print("=== S1b: Claims 1 and 2 for every m <= 64 (complete divisor enumeration) ===")
    bad1 = []
    bad2 = []
    badiff = 0
    for m in range(1, 65):
        N = 1 << m
        a1 = sum(1 for j in range(1, m + 2) if occ_def(N, 1 << j))
        if a1 != tau(m) - 1:
            bad1.append(m)
        a2 = sum(1 for j in range(0, m + 2) if occ_def(N + 1, (1 << j) + 1))
        if a2 != tau(odd_part(m)):
            bad2.append(m)
        for d in range(1, m + 1):
            if (((1 << (m - d)) - 1) % ((1 << d) - 1) == 0) != (m % d == 0):
                badiff += 1
            if (((1 << m) + 1) % ((1 << d) + 1) == 0) != (m % d == 0 and (m // d) % 2 == 1):
                badiff += 1
    check("S1b.A2pow_all_m_le_64", not bad1, "A(2^m) = tau(m)-1, bad m = " + str(bad1))
    check("S1b.A2pow1_all_m_le_64", not bad2, "A(2^m+1) = tau(odd part), bad m = " + str(bad2))
    check("S1b.divisibility_cores", badiff == 0, "all d <= m <= 64, bad=" + str(badiff))
    # Theorem 4.2 construction for k = 1..5
    for k in range(1, 6):
        M = 1
        for d in range(1, k + 1):
            M = M * ((1 << d) - 1) // math.gcd(M, (1 << d) - 1)
        p = (1 << (k + 1)) - 1
        while not (((1 << (k - 1)) * p - 1) % M == 0 and is_prime(p)):
            p += 1 << (k + 1)
        N = (1 << (k - 1)) * p
        dv = [(1 << i) * q for i in range(k + 1) for q in (1, p)]
        occ = sorted(r for r in dv if r >= 2 and occ_def(N, r))
        check("S1b.thm42_construction_k" + str(k), occ == [1 << d for d in range(1, k + 1)],
              "p=" + str(p) + " N=" + str(N) + " indices=" + str(occ))


# ------------------------------------------------------------------ section 3b
def section3b(a063778):
    # Binds the receipt of the exhaustive native sieve (sieve_l28.c) to values
    # recomputed here.  The sweep itself is NOT rerun in Python.
    print("=== S3b: exhaustive-sieve receipt (sieve_l28_run.txt) ===")
    H = 14189300403201
    receipt = os.path.join(BASE, "sieve_l28_run.txt")
    if not os.path.isfile(receipt):
        print("NOT VERIFIED: native exhaustive-sieve receipt missing; L(28) minimality not certified by this checkout.")
        return False
    with open(receipt) as f:
        lines = [ln.split() for ln in f]
    kv = {}
    hits = {}
    rows = {}
    for w in lines:
        if not w:
            continue
        d = dict(x.split("=", 1) for x in w if "=" in x)
        if w[0] == "hit":
            hits[int(d["n"])] = int(d["A"])
        elif w[0][:3] == "row":
            rows[int(w[0][3:])] = (int(d["groups_ge9"]), int(d["tested"]), int(d["A_ge28"]))
        elif w[0] != "tested28":
            kv.update(d)
    check("S3b.range_is_full", int(kv["H"]) == H and int(kv["groups"]) == (H - 3) // 16 + 1,
          "H and group count")
    want = 0
    r = 81
    while r + T(r) <= H:
        want += (H - r) // T(r)
        r += 1
    check("S3b.term_checksum", want == int(kv["terms_counted"]) == int(kv["expected"]),
          "sum_{r=81..R} F_r(H) = " + str(want) + " = terms accumulated by the sieve")
    check("S3b.clean_exit", kv["checksum"] == "OK" and kv["bucket_overflow"] == "0"
          and kv["exit"] == "0", "checksum OK, no overflow, exit 0")
    paper = {0: (23817, 1, 0), 1: (23712, 0, 0), 2: (23760, 0, 0), 3: (23048, 1, 1)}
    check("S3b.table1_reproduced_exactly", rows == paper, str(rows))
    for n in sorted(hits):
        divs = [1]
        for p, e in sorted(factorize(2 * n).items()):
            divs = [d * p ** i for d in divs for i in range(e + 1)]
        a = sum(1 for r in divs if r >= 2 and occ_def(n, r))
        check("S3b.hit_" + str(n), a == hits[n], "A = " + str(a))
    for k in (26, 27):
        check("S3b.positive_control_a" + str(k),
              min(n for n in hits if hits[n] == k) == a063778[k],
              "least hit with A=" + str(k) + " is OEIS a(" + str(k) + ")")
    check("S3b.L28", [n for n in sorted(hits) if hits[n] >= 28] == [H],
          "only n in [3,H] with A(n) >= 28 is H")
    return True


# ------------------------------------------------------------------ self audit
def self_audit():
    print("=== S4: R4 self-audit ===")
    with open(os.path.abspath(__file__)) as f:
        src = f.read()
    tree = ast.parse(src)
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    n_float = sum(1 for node in ast.walk(tree)
                  if isinstance(node, ast.Constant) and isinstance(node.value, float))
    check("S4.zero_bare_asserts", n_assert == 0, "ast.Assert nodes = " + str(n_assert))
    check("S4.zero_float_literals", n_float == 0, "float constants = " + str(n_float))


# ------------------------------------------------------------------------ main
def main():
    X3 = int(sys.argv[1]) if len(sys.argv) > 1 else 40000000
    X2 = int(sys.argv[2]) if len(sys.argv) > 2 else 10000000
    print("config: X3=" + str(X3) + " X2=" + str(X2)
          + " python=" + sys.version.split()[0])
    a177025 = load_bfile("oeis_A177025.txt")
    a063778 = load_bfile("oeis_A063778.txt")
    check("S0.bfiles_loaded", len(a177025) > 9000 and len(a063778) == 27,
          "A177025 entries=" + str(len(a177025)) + " A063778 entries=" + str(len(a063778)))
    check("S0.rank_2_positive_control", P(3,2) == 3 and A_of(3) == 1, "A(3) = 1; rank 2 is included")
    section0(a177025)
    section1(a177025)
    section1b()
    section2(X2)
    section3(X3, a063778)
    full_receipt = section3b(a063778)
    self_audit()
    print("=== TOTAL checks: " + str(NCHECK[0]) + "; failures: "
          + str(len(FAILED)) + " ===")
    if FAILED:
        print("FAILED CHECKS: " + ", ".join(FAILED))
        sys.exit(1)
    print("ALL EXECUTED CHECKS PASSED" if not full_receipt else "ALL CHECKS PASSED")


main()
