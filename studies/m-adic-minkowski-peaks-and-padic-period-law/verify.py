#!/usr/bin/env python3
"""Independent exact-integer verifier for the m-adic Minkowski peaks and the odd-prime period law.

Shares no code with the Lean files. Integers only: no floating point, no assert statements
(every failed check raises ValueError). Deterministic output, so the three runs
    python3 -I -B verify.py
    python3 -I -O -B verify.py
    python3 -I -B -W error verify.py
must print byte-identical text.
"""

import itertools
import math
import random

CHECKS = [0]


def need(cond, msg):
    if not cond:
        raise ValueError("FAILED: " + msg)
    CHECKS[0] += 1


def reject(cond, msg):
    """Negative control: `cond` must be False."""
    if cond:
        raise ValueError("NEGATIVE CONTROL NOT REJECTED: " + msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------- norms and functionals

def cnorm(x, n):
    r = x % n
    return min(r, n - r)


def lam_k(c, n):
    """K-method functional: min over 1 <= j < n of max_i ||j c_i mod n||."""
    best = n
    for j in range(1, n):
        m = 0
        for ci in c:
            v = cnorm(j * ci, n)
            if v > m:
                m = v
                if m >= best:
                    break
        if m < best:
            best = m
    return best


def lam_k_nonzero(c, n):
    """Same, but only multiples j c that are nonzero mod n count."""
    best = n
    for j in range(1, n):
        if all((j * ci) % n == 0 for ci in c):
            continue
        best = min(best, max(cnorm(j * ci, n) for ci in c))
    return best


def mu_k(n, k):
    """max over primitive c in (Z/n)^k, up to signs and permutations, of lam_k."""
    best = 0
    for c in itertools.combinations_with_replacement(range(n // 2 + 1), k):
        g = n
        for ci in c:
            g = math.gcd(g, ci)
        if g == 1:
            v = lam_k(c, n)
            if v > best:
                best = v
    return best


def box_vectors(k, b):
    vs = [v for v in itertools.product(range(-b, b + 1), repeat=k) if any(v)]
    vs.sort(key=lambda v: max(abs(x) for x in v))
    return vs


def lattice_lambda(rows, n, k, vecs):
    """l_inf length of the shortest nonzero a with rows . a == 0 (mod n), searched in `vecs`."""
    for v in vecs:
        if all(sum(r[i] * v[i] for i in range(k)) % n == 0 for r in rows):
            return max(abs(x) for x in v)
    return None


def has_rel(rows, n, k, bound):
    for v in itertools.product(range(-bound, bound + 1), repeat=k):
        if any(v) and all(sum(r[i] * v[i] for i in range(k)) % n == 0 for r in rows):
            return True
    return False


def rows_of_c(c):
    """kernel matrix of c with c[0] = 1: row r is a_{r+1} - c_{r+1} a_0."""
    k = len(c)
    out = []
    for r in range(k - 1):
        row = [0] * k
        row[r + 1] = 1
        row[0] = -c[r + 1]
        out.append(row)
    return out


def rows_madic(m, R):
    """row r is a_{r+1} - m a_r."""
    out = []
    for r in range(R):
        row = [0] * (R + 1)
        row[r + 1] = 1
        row[r] = -m
        out.append(row)
    return out


def mu_matrix(n, R, k):
    """exact mu(n,R,k) by enumerating every R x k matrix mod n (tiny cases only)."""
    vecs = box_vectors(k, n // 2)
    best = 0
    cols = list(itertools.product(range(n), repeat=R))
    for A in itertools.product(cols, repeat=k):
        rows = [[A[i][r] for i in range(k)] for r in range(R)]
        lam = lattice_lambda(rows, n, k, vecs)
        if lam is None:
            lam = n
        best = max(best, lam)
    return best


# ---------------------------------------------------------------- Part A

def part_a():
    print("== Part A: m-adic Minkowski peaks ==")

    # A1. duality bridge for c with c_0 = 1: lattice lambda of rows_of_c == K-method lambda
    cnt = 0
    for n in range(2, 10):
        vecs3 = box_vectors(3, n // 2)
        vecs2 = box_vectors(2, n // 2)
        for c1 in range(n):
            need(lattice_lambda(rows_of_c((1, c1)), n, 2, vecs2) == lam_k((1, c1), n), "bridge k=2")
            cnt += 1
            for c2 in range(n):
                c = (1, c1, c2)
                need(lattice_lambda(rows_of_c(c), n, 3, vecs3) == lam_k(c, n), "bridge k=3")
                cnt += 1
    print("A1 bridge: lattice lambda(gOf c) == lambda_K(c) for all c=(1,..), n<=9, k<=3:", cnt)

    # A2. K-method maximum == full-matrix maximum where full enumeration is feasible
    for n in range(2, 6):
        need(mu_matrix(n, 2, 3) == mu_k(n, 3), "mu matrix vs K n=%d R=2" % n)
    for n in range(2, 13):
        need(mu_matrix(n, 1, 2) == mu_k(n, 2), "mu matrix vs K n=%d R=1" % n)
    need(mu_matrix(2, 3, 4) == mu_k(2, 4), "mu matrix vs K n=2 R=3")
    print("A2 mu(n,R,R+1) by every matrix == K-method: R=1 n<=12, R=2 n<=5, R=3 n=2")

    # A3. m-adic family: lambda_K(1,m,...,m^R) = m^R and the power inequalities
    fam = 0
    for m in range(2, 8):
        for R in range(1, 6):
            n = m ** (R + 1)
            if n > 20000:
                continue
            c = tuple(m ** i for i in range(R + 1))
            need(lam_k(c, n) == m ** R, "madic lambda m=%d R=%d" % (m, R))
            fam += 1
    ineq = 0
    for m in range(2, 13):
        for R in range(1, 9):
            q = m ** R
            n = m ** (R + 1)
            need(q ** (R + 1) == n ** R, "Minkowski equality")
            need(n ** R < (q + 1) ** (R + 1), "mu <= m^R pigeonhole")
            need(n ** R < q ** (R + 2), "D <= R+2 pigeonhole")
            need((n - 1) ** R < q ** (R + 1), "pre-peak pigeonhole")
            need(q - 1 < n - 1, "basis lower bound")
            ineq += 1
    print("A3 lambda_K(1,m,..,m^R) = m^R for", fam, "(m,R); power inequalities for", ineq, "(m,R)")

    # A4. lattice-side lower bound: no relation of rows_madic below m^R (brute force)
    for m, R in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (5, 1), (4, 2)):
        n = m ** (R + 1)
        rows = rows_madic(m, R)
        reject(has_rel(rows, n, R + 1, m ** R - 1), "madic relation below m^R m=%d R=%d" % (m, R))
        need(has_rel(rows, n, R + 1, m ** R), "madic relation at m^R m=%d R=%d" % (m, R))
    print("A4 kernel of a_{r+1} = m a_r mod m^(R+1): no relation below m^R, one at m^R (8 cases)")

    # A5. rank-two table mu(n,2,3), n = 2..36
    table = [mu_k(n, 3) for n in range(2, 37)]
    expect = [1, 1, 2, 2, 2, 3, 4, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 9, 8, 8,
              9, 9, 9, 9, 9, 9, 9]
    need(table == expect, "rank-two table")
    dips = [(n, table[n - 3], table[n - 2]) for n in range(3, 37) if table[n - 2] < table[n - 3]]
    need(dips == [(9, 4, 3), (28, 9, 8)], "dips")
    print("A5 mu(n,2,3) n=2..36:", table)
    print("   strict drops (n, mu(n-1), mu(n)):", dips)

    # A6. universal divisor ceiling, K-method form for every c, and on the table
    cnt = 0
    for n in range(2, 21):
        for d in range(2, n + 1):
            if n % d:
                continue
            ceil_d = (d // 2) * (n // d)
            j = n // d
            for c in itertools.product(range(n), repeat=3):
                need(max(cnorm(j * x, n) for x in c) <= ceil_d, "divisor ceiling")
                cnt += 1
    for n in range(2, 37):
        for d in range(2, n + 1):
            if n % d == 0:
                need(table[n - 2] <= (d // 2) * (n // d), "table ceiling n=%d d=%d" % (n, d))
    print("A6 divisor ceiling ||(n/d) c|| <= floor(d/2)(n/d): all c in (Z/n)^3, n<=20:", cnt)

    # A7. dyadic triple: mu(2^(R+1)-1), mu(2^(R+1)), mu(2^(R+1)+1) for R = 2, 3, 4
    for R in (2, 3, 4):
        k = R + 1
        lo, mid, hi = (mu_k(2 ** (R + 1) + e, k) for e in (-1, 0, 1))
        need(lo <= 2 ** R - 1 and mid == 2 ** R and hi <= 2 ** R - 1, "dyadic triple R=%d" % R)
        print("A7 R=%d: mu(%d), mu(%d), mu(%d) = %d, %d, %d  => D_%d triple (%d, %d, %d)"
              % (R, 2 ** (R + 1) - 1, 2 ** (R + 1), 2 ** (R + 1) + 1, lo, mid, hi, 2 ** R,
                 R + 1, R + 2, R + 1))
    for R in range(2, 64):
        need(R + 1 < 2 ** R, "middle-residue count")
        need(2 ** (R * (R + 1)) < (2 ** (R + 1) + 1) ** R, "pigeonhole fails after peak")
    print("A7 R+1 < 2^R and (2^(R+1)+1)^R > 2^(R(R+1)) for R=2..63 (the dip is not a pigeonhole bound)")

    # A8. ternary peak n = 26, 27, 28
    c26, c28, c27 = (1, 23, 17), (1, 25, 18), (1, 3, 9)
    v8 = box_vectors(3, 9)
    need(lam_k(c26, 26) == 8 and lam_k(c28, 28) == 8 and lam_k(c27, 27) == 9, "ternary K")
    need(lattice_lambda(rows_of_c(c26), 26, 3, v8) == 8, "26 lattice witness")
    need(lattice_lambda(rows_of_c(c28), 28, 3, v8) == 8, "28 lattice witness")
    need(lattice_lambda(rows_madic(3, 2), 27, 3, v8) == 9, "27 lattice witness")
    need(26 ** 2 < 9 ** 3 and 27 ** 2 == 9 ** 3 and 28 ** 2 > 9 ** 3 and 27 ** 2 < 10 ** 3, "ternary powers")
    # the two finite certificates used by the Lean proof of mu(28,2,3) <= 8
    for a in itertools.product(range(4), repeat=6):
        ok = False
        for w in itertools.product(range(4), repeat=3):
            if any(x % 2 for x in w) and (w[0] * a[0] + w[1] * a[1] + w[2] * a[2]) % 4 == 0 \
                    and (w[0] * a[3] + w[1] * a[4] + w[2] * a[5]) % 4 == 0:
                ok = True
                break
        need(ok, "mod-4 certificate")
    cnt = 0
    for c in itertools.product(range(28), repeat=3):
        if any(x % 2 for x in c) and any(x % 7 for x in c):
            need(lam_k_nonzero(c, 28) <= 8, "mod-28 certificate")
            cnt += 1
    rng = random.Random(2627)
    for _ in range(400):
        rows = [[rng.randrange(28) for _ in range(3)] for _ in range(2)]
        need(lattice_lambda(rows, 28, 3, v8) <= 8, "random 2x3 matrix mod 28")
    print("A8 mu(26,2,3)=8, mu(27,2,3)=9, mu(28,2,3)=8; mod-4 certificate 4096 matrices;",
          "mod-28 certificate", cnt, "vectors; 400 random matrices mod 28 (seed 2627)")
    print("   => (D_9(C_26^2), D_9(C_27^2), D_9(C_28^2)) = (3, 4, 3)")

    # A9. negative controls
    reject(lam_k((1, 2, 4), 9) >= 4, "(1,2,4) mod 9 reaching 4")
    reject(mu_k(5, 2) < 2, "no dip at R=1 (n=5 keeps mu = 2)")
    reject(lam_k(c26, 26) >= 9, "c26 reaching 9")
    reject(has_rel(rows_madic(3, 2), 27, 3, 8), "27-witness with weights <= 8")
    reject(table[25] == 8, "tampered mu(27,2,3)")
    reject(all(lam_k_nonzero(c, 28) <= 8 for c in ((14, 14, 14), (0, 0, 14))), "non-primitive mod 28")
    reject(9 ** 2 < 4 ** 3, "R=2 dip at n=9 from the pigeonhole bound alone")
    print("A9 negative controls rejected: 7")


# ---------------------------------------------------------------- Part B

def peval(P, x, mod):
    r = 0
    for coef in reversed(P):
        r = (r * x + coef) % mod
    return r


def pexact(P, x):
    r = 0
    for coef in reversed(P):
        r = r * x + coef
    return r


def make_F(p, a0, c, P, mod, pref=None):
    pref = p if pref is None else pref
    return lambda x: (x + pref * (a0 + c * (x - pow(x, p, mod)) + p * peval(P, x, mod))) % mod


def vp(x, p):
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def cycle_ok(F, p, k):
    mod = p ** k
    seen = [False] * mod
    for s in range(mod):
        if seen[s]:
            continue
        x, n = s, 0
        while True:
            seen[x] = True
            x = F(x)
            n += 1
            if x == s:
                break
            if n > mod:
                return False
        if n != p ** (k - 1):
            return False
    for s in range(p):
        orbit = set()
        x = s
        for _ in range(p ** (k - 1)):
            orbit.add(x)
            x = F(x)
        if orbit != {y for y in range(mod) if y % p == s}:
            return False
    return True


def part_b():
    print("== Part B: odd-prime period law ==")
    rng = random.Random(3003)
    for p in (3, 5, 7, 11, 13):
        for x in range(-50, 51):
            need((pow(x, p) - x) % p == 0, "Fermat")
    print("B1 Fermat x^p = x mod p for p in {3,5,7,11,13}, |x| <= 50")

    maps = 0
    shift = 0
    for p, kmax in ((3, 7), (5, 5), (7, 4), (11, 3), (13, 3)):
        cs = [0, 1, p, 2 * p, p * p, -p, rng.randrange(-99, 100)]
        for c in cs:
            for t in range(3):
                a0 = rng.choice([a for a in range(-3 * p, 3 * p) if a % p])
                P = [rng.randrange(-30, 31) for _ in range(rng.randrange(0, 7))]
                for k in range(1, kmax + 1):
                    F = make_F(p, a0, c, P, p ** k)
                    need(cycle_ok(F, p, k), "single cycles p=%d k=%d c=%d" % (p, k, c))
                    maps += 1
                big = p ** (kmax + 2)
                Fb = make_F(p, a0, c, P, big)
                for x in range(0, min(big, 3 * p)):
                    y = x
                    steps = 0
                    for j in range(kmax):
                        while steps < p ** j:
                            y = Fb(y)
                            steps += 1
                        need((y - x - p ** (j + 1) * a0) % p ** (j + 2) == 0, "shift law")
                        shift += 1
                    y = x
                    for tt in range(1, min(3 * p * p, p ** kmax) + 1):
                        y = Fb(y)
                        need(vp((y - x) % big, p) == 1 + vp(tt, p), "valuation law")
    print("B2 single cycle of length p^(k-1) on every coset, all residues:", maps, "maps",
          "(c in {0,1,p,2p,p^2,-p,random}, seed 3003)")
    print("B3 shift law F^[p^j](x) = x + p^(j+1) a0 mod p^(j+2):", shift, "instances; valuation law",
          "v_p(F^[t](x)-x) = 1+v_p(t) on all tested orbits")

    cnt = 0
    for p in (3, 5, 7):
        for _ in range(200):
            a0, c = rng.randrange(-50, 50), rng.randrange(-50, 50)
            P = [rng.randrange(-9, 10) for _ in range(4)]
            x, h = rng.randrange(-10 ** 6, 10 ** 6), rng.randrange(-10 ** 4, 10 ** 4)

            def Fz(z):
                return z + p * (a0 + c * (z - z ** p) + p * pexact(P, z))
            need((Fz(x + h) - Fz(x) - h) % (p * h if h else 1) == 0, "difference quotient")
            hp = p * rng.randrange(1, 10 ** 3)

            def G(z):
                return a0 + c * (z - z ** p)
            dg = G(x + hp) - G(x)
            need((dg - c * hp) % (p * hp) == 0, "G increment")
            need((dg % (p * hp) == 0) == (c % p == 0), "unit divided difference iff p does not divide c")
            cnt += 1
    print("B4 (F(x+h)-F(x)) = h mod p h and G(y+h)-G(y) = c h mod p h (p | h):", cnt, "random cases")

    # negative controls
    reject(cycle_ok(make_F(5, 5, 1, [], 125), 5, 3), "p | a0 keeps the period")
    reject(cycle_ok(make_F(5, 1, 1, [], 125, pref=25), 5, 3), "prefactor p^2 keeps the period")
    reject(cycle_ok(make_F(3, 3, 3, [1, 2], 81), 3, 4), "p | a0 with p | c keeps the period")
    F2 = make_F(2, 1, 1, [], 2 ** 6)
    reject(cycle_ok(F2, 2, 6), "p = 2 analogue keeps the period")
    reject(all((pow(x, 9) - x) % 9 == 0 for x in range(9)), "Fermat for the composite 9")
    print("B5 negative controls rejected: 5")


def main():
    part_a()
    part_b()
    print("ALL CHECKS PASSED:", CHECKS[0])


main()
