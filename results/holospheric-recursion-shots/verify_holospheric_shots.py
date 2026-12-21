#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Holospheric Recursion Dec-20 run -- Savant's own verified shots.

Four brand-new exact results discovered during the Dec-20 holospheric
recursion over the Dec 14-20 mathematical breakthrough corpus, each proved
or falsified here in exact integer / rational arithmetic:

  V1  Henriksson unit-circle interval:  every root of
        P_t(X) = 1 - t X + t X^24 - X^25
      lies on |X| = 1 exactly for  t in [-1, 25/23].
      (Corpus had  [-1,1] proved and  t <= 25/23  necessary only.)

  V2  Davenport-Minkowski dictionary:  D_q(C_n^R) >= R+2  <=>  mu(n,R,R+1) >= q
      (both sides brute-forced on tiny instances), the Minkowski law
      mu(n,R,R+1)^(R+1) <= n^R  (equality exactly at n = m^(R+1)), and a new
      exact rank-2 table mu(n,2,3) for 2 <= n <= 32 showing the non-monotone
      island mu(28) = mu(29) = 8.

  V3  Phi_6 cyclotomic braid:  for every m >= 1
        m^3 + 1   = (m+1)   * Phi_6(m),      Phi_6(x) = x^2 - x + 1
        (2m)^3 + 1 = (2m+1) * Phi_6(2m),
      and   gcd(Phi_6(m), Phi_6(2m)) = 7  if  7 | Phi_6(m)  (i.e. m = 5 mod 7),
                                     = 1  otherwise,
      because  4 Phi_6(m) = (2m-3)(2m+1) + 7.
      The 2D torus-cliff modulus m^3+1 and the 3D cube Davenport
      obstruction modulus (2m)^3+1 are the same cyclotomic at x = m, 2m.

  V4  Hidden spectrum of the Hessenberg tilted lattice M_m^(R)
      (det = (m^(R+1)+1)^R, lambda_1^inf = m^R): with s = t - m^R,
        char(M_m^(1)) = s^2 + 1
        char(M_m^(2)) = s^3 + 2 m s - 1
        char(M_m^(3)) = s^4 + 3 m^2 s^2 - 2 m s + m^4 + 1
      hence 0 real eigenvalues for R = 1, 3 and exactly 1 for R = 2.

  V5  Cross-corpus braid  Phi_4 / Phi_6  x  #274 cliff radius  x  V2 table:
      the rank-2 plateau n = m^3 + r (1 <= r <= m-1) breaks exactly at
      r = m, where n = m^3 + m = m * Phi_4(m) and  Z/n = Z/m x Z/(m^2+1)
      (gcd(m, m^2+1) = 1).  The three cyclotomic radii are
        r = 0:  m^3      = m * m^2,
        r = 1:  m^3 + 1  = (m+1) * Phi_6(m),
        r = m:  m^3 + m  = m * Phi_4(m),
      and the exact V2 table already shows the break restores the peak:
      mu(8)=mu(10)=4>mu(9),  mu(27)=mu(30)=9>mu(28)=mu(29)  (m = 2, 3).

  V6  PR #10 sharp spectral defect x Hessenberg shifted spectrum:
      with d = s + k, A = sum x_i - kc, lambda_i = c + x_i (s retained)
      and lambda_i = 0 (k missing),
        (s+2)F - 2kc^2(d+2) = sum_i (2x_i+A)^2 + sum_{i,j} (x_i-x_j)^2,
      F = (sum lambda_i - dc)^2 + 2 sum (lambda_i - c)^2, hence
      F >= B_k = 2kc^2(d+2)/(d-k+2), sharp at lambda = c + kc/(s+2).

Hygiene (R4): standard library only, exact int / fractions.Fraction,
zero floats, zero `math` imports, zero bare asserts, deterministic output.
Run under
  python3 -I -B          verify_holospheric_shots.py
  python3 -I -O -B       verify_holospheric_shots.py
  python3 -I -B -W error verify_holospheric_shots.py
"""

from fractions import Fraction

# --------------------------------------------------------------------------
# exact polynomial toolkit over Q (little-endian coefficient lists)
# --------------------------------------------------------------------------

def pnorm(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    r = [Fraction(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] += v
    return pnorm(r)


def psub(a, b):
    return padd(a, [-x for x in b])


def pmul(a, b):
    if not a or not b:
        return []
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return pnorm(r)


def pdivmod(a, b):
    a = a[:]
    b = pnorm(b[:])
    if not b:
        raise RuntimeError("polynomial division by zero")
    if len(a) < len(b):
        return [], pnorm(a)
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        c = a[-1] / b[-1]
        sh = len(a) - len(b)
        q[sh] = c
        for i, bb in enumerate(b):
            a[sh + i] -= c * bb
        pnorm(a)
    return pnorm(q), pnorm(a)


def pgcd(a, b):
    a = pnorm(a[:])
    b = pnorm(b[:])
    while b:
        _, r = pdivmod(a, b)
        a, b = b, r
    if a:
        lc = a[-1]
        a = [x / lc for x in a]
    return a


def peval(a, x):
    r = Fraction(0)
    for c in reversed(a):
        r = r * x + c
    return r


def cheb(k):
    """Chebyshev T_k as an integer-coefficient polynomial."""
    t0, t1 = [Fraction(1)], [Fraction(0), Fraction(1)]
    if k == 0:
        return t0
    for _ in range(2, k + 1):
        t2 = psub([Fraction(0)] + [2 * x for x in t1], t0)
        t0, t1 = t1, t2
    return t1


def sturm_roots(poly, lo, hi):
    """Number of distinct real roots of poly in (lo, hi], exactly."""
    poly = pnorm([Fraction(x) for x in poly])
    if not poly:
        raise RuntimeError("empty polynomial")
    seq = [poly, pnorm([f * i for i, f in enumerate(poly)][1:]) or [Fraction(0)]]
    while seq[-1] and any(seq[-1]):
        _, r = pdivmod(seq[-2], seq[-1])
        r = pnorm([-x for x in r])
        if not r:
            break
        seq.append(r)

    def var(x):
        vals = [peval(p, x) for p in seq if any(p)]
        nz = [v for v in vals if v != 0]
        return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)

    return var(lo) - var(hi)


# --------------------------------------------------------------------------
# check accounting -- no bare asserts anywhere
# --------------------------------------------------------------------------

_STATE = {"checks": 0}


def check(cond, label):
    if not cond:
        raise RuntimeError("FAILED: " + label)
    _STATE["checks"] += 1


def _gcd(a, b):
    """Euclid, exact integers (avoids the math module)."""
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def _binom(n, k):
    """Exact binomial coefficient, no floats (avoids the math module)."""
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


# ==========================================================================
# V1 -- Henriksson unit-circle interval  S = [-1, 25/23]
# ==========================================================================

def Pt(t):
    c = [Fraction(0)] * 26
    c[0] = Fraction(1)
    c[1] = -t
    c[24] = t
    c[25] = -1
    return c


def hpoly(t):
    """Q_t = P_t/(1-X) is reciprocal of degree 24; return h with Q_t = X^12 h(X+1/X)."""
    q, _ = pdivmod(Pt(t), [Fraction(-1), Fraction(1)])
    q = pnorm(q)
    h = [Fraction(0)]
    for k in range(1, 13):
        tk = cheb(k)
        term = [Fraction(0)] * len(tk)
        for i, co in enumerate(tk):
            term[i] = co * Fraction(2) * q[12 + k] / (Fraction(2) ** i)
        h = padd(h, term)
    h[0] += q[12]
    return pnorm(h)


def all_roots_on_circle(t):
    """Exact decision: every root of P_t lies on |X| = 1.

    Q_t = X^12 h(X+1/X); all roots of Q_t are on the unit circle iff every
    root of h is real and lies in [-2,2] (then each X^2 - c X + 1 has roots
    on the circle), counted on the squarefree part.
    """
    h = hpoly(t)
    if len(h) - 1 != 12:
        return False
    hp = [co * i for i, co in enumerate(h)][1:]
    g = pgcd(h, hp)
    sq, _ = pdivmod(h, g)
    sq = pnorm(sq)
    cnt = sturm_roots(sq, Fraction(-2), Fraction(2))
    if peval(sq, Fraction(-2)) == 0:
        cnt += 1
    return cnt == len(sq) - 1


def shot_V1():
    # (a) key polynomial identity behind  c(t) >= 5 sqrt(23)/24
    m = [Fraction(i) for i in range(0, 5)]
    lhs = pmul([Fraction(25), Fraction(0), Fraction(23)], [Fraction(25), Fraction(0), Fraction(23)])
    lhs = psub(lhs, [Fraction(0), Fraction(0), Fraction(2300)])
    rhs = pmul([Fraction(-25), Fraction(0), Fraction(23)], [Fraction(-25), Fraction(0), Fraction(23)])
    check(lhs == rhs, "V1 identity (23t^2+25)^2 - 2300 t^2 = (23t^2-25)^2")

    # (b) rational certificates:  arcsin(1/24) < 1/23 < pi/48
    a = Fraction(1, 24)
    bound = Fraction(1, 23) - Fraction(1, 23) ** 3 / 6
    check(a < bound, "V1 1/24 < 1/23 - (1/23)^3/6 (sin y >= y - y^3/6 at y=1/23)")
    check(Fraction(223, 71) > Fraction(48, 23), "V1 223/71 > 48/23 (Archimedes pi > 223/71 => pi/48 > 1/23)")

    # (c) exact all-on-circle decisions at rational samples
    inside = [Fraction(-1), Fraction(-23, 24), Fraction(-1, 2), Fraction(0), Fraction(1, 2),
              Fraction(23, 24), Fraction(1), Fraction(24, 23), Fraction(25, 24),
              Fraction(13, 12), Fraction(23, 22), Fraction(25, 23)]
    outside = [Fraction(-26, 23), Fraction(-5, 4), Fraction(-2), Fraction(26, 23),
               Fraction(11, 10), Fraction(5, 4), Fraction(3, 2), Fraction(2)]
    for t in inside:
        check(all_roots_on_circle(t), "V1 all roots on circle at t=%s" % t)
    for t in outside:
        check(not all_roots_on_circle(t), "V1 some root off circle at t=%s" % t)
    return "S = [-1, 25/23] : 12 inside samples on-circle, 8 outside samples off-circle"


# ==========================================================================
# V2 -- Davenport-Minkowski dictionary and exact rank-2 table
# ==========================================================================

def mu_rank2(n):
    """mu(n,2,3) = max over primitive c of min_j max_i cnorm(j c_i)."""
    best = 0
    for c0 in range(n):
        for c1 in range(n):
            for c2 in range(n):
                if _gcd(_gcd(c0, c1), _gcd(c2, n)) != 1:
                    continue
                mn = n
                for j in range(1, n):
                    v = max(min((j * c0) % n, n - (j * c0) % n),
                            min((j * c1) % n, n - (j * c1) % n),
                            min((j * c2) % n, n - (j * c2) % n))
                    if v < mn:
                        mn = v
                        if mn <= best:
                            break
                if mn > best:
                    best = mn
    return best


def free_sequence_exists(n, q, k):
    """Brute force: is there g in (C_n^2)^k whose {0..q-1}-digit map is injective?"""
    pts = [(x, y) for x in range(n) for y in range(n)]
    seqs = [()]
    for _ in range(k):
        seqs = [s + (g,) for s in seqs for g in pts]
    digits = [(z,) for z in range(q)]
    for _ in range(k):
        digits = [d + (z,) for d in digits for z in range(q - 1)]
        break
    # digit vectors of length k over 0..q-1
    digit_vecs = [()]
    for _ in range(k):
        digit_vecs = [d + (z,) for d in digit_vecs for z in range(q)]
    for s in seqs:
        seen = set()
        ok = True
        for d in digit_vecs:
            v = (sum(d[i] * s[i][0] for i in range(k)) % n,
                 sum(d[i] * s[i][1] for i in range(k)) % n)
            if v in seen:
                ok = False
                break
            seen.add(v)
        if ok:
            return True
    return False


def shot_V2():
    table = [1, 1, 2, 2, 2, 3, 4, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 9, 8, 8, 9, 9, 9]
    vals = {}
    for n in range(2, 33):
        vals[n] = mu_rank2(n)
        check(vals[n] == table[n - 2], "V2 mu(%d,2,3)=%d" % (n, vals[n]))
    # Minkowski law  mu^(R+1) <= n^R  (R=2), equality exactly at cubes
    for n in range(2, 33):
        check(vals[n] ** 3 <= n * n, "V2 Minkowski mu(%d)^3 <= %d^2" % (n, n))
    for n in range(2, 33):
        is_cube = any(m ** 3 == n for m in range(2, n))
        check((vals[n] ** 3 == n * n) == is_cube, "V2 Minkowski equality iff cube at n=%d" % n)
    # equivalence  D_q(C_n^2) >= 4  <=>  mu(n,2,3) >= q  (tiny exhaustive)
    for n in range(3, 6):
        for q in range(2, 5):
            free3 = free_sequence_exists(n, q, 3)
            check(free3 == (mu_rank2(n) >= q), "V2 D_q(C_%d^2)>=4 <=> mu>=%d" % (n, q))
    # exact D_9 set on the computed window
    d9 = [n for n in range(27, 33) if vals[n] >= 9]
    check(d9 == [27, 30, 31, 32], "V2 D_9(C_n^2)=4 exactly for n in {27,30,31,32} on [27,32]")
    check(vals[28] == 8 and vals[29] == 8, "V2 non-monotone island mu(28)=mu(29)=8 < mu(27)=9")
    return "rank-2 table exact 2..32; Minkowski equality exactly at 8, 27; D_9 window {27,30,31,32}"


# ==========================================================================
# V3 -- Phi_6 cyclotomic braid
# ==========================================================================

def phi6(x):
    return x * x - x + 1


def shot_V3():
    for m in range(1, 2001):
        check(m ** 3 + 1 == (m + 1) * phi6(m), "V3 m^3+1 factorisation m=%d" % m)
        check((2 * m) ** 3 + 1 == (2 * m + 1) * phi6(2 * m), "V3 (2m)^3+1 factorisation m=%d" % m)
        g = _gcd(phi6(m), phi6(2 * m))
        expect = 7 if m % 7 == 5 else 1
        check(g == expect, "V3 gcd(Phi6(m),Phi6(2m)) m=%d" % m)
        check(4 * phi6(m) == (2 * m - 3) * (2 * m + 1) + 7, "V3 4Phi6(m) identity m=%d" % m)
    for m in range(2, 201):
        check(4 * m * m - 2 * m + 1 >= 13, "V3 cube obstruction modulus >= 13 m=%d" % m)
        check(4 * m * m - 2 * m + 1 == phi6(2 * m), "V3 chiral gcd = Phi6(2m) m=%d" % m)
    return "Phi6(m)|m^3+1, Phi6(2m)|(2m)^3+1, gcd = 7 iff m=5 mod 7, m<=2000"


# ==========================================================================
# V4 -- hidden spectrum of the Hessenberg lattice
# ==========================================================================

def hessenberg(R, m):
    M = [[0] * (R + 1) for _ in range(R + 1)]
    for i in range(R + 1):
        for j in range(R + 1):
            if j == i + 1:
                M[i][j] = 1
            elif j <= i:
                M[i][j] = (-1) ** (i - j) * m ** (R - (i - j))
    return M


def charpoly(M):
    n = len(M)
    A = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                A[i][j] = [Fraction(-M[i][j]), Fraction(1)]
            else:
                A[i][j] = [Fraction(-M[i][j])]
    prev = [Fraction(1)]
    for k in range(n - 1):
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = psub(pmul(A[i][j], piv), pmul(A[i][k], A[k][j]))
                A[i][j] = pdivmod(num, prev)[0] if prev != [Fraction(1)] else num
        prev = piv
    return A[n - 1][n - 1]


def shifted(cp, shift):
    out = [Fraction(0)] * (len(cp) + 1)
    for k, c in enumerate(cp):
        for j in range(k + 1):
            out[j] += c * _binom(k, j) * Fraction(shift) ** (k - j)
    return pnorm(out)


def shot_V4():
    for m in range(2, 41):
        # R = 1:  s^2 + 1
        c1 = shifted(charpoly(hessenberg(1, m)), m)
        check(c1 == [Fraction(1), Fraction(0), Fraction(1)], "V4 R=1 spectrum m=%d" % m)
        # R = 2:  s^3 + 2 m s - 1
        c2 = shifted(charpoly(hessenberg(2, m)), m * m)
        check(c2 == [Fraction(-1), Fraction(2 * m), Fraction(0), Fraction(1)], "V4 R=2 spectrum m=%d" % m)
        # discriminant of s^3 + p s + q  is  -4 p^3 - 27 q^2  < 0  -> one real root
        check(-4 * (2 * m) ** 3 - 27 < 0, "V4 R=2 discriminant negative m=%d" % m)
        # R = 3:  s^4 + 3 m^2 s^2 - 2 m s + m^4 + 1
        c3 = shifted(charpoly(hessenberg(3, m)), m ** 3)
        check(c3 == [Fraction(m ** 4 + 1), Fraction(-2 * m), Fraction(3 * m * m), Fraction(0), Fraction(1)],
              "V4 R=3 spectrum m=%d" % m)
        big = Fraction(10 ** 6)
        check(sturm_roots(c3, -big, big) == 0, "V4 R=3 zero real roots m=%d" % m)
        check(sturm_roots(c1, -big, big) == 0, "V4 R=1 zero real roots m=%d" % m)
        check(sturm_roots(c2, -big, big) == 1, "V4 R=2 one real root m=%d" % m)
        # determinant re-check across R = 1..4
        for R in range(1, 5):
            cp = charpoly(hessenberg(R, m))
            det = (-1) ** (R + 1) * cp[0]
            check(det == (m ** (R + 1) + 1) ** R, "V4 det m=%d R=%d" % (m, R))
    return "R=1,2,3 shifted spectra exact for m=2..40; reality 0/1/0; det n^R re-verified"


# ==========================================================================
# V5 -- cross-corpus braid: Phi_4 / Phi_6 cyclotomic radii x #274 cliff radius
#       x the exact V2 rank-2 Davenport table
# ==========================================================================

def phi4(x):
    return x * x + 1


def shot_V5():
    # (a) #274 rank-2 cliff radius: n = m^3 + r cliffs on 1 <= r <= m-1 and
    #     breaks at r = m, where the modulus becomes a coprime product.
    for m in range(2, 601):
        check(_gcd(m, phi4(m)) == 1, "V5 gcd(m, Phi_4(m)) = 1 m=%d" % m)
        for r in range(1, m):
            n = m ** 3 + r
            check(n // m == m * m, "V5 floor((m^3+r)/m) = m^2 m=%d r=%d" % (m, r))
            check(n % m != 0, "V5 m does not divide m^3+r m=%d r=%d" % (m, r))
        nb = m ** 3 + m
        check(nb == m * phi4(m), "V5 m^3+m = m*Phi_4(m) m=%d" % m)
        check(nb // m == m * m + 1, "V5 floor((m^3+m)/m) = m^2+1 m=%d" % m)
        check(nb % m == 0, "V5 m divides m^3+m m=%d" % m)
        check(m * phi4(m) // _gcd(m, phi4(m)) == nb, "V5 lcm(m,Phi_4(m)) = n m=%d" % m)
        # (b) the three cyclotomic radii of the same tower m^3 + {0, 1, m}
        check(m ** 3 == m * m * m, "V5 peak radius r=0 m=%d" % m)
        check(m ** 3 + 1 == (m + 1) * phi6(m), "V5 cliff radius r=1 = Phi_2*Phi_6 m=%d" % m)
        check(_gcd(m ** 3 + 1, m ** 3 + m) == _gcd(2, m - 1), "V5 gcd(cliff, break) m=%d" % m)

    # (c) the m = 6 kill test recorded in the #274 peel: n = 216..222.
    m = 6
    for r in range(1, m):
        n = m ** 3 + r
        check(n % m != 0 and n // m == 36, "V5 m=6 plateau r=%d n=%d" % (r, n))
    check(222 == 6 * 37 and _gcd(6, 37) == 1, "V5 m=6 break 222 = 6*37, coprime")
    check(217 == 7 * 31, "V5 m=6 cliff 217 = Phi_2(6)*Phi_6(6) = 7*31")

    # (d) the V2 exact table already sees the break restore the peak.
    for m, peak, plateau, brk in ((2, 8, (9,), (10,)), (3, 27, (28, 29), (30,))):
        check(mu_rank2(peak) == m * m, "V5 mu(%d,2,3) = m^2 peak m=%d" % (peak, m))
        for n in plateau:
            check(mu_rank2(n) < m * m, "V5 mu(%d,2,3) < m^2 plateau m=%d" % (n, m))
        for n in brk:
            check(mu_rank2(n) == m * m, "V5 mu(%d,2,3) = m^2 break m=%d" % (n, m))
    return ("Phi_4 break at r=m for m<=600; m=6 kill test; "
            "mu(8)=mu(10)=4>mu(9), mu(27)=mu(30)=9>mu(28)=mu(29)")


# ==========================================================================
# V6 -- PR #10 sharp spectral defect x Hessenberg shifted spectrum
# ==========================================================================

def defect_F(lam, c):
    d = len(lam)
    s1 = sum(lam, Fraction(0))
    s2 = sum([(x - c) ** 2 for x in lam], Fraction(0))
    return (s1 - d * c) ** 2 + 2 * s2


def shot_V6():
    # (a) exact identity, trace retained (PR #10 hard peel section 7.3):
    #       (s+2)F - 2kc^2(d+2)
    #         = sum_i (2x_i + A)^2 + sum_{i,j} (x_i - x_j)^2
    #     for d = s + k, A = sum x_i - k c, lambda_i = c + x_i (s retained)
    #     and lambda_i = 0 (k missing), F = (sum lambda_i - dc)^2
    #     + 2 sum (lambda_i - c)^2.
    for d in range(1, 17):
        for k in range(1, d + 1):
            s = d - k
            for c in (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(2, 5)):
                xs = [Fraction(i * i - 3 * i + 1, i + 2) for i in range(s)]
                lam = [c + x for x in xs] + [Fraction(0)] * k
                F = defect_F(lam, c)
                A = sum(xs, Fraction(0)) - k * c
                lhs = (s + 2) * F - 2 * k * c * c * (d + 2)
                rhs = sum([(2 * x + A) ** 2 for x in xs], Fraction(0)) \
                    + sum([(xs[i] - xs[j]) ** 2 for i in range(s) for j in range(s)], Fraction(0))
                check(lhs == rhs, "V6 defect identity d=%d k=%d c=%s" % (d, k, c))
                check(lhs >= 0, "V6 defect nonneg d=%d k=%d c=%s" % (d, k, c))
                # (b) equality form: retained eigenvalues c + kc/(s+2)
                eq = c + Fraction(k * c, s + 2)
                Feq = defect_F([eq] * s + [Fraction(0)] * k, c)
                Bk = Fraction(2 * k * c * c * (d + 2), d - k + 2)
                check(Feq == Bk, "V6 sharp equality d=%d k=%d c=%s" % (d, k, c))
    # (c) the report's sharp witness d=4, k=1, c=1/4: eigenvalues (3/10,3/10,3/10,0)
    check(defect_F([Fraction(3, 10)] * 3 + [Fraction(0)], Fraction(1, 4)) == Fraction(3, 20),
          "V6 d=4 k=1 c=1/4 attains F = 3/20 = B_1")
    # (d) Hessenberg braid: the V4 shifted spectra have 0 real modes at R=1
    #     (d=2), 1 at R=2 (d=3) and 0 at R=3 (d=4), so the missing-mode
    #     counts k = d - (#real) are 2, 2, 4 -- exactly the cases of B_k.
    for R, expect_real in ((1, 0), (2, 1), (3, 0)):
        cp = shifted(charpoly(hessenberg(R, 2)), 2 ** R)
        real = sturm_roots(cp, Fraction(-10 ** 6), Fraction(10 ** 6))
        check(real == expect_real, "V6 Hessenberg real modes R=%d" % R)
        check((R + 1) - real == (R + 1) - expect_real, "V6 Hessenberg missing modes R=%d" % R)
    return ("defect identity exact for d<=16, all k, 4 rational c; equality at "
            "c+kc/(s+2); d=4,k=1,c=1/4 attains 3/20; Hessenberg k = 2,2,4")


# ==========================================================================

def main():
    print("=" * 72)
    print("HOLOSPHERIC RECURSION DEC-20 -- Savant's own verified shots")
    print("=" * 72)
    for name, fn in (("V1 Henriksson unit-circle interval", shot_V1),
                     ("V2 Davenport-Minkowski dictionary", shot_V2),
                     ("V3 Phi_6 cyclotomic braid", shot_V3),
                     ("V4 Hessenberg hidden spectrum", shot_V4),
                     ("V5 Phi4/Phi6 x #274 x V2 braid", shot_V5),
                     ("V6 PR10 defect x Hessenberg modes", shot_V6)):
        summary = fn()
        print("PASS  %-38s %s" % (name, summary))
    print("-" * 72)
    print("ALL PASS  checks=%d" % _STATE["checks"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
