#!/usr/bin/env python3
"""verify_strong_bsd_cr.py

Exact-arithmetic / fixed-point verifier for the study
"Strong BSD leading coefficient: covolume bridge and explicit-formula obstruction".

Conventions
  * All exact quantities are Python ints / fractions.Fraction.
  * All transcendental quantities (periods, heights, L-values, logarithms) are
    fixed-point integers with W fractional bits (no floating point anywhere).
  * Every test goes through check(); there are no assert statements, so the
    script behaves identically under -O.
  * Output is deterministic; the three modes  -I -B / -I -O -B / -I -B -W error
    must give byte-identical stdout.
"""
import ast
import sys
from fractions import Fraction
from math import gcd, isqrt

CHECKS = [0, 0]


def check(cond, label, detail=""):
    CHECKS[0] += 1
    if cond:
        CHECKS[1] += 1
        print("[PASS] " + label + ((" :: " + detail) if detail else ""))
    else:
        print("[FAIL] " + label + ((" :: " + detail) if detail else ""))
    return bool(cond)


def section(title):
    print("")
    print("=== " + title + " ===")


class FP:
    """Fixed-point context with W fractional bits; all values are Python ints."""
    def __init__(self, W):
        self.W = W
        self.ONE = 1 << W
        self.LN2 = self._ln2()
        self.PI = self._pi()
        self.GAMMA = self._gamma()
        self._zeta = {}

    def fx(self, n, d=1):
        return (n << self.W) // d
    def fr(self, q):
        return (q.numerator << self.W) // q.denominator
    def mul(self, a, b):
        return (a * b) >> self.W
    def div(self, a, b):
        return (a << self.W) // b
    def sqrt(self, a):
        return isqrt(a << self.W)

    def _atanh_inv(self, n):
        # atanh(1/n) = sum 1/((2k+1) n^(2k+1))
        s = 0; t = self.ONE // n; k = 1; n2 = n * n
        while t:
            s += t // k; t //= n2; k += 2
        return s
    def _atan_inv(self, n):
        s = 0; t = self.ONE // n; k = 1; n2 = n * n; sg = 1
        while t:
            s += sg * (t // k); t //= n2; k += 2; sg = -sg
        return s
    def _ln2(self):
        return 2 * self._atanh_inv(3)
    def _pi(self):
        return 16 * self._atan_inv(5) - 4 * self._atan_inv(239)

    def ln(self, a):
        """natural log of fixed-point a > 0"""
        if a <= 0:
            raise ValueError("ln of non-positive")
        W = self.W
        e = a.bit_length() - 1 - W
        m = (a >> e) if e >= 0 else (a << (-e))       # m in [1,2)
        m = self.sqrt(self.sqrt(self.sqrt(m)))         # m^(1/8) in [1, 1.0906)
        y = self.div(m - self.ONE, m + self.ONE)
        y2 = self.mul(y, y)
        s = 0; t = y; k = 1
        while t:
            s += t // k; t = self.mul(t, y2); k += 2
        return 16 * s + e * self.LN2
    def ln_int(self, n):
        return self.ln(n << self.W)
    def ln_frac(self, q):
        return self.ln_int(q.numerator) - self.ln_int(q.denominator)

    def exp(self, x):
        k = (2 * x + self.LN2) // (2 * self.LN2)
        r = x - k * self.LN2
        r >>= 10
        s = self.ONE; t = self.ONE; n = 1
        while t:
            t = self.mul(t, r) // n
            s += t; n += 1
        for _ in range(10):
            s = self.mul(s, s)
        return (s << k) if k >= 0 else (s >> (-k))

    def _gamma(self):
        # Brent-McMillan: gamma = S0/I0 - ln n + O(e^{-4n})
        W = self.W
        n = (W + 40) * 7 // 40 + 1
        Wg = W + 3 * n + 64
        one = 1 << Wg
        a = one; A = one; B = 0; H = 0; k = 1
        while a:
            a = a * n * n // (k * k)
            H += one // k
            A += a
            B += (a * H) >> Wg
            k += 1
        g = ((B << Wg) // A) >> (Wg - W)
        return g - self.ln_int(n)

    def eta(self, s):
        """Dirichlet eta(s) by the Cohen-Villegas-Zagier acceleration (integer s>=1)."""
        W = self.W
        n = (W * 2) // 5 + 12
        d = []
        term = 1; acc = 0
        for i in range(n + 1):
            acc += term
            d.append(acc)
            term = term * 4 * (n + i) * (n - i) // ((2 * i + 1) * (2 * i + 2))
        dn = d[n]
        S = 0
        for k in range(n):
            c = dn - d[k]
            v = (c << W) // ((k + 1) ** s)
            S += v if k % 2 == 0 else -v
        return S // dn
    def zeta(self, s):
        if s not in self._zeta:
            e = self.eta(s)
            # zeta = eta / (1 - 2^(1-s))
            self._zeta[s] = (e << (s - 1)) // ((1 << (s - 1)) - 1)
        return self._zeta[s]
    def zeta3_apery(self):
        # zeta(3) = 5/2 sum (-1)^(k-1) / (k^3 binom(2k,k))
        W = self.W
        s = 0; k = 1; b = 2
        while True:
            t = (self.ONE * 5) // (2 * k ** 3 * b)
            if t == 0:
                break
            s += t if k % 2 == 1 else -t
            k += 1
            b = b * (2 * k) * (2 * k - 1) // (k * k)
        return s

    def agm(self, a, b):
        while abs(a - b) > 4:
            a, b = (a + b) >> 1, isqrt(a * b)
        return (a + b) >> 1

    def dec(self, a, digits=30):
        sg = '-' if a < 0 else ''
        q = (abs(a) * 10 ** digits + (self.ONE >> 1)) >> self.W
        s = str(q).rjust(digits + 1, '0')
        return sg + s[:-digits] + '.' + s[-digits:]

    def G_all(self, x, rmax):
        """G_0..G_rmax at fixed-point x>0, G_r(x)=1/(r-1)! int_1^inf e^{-xt} (log t)^{r-1} dt/t"""
        W = self.W
        out = [self.exp(-x)]
        if rmax == 0:
            return out
        t = -self.ln(x) - self.GAMMA
        e = [0, t]
        for k in range(2, rmax + 1):
            z = self.zeta(k) // k
            e.append(z if k % 2 == 0 else -z)
        p = [self.ONE]
        for m in range(1, rmax + 1):
            acc = 0
            for k in range(1, m + 1):
                acc += k * self.mul(e[k], p[m - k])
            p.append(acc // m)
        sums = [0] * (rmax + 1)
        term = self.ONE; n = 0
        while True:
            n += 1
            term = self.mul(term, x) // n
            if term == 0:
                break
            q = term
            for r in range(1, rmax + 1):
                q = q // n
                if (n - r) % 2 == 0:
                    sums[r] += q
                else:
                    sums[r] -= q
        for r in range(1, rmax + 1):
            out.append(p[r] + sums[r])
        return out


def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\x00\x00'
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i*i::i] = bytearray(len(range(i*i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v

def factor(n):
    n = abs(n); f = []; p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p; e += 1
            f.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        f.append((n, 1))
    return f


def poly_bezout_const(p, q):
    """p, q coprime integer polynomials (coefficient lists, low degree first).
    Returns a positive integer D with u*p + v*q = D for some u, v in Z[x]."""
    def trim(a):
        a = list(a)
        while a and a[-1] == 0:
            a.pop()
        return a
    def sub(a, b):
        n = max(len(a), len(b))
        return trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])
    def mulp(a, b):
        if not a or not b:
            return []
        r = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        return trim(r)
    def divmod_p(a, b):
        a = list(a); qt = [Fraction(0)] * max(1, len(a) - len(b) + 1)
        while len(a) >= len(b) and a:
            c = a[-1] / b[-1]; d = len(a) - len(b)
            qt[d] = c
            for i, y in enumerate(b):
                a[i + d] -= c * y
            a = trim(a)
        return trim(qt), a
    r0 = [Fraction(c) for c in trim(p)]; r1 = [Fraction(c) for c in trim(q)]
    u0, u1 = [Fraction(1)], []
    v0, v1 = [], [Fraction(1)]
    while r1:
        qt, rem = divmod_p(r0, r1)
        r0, r1 = r1, rem
        u0, u1 = u1, sub(u0, mulp(qt, u1))
        v0, v1 = v1, sub(v0, mulp(qt, v1))
    if len(r0) != 1:
        raise ValueError("polynomials not coprime")
    g = r0[0]
    u = [c / g for c in u0]; v = [c / g for c in v0]
    D = 1
    for c in u + v:
        D = D * c.denominator // gcd(D, c.denominator)
    # exact verification of the identity u*p + v*q = 1
    lhs = sub(mulp(u, [Fraction(c) for c in p]), [-c for c in mulp(v, [Fraction(c) for c in q])])
    if lhs != [Fraction(1)]:
        raise ValueError("bezout identity failed")
    return D

def icbrt(n):
    """floor of the cube root of a nonnegative integer"""
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def divisors(n):
    ds = [1]
    for p, e in factor(n):
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return ds


def int_roots(coeffs):
    """all integer roots of an integer polynomial (coefficient list, low degree first)"""
    c = list(coeffs); roots = set()
    while len(c) > 1 and c[0] == 0:
        roots.add(0); c = c[1:]
    if len(c) > 1:
        for d in divisors(abs(c[0])):
            for m in (d, -d):
                v = 0
                for a in reversed(c):
                    v = v*m + a
                if v == 0:
                    roots.add(m)
    return sorted(roots)


class EC:
    def __init__(self, ai):
        a1, a2, a3, a4, a6 = ai
        self.ai = tuple(ai)
        self.a1, self.a2, self.a3, self.a4, self.a6 = a1, a2, a3, a4, a6
        self.b2 = a1*a1 + 4*a2
        self.b4 = 2*a4 + a1*a3
        self.b6 = a3*a3 + 4*a6
        self.b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
        self.c4 = self.b2**2 - 24*self.b4
        self.c6 = -self.b2**3 + 36*self.b2*self.b4 - 216*self.b6
        self.disc = -self.b2**2*self.b8 - 8*self.b4**3 - 27*self.b6**2 + 9*self.b2*self.b4*self.b6
        self._ap = {}

    # ---- exact group law over Q (points are None or (x,y) Fractions) ----
    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        return y*y + self.a1*x*y + self.a3*y == x**3 + self.a2*x*x + self.a4*x + self.a6
    def neg(self, P):
        if P is None:
            return None
        x, y = P
        return (x, -y - self.a1*x - self.a3)
    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if y1 + y2 + self.a1*x2 + self.a3 == 0:
                return None
            lam = (3*x1*x1 + 2*self.a2*x1 + self.a4 - self.a1*y1) / (2*y1 + self.a1*x1 + self.a3)
        else:
            lam = (y2 - y1) / (x2 - x1)
        x3 = lam*lam + self.a1*lam - self.a2 - x1 - x2
        y3 = -(lam + self.a1)*x3 - (y1 - lam*x1) - self.a3
        return (x3, y3)
    def mul(self, n, P):
        if n < 0:
            return self.mul(-n, self.neg(P))
        R = None; Q = P
        while n:
            if n & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            n >>= 1
        return R
    def comb(self, coeffs, pts):
        R = None
        for c, P in zip(coeffs, pts):
            R = self.add(R, self.mul(c, P))
        return R

    # ---- reduction mod p ----
    def ap(self, p):
        """p - (number of affine points mod p); equals a_p for good and for bad p (minimal model)."""
        if p in self._ap:
            return self._ap[p]
        a1, a2, a3, a4, a6 = self.ai
        if p == 2:
            n = 0
            for x in range(2):
                for y in range(2):
                    if (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % 2 == 0:
                        n += 1
            r = 2 - n
        else:
            tb = bytearray(p)
            for x in range(1, (p + 1) // 2):
                tb[x*x % p] = 2
            tb[0] = 1
            b2, b4, b6 = self.b2 % p, (2*self.b4) % p, self.b6 % p
            r = p - sum(map(tb.__getitem__, [(((4*x + b2)*x + b4)*x + b6) % p for x in range(p)]))
        self._ap[p] = r
        return r

    # ---- arithmetic invariants (semistable curves only) ----
    def bad_primes(self):
        return [p for p, e in factor(self.disc)]
    def is_semistable_minimal(self):
        return all(self.c4 % p != 0 for p in self.bad_primes())
    def conductor(self):
        N = 1
        for p in self.bad_primes():
            N *= p
        return N
    def tamagawa(self):
        out = {}
        for p in self.bad_primes():
            n = vp(self.disc, p)
            a = self.ap(p)
            if a == 1:
                out[p] = n
            elif a == -1:
                out[p] = 1 if n % 2 else 2
            else:
                raise ValueError("additive reduction not supported")
        return out
    def root_number(self):
        w = -1
        for p in self.bad_primes():
            w *= -self.ap(p)
        return w
    def torsion_points(self):
        """ALL rational torsion points (exact, rigorous).

        Order-2 points are the rational roots of f = 4x^3+b2x^2+2b4x+b6 (4x integral).
        A torsion point P of order >= 3 has integral x, and x(2P) = phi(x)/f(x) has
        denominator dividing 4, so f(x) | 4*phi(x); with u*phi + v*f = D (u, v in Z[x],
        D a positive integer) this forces f(x) | 4D, a finite search."""
        a1, a2, a3, a4, a6 = self.ai
        b2, b4, b6 = self.b2, self.b4, self.b6
        f = [b6, 2*b4, b2, 4]
        phi = [-self.b8, -2*b6, -b4, 0, 1]
        D = poly_bezout_const(phi, f)
        cands = []
        # order 2: x = m/4 with m an integer root of the monic cubic 16*f(m/4)
        for m in int_roots([16*b6, 8*b4, b2, 1]):
            cands.append(Fraction(m, 4))
        # order >= 3: integral x with f(x) | 4D; |f(x)| >= 3|x|^3 once |x| >= S
        S = abs(b2) + 2*abs(b4) + abs(b6) + 1
        B = S
        if 3*B**3 <= 4*D:
            B = icbrt(4*D // 3) + 1
        D4 = 4*D
        for x in range(-B, B + 1):
            fx = ((4*x + b2)*x + 2*b4)*x + b6
            if fx != 0 and D4 % fx == 0:
                cands.append(Fraction(x))
        pts = []
        for x in cands:
            bb = a1*x + a3
            Dy = bb*bb + 4*(x**3 + a2*x*x + a4*x + a6)
            if Dy < 0:
                continue
            num, den = Dy.numerator, Dy.denominator
            rn, rd = isqrt(num), isqrt(den)
            if rn*rn != num or rd*rd != den:
                continue
            sq = Fraction(rn, rd)
            ys = [(-bb + sq)/2]
            if sq != 0:
                ys.append((-bb - sq)/2)
            for y in ys:
                P = (x, y)
                Q = P
                for k in range(2, 13):
                    Q = self.add(Q, P)
                    if Q is None:
                        pts.append(P)
                        break
                    if Q[0].denominator not in (1, 4):
                        break
        return pts
    def torsion_upper(self, bound=200):
        g = 0
        for p in primes_upto(bound):
            if p == 2 or self.disc % p == 0:
                continue
            g = gcd(g, p + 1 - self.ap(p))
        return g

    # ---- Dirichlet coefficients ----
    def an_list(self, nmax):
        ps = primes_upto(nmax)
        a = [0] * (nmax + 1)
        if nmax >= 1:
            a[1] = 1
        bad = set(self.bad_primes())
        # prime powers
        ppow = {}
        for p in ps:
            ap = self.ap(p)
            vals = [1, ap]
            q = p * p
            while q <= nmax:
                if p in bad:
                    vals.append(ap * vals[-1])
                else:
                    vals.append(ap * vals[-1] - p * vals[-2])
                q *= p
            ppow[p] = vals
        # multiplicative fill via smallest prime factor
        spf = list(range(nmax + 1))
        for p in ps:
            if p * p > nmax:
                break
            for m in range(p*p, nmax + 1, p):
                if spf[m] == m:
                    spf[m] = p
        for n in range(2, nmax + 1):
            p = spf[n]; m = n; e = 0
            while m % p == 0:
                m //= p; e += 1
            a[n] = ppow[p][e] * a[m]
        return a

    # ---- real period ----
    def real_roots(self, F):
        """real roots (fixed-point, descending) of 4x^3 + b2 x^2 + 2 b4 x + b6"""
        b2, b4, b6 = self.b2, self.b4, self.b6
        W = F.W
        def f(xf):  # sign of cubic at fixed-point xf, exact integer evaluation scaled by 2^(3W)
            return 4*xf**3 + b2*xf*xf*(1 << W) + 2*b4*xf*(1 << (2*W)) + b6*(1 << (3*W))
        M = (2 + max(abs(b2), abs(2*b4), abs(b6))) << W
        def bis(lo, hi):
            flo = f(lo)
            while hi - lo > 1:
                mid = (lo + hi) >> 1
                fm = f(mid)
                if (fm > 0) == (flo > 0):
                    lo = mid; flo = fm
                else:
                    hi = mid
            return lo
        if self.disc > 0:
            dsc = b2*b2 - 24*b4            # critical points (-b2 +- sqrt(dsc))/12
            sq = isqrt(dsc << (2*W))
            cm = ((-b2 << W) - sq) // 12
            cp = ((-b2 << W) + sq) // 12
            return [bis(cp, M), bis(cm, cp), bis(-M, cm)]
        return [bis(-M, M)]
    def omega(self, F):
        """BSD real period Omega = (number of real components) * (least positive real period)"""
        r = self.real_roots(F)
        if self.disc > 0:
            e1, e2, e3 = r
            return 2 * F.div(F.PI, F.agm(F.sqrt(e1 - e3), F.sqrt(e1 - e2)))
        e1 = r[0]
        a = 3*e1 + F.fx(self.b2, 4)
        b = F.sqrt(3*F.mul(e1, e1) + F.mul(F.fx(self.b2, 2), e1) + F.fx(self.b4, 2))
        return F.div(2*F.PI, F.agm(2*F.sqrt(b), F.sqrt(2*b + a)))

    # ---- canonical height (points with everywhere nonsingular reduction) ----
    def nonsingular_everywhere(self, P):
        x, y = P
        a1, a2, a3, a4, a6 = self.ai
        for p in self.bad_primes():
            if x.denominator % p == 0:
                continue          # reduces to O, a nonsingular point
            xi = x.numerator * pow(x.denominator, -1, p) % p
            yi = y.numerator * pow(y.denominator, -1, p) % p
            fx = (a1*yi - 3*xi*xi - 2*a2*xi - a4) % p
            fy = (2*yi + a1*xi + a3) % p
            if fx == 0 and fy == 0:
                return False
        return True
    def height_good(self, F, P):
        """canonical height (h(P) ~ h(x(P)) normalisation) of a point with nonsingular reduction at all primes"""
        x = P[0]
        b2, b4, b6, b8 = self.b2, self.b4, self.b6, self.b8
        c2, c4, c6, c8 = b2 - 12, b4 - b2 + 6, b6 - 2*b4 + b2 - 4, b8 - 3*b6 + 3*b4 - b2 + 3
        if abs(x) < Fraction(1, 2):
            beta = 0; t = F.fr(1 / (x + 1))
        else:
            beta = 1; t = F.fr(1 / x)
        lam = -F.ln(abs(t)); mu = 0
        mul = F.mul
        for n in range(F.W // 2 + 4):
            t2 = mul(t, t); t3 = mul(t2, t); t4 = mul(t2, t2)
            if beta:
                w = b6*t4 + 2*b4*t3 + b2*t2 + 4*t
                z = F.ONE - b4*t2 - 2*b6*t3 - b8*t4
                zw = z + w
            else:
                w = c6*t4 + 2*c4*t3 + c2*t2 + 4*t
                z = F.ONE - c4*t2 - 2*c6*t3 - c8*t4
                zw = z - w
            if abs(w) <= 2*abs(z):
                mu += F.ln(abs(z)) >> (2*(n + 1))
                t = F.div(w, z)
            else:
                mu += F.ln(abs(zw)) >> (2*(n + 1))
                t = F.div(w, zw)
                beta ^= 1
        return lam + mu + F.ln_int(x.denominator)
    def height(self, F, P, m=None):
        if m is None:
            m = 1
            for c in self.tamagawa().values():
                m = m * c // gcd(m, c)
        if P is None:
            return 0
        Q = self.mul(m, P)
        if Q is None:
            return 0
        if not self.nonsingular_everywhere(Q):
            raise ValueError("singular reduction")
        return self.height_good(F, Q) // (m*m)
    def pairing_matrix(self, F, pts):
        r = len(pts)
        h = [self.height(F, P) for P in pts]
        H = [[0]*r for _ in range(r)]
        for i in range(r):
            H[i][i] = h[i]
            for j in range(i + 1, r):
                hij = self.height(F, self.add(pts[i], pts[j]))
                H[i][j] = H[j][i] = (hij - h[i] - h[j]) // 2
        return H

    # ---- L-series: Lam_k = sum a_n/n G_k(2 pi n / sqrt N) ----
    def lam(self, F, N, kmax, xmax=100):
        step = F.div(2*F.PI, F.sqrt(F.fx(N)))
        nmax = (xmax << F.W) // step + 1
        a = self.an_list(nmax)
        out = [0] * (kmax + 1)
        for n in range(1, nmax + 1):
            if a[n] == 0:
                continue
            g = F.G_all(n * step, kmax)
            for k in range(kmax + 1):
                out[k] += a[n] * g[k] // n
        return out
    def fe_test(self, F, N, w, A, xmax=100):
        """F(A) = sum a_n/n (exp(-2 pi n A/sqrt N) + w exp(-2 pi n/(A sqrt N))); independent of A"""
        step = F.div(2*F.PI, F.sqrt(F.fx(N)))
        lo = min(A, 1 / A)
        nmax = int(Fraction((xmax << F.W), step) / lo) + 1
        a = self.an_list(nmax)
        s = 0
        fa = F.fr(A); fb = F.fr(1 / A)
        for n in range(1, nmax + 1):
            if a[n] == 0:
                continue
            x = n * step
            s += a[n] * (F.exp(-F.mul(x, fa)) + w * F.exp(-F.mul(x, fb))) // n
        return s

def det(F, M):
    r = len(M)
    if r == 0:
        return F.ONE
    if r == 1:
        return M[0][0]
    if r == 2:
        return F.mul(M[0][0], M[1][1]) - F.mul(M[0][1], M[1][0])
    tot = 0
    for j in range(r):
        minor = [row[:j] + row[j+1:] for row in M[1:]]
        tot += (-1)**j * F.mul(M[0][j], det(F, minor))
    return tot

# ---------- model utilities ----------
def invariants_c4c6(ai):
    a1, a2, a3, a4, a6 = ai
    b2 = a1*a1 + 4*a2; b4 = 2*a4 + a1*a3; b6 = a3*a3 + 4*a6
    return b2*b2 - 24*b4, -b2**3 + 36*b2*b4 - 216*b6

def model_from_c4c6(c4, c6):
    """Connell/Kraus reconstruction: integral model with these c4,c6 or None."""
    b2 = (-c6) % 12
    if b2 > 6:
        b2 -= 12
    if (b2*b2 - c4) % 24:
        return None
    b4 = (b2*b2 - c4) // 24
    if (-b2**3 + 36*b2*b4 - c6) % 216:
        return None
    b6 = (-b2**3 + 36*b2*b4 - c6) // 216
    a1 = b2 % 2; a3 = b6 % 2
    if (b2 - a1) % 4 or (b4 - a1*a3) % 2 or (b6 - a3) % 4:
        return None
    ai = [a1, (b2 - a1)//4, a3, (b4 - a1*a3)//2, (b6 - a3)//4]
    if invariants_c4c6(ai) != (c4, c6):
        return None
    return ai

def minimal_model(c4, c6):
    """c4,c6 rationals of some Weierstrass model; returns integral model of minimal discriminant found
    by exact u-scalings (globally minimal whenever the result is certified semistable-minimal)."""
    c4 = Fraction(c4); c6 = Fraction(c6)
    # scale up to integers: (c4,c6) -> (u^4 c4, u^6 c6)
    u = 1
    for q in (c4, c6):
        for p, e in factor(q.denominator):
            while (c4 * (u*p)**4).denominator % p == 0 or (c6 * (u*p)**6).denominator % p == 0 or vp(u, p) == 0:
                u *= p
                if (c4 * u**4).denominator % p and (c6 * u**6).denominator % p:
                    break
    C4 = c4 * u**4; C6 = c6 * u**6
    while C4.denominator != 1 or C6.denominator != 1:
        d = C4.denominator * C6.denominator
        C4 *= d**4; C6 *= d**6
    C4 = int(C4); C6 = int(C6)
    # make sure an integral model exists at this scale (scale by 6 if needed), then reduce
    while model_from_c4c6(C4, C6) is None:
        C4 *= 6**4; C6 *= 6**6
    changed = True
    while changed:
        changed = False
        D1728 = C4**3 - C6**2
        for p, e in factor(gcd(abs(C4), abs(C6)) if C4 and C6 else max(abs(C4), abs(C6))):
            if C4 % p**4 == 0 and C6 % p**6 == 0 and D1728 % p**12 == 0:
                m = model_from_c4c6(C4 // p**4, C6 // p**6)
                if m is not None:
                    C4 //= p**4; C6 //= p**6; changed = True
                    break
    return model_from_c4c6(C4, C6)

def velu(E, kernel_pts):
    """Velu quotient by the finite rational subgroup {O} u kernel_pts; returns minimal integral model."""
    a1, a2, a3, a4, a6 = E.ai
    seen = []; v = Fraction(0); w = Fraction(0)
    for Q in kernel_pts:
        if Q in seen:
            continue
        nQ = E.neg(Q); seen.append(Q); seen.append(nQ)
        x, y = Q
        gx = 3*x*x + 2*a2*x + a4 - a1*y
        gy = -2*y - a1*x - a3
        vq = gx if nQ == Q else 2*gx - a1*gy
        v += vq; w += gy*gy + x*vq
    raw = [Fraction(a1), Fraction(a2), Fraction(a3), a4 - 5*v, a6 - (a1*a1 + 4*a2)*v - 7*w]
    c4, c6 = invariants_c4c6(raw)
    return minimal_model(c4, c6), raw

def subgroup(E, gens):
    """finite subgroup generated by torsion points gens (nonzero elements)"""
    S = [None]
    grew = True
    while grew:
        grew = False
        for P in list(S):
            for g in gens:
                Q = E.add(P, g)
                if Q not in S:
                    S.append(Q); grew = True
    return [P for P in S if P is not None]


# =====================================================================
#                       auxiliary exact machinery
# =====================================================================
class LCG:
    def __init__(self, seed):
        self.x = seed
    def nxt(self):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return self.x >> 33
    def rng(self, lo, hi):
        return lo + self.nxt() % (hi - lo + 1)


def fdet(M):
    """exact determinant (Fractions / ints) by cofactor expansion"""
    r = len(M)
    if r == 0:
        return 1
    if r == 1:
        return M[0][0]
    tot = 0
    for j in range(r):
        minor = [row[:j] + row[j+1:] for row in M[1:]]
        tot += (-1)**j * M[0][j] * fdet(minor)
    return tot


def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def red_point(P, q):
    """reduction mod q of a rational point (None = point at infinity)"""
    if P is None:
        return None
    x, y = P
    if x.denominator % q == 0:
        return None
    return (x.numerator * pow(x.denominator, -1, q) % q, y.numerator * pow(y.denominator, -1, q) % q)


def add_mod(E, P, Q, q):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, a6 = E.ai
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2 + a1*x2 + a3) % q == 0:
            return None
        lam = (3*x1*x1 + 2*a2*x1 + a4 - a1*y1) * pow(2*y1 + a1*x1 + a3, -1, q) % q
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, q) % q
    x3 = (lam*lam + a1*lam - a2 - x1 - x2) % q
    y3 = (-(lam + a1)*x3 - (y1 - lam*x1) - a3) % q
    return (x3, y3)


def mul_mod(E, n, P, q):
    R = None; Q = P
    while n:
        if n & 1:
            R = add_mod(E, R, Q, q)
        Q = add_mod(E, Q, Q, q)
        n >>= 1
    return R


def points_mod(E, q):
    """all points of E(F_q) for an odd prime q of good reduction (None = point at infinity)"""
    a1, a2, a3, a4, a6 = E.ai
    roots = {}
    for y in range(q):
        roots.setdefault(y*y % q, []).append(y)
    inv2 = pow(2, -1, q)
    pts = [None]
    for x in range(q):
        bb = (a1*x + a3) % q
        D = (bb*bb + 4*(x**3 + a2*x*x + a4*x + a6)) % q
        for s in roots.get(D, []):
            pts.append((x, (s - bb) * inv2 % q))
    return pts


def saturated_at(E, pts, tors, ell, qmax=4000):
    """True if no combination sum c_i P_i + T (c != 0 mod ell, T torsion) lies in ell*E(Q).
    Witness for each combination: a good prime q such that its reduction is not in
    ell*E(F_q), decided by exact enumeration of E(F_q). Primes are added until every
    combination has a witness (or qmax is reached, in which case the answer is False)."""
    r = len(pts)
    tlist = list(range(len(tors) + 1)) if (len(tors) + 1) % ell == 0 else [0]
    cvec = [[]]
    for _ in range(r):
        cvec = [c + [k] for c in cvec for k in range(ell)]
    todo = [(c, ti) for c in cvec if any(c) for ti in tlist]
    for q in primes_upto(qmax):
        if not todo:
            break
        if q == 2 or E.disc % q == 0:
            continue
        n = q + 1 - E.ap(q)
        if n % ell or any(P[0].denominator % q == 0 for P in pts + tors):
            continue
        grp = points_mod(E, q)
        if len(grp) != n:
            raise ValueError("point count mismatch")
        img = set()
        for Q in grp:
            R = mul_mod(E, ell, Q, q)
            img.add((-1, -1) if R is None else R)
        rp = [red_point(P, q) for P in pts]
        rt = [red_point(T, q) for T in tors]
        left = []
        for c, ti in todo:
            S = None
            for k, P in zip(c, rp):
                S = add_mod(E, S, mul_mod(E, k, P, q), q)
            if ti:
                S = add_mod(E, S, rt[ti - 1], q)
            if ((-1, -1) if S is None else S) in img:
                left.append((c, ti))
        todo = left
    return not todo


def velu_x(E, kernel_pts, raw, P):
    """image of P under the Velu isogeny with kernel {O} u kernel_pts, on the raw Velu model
    (x by Velu's formula, y from the curve equation; the sign of y is immaterial here)."""
    if P is None or P in kernel_pts:
        return None
    a1, a2, a3, a4, a6 = E.ai
    x, y = P
    X = x
    seen = []
    for Q in kernel_pts:
        if Q in seen:
            continue
        nQ = E.neg(Q); seen.append(Q); seen.append(nQ)
        xq, yq = Q
        gx = 3*xq*xq + 2*a2*xq + a4 - a1*yq
        gy = -2*yq - a1*xq - a3
        tq = gx if nQ == Q else 2*gx - a1*gy
        X += tq / (x - xq) + gy*gy / (x - xq)**2
    A1, A2, A3, A4, A6 = raw
    bb = A1*X + A3
    D = bb*bb + 4*(X**3 + A2*X*X + A4*X + A6)
    num, den = D.numerator, D.denominator
    rn, rd = isqrt(num), isqrt(den)
    if D < 0 or rn*rn != num or rd*rd != den:
        raise ValueError("Velu image not on curve")
    return (X, (-bb + Fraction(rn, rd)) / 2)


def model_iso(raw, mini, P):
    """transport a point from the model raw to the Q-isomorphic integral model mini"""
    if P is None:
        return None
    c4r, c6r = invariants_c4c6(raw); c4m, c6m = invariants_c4c6(mini)
    if c4r == 0 or c6r == 0:
        raise ValueError("j = 0 or 1728 not handled")
    u2 = (Fraction(c6r) / c6m) / (Fraction(c4r) / c4m)
    rn, rd = isqrt(u2.numerator), isqrt(u2.denominator)
    if u2 <= 0 or rn*rn != u2.numerator or rd*rd != u2.denominator:
        raise ValueError("models are not isomorphic over Q")
    a1, a2, a3, a4, a6 = raw
    b1, b2_, b3, b4_, b6_ = mini
    for u in (Fraction(rn, rd), -Fraction(rn, rd)):
        s = (u*b1 - a1) / 2
        r = (u*u*b2_ - a2 + s*a1 + s*s) / 3
        t = (u**3*b3 - a3 - r*a1) / 2
        x, y = P
        Q = ((x - r) / (u*u), (y - s*(x - r) - t) / u**3)
        if EC(mini).on_curve(Q):
            return Q
    raise ValueError("isomorphism failed")


def express(E, target, basis, tors, B=4):
    """find integers m (|m_j| <= B) and torsion T with target = +-(sum m_j basis_j + T)"""
    r = len(basis)
    vecs = [[]]
    for _ in range(r):
        vecs = [v + [k] for v in vecs for k in range(-B, B + 1)]
    vecs.sort(key=lambda v: (sum(abs(k) for k in v), v))
    for v in vecs:
        S = E.comb(v, basis)
        for T in [None] + tors:
            Q = E.add(S, T)
            if Q == target or Q == E.neg(target):
                return v
    return None


def nearest_fraction(F, a, b, maxden=4096):
    """best rational approximation p/q (q <= maxden) of the fixed-point ratio a/b, and the error"""
    q = Fraction(a, b).limit_denominator(maxden)
    err = abs(a * q.denominator - b * q.numerator)       # |a/b - q| * b * den
    return q, err


def is_square_fraction(q):
    if q <= 0:
        return False
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return a*a == q.numerator and b*b == q.denominator


# =====================================================================
#                              sections
# =====================================================================
def sec_audit():
    section("S0  source self-audit")
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    n_float = 0; n_assert = 0; n_floatcall = 0; bad_import = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            n_float += 1
        if isinstance(node, ast.Assert):
            n_assert += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            n_floatcall += 1
        if isinstance(node, ast.ImportFrom):
            for al in node.names:
                if (node.module, al.name) not in (("fractions", "Fraction"), ("math", "gcd"), ("math", "isqrt")):
                    bad_import.append(str(node.module) + "." + al.name)
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name not in ("ast", "sys"):
                    bad_import.append(al.name)
    check(n_float == 0, "no float/complex literals", "count=%d" % n_float)
    check(n_floatcall == 0, "no float()/complex() calls", "count=%d" % n_floatcall)
    check(n_assert == 0, "no assert statements", "count=%d" % n_assert)
    check(not bad_import, "imports limited to ast, sys, fractions.Fraction, math.gcd, math.isqrt", ",".join(bad_import))


def sec_constants(F):
    section("S1  fixed-point constants (W=%d bits)" % F.W)
    tol = 1 << (F.W - 220)
    z2 = F.mul(F.PI, F.PI) // 6
    z4 = F.mul(F.mul(F.PI, F.PI), F.mul(F.PI, F.PI)) // 90
    check(abs(F.zeta(2) - z2) < tol, "zeta(2) [accelerated eta series] = pi^2/6", F.dec(z2, 40))
    check(abs(F.zeta(4) - z4) < tol, "zeta(4) [accelerated eta series] = pi^4/90", F.dec(z4, 40))
    check(abs(F.zeta(3) - F.zeta3_apery()) < tol, "zeta(3): accelerated eta series = Apery series", F.dec(F.zeta(3), 40))
    check(abs(F.exp(F.ln(F.fx(7, 3))) - F.fx(7, 3)) < tol, "exp(ln(7/3)) = 7/3")
    check(abs(F.exp(F.LN2) - 2*F.ONE) < tol, "exp(ln 2) = 2")
    print("       gamma = " + F.dec(F.GAMMA, 40))
    print("       zeta(5) = " + F.dec(F.zeta(5), 40))
    # G_1 = E_1 satisfies the two-point relation  E_1(x) - E_1(2x) = int_x^{2x} e^-t dt/t, checked by Simpson-free
    # exact series identity: G_r'(x) = -G_{r-1}(x)/x  =>  finite-difference consistency of the family
    x = F.fx(3, 2); h = F.ONE >> 40
    g_lo = F.G_all(x - h, 3); g_hi = F.G_all(x + h, 3); g_mid = F.G_all(x, 3)
    ok = True
    for r in range(1, 4):
        lhs = F.div(g_hi[r] - g_lo[r], 2*h)            # ~ G_r'(x)
        rhs = -F.div(g_mid[r - 1], x)
        ok = ok and abs(lhs - rhs) < (F.ONE >> 70)
    check(ok, "G_r'(x) = -G_{r-1}(x)/x for r=1,2,3 (central difference, h=2^-40)")


def sec_algebra():
    section("S2  exact finite models of the algebraic lemmas (mirrors the Lean modules)")
    g = LCG(20261220)
    ok = True; n = 0
    for r in (2, 3):
        for _ in range(300):
            M = [[g.rng(-5, 5) for _ in range(r)] for _ in range(r)]
            G = [[Fraction(0)]*r for _ in range(r)]
            for i in range(r):
                for j in range(i, r):
                    G[i][j] = G[j][i] = Fraction(g.rng(-9, 9), g.rng(1, 7))
            lhs = fdet(matmul(matmul(transpose(M), G), M))
            ok = ok and lhs == fdet(M)**2 * fdet(G)
            d = g.rng(2, 7)
            ok = ok and fdet([[d*v for v in row] for row in G]) == d**r * fdet(G)
            n += 2
    check(ok, "Gram covolume law det(M^T G M) = det(M)^2 det(G) and det(dG) = d^r det(G), r=2,3", "%d exact instances" % n)
    # index of M Z^r in Z^r equals |det M| (count integer points of the half-open fundamental cell)
    ok = True; n = 0
    for r in (2, 3):
        for _ in range(60):
            M = [[g.rng(-3, 3) for _ in range(r)] for _ in range(r)]
            dM = fdet(M)
            if dM == 0:
                continue
            adj = [[(-1)**(i + j) * fdet([row[:i] + row[i+1:] for k, row in enumerate(M) if k != j]) for j in range(r)] for i in range(r)]
            lo = [sum(min(0, M[i][j]) for j in range(r)) for i in range(r)]
            hi = [sum(max(0, M[i][j]) for j in range(r)) for i in range(r)]
            cnt = 0
            vs = [[]]
            for i in range(r):
                vs = [v + [k] for v in vs for k in range(lo[i], hi[i] + 1)]
            for v in vs:
                w = [sum(adj[i][j]*v[j] for j in range(r)) for i in range(r)]     # = det * M^-1 v
                if dM < 0:
                    w = [-c for c in w]
                if all(0 <= c < abs(dM) for c in w):
                    cnt += 1
            ok = ok and cnt == abs(dM)
            n += 1
    check(ok, "lattice index [Z^r : M Z^r] = |det M| by exhaustive coset count, r=2,3", "%d matrices" % n)
    # Cassels bookkeeping: Selmer-ratio identity => invariance of the BSD quotient
    ok = True
    for _ in range(500):
        c, c2, k, k2, s, s2 = [Fraction(g.rng(1, 40), g.rng(1, 9)) for _ in range(6)]
        S = c*s; S2 = c2*s2                      # |Sel^phi| = |coker phi_Q| |Sha[phi]|
        Pi = (S / S2) * (k2 / k)                 # Cassels: |Sel^phi|/|Sel^phi'| = (|ker|/|ker'|) * prod_v z(phi_v)
        z, z2 = c / k, c2 / k2                   # z(phi_Q), z(phi'_Q)
        ok = ok and Pi * (z2 / z) * (s2 / s) == 1
    check(ok, "Cassels bookkeeping: Pi * (z'/z) * (|Sha'|/|Sha|) = 1 whenever the Selmer-ratio identity holds", "500 rational instances")
    # finite-degree leading-term extraction (function-field model): Newton identities
    ok = True
    for _ in range(300):
        a, b, c = g.rng(-9, 9), g.rng(-9, 9), g.rng(-9, 9)
        p1, p2 = a + b, a*a + b*b
        ok = ok and 2*(1 - a)*(1 - b) == 2 - 2*p1 + p1*p1 - p2
        q1, q2, q3 = a + b + c, a*a + b*b + c*c, a**3 + b**3 + c**3
        ok = ok and 6*(1 - a)*(1 - b)*(1 - c) == 6 - 6*q1 + 3*(q1*q1 - q2) - (q1**3 - 3*q1*q2 + 2*q3)
    check(ok, "finite degree: prod(1-a_i) is a polynomial in the power sums (degrees 2,3)", "300 instances each")
    # log-derivative jets are blind to the leading coefficient; Riesz residue polynomial
    ok = True
    for _ in range(300):
        c0 = Fraction(g.rng(1, 30), g.rng(1, 9)); c1 = Fraction(g.rng(-30, 30), g.rng(1, 9)); c2 = Fraction(g.rng(-30, 30), g.rng(1, 9))
        kap = Fraction(g.rng(1, 30), g.rng(1, 9))
        j1 = (c1/c0, 2*c2/c0 - (c1/c0)**2)
        j2 = (kap*c1/(kap*c0), 2*kap*c2/(kap*c0) - (kap*c1/(kap*c0))**2)
        ok = ok and j1 == j2
        r = g.rng(0, 5); T = Fraction(g.rng(1, 50), g.rng(1, 5)); al, el = j1
        # [z^1] (r/z + al + el z)(1 + T z + T^2 z^2/2)
        lau = {-1: Fraction(r), 0: al, 1: el}; ex = {0: Fraction(1), 1: T, 2: T*T/2}
        coef = sum(lau[i]*ex[1 - i] for i in lau if (1 - i) in ex)
        ok = ok and coef == Fraction(r, 2)*T*T + al*T + el
    check(ok, "explicit-formula jets (r, c1/c0, 2c2/c0-(c1/c0)^2) are invariant under c -> kappa*c; residue = r T^2/2 + a T + l", "300 instances")
    # normalised (orthonormalised) Gram data is blind to the covolume
    ok = True
    for _ in range(300):
        a, c = Fraction(g.rng(1, 30)), Fraction(g.rng(1, 30)); b = Fraction(g.rng(-20, 20))
        k1, k2 = g.rng(1, 9), g.rng(1, 9)
        cor = b*b/(a*c)
        cor2 = (k1*k2*b)**2 / ((k1*k1*a)*(k2*k2*c))
        ok = ok and cor == cor2 and (k1*k1*a)*(k2*k2*c) - (k1*k2*b)**2 == (k1*k2)**2 * (a*c - b*b)
    check(ok, "normalised Gram correlation b^2/(ac) is invariant under P_i -> k_i P_i while det scales by (k1 k2)^2", "300 instances")


def sec_function_field():
    section("S3  function-field model: constant curve E0 x K over K = F_p(E0), exact leading term = Gram determinant")
    tot = 0; ok_w = True; ok_l = True; forced = 0; sq = True
    for p in (5, 7, 11, 13):
        # non-residue for F_{p^2} = F_p[w]/(w^2 - g)
        qr = set((x*x) % p for x in range(1, p))
        gnr = [x for x in range(2, p) if x not in qr][0]
        def mul2(u, v):
            return ((u[0]*v[0] + gnr*u[1]*v[1]) % p, (u[0]*v[1] + u[1]*v[0]) % p)
        elems = [(a, b) for a in range(p) for b in range(p)]
        sqcount = {}
        for e in elems:
            s2 = mul2(e, e)
            sqcount[s2] = sqcount.get(s2, 0) + 1
        for a4 in range(p):
            for a6 in range(p):
                if (4*a4**3 + 27*a6*a6) % p == 0:
                    continue
                N1 = 1 + sum(1 + (1 if (x**3 + a4*x + a6) % p in qr else (0 if (x**3 + a4*x + a6) % p == 0 else -1)) for x in range(p))
                N2 = 1
                for x in elems:
                    x3 = mul2(mul2(x, x), x)
                    rhs = ((x3[0] + a4*x[0] + a6) % p, (x3[1] + a4*x[1]) % p)
                    N2 += sqcount.get(rhs, 0)
                a = p + 1 - N1
                ok_w = ok_w and N2 == (p + 1)**2 - a*a and a*a < 4*p
                # analytic side from point counts only: alpha^2 + alphabar^2 = p^2 + 1 - N2
                lead = Fraction(2*p*p - p*(p*p + 1 - N2), p*p)          # (1 - alpha^2/p)(1 - alphabar^2/p)
                Lstar = lead * p / Fraction(N1*N1)                     # L*(1)/(log p)^2
                # arithmetic side: Gram of <f,g> = deg(f+g)-deg f-deg g on Z[pi] = Z*1 + Z*(-pi); deg(1-pi) = N1
                gram = [[2, N1 - 1 - p], [N1 - 1 - p, 2*p]]
                reg = fdet(gram)
                ok_l = ok_l and Lstar == Fraction(reg, N1*N1) and reg == 4*p - a*a and reg > 0
                # conductor f of Z[pi]: a^2 - 4p = f^2 * D_K ; |Sha| = [End : Z[pi]]^2 divides f^2
                D = a*a - 4*p
                f = 1; m = -D; d = 2
                while d*d <= m:
                    while m % (d*d) == 0:
                        m //= d*d; f *= d
                    d += 1
                if (-m) % 4 not in (0, 1):       # D/f^2 must be a discriminant; adjust the 2-part
                    f //= 2
                if f == 1:
                    forced += 1
                tot += 1
    check(ok_w, "Weil relation #E0(F_{p^2}) = (p+1)^2 - a^2 and Hasse bound, by brute-force counts", "%d curves over F_5,F_7,F_11,F_13" % tot)
    check(ok_l, "L*(E0/K,1)/(log p)^2 [from N1,N2] = det Gram(Z[pi]) / #E0(F_p)^2 = (4p-a^2)/N1^2", "%d curves, exact rationals" % tot)
    print("       curves with Z[pi] maximal (then End = Z[pi], Reg = (4p-a^2)(log p)^2 and the formula forces |Sha| = 1): %d of %d" % (forced, tot))


def prod(vals):
    out = 1
    for v in vals:
        out *= v
    return out


def analyse(F, name, ai, r, gens, lam_shared=None, xmax=100, quiet=False):
    """all BSD data of a semistable curve given by a minimal model; returns a dict"""
    E = EC(ai)
    d = {"name": name, "E": E, "ai": list(ai), "r": r, "gens": gens}
    ss = E.is_semistable_minimal()
    N = E.conductor(); w = E.root_number()
    tors = E.torsion_points(); t = len(tors) + 1
    tam = E.tamagawa(); C = prod(tam.values())
    d.update(N=N, w=w, tors=tors, t=t, tam=tam, C=C)
    check(ss and all(E.on_curve(P) for P in gens) and all(E.on_curve(P) for P in tors),
          name + ": model semistable and minimal at every bad prime; listed points lie on the curve",
          "a=%s disc=%s N=%d w=%+d" % (list(ai), "*".join("%d^%d" % pe for pe in factor(E.disc)), N, w))
    check(E.torsion_upper() % t == 0 and w == (-1)**r,
          name + ": torsion determined exactly; root number matches rank parity",
          "|tors|=%d (divides gcd #E(F_p)=%d), c_p=%s" % (t, E.torsion_upper(), ",".join("%d:%d" % kv for kv in sorted(tam.items()))))
    Om = E.omega(F)
    H = E.pairing_matrix(F, gens)
    Reg = det(F, H)
    d.update(Om=Om, H=H, Reg=Reg)
    if lam_shared is None:
        lam = E.lam(F, N, r + 2, xmax)
        fa = E.fe_test(F, N, w, Fraction(1), 80); fb = E.fe_test(F, N, w, Fraction(5, 4), 80)
        check(abs(fa - fb) < (F.ONE >> 100), name + ": functional-equation test F(1) = F(5/4) (validates N, w, a_n)", "|diff| < 2^-100")
    else:
        lam = lam_shared
    d["lam"] = lam
    low = [lam[k] for k in range(r) if (k - r) % 2 == 0]
    if low:
        check(all(abs(v) < (F.ONE >> 110) for v in low), name + ": lower central derivatives vanish numerically",
              "|L^(k)(1)/k!| < 2^-110 for k<%d, k=%d mod 2" % (r, r % 2))
    cr = 2 * lam[r]
    d["cr"] = cr
    d["Z2"] = F.div(2 * lam[r + 2], lam[r])
    sha = F.div(cr * t * t, F.mul(Om, Reg) * C)
    s = (sha + (F.ONE >> 1)) >> F.W
    d.update(sha_fx=sha, sha=s)
    check(abs(sha - (s << F.W)) < (F.ONE >> 100) and s >= 1 and isqrt(s)**2 == s,
          name + ": analytic |Sha| = c_r |tors|^2/(Omega Reg prod c_p) is a perfect-square integer to 30 digits",
          "Sha_an=" + F.dec(sha, 30))
    if not quiet:
        print("       Omega      = " + F.dec(Om, 30))
        print("       Reg        = " + F.dec(Reg, 30))
        print("       L^(%d)(1)/%d! = %s" % (r, r, F.dec(cr, 30)))
    return d


def sec_rank_curves(F):
    section("S4  rank 1, 2, 3 curves of minimal conductor: unnormalised lattice data vs leading coefficient")
    fr = Fraction
    out = {}
    specs = [("37a1", [0, 0, 1, -1, 0], 1, [(fr(0), fr(0))]),
             ("389a1", [0, 1, 1, -2, 0], 2, [(fr(-1), fr(1)), (fr(0), fr(0))]),
             ("5077a1", [0, 0, 1, -7, 6], 3, [(fr(-2), fr(3)), (fr(-1), fr(3)), (fr(0), fr(2))])]
    tol = F.ONE >> (F.W - 60)
    for name, ai, r, gens in specs:
        d = analyse(F, name, ai, r, gens)
        out[name] = d
        E = d["E"]; H = d["H"]
        # exact lattice structure
        sat = [ell for ell in (2, 3, 5, 7, 11, 13) if saturated_at(E, gens, d["tors"], ell)]
        check(sat == [2, 3, 5, 7, 11, 13], name + ": listed points are saturated at 2,3,5,7,11,13 (exact reduction witnesses)",
              "index of <P_i> in E(Q) is prime to 30030")
        # quadraticity and parallelogram law, each height evaluated independently
        P = gens[0]
        h1 = E.height(F, P)
        ok = abs(E.height(F, E.mul(2, P)) - 4*h1) < tol and abs(E.height(F, E.mul(3, P)) - 9*h1) < tol
        if r >= 2:
            Q = gens[1]
            lhs = E.height(F, E.add(P, Q)) + E.height(F, E.add(P, E.neg(Q)))
            ok = ok and abs(lhs - 2*h1 - 2*E.height(F, Q)) < tol
        check(ok, name + ": canonical height is a quadratic form (h(2P)=4h(P), h(3P)=9h(P), parallelogram law)", "tolerance 2^-%d" % (F.W - 60))
        # sublattice (index) law: Gram of M-transformed points computed from scratch
        if r == 1:
            mats = [[[2]], [[3]]]
        elif r == 2:
            mats = [[[2, 1], [1, 3]], [[1, 2], [3, 4]]]
        else:
            mats = [[[1, 1, 0], [0, 1, 1], [1, 0, 2]], [[2, 0, 1], [1, 1, 0], [0, 1, 1]]]
        ok = True; dets = []
        for M in mats:
            newpts = [E.comb(row, gens) for row in M]
            H2 = E.pairing_matrix(F, newpts)
            dM = fdet(M); dets.append(dM)
            ok = ok and abs(det(F, H2) - dM*dM*d["Reg"]) < tol * 64
            MH = [[sum(M[i][k]*H[k][l]*M[j][l] for k in range(r) for l in range(r)) for j in range(r)] for i in range(r)]
            ok = ok and all(abs(MH[i][j] - H2[i][j]) < tol * 64 for i in range(r) for j in range(r))
        check(ok, name + ": sublattice law Gram(MP) = M Gram(P) M^T and covolume = index^2 * Reg (heights recomputed)",
              "indices |det M| = " + ",".join(str(abs(x)) for x in dets))
        check(abs(d["sha_fx"] - F.ONE) < (F.ONE >> 100),
              name + ": L^(%d)(1)/%d! = Omega * Reg * prod c_p / |tors|^2 to 30 digits (strong BSD with |Sha|=1)" % (r, r),
              "ratio=" + F.dec(d["sha_fx"], 30))
    return out


def sec_isogeny(F):
    section("S5  isogeny classes: the full quotient is invariant, the individual factors jump")
    fr = Fraction
    results = {}
    plist = primes_upto(1500)
    specs = [("11a", 0, [0, -1, 1, 0, 0], "chain", {}),
             ("37b", 0, [0, 1, 1, -3, 1], "chain", {}),
             ("681b", 0, [1, 1, 0, -1154, -15345], "star", {}),
             ("N777", 0, [1, 1, 0, -21, 0], "star", {}),
             ("65a", 1, [1, 0, 0, -1, 0], "star", {(1, 0, 0, -1, 0): [(fr(1), fr(0))], (1, 0, 0, 4, 1): [(fr(1), fr(2))]}),
             ("N2454", 2, [1, 1, 0, -6, 0], "star", {(1, 1, 0, -6, 0): [(fr(-3), fr(3)), (fr(-2), fr(4))],
                                                    (1, 1, 0, 24, 30): [(fr(-1), fr(3)), (fr(1), fr(7))]})]
    tol = F.ONE >> (F.W - 60)
    for cname, r, start, kind, gens in specs:
        print("--- class %s (rank %d) ---" % (cname, r))
        E0 = EC(start)
        t0 = E0.torsion_points()
        edges = []          # (source ai, kernel points, raw model, target ai)
        curves = [list(start)]
        if kind == "chain":
            cur = E0
            while True:
                tp = cur.torsion_points()
                if not tp:
                    break
                mini, raw = velu(cur, tp)
                edges.append((cur.ai, tp, raw, tuple(mini)))
                if list(mini) in curves:
                    break
                curves.append(list(mini)); cur = EC(mini)
        else:
            for T in t0:
                if E0.add(T, T) is None:
                    mini, raw = velu(E0, [T])
                    edges.append((E0.ai, [T], raw, tuple(mini)))
                    if list(mini) not in curves:
                        curves.append(list(mini))
        ok = all(EC(c).conductor() == E0.conductor() and EC(c).is_semistable_minimal() for c in curves)
        ok = ok and all(EC(c).ap(p) == E0.ap(p) for c in curves for p in plist)
        check(ok, cname + ": %d curves linked by exact Velu isogenies; a_p identical for every prime p <= 1500" % len(curves),
              " | ".join(str(c) for c in curves))
        data = []
        lam = None
        for i, c in enumerate(curves):
            d = analyse(F, "%s[%d]" % (cname, i), c, r, gens.get(tuple(c), []), lam_shared=lam, quiet=True)
            lam = d["lam"]
            data.append(d)
            print("       %s  Omega=%s  Reg=%s  prod c_p=%d  |tors|=%d  |Sha|_an=%d" %
                  (str(c).ljust(26), F.dec(d["Om"], 18), F.dec(d["Reg"], 18), d["C"], d["t"], d["sha"]))
        results[cname] = data
        base = data[0]
        q0 = F.div(F.mul(base["Om"], base["Reg"]) * base["C"] * base["sha"], F.fx(base["t"]**2))
        ok_q = True; ok_rat = True; jump = False; ok_sq = True; rats = []
        for d in data[1:]:
            q = F.div(F.mul(d["Om"], d["Reg"]) * d["C"] * d["sha"], F.fx(d["t"]**2))
            ok_q = ok_q and abs(q - q0) < tol
            rho, err = nearest_fraction(F, d["Om"], base["Om"])
            ok_rat = ok_rat and err < (base["Om"] >> (F.W - 80))
            reg_rat, err2 = nearest_fraction(F, d["Reg"], base["Reg"])
            ok_rat = ok_rat and err2 < (base["Reg"] >> (F.W - 80))
            # exact rational form of the invariance:  rho * regrat * (Sha C / t^2)' = (Sha C / t^2)
            lhs = rho * reg_rat * fr(d["sha"] * d["C"], d["t"]**2)
            ok_q = ok_q and lhs == fr(base["sha"] * base["C"], base["t"]**2)
            # Cassels-Tate: with the regulators divided out, the arithmetic quotients differ by a rational square
            ok_sq = ok_sq and is_square_fraction(rho * reg_rat * fr(d["C"], d["t"]**2) / fr(base["C"], base["t"]**2))
            jump = jump or rho != 1 or d["C"] != base["C"] or d["t"] != base["t"] or reg_rat != 1 or d["sha"] != base["sha"]
            rats.append("Om'/Om=%s Reg'/Reg=%s Sha'/Sha=%s" % (rho, reg_rat, fr(d["sha"], base["sha"])))
        check(ok_rat and ok_q, cname + ": period and regulator ratios are rational; Omega*Reg*|Sha|*prod c_p/|tors|^2 is constant on the class (exact rational identity)",
              "; ".join(rats))
        check(ok_sq and jump, cname + ": individual factors jump, and Omega*Reg*prod c_p/|tors|^2 changes only by rational squares (= |Sha|/|Sha'|)")
        if r > 0:
            # exact Mordell-Weil index of the isogeny from Velu's x-map
            src, K, raw, tgt = edges[0]
            dA = data[0]; dB = [d for d in data if tuple(d["ai"]) == tgt][0]
            EA, EB = dA["E"], dB["E"]
            deg = len(subgroup(EA, K)) + 1
            imgs = [model_iso(raw, list(tgt), velu_x(EA, K, raw, P)) for P in dA["gens"]]
            M = [express(EB, Q, dB["gens"], dB["tors"]) for Q in imgs]
            okm = all(m is not None for m in M)
            idx = abs(fdet(M)) if okm else 0
            check(okm and idx > 0 and abs(dB["Reg"] * idx * idx - deg**r * dA["Reg"]) < tol * 64,
                  cname + ": exact Mordell-Weil index of the degree-%d isogeny and regulator law Reg' * index^2 = %d^%d * Reg" % (deg, deg, r),
                  "phi(P_i) = sum M_ij P'_j + torsion with M=%s, index=%d" % (M, idx))
            # dual isogeny
            KB = [T for T in dB["tors"] if EB.add(T, T) is None]
            found = False
            for T in KB:
                mini2, raw2 = velu(EB, [T])
                if tuple(mini2) == tuple(dA["ai"]):
                    imgs2 = [model_iso(raw2, list(mini2), velu_x(EB, [T], raw2, P)) for P in dB["gens"]]
                    M2 = [express(EA, Q, dA["gens"], dA["tors"]) for Q in imgs2]
                    if all(m is not None for m in M2):
                        idx2 = abs(fdet(M2))
                        found = idx * idx2 == deg**r
                        print("       dual isogeny: M'=%s, index'=%d, index*index' = %d = deg^rank" % (M2, idx2, idx * idx2))
            check(found, cname + ": dual isogeny returns to the original curve and index * index' = deg^rank exactly")
            sat = all(saturated_at(d["E"], d["gens"], d["tors"], ell) for d in (dA, dB) for ell in (2, 3, 5, 7))
            check(sat, cname + ": generators on both curves are saturated at 2,3,5,7")
            rs = fr(deg**r, idx*idx) * fr(dB["sha"], dA["sha"])
            if not is_square_fraction(rs) or rs != 1:
                print("       Reg*|Sha| ratio across the isogeny = %s  (not 1: Reg*|Sha| is not an isogeny invariant)" % rs)
            results[cname + "_regsha_ratio"] = rs
    check(results["65a_regsha_ratio"] == fr(1, 2) and results["N2454_regsha_ratio"] == 4,
          "Reg*|Sha| is NOT a function of the L-function: it changes by 1/2 (rank 1) and by 4 (rank 2) inside an isogeny class")
    shas = sorted(set(d["sha"] for d in results["N777"]))
    check(shas == [1, 4] and set(d["sha"] for d in results["681b"]) == {9},
          "analytic |Sha| jumps 1 -> 4 inside the conductor-777 class; it is 9 on all four curves of 681b (2-isogenies preserve the odd part)")
    d571 = analyse(F, "571a1", [0, -1, 1, -929, -10595], 0, [], quiet=True)
    check(d571["sha"] == 4, "571a1 (rank 0): analytic |Sha| = 4, a perfect square as forced by the Cassels-Tate pairing", "Sha_an=" + F.dec(d571["sha_fx"], 30))
    return results


def sec_explicit(F, cdata):
    section("S6  explicit formula: triangular (slope) functional vs logarithmic (constant-term) functional, X = 10^4")
    X = 10000
    ps = primes_upto(X)
    mul, div = F.mul, F.div
    z2 = mul(F.PI, F.PI) // 6
    summary = {}
    for name in ("11a[1]", "37a1", "389a1", "5077a1"):
        d = cdata[name]
        E, r, N = d["E"], d["r"], d["N"]
        alpha1 = F.ln(2 * F.PI) - F.ln_int(N) // 2 + F.GAMMA
        Z2 = d["Z2"]
        logcr = F.ln(d["cr"])
        logB = F.ln(d["Om"]) + F.ln(d["Reg"]) + F.ln_frac(Fraction(d["sha"] * d["C"], d["t"]**2))
        bad = set(E.bad_primes())
        items = []
        for p in ps:
            ap = E.ap(p); lp = F.ln_int(p)
            A0, A1 = 2, ap
            q = p; j = 1
            while q <= X:
                A = A1 if p not in bad else ap**j
                items.append((q, j, A * lp // q, (A << F.W) // (j * q), j * lp))
                A0, A1 = A1, ap * A1 - p * A0
                q *= p; j += 1
        items.sort()
        M0 = M1 = B0 = 0
        minR = None; maxR = None; worst = Fraction(0); encl = True; enclB = True
        fail_up = False; fail_dn = False
        marks = [100, 1000, X + 1]; mi = 0
        area = 0; prevT = None; prevR = None; T_a = None
        rows = []
        for idx, (n, j, lamn, bn, T) in enumerate(items):
            S = -(mul(T, M0) - M1)
            tail = 0; pw = F.ONE // n; m = 1
            while pw:
                tail += pw // (m * m); pw //= n; m += 1
            Dt = z2 - tail
            R = S - r * mul(T, T) // 2 - mul(alpha1, T) + Dt
            T2 = mul(T, T)
            if minR is None or R < minR:
                minR = R
            Ghat = B0 - div(M0, T) + r * (F.ln(T) + F.GAMMA - F.ONE) - div(alpha1, T)
            hw = div(Z2, T2) + div(2 * (F.ONE // n), T2)
            dev = abs(Ghat - logcr)
            if dev > hw:
                encl = False
            if abs(Ghat - logB) > hw:
                enclB = False
            rat = Fraction(dev, hw)
            if rat > worst:
                worst = rat
            if R - T2 // 2 < 0:
                fail_up = True
            if R + T2 // 2 > 2 * Z2:
                fail_dn = True
            if n >= marks[mi] or idx == len(items) - 1:
                rows.append((n, T, div(2 * S, T2), Ghat, hw, R))
                while mi < len(marks) - 1 and n >= marks[mi]:
                    mi += 1
            if n >= 50:
                if prevT is not None:
                    area += mul((R + prevR) // 2, T - prevT)
                else:
                    T_a = T
                prevT, prevR = T, R
            M0 += lamn; M1 += mul(lamn, T); B0 += bn
            slope = -M0 - r * T - alpha1 - F.ln(F.ONE - F.ONE // n)
            Tn = items[idx + 1][4] if idx + 1 < len(items) else T
            ub = R + (slope if slope > 0 else 0) * (Tn - T) // F.ONE
            if maxR is None or ub > maxR:
                maxR = ub
        mean = div(area, prevT - T_a)
        print("--- %s: r=%d, N=%d, alpha_1 = log(2pi/sqrt N)+gamma = %s, Z2 = sum 1/gamma^2 = %s, %d prime powers ---" %
              (name, r, N, F.dec(alpha1, 12), F.dec(Z2, 12), len(items)))
        for n, T, TL, Gh, hw, R in rows:
            print("       n=%5d  T=%s  T_L=2S/T^2=%s  R(T)=%s  exp(Ghat)=%s  +-%s" %
                  (n, F.dec(T, 6), F.dec(TL, 6), F.dec(R, 6), F.dec(F.exp(Gh), 8), F.dec(mul(F.exp(Gh), hw), 8)))
        print("       c_r = %s   Omega*Reg*|Sha|*prod c_p/|tors|^2 = %s" % (F.dec(d["cr"], 12), F.dec(F.exp(logB), 12)))
        check(minR >= -(F.ONE >> 150) and maxR <= 2 * Z2,
              name + ": RH window 0 <= R(T) <= 2*Z2 on all of [0, log X] (R concave between breakpoints)",
              "min R=%s  sup R<=%s  2*Z2=%s  mean R=%s" % (F.dec(minR, 8), F.dec(maxR, 8), F.dec(2 * Z2, 8), F.dec(mean, 8)))
        check(fail_up and (fail_dn or r == 0), name + ": the same window is violated if r is replaced by r+1" + ("" if r == 0 else " or r-1") + " (it pins the rank, not c_r)")
        check(encl, name + ": bridge enclosure |Ghat(T) - log c_r| <= Z2/T^2 + 2e^-T/T^2 at every prime-power breakpoint",
              "worst |dev|/halfwidth = " + F.dec(F.fr(worst), 4))
        check(enclB, name + ": the same prime-side enclosure contains log(Omega*Reg*|Sha|*prod c_p/|tors|^2) at every breakpoint")
        summary[name] = rows[-1]
    return summary


def sec_tunnell():
    section("S7  Tunnell / Monsky gate for the congruent-number curves E_n: y^2 = x^3 - n^2 x, squarefree n <= 2000")
    NMAX = 2000
    def counts(b, c):
        arr = [0] * (NMAX + 1)
        x = 0
        while x * x <= NMAX:
            mx = 1 if x == 0 else 2
            y = 0
            while x*x + b*y*y <= NMAX:
                my = 1 if y == 0 else 2
                z = 0
                while x*x + b*y*y + c*z*z <= NMAX:
                    arr[x*x + b*y*y + c*z*z] += mx * my * (1 if z == 0 else 2)
                    z += 1
                y += 1
            x += 1
        return arr
    c128, c1232, c148, c1432 = counts(2, 8), counts(2, 32), counts(4, 8), counts(4, 32)
    def leg(a, p):
        v = pow(a % p, (p - 1) // 2, p)
        return -1 if v == p - 1 else v
    def f2rank(rows):
        rk = 0; rows = list(rows)
        for i in range(len(rows)):
            piv = None
            for jx in range(rk, len(rows)):
                if rows[jx]:
                    piv = jx; break
            if piv is None:
                break
            rows[rk], rows[piv] = rows[piv], rows[rk]
            low = rows[rk] & -rows[rk]
            for jx in range(len(rows)):
                if jx != rk and rows[jx] & low:
                    rows[jx] ^= rows[rk]
            rk += 1
        return rk
    def monsky(n):
        odd = n if n % 2 else n // 2
        P = [p for p, e in factor(odd)]
        k = len(P)
        if k == 0:
            return 0
        A = [[0]*k for _ in range(k)]
        for i in range(k):
            for jx in range(k):
                if i != jx and leg(P[jx], P[i]) == -1:
                    A[i][jx] = 1
            A[i][i] = sum(A[i]) % 2
        Dv = lambda u: [1 if leg(u, p) == -1 else 0 for p in P]
        D2, Dm2, Dm1 = Dv(2), Dv(-2), Dv(-1)
        Mx = [[0]*(2*k) for _ in range(2*k)]
        for i in range(k):
            for jx in range(k):
                dlt = 1 if i == jx else 0
                if n % 2:
                    Mx[i][jx] = (A[i][jx] + dlt*D2[i]) % 2
                    Mx[i][k + jx] = dlt*D2[i]
                    Mx[k + i][jx] = dlt*D2[i]
                    Mx[k + i][k + jx] = (A[i][jx] + dlt*Dm2[i]) % 2
                else:
                    Mx[i][jx] = dlt*D2[i]
                    Mx[i][k + jx] = (A[i][jx] + dlt*D2[i]) % 2
                    Mx[k + i][jx] = (A[jx][i] + dlt*D2[i]) % 2
                    Mx[k + i][k + jx] = dlt*Dm1[i]
        rows = [sum(v << c for c, v in enumerate(row)) for row in Mx]
        return 2*k - f2rank(rows)
    # squarefree n
    sqf = [n for n in range(1, NMAX + 1) if all(e == 1 for p, e in factor(n))]
    # explicit rational right triangles: area p q (p^2 - q^2) = n * square
    BP = 1200
    spf = list(range(2*BP + 1))
    for i in range(2, isqrt(2*BP) + 1):
        if spf[i] == i:
            for m in range(i*i, 2*BP + 1, i):
                if spf[m] == m:
                    spf[m] = i
    def sqfree_part(m):
        out = 1
        while m > 1:
            p = spf[m]; e = 0
            while m % p == 0:
                m //= p; e += 1
            if e % 2:
                out *= p
        return out
    sp = [0, 1] + [sqfree_part(m) for m in range(2, 2*BP + 1)]
    witness = {}
    for p in range(2, BP + 1):
        for q in range(1 + (p % 2), p, 2):
            if gcd(p, q) != 1:
                continue
            n = sp[p] * sp[q]
            if n > NMAX:
                continue
            n *= sp[p - q]
            if n > NMAX:
                continue
            n *= sp[p + q]
            if n <= NMAX and n not in witness:
                witness[n] = (p, q)
    okT1 = okT2 = okT4 = okT5 = okT6 = True
    hits = []; gate = []; zero_rank2 = []; shadist = {}
    for n in sqf:
        if n % 2:
            R8, R32 = c128[n], c1232[n]
        else:
            R8, R32 = c148[n // 2], c1432[n // 2]
        A2 = 2*R32 - R8                       # = 2*(R32 - R8/2)
        s = monsky(n)
        om = len(factor(n if n % 2 else n // 2))
        neg = n % 8 in (5, 6, 7)
        if neg and A2 != 0:
            okT1 = False
        if (s % 2 == 1) != neg:
            okT2 = False
        if A2 == 0:
            hits.append(n)
            if s == 0:
                gate.append(n)
            if not neg:
                zero_rank2.append((n, s))
        else:
            if A2 % 2 or (A2 // 2) % (1 << om):
                okT4 = False
            else:
                root = abs(A2 // 2) >> om
                shadist[root*root] = shadist.get(root*root, 0) + 1
                if (s == 0) != (root % 2 == 1):
                    okT5 = False
        if n in witness and A2 != 0:
            okT6 = False
    # verify the witnesses exactly: sides (p^2-q^2, 2pq, p^2+q^2)/k with area n
    okW = True
    for n, (p, q) in sorted(witness.items()):
        area = p*q*(p*p - q*q)
        k2 = area // n
        k = isqrt(k2)
        okW = okW and area % n == 0 and k*k == k2 and (p*p - q*q)**2 + (2*p*q)**2 == (p*p + q*q)**2
    check(okT1, "root number -1 (n = 5,6,7 mod 8) forces R_8 = 2 R_32", "%d squarefree n <= %d" % (len(sqf), NMAX))
    check(okT2, "Monsky 2-Selmer rank s(n) has the parity of the root number for every n")
    check(not gate, "refutation gate: no n with R_8 = 2 R_32 (L(E_n,1)=0) and 2-Selmer rank s(n) = 0",
          "%d n with R_8 = 2 R_32; all have s(n) >= 1" % len(hits))
    check(all(s >= 2 for n, s in zero_rank2), "every n = 1,2,3 mod 8 with R_8 = 2 R_32 has s(n) >= 2 (room for rank 2)",
          "n = " + ",".join(str(n) for n, s in zero_rank2[:24]) + (",..." if len(zero_rank2) > 24 else "") + " (%d values)" % len(zero_rank2))
    check(okT4, "strong BSD at rank 0 is integral: (R_32 - R_8/2) / 2^omega(n) is an integer, |Sha|_an = its square",
          "|Sha|_an distribution: " + ", ".join("%d:%d" % kv for kv in sorted(shadist.items())))
    check(okT5, "2-part: for L(E_n,1) != 0, |Sha|_an is odd exactly when the 2-Selmer rank s(n) is 0")
    check(okW and okT6 and len(witness) > 0, "every n with an explicit rational right triangle of area n has R_8 = 2 R_32 (Tunnell, unconditional direction)",
          "%d of the %d vanishing n have an explicit triangle with p,q <= %d" % (len([n for n in hits if n in witness]), len(hits), BP))
    return len(hits)


def sec_stability(F, cdata):
    section("S8  precision stability (independent recomputation at W=%d bits, x_max=120)" % (F.W + 64))
    F2 = FP(F.W + 64)
    for name in ("389a1", "5077a1"):
        d = cdata[name]
        E = EC(d["ai"])
        sh = F2.W - F.W
        Om = E.omega(F2); Reg = det(F2, E.pairing_matrix(F2, d["gens"]))
        cr = 2 * E.lam(F2, d["N"], d["r"], 120)[d["r"]]
        tol = F.ONE >> 125
        ok = abs((Om >> sh) - d["Om"]) < tol and abs((Reg >> sh) - d["Reg"]) < tol and abs((cr >> sh) - d["cr"]) < tol
        check(ok, name + ": Omega, Reg, L^(r)(1)/r! agree between the two precisions to 2^-125",
              "ratio at higher precision = " + F2.dec(F2.div(cr, F2.mul(Om, Reg)), 36))


def main():
    F = FP(256)
    sec_audit()
    sec_constants(F)
    sec_algebra()
    sec_function_field()
    cdata = sec_rank_curves(F)
    iso = sec_isogeny(F)
    cdata["11a[1]"] = iso["11a"][1]
    sec_explicit(F, cdata)
    sec_tunnell()
    sec_stability(F, cdata)
    print("")
    print("SUMMARY checks=%d pass=%d fail=%d" % (CHECKS[0], CHECKS[1], CHECKS[0] - CHECKS[1]))
    return 0 if CHECKS[0] == CHECKS[1] else 1


if __name__ == "__main__":
    sys.exit(main())
