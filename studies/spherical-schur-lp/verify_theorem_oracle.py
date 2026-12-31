#!/usr/bin/env python3
"""Exact oracle for SPHERICAL_SCHUR_LP_THEOREM.md.

Pure standard library, exact arithmetic only (int, Fraction, and Q(sqrt5) built on Fraction).
No floating point, no assert statements, no randomness beyond a fixed integer LCG, no timing output.
Every check raises OracleFailure on failure, so behaviour is identical under -O.
Two unrelated algorithms are used for the two sides of every determinant identity:
Gaussian elimination on the N-side and Faddeev-LeVerrier (elementary symmetric invariants) on the d-side.
Run: python3 -I -B verify_theorem_oracle.py
"""
from fractions import Fraction as Fr
from math import comb, isqrt
import sys

DIMS = (2, 3, 4, 5, 6, 8)


class OracleFailure(Exception):
    pass


COUNT = {}
SECTION = ["init"]


def section(name):
    SECTION[0] = name
    COUNT[name] = 0


def check(cond, msg):
    if cond is not True:
        raise OracleFailure(SECTION[0] + ": " + msg)
    COUNT[SECTION[0]] += 1


class LCG:
    """Deterministic integer generator."""

    def __init__(self, seed):
        self.x = seed

    def below(self, n):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.x >> 33) % n

    def between(self, a, b):
        return a + self.below(b - a + 1)


# ---------------------------------------------------------------- linear algebra over any field
def identity(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(r) for r in zip(*a)]


def matmul(a, b):
    bt = list(zip(*b))
    return [[sum((x * y for x, y in zip(r, c)), Fr(0)) for c in bt] for r in a]


def madd(a, b, s=1):
    return [[x + s * y for x, y in zip(r, q)] for r, q in zip(a, b)]


def mscale(c, a):
    return [[c * x for x in r] for r in a]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), Fr(0))


def frob2(a):
    return sum((x * x for r in a for x in r), Fr(0))


def det_gauss(a):
    """Field Gaussian elimination."""
    m = [list(r) for r in a]
    n = len(m)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            m[p], m[c] = m[c], m[p]
            d = -d
        piv = m[c][c]
        d = d * piv
        for r in range(c + 1, n):
            if m[r][c] != 0:
                f = m[r][c] / piv
                rc, rr = m[c], m[r]
                for k in range(c, n):
                    rr[k] = rr[k] - f * rc[k]
    return d


def inverse(a):
    n = len(a)
    m = [list(r) + e for r, e in zip(a, identity(n))]
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            raise OracleFailure("singular matrix in inverse")
        m[p], m[c] = m[c], m[p]
        piv = m[c][c]
        m[c] = [x / piv for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [r[n:] for r in m]


def rank(a):
    m = [list(r) for r in a]
    rk = 0
    for c in range(len(m[0])):
        p = next((r for r in range(rk, len(m)) if m[r][c] != 0), None)
        if p is None:
            continue
        m[p], m[rk] = m[rk], m[p]
        for r in range(rk + 1, len(m)):
            if m[r][c] != 0:
                f = m[r][c] / m[rk][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[rk])]
        rk += 1
        if rk == len(m):
            break
    return rk


def esym(a):
    """Elementary symmetric invariants e_0..e_n of a square matrix (Faddeev-LeVerrier)."""
    n = len(a)
    e = [Fr(1)]
    m = identity(n)
    for k in range(1, n + 1):
        am = matmul(a, m)
        ek = trace(am) / k
        e.append(ek)
        m = [[(ek if i == j else 0) - am[i][j] for j in range(n)] for i in range(n)]
    return e


def poly_at(coef, x):
    r = Fr(0)
    for c in reversed(coef):
        r = r * x + c
    return r


def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def spectrum_poly(levels):
    """prod (1 + mu x)^mult as a coefficient list, i.e. (e_0, e_1, ...)."""
    p = [Fr(1)]
    for mu, mult in levels:
        for _ in range(mult):
            p = pmul(p, [Fr(1), Fr(mu)])
    return p


# ---------------------------------------------------------------- Q(sqrt 5)
class Q5:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, Q5) else Q5(x)

    def __add__(self, o):
        o = Q5.of(o)
        return Q5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Q5.of(o))

    def __rsub__(self, o):
        return Q5.of(o) - self

    def __mul__(self, o):
        o = Q5.of(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Q5.of(o)
        n = o.a * o.a - 5 * o.b * o.b
        return self * Q5(o.a / n, -o.b / n)

    def __rtruediv__(self, o):
        return Q5.of(o) / self

    def __eq__(self, o):
        o = Q5.of(o)
        return self.a == o.a and self.b == o.b

    def __ne__(self, o):
        return not self == o

    def __hash__(self):
        return hash((self.a, self.b))


# ---------------------------------------------------------------- configurations (rows = vectors)
def unit_rational(rng, d, h=4):
    """Rational unit vector by inverse stereographic projection."""
    y = [Fr(rng.between(-h, h), rng.between(1, h)) for _ in range(d - 1)]
    q = sum((t * t for t in y), Fr(0))
    v = [2 * t / (1 + q) for t in y] + [(q - 1) / (1 + q)]
    k = rng.below(d)
    return v[k:] + v[:k]


def gram(vs):
    return [[sum((a * b for a, b in zip(u, v)), Fr(0)) for v in vs] for u in vs]


def frame(vs):
    c = transpose(vs)
    return matmul(c, vs)


def eye_plus(l, m):
    n = len(m)
    return [[(1 if i == j else 0) + l * m[i][j] for j in range(n)] for i in range(n)]


def rational_orthogonal(rng, d):
    """Product of rational reflections."""
    q = identity(d)
    for _ in range(3):
        v = [Fr(rng.between(-3, 3)) for _ in range(d)]
        n2 = sum((t * t for t in v), Fr(0))
        if n2 == 0:
            continue
        h = [[(1 if i == j else 0) - 2 * v[i] * v[j] / n2 for j in range(d)] for i in range(d)]
        q = matmul(q, h)
    return q


def cross(d):
    return [[Fr(s * int(i == j)) for j in range(d)] for s in (1, -1) for i in range(d)]


# ---------------------------------------------------------------- Gegenbauer P_k^{(d)}, P_k(1) = 1
def zonal(d, m):
    """Coefficient lists of the normalised zonal polynomials P_0..P_m on S^{d-1}."""
    ps = [[Fr(1)], [Fr(0), Fr(1)]]
    for k in range(1, m):
        # (k + d - 2) P_{k+1} = (2k + d - 2) t P_k - k P_{k-1}
        a = [Fr(0)] + [Fr(2 * k + d - 2, k + d - 2) * c for c in ps[k]]
        b = [Fr(k, k + d - 2) * c for c in ps[k - 1]]
        for i, c in enumerate(b):
            a[i] -= c
        ps.append(a)
    return ps[: m + 1]


def zonal_expand(d, f):
    ps = zonal(d, max(1, len(f) - 1))
    f = list(f)
    cs = [Fr(0)] * len(f)
    for k in range(len(f) - 1, -1, -1):
        cs[k] = f[k] / ps[k][k]
        for i, c in enumerate(ps[k]):
            f[i] -= cs[k] * c
    if any(x != 0 for x in f):
        raise OracleFailure("zonal expansion")
    return cs


# ================================================================= sections
def sec_duality():
    section("1 Woodbury-Schur duality, e_m transfer, resolvent trace")
    rng = LCG(11)
    for d in DIMS:
        for n in (1, d - 1, d, d + 1, d + 4):
            if n < 1:
                continue
            vs = [unit_rational(rng, d) for _ in range(n)]
            g, s = gram(vs), frame(vs)
            es, eg = esym(s), esym(g)
            for m in range(max(d, n) + 1):
                check((es[m] if m <= d else 0) == (eg[m] if m <= n else 0), "e_m(S)=e_m(G)")
            for l in (Fr(1), Fr(2, 7), Fr(-1, 3 * n), Fr(9)):
                check(det_gauss(eye_plus(l, g)) == poly_at(es, l), "det(I+lG)=det(I+lS)")
                rg, rs = inverse(eye_plus(l, g)), inverse(eye_plus(l, s))
                check(trace(rg) == n - d + trace(rs), "resolvent trace")
            check(trace(s) == n, "trace S = N")
            check(sum((x * x for r in g for x in r), Fr(0)) == frob2(s), "tr G^2 = tr S^2")
            check(frob2(madd(s, mscale(Fr(n, d), identity(d)), -1)) == frob2(g) - Fr(n * n, d),
                  "frame deficit identity")


def sec_blocks():
    section("2 multi-block Schur chain, Fischer, leave-one-block-out, water-filling")
    rng = LCG(23)
    for d in DIMS:
        for sizes in ((1, 2, 3), (d, 1, 2), (2, 2, 2, 1)):
            blocks = [[unit_rational(rng, d, 3) for _ in range(m)] for m in sizes]
            allv = [v for b in blocks for v in b]
            l = Fr(rng.between(1, 5), rng.between(1, 4))
            full = eye_plus(l, gram(allv))
            total = det_gauss(full)
            for order in (list(range(len(sizes))), list(reversed(range(len(sizes))))):
                acc, prod, fischer = identity(d), Fr(1), Fr(1)
                for j in order:
                    c = transpose(blocks[j])
                    cond = matmul(matmul(blocks[j], inverse(acc)), c)
                    schur = det_gauss(eye_plus(l, cond))
                    alone = det_gauss(eye_plus(l, gram(blocks[j])))
                    check(schur <= alone, "conditioning decreases block determinant")
                    prod, fischer = prod * schur, fischer * alone
                    acc = madd(acc, mscale(l, frame(blocks[j])))
                check(prod == total, "block chain rule")
                check(total <= fischer, "block Fischer")
            inv = inverse(full)
            pos, hsum = 0, Fr(0)
            for j, b in enumerate(blocks):
                rest = [v for i, q in enumerate(blocks) if i != j for v in q]
                r = inverse(eye_plus(l, frame(rest)))
                sig = eye_plus(l, matmul(matmul(b, r), transpose(b)))
                m = len(b)
                check([row[pos:pos + m] for row in inv[pos:pos + m]] == inverse(sig),
                      "inverse block = inverse of leave-one-out Schur complement")
                hsum += trace(inverse(sig))
                pos += m
            n = len(allv)
            check(hsum >= n - d + Fr(d * d) / (d + l * n), "leave-one-out harmonic bound")
        x = cross(d)
        l = Fr(3, 5)
        check(trace(inverse(eye_plus(l, gram(x)))) == 2 * d - d + Fr(d * d) / (d + l * 2 * d),
              "harmonic bound attained by a tight frame")
        # water-filling: A = diag(a), m unit vectors, l=1
        a = [Fr(1) + Fr(i, 3) for i in range(d)]
        for m in range(1, d + 3):
            act = next(k for k in range(d, 0, -1) if (m + sum(a[:k])) / k > a[k - 1])
            nu = (m + sum(a[:act])) / act
            best = Fr(1)
            for t in a:
                best *= max(nu, t)
            if m < act:
                continue
            for _ in range(3):
                vs = [unit_rational(rng, d, 3) for _ in range(m)]
                w = frame(vs)
                w = [[w[i][j] + (a[i] if i == j else 0) for j in range(d)] for i in range(d)]
                check(det_gauss(w) <= best, "water-filling bound")


def sec_lp_identity():
    section("3 zonal positivity and the exact LP slack identity")
    rng = LCG(37)
    for d in DIMS:
        ps = zonal(d, 6)
        for k in range(1, 7):
            check(sum(ps[k], Fr(0)) == 1, "P_k(1)=1")
        for n in (3, d + 2):
            vs = [unit_rational(rng, d, 3) for _ in range(n)]
            g, s = gram(vs), frame(vs)
            mom = [sum((poly_at(ps[k], x) for r in g for x in r), Fr(0)) for k in range(7)]
            check(all(x >= 0 for x in mom), "Schoenberg positivity M_k >= 0")
            cen = [sum((v[a] for v in vs), Fr(0)) for a in range(d)]
            check(mom[1] == sum((t * t for t in cen), Fr(0)), "M_1 = |centroid sum|^2")
            dev = frob2(madd(s, mscale(Fr(n, d), identity(d)), -1))
            check(Fr(d - 1, d) * mom[2] == dev, "((d-1)/d) M_2 = |S-(N/d)I|^2")
            f = [Fr(rng.between(-5, 5), rng.between(1, 4)) for _ in range(7)]
            c = zonal_expand(d, f)
            off = sum((-poly_at(f, g[i][j]) for i in range(n) for j in range(n) if i != j), Fr(0))
            lhs = n * sum(f, Fr(0)) - c[0] * n * n
            rhs = c[1] * mom[1] + c[2] * Fr(d, d - 1) * dev + sum((c[k] * mom[k] for k in range(3, 7)), Fr(0)) + off
            check(lhs == rhs, "master identity")
            off2 = sum((-x * (1 + x) for i, r in enumerate(g) for j, x in enumerate(r) if i != j), Fr(0))
            check(dev + mom[1] + off2 == Fr(n * (2 * d - n), d), "orthoplex slack identity")


def poly_roots_product(factors):
    p = [Fr(1)]
    for q in factors:
        p = pmul(p, [Fr(t) for t in q])
    return p


def sharp_configuration(name, d, g, f, vals, lam=(Fr(1), Fr(2, 3), Fr(-1, 50))):
    """g: exact Gram matrix, f: certificate vanishing on all off-diagonal values."""
    n = len(g)
    c = zonal_expand(d, f)
    check(c[0] > 0 and c[2] > 0 and all(x >= 0 for x in c), name + ": certificate signs")
    check(sum(f, Fr(0)) / c[0] == n, name + ": f(1)/c0 = N")
    seen = set()
    for i in range(n):
        for j in range(n):
            if i != j:
                seen.add(g[i][j])
    check(seen == set(vals), name + ": inner product set")
    for v in seen:
        r = Fr(0)
        for t in reversed(f):
            r = v * r + t
        check(r == 0, name + ": f vanishes on inner products")
    m = Fr(n, d)
    check(matmul(g, g) == mscale(m, g), name + ": G^2=(N/d)G")
    for l in lam:
        check(det_gauss(eye_plus(l, g)) == (1 + l * m) ** d, name + ": det equality")


def d4_roots():
    r = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s in (1, -1):
                for t in (1, -1):
                    v = [0] * 4
                    v[i], v[j] = s, t
                    r.append(v)
    return r


def e8_roots():
    """All 240 roots, scaled by 2 (norm^2 = 8)."""
    r = []
    for i in range(8):
        for j in range(i + 1, 8):
            for s in (2, -2):
                for t in (2, -2):
                    v = [0] * 8
                    v[i], v[j] = s, t
                    r.append(v)
    for mask in range(256):
        if bin(mask).count("1") % 2 == 0:
            r.append([(-1 if mask >> i & 1 else 1) for i in range(8)])
    return r


def det_mod(a, p):
    m = [[x % p for x in r] for r in a]
    n, d = len(m), 1
    for c in range(n):
        q = next((r for r in range(c, n) if m[r][c]), None)
        if q is None:
            return 0
        if q != c:
            m[q], m[c] = m[c], m[q]
            d = -d
        rc = m[c]
        d = d * rc[c] % p
        iv = pow(rc[c], -1, p)
        tail = rc[c + 1:]
        for r in range(c + 1, n):
            rr = m[r]
            if rr[c]:
                f = rr[c] * iv % p
                rr[c + 1:] = [(x - f * y) % p for x, y in zip(rr[c + 1:], tail)]
    return d % p


def sec_sharp():
    section("4 LP-sharp configurations: both sides of the pinch coincide")
    for d in DIMS:
        g = [[Fr(1) if i == j else Fr(-1, d) for j in range(d + 1)] for i in range(d + 1)]
        sharp_configuration("simplex", d, g, poly_roots_product([(Fr(1, d), 1), (1, 1)]), [Fr(-1, d)])
        sharp_configuration("cross-polytope", d, gram(cross(d)), poly_roots_product([(0, 1), (1, 1)]),
                            [Fr(0), Fr(-1)])
    # icosahedron over Q(sqrt5): vertices (0, +-1, +-phi) cyclic, norm^2 = 1 + phi^2
    phi = Q5(Fr(1, 2), Fr(1, 2))
    ico = []
    for k in range(3):
        for s in (1, -1):
            for t in (1, -1):
                v = [Q5(0), Q5(s), phi * t]
                ico.append(v[k:] + v[:k])
    nn = Q5(1) + phi * phi
    g = [[sum((a * b for a, b in zip(u, v)), Q5(0)) / nn for v in ico] for u in ico]
    r5 = Q5(0, Fr(1, 5))
    sharp_configuration("icosahedron", 3, g, poly_roots_product([(1, 1), (Fr(-1, 5), 0, 1)]),
                        [Q5(-1), r5, -r5])
    r = d4_roots()
    g = [[Fr(sum(a * b for a, b in zip(u, v)), 2) for v in r] for u in r]
    h = Fr(1, 2)
    sharp_configuration("24-cell", 4, g, poly_roots_product([(1, 1), (h, 1), (0, 1), (-h, 1)]),
                        [Fr(-1), -h, Fr(0), h])
    # E8: S on the 8-side exactly, det on the 240-side modulo two primes
    r = e8_roots()
    check(len(r) == 240, "E8 count")
    gi = [[sum(a * b for a, b in zip(u, v)) for v in r] for u in r]
    check(set(x for row in gi for x in row) == {8, 4, 0, -4, -8}, "E8 inner products")
    s = [[Fr(sum(v[a] * v[b] for v in r), 8) for b in range(8)] for a in range(8)]
    check(s == mscale(Fr(30), identity(8)), "E8: S = 30 I")
    f = poly_roots_product([(1, 1), (h, 1), (h, 1), (0, 1), (0, 1), (-h, 1)])
    c = zonal_expand(8, f)
    check(all(x > 0 for x in c) and sum(f, Fr(0)) / c[0] == 240, "E8 certificate, N = 240")
    # det(I + G) = 31^8, i.e. det(8 I + 8 G) = 8^240 31^8
    big = [[x + (8 if i == j else 0) for j, x in enumerate(row)] for i, row in enumerate(gi)]
    for p in ((1 << 61) - 1, (1 << 31) - 1):
        check(det_mod(big, p) == pow(8, 240, p) * pow(31, 8, p) % p, "E8 240x240 determinant mod p")


def sqrt_up(x, den=10 ** 6):
    """Rational upper bound for sqrt(x), exact when x is a square of small height."""
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    if a * a == x.numerator and b * b == x.denominator:
        return Fr(a, b)
    return Fr(isqrt(x.numerator * den * den // x.denominator) + 1, den)


def window_value(l, m, dl, d):
    return (1 + l * (m + dl)) ** (d - 1) * (1 + l * (m - (d - 1) * dl))


def steiner_etf_6_16():
    had = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    vs = []
    for pt in range(4):
        rows = [i for i, b in enumerate(pairs) if pt in b]
        for col in range(4):
            v = [0] * 6
            for t, i in enumerate(rows):
                v[i] = had[t + 1][col]
            vs.append(v)
    return vs


def petersen_gram():
    """ETF(5,10): Seidel matrix of the Petersen graph, G = I + Sigma/3."""
    vert = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    return [[Fr(1) if a == b else Fr(1 if set(a) & set(b) else -1, 3) for b in vert] for a in vert]


def sec_window():
    section("5 two-level window: coherence sandwich, LP pinch, equality at ETF minus a vector")
    rng = LCG(41)
    fired = 0
    for d in DIMS:
        for n in (d, d + 1, d + 3, 2 * d + 1):
            for _ in range(3):
                vs = [unit_rational(rng, d, 3) for _ in range(n)]
                g = gram(vs)
                es = esym(frame(vs))
                m = Fr(n, d)
                pot = frob2(g)
                coh = max(abs(g[i][j]) for i in range(n) for j in range(n) if i != j)
                e1 = sqrt_up((pot - n * m) / (d * (d - 1)))
                e2 = sqrt_up((n * (1 + (n - 1) * coh ** 2) - n * m) / (d * (d - 1)))
                f2 = zonal_expand(d, [-coh ** 2, Fr(0), Fr(1)])
                check(Fr(n) * (1 - coh ** 2 - f2[0] * n) / (d * d * f2[2])
                      == (n * (1 + (n - 1) * coh ** 2) - n * m) / (d * (d - 1)), "LP delta = coherence delta")
                for l in (Fr(1, 4), Fr(1), Fr(5)):
                    det = poly_at(es, l)
                    check(det <= (1 + l * m) ** d, "Welch-side upper bound")
                    for dl in (e1, e2):
                        if 1 + l * (m - (d - 1) * dl) > 0:
                            fired += 1
                            check(det >= window_value(l, m, dl, d), "window lower bound")
                    lo = Fr(isqrt(e1.numerator * 10 ** 6 // e1.denominator * 10 ** 6), 10 ** 6)
                    lo = min(lo, e1 - Fr(1, 10 ** 5))
                    if lo > 0:
                        up = (1 + l * (m - lo)) ** (d - 1) * (1 + l * (m + (d - 1) * lo))
                        check(det <= up, "window upper bound")
    check(fired >= 100, "window lower bound exercised non-vacuously")
    lams = (Fr(1), Fr(1, 3), Fr(7, 2))
    # simplex minus a vertex (d >= 2), s = delta = 1/d
    fams = []
    for d in DIMS:
        fams.append(("simplex", d, [[Fr(1) if i == j else Fr(-1, d) for j in range(d + 1)]
                                    for i in range(d + 1)], Fr(1, d * d)))
    ico6 = []
    phi = Q5(Fr(1, 2), Fr(1, 2))
    for k in range(3):
        for t in (1, -1):
            v = [Q5(0), Q5(1), phi * t]
            ico6.append(v[k:] + v[:k])
    nn = Q5(1) + phi * phi
    fams.append(("icosahedral lines", 3,
                 [[sum((a * b for a, b in zip(u, v)), Q5(0)) / nn for v in ico6] for u in ico6], Fr(1, 5)))
    fams.append(("Petersen ETF(5,10)", 5, petersen_gram(), Fr(1, 9)))
    st = steiner_etf_6_16()
    fams.append(("Steiner ETF(6,16)", 6,
                 [[Fr(sum(a * b for a, b in zip(u, v)), 3) for v in st] for u in st], Fr(1, 9)))
    for name, d, g, s2 in fams:
        big = len(g)
        check(all(g[i][j] * g[i][j] == s2 for i in range(big) for j in range(big) if i != j),
              name + ": equiangular")
        check(matmul(g, g) == mscale(Fr(big, d), g), name + ": tight")
        check(s2 == Fr(big - d, d * (big - 1)), name + ": Welch coherence")
        h = [r[:-1] for r in g[:-1]]
        n = big - 1
        m = Fr(n, d)
        dl2 = (n * (1 + (n - 1) * s2) - n * m) / (d * (d - 1))
        check(dl2 == Fr(1, d * d), name + " minus one: delta = 1/d")
        for l in lams:
            det = det_gauss(eye_plus(l, h))
            if isinstance(det, Q5):
                check(det.b == 0, name + ": rational determinant")
                det = det.a
            check(det == window_value(l, m, Fr(1, d), d), name + " minus one: equality in lower window")
            check(det != (1 + l * m) ** d, name + " minus one: strictly below Welch value")
            # negative control: any smaller delta is violated
            check(det < window_value(l, m, Fr(1, d) - Fr(1, 100 * d), d), "delta cannot be decreased")
    for d in DIMS:  # N = d, all inner products -s: one-parameter equality family
        for s in (Fr(1, 4 * d), Fr(1, 2 * d), Fr(1, d)):
            g = [[Fr(1) if i == j else -s for j in range(d)] for i in range(d)]
            for l in lams:
                check(det_gauss(eye_plus(l, g)) == window_value(l, Fr(1), s, d), "N=d equality family")


def balanced(d, k):
    q, rho = divmod(d, k)
    return [(1 + Fr(1, q), q * (k - rho)), (1 + Fr(1, q + 1), (q + 1) * rho)]


def spread(n, d):
    return [(Fr(2), n // 2), (Fr(1), n % 2), (Fr(0), d - (n + 1) // 2)]


def partitions(n, most=None):
    most = n if most is None else most
    if n == 0:
        yield []
        return
    for p in range(min(n, most), 0, -1):
        for r in partitions(n - p, p):
            yield [p] + r


def obtuse_invariants(comps):
    """comps: list of (B, D). Unit Gram matrix D^{-1/2}(D-B)D^{-1/2}; its invariants are those of
    the similar rational matrix D^{-1}(D-B). Returns coefficient list of det(I + x G)."""
    p = [Fr(1)]
    for b, dg in comps:
        n = len(b)
        p = pmul(p, esym([[(Fr(1) if i == j else -Fr(b[i][j]) / dg[i]) for j in range(n)] for i in range(n)]))
    return p


def random_component(rng, n, killed):
    b = [[0] * n for _ in range(n)]
    for j in range(1, n):
        i = rng.below(j)
        b[i][j] = b[j][i] = rng.between(1, 9)
    for i in range(n):
        for j in range(i + 1, n):
            if rng.below(3) == 0:
                b[i][j] = b[j][i] = rng.between(1, 9)
    kill = [rng.between(0, 4) if killed else 0 for _ in range(n)]
    if killed:
        kill[rng.below(n)] += 1
    return b, [sum(b[i]) + kill[i] for i in range(n)]


def sec_obtuse():
    section("6 obtuse configurations: two-sided spectral sandwich")
    rng = LCG(59)
    lams = (Fr(1), Fr(1, 5), Fr(12), Fr(-1, 3), Fr(-9, 20))
    for n in range(2, 10):
        for part in partitions(n):
            comps, dep = [], 0
            for size in part:
                killed = size == 1 or rng.below(3) == 0
                comps.append(random_component(rng, size, killed))
                dep += 0 if killed else 1
            e = obtuse_invariants(comps)
            rk = n - dep
            check(e[rk] != 0 and all(x == 0 for x in e[rk + 1:]), "rank = N - #dependent components")
            for d in range(max(2, rk), n + 1):
                if n > 2 * d:
                    continue
                k = n - d
                hi = balanced(d, k) if k > 0 else [(Fr(1), n)]
                ph, pl = spectrum_poly(hi), spectrum_poly(spread(n, d))
                for m in range(d + 1):
                    a = pl[m] if m < len(pl) else Fr(0)
                    c = ph[m] if m < len(ph) else Fr(0)
                    x = e[m] if m < len(e) else Fr(0)
                    check(a <= x <= c, "e_m sandwich")
                for l in lams:
                    check(poly_at(pl, l) <= poly_at(e, l) <= poly_at(ph, l), "determinant sandwich")
                p2 = e[1] ** 2 - 2 * e[2]
                fp = lambda lv: sum((mu * mu * t for mu, t in lv), Fr(0))
                check(fp(hi) <= p2 <= fp(spread(n, d)), "frame potential sandwich")
                if k > 0:
                    q, rho = divmod(d, k)
                    check(fp(hi) == n + (k - rho) * (1 + Fr(1, q)) + rho * (1 + Fr(1, q + 1)),
                          "closed form of minimal obtuse frame potential")
                    check((fp(hi) == Fr(n * n, d)) == (rho == 0), "coincides with Welch iff k | d")
                    for l in lams:
                        a, b = poly_at(ph, l), (1 + l * Fr(n, d)) ** d
                        check((a == b) if rho == 0 else (a < b), "Turan value vs Welch value")
    # attainment by complete graphs, and strictness of unbalanced splittings
    for d in DIMS:
        for k in range(1, d + 1):
            q, rho = divmod(d, k)
            dims = [q] * (k - rho) + [q + 1] * rho
            n = d + k
            g = [[Fr(0)] * n for _ in range(n)]
            at = 0
            for r in dims:
                for i in range(r + 1):
                    for j in range(r + 1):
                        g[at + i][at + j] = Fr(1) if i == j else Fr(-1, r)
                at += r + 1
            val = det_gauss(eye_plus(Fr(2, 3), g))
            check(val == poly_at(spectrum_poly(balanced(d, k)), Fr(2, 3)), "balanced simplices attain")
            check(rank(g) == d, "balanced simplices have rank d")
            for part in partitions(d):
                if len(part) == k and sorted(part) != sorted(dims):
                    v = poly_at(spectrum_poly([(1 + Fr(1, r), r) for r in part]), Fr(2, 3))
                    check(v < val, "unbalanced splitting strictly smaller")
    # odd-N equality family on the spread side: (p-1) antipodal pairs + {e, e', -(c e + s e')}
    for c, s in ((Fr(3, 5), Fr(4, 5)), (Fr(5, 13), Fr(12, 13)), (Fr(1), Fr(0)), (Fr(0), Fr(1))):
        for d in (2, 3, 4, 5):
            for p in range(1, d):
                e = identity(d)
                vs = [v for i in range(2, p + 1) for v in (e[i], [-x for x in e[i]])]
                vs += [e[0], e[1], [-c * x - s * y for x, y in zip(e[0], e[1])]]
                g = gram(vs)
                n = len(vs)
                check(all(g[i][j] <= 0 for i in range(n) for j in range(n) if i != j), "obtuse")
                check(esym(frame(vs)) == spectrum_poly(spread(n, d)), "odd equality family")
    # negative control: the obtuse hypothesis cannot be dropped
    found = False
    top = spectrum_poly(balanced(3, 2))
    for _ in range(4000):
        vs = [unit_rational(rng, 3, 3) for _ in range(5)]
        if poly_at(esym(frame(vs)), Fr(1)) > poly_at(top, Fr(1)):
            found = True
            break
    check(found, "a non-obtuse 5-point set in R^3 must exceed the Turan value")


def nested_levels(sizes, d):
    out = []
    for m in range(1, d + 1):
        out.append((Fr(sum(min(2 * m, n) - min(2 * m - 2, n) for n in sizes)), 1))
    return out


def random_obtuse_vectors(rng, d):
    """Rational obtuse unit vectors: coordinate pairs / singles / planar Pythagorean triples, rotated."""
    e = identity(d)
    out, i = [], 0
    while i < d:
        c = rng.below(4)
        if c == 0 and i + 1 < d:
            a, b = ((Fr(3, 5), Fr(4, 5)), (Fr(8, 17), Fr(15, 17)))[rng.below(2)]
            out += [e[i], e[i + 1], [-a * x - b * y for x, y in zip(e[i], e[i + 1])]]
            i += 2
        else:
            if c == 1 or not out:
                out.append(e[i])
            elif c == 2:
                out += [e[i], [-x for x in e[i]]]
            i += 1
    return matmul(out, rational_orthogonal(rng, d))


def sec_multiblock():
    section("7 unions of k obtuse blocks: nested majorant and conditional Schur bound")
    rng = LCG(71)
    for d in DIMS:
        for k in (1, 2, 3):
            for _ in range(5):
                blocks = [random_obtuse_vectors(rng, d) for _ in range(k)]
                blocks.sort(key=len, reverse=True)
                sizes = [len(b) for b in blocks]
                n = sum(sizes)
                check(n <= 2 * k * d, "N <= 2kd")
                for b in blocks:
                    g = gram(b)
                    check(all(g[i][j] <= 0 for i in range(len(b)) for j in range(len(b)) if i != j), "block obtuse")
                e = esym(frame([v for b in blocks for v in b]))
                low = spectrum_poly(nested_levels(sizes, d))
                for m in range(d + 1):
                    check(low[m] <= e[m], "e_m lower bound by nested majorant")
                for l in (Fr(1), Fr(1, 6), Fr(-1, 2 * k + 1)):
                    det = poly_at(e, l)
                    check(poly_at(low, l) <= det, "nested determinant bound")
                    check((1 + 2 * k * l) ** n <= det ** (2 * k), "(1+2kl)^N <= det^{2k}")
                for l in (Fr(1), Fr(1, 6)):
                    det = poly_at(e, l)
                    chain = Fr(1)
                    for j, nj in enumerate(sizes):
                        chain *= ((1 + 2 * (j + 1) * l) / (1 + 2 * j * l)) ** nj
                    check(chain <= det ** 2, "Schur-chain bound (squared)")
                    acc = identity(d)
                    for j, b in enumerate(blocks):
                        cond = det_gauss(eye_plus(l, matmul(matmul(b, inverse(acc)), transpose(b))))
                        check(cond ** 2 >= ((1 + 2 * (j + 1) * l) / (1 + 2 * j * l)) ** len(b),
                              "conditional block bound")
                        acc = madd(acc, mscale(l, frame(b)))
        # equality: nested antipodal frames
        e = identity(d)
        ranks = [d, max(1, d // 2), 1]
        vs = [v for r in ranks for i in range(r) for v in (e[i], [-x for x in e[i]])]
        l = Fr(4, 7)
        det = det_gauss(eye_plus(l, gram(vs)))
        rhs = Fr(1)
        for j, r in enumerate(ranks):
            rhs *= ((1 + 2 * (j + 1) * l) / (1 + 2 * j * l)) ** r
        check(det == rhs, "nested antipodal frames attain the chain bound")
        check(det == poly_at(spectrum_poly(nested_levels([2 * r for r in ranks], d)), l), "nested majorant attained")


def laplace_bound(k, t):
    """(1/pi) int_0^pi (t^2 + (1-t^2) cos^2 phi)^{k/2} dphi for even k; decreasing in k,
    and an upper bound for |P_j(t)| (Legendre) for every j >= k."""
    h = k // 2
    return sum((comb(h, j) * t ** (2 * (h - j)) * (1 - t * t) ** j * Fr(comb(2 * j, j), 4 ** j)
                for j in range(h + 1)), Fr(0))


def sec_gap():
    section("8 minimal obstruction (d,N,s)=(3,5,0): every-degree LP gap")
    nu = [(Fr(-1), Fr(1, 2)), (Fr(-1, 3), Fr(3, 2)), (Fr(0), Fr(2))]
    check(sum(w for _, w in nu) == 4, "mass N-1")
    top = 12
    ps = zonal(3, top)
    vals = []
    for k in range(1, top + 1):
        v = 1 + sum((w * poly_at(ps[k], t) for t, w in nu), Fr(0))
        check(v >= 0, "LP feasibility, degree " + str(k))
        vals.append(v)
    check(vals[1] == 0 and vals[0] == 0 and vals[4] == 0, "tight degrees 1, 2, 5")
    third, zero = laplace_bound(top, Fr(1, 3)), laplace_bound(top, Fr(0))
    for k in range(top, 2 * top):
        pk = zonal(3, k)[k]
        check(abs(poly_at(pk, Fr(-1, 3))) <= third and abs(poly_at(pk, Fr(0))) <= zero, "Laplace majorant")
    check(1 - Fr(1, 2) - Fr(3, 2) * third > 0, "odd tail")
    check(1 + Fr(1, 2) - Fr(3, 2) * third - 2 * zero > 0, "even tail")
    lp = 5 * (1 + sum((w * t * t for t, w in nu), Fr(0)))
    check(lp == Fr(25, 3), "LP value of tr S^2 is the Welch value 25/3")
    true = sum((mu * mu * t for mu, t in balanced(3, 2)), Fr(0))
    check(true == Fr(17, 2) and true - lp == Fr(1, 6), "true minimum 17/2, gap 1/6")
    a, b = spectrum_poly(balanced(3, 2)), spectrum_poly([(Fr(5, 3), 3)])
    check([y - x for x, y in zip(a, b)] == [0, 0, Fr(1, 12), Fr(7, 54)], "gap polynomial l^2/12 + 7 l^3/54")
    pairs = [(d, k) for d in range(2, 4) for k in range(1, d + 1) if d % k]
    check(pairs == [(3, 2)], "(3,2) is the first pair with k not dividing d")


def sec_stability():
    section("9 stability and perturbed counterexample checks")
    for d in DIMS:
        for den in (7, 50, 1000):
            t = Fr(1, den)
            c, s = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
            vs = cross(d)
            v = [Fr(0)] * d
            v[0], v[1] = c, s
            vs[0] = v
            g, fr = gram(vs), frame(vs)
            n = 2 * d
            smax = max(g[i][j] for i in range(n) for j in range(n) if i != j)
            check(smax == s and s > 0, "perturbation leaves the obtuse cone")
            cen = [sum((u[a] for u in vs), Fr(0)) for a in range(d)]
            dev = frob2(madd(fr, mscale(Fr(2), identity(d)), -1)) + sum((x * x for x in cen), Fr(0))
            check(0 < dev <= 2 * d * (2 * d - 1) * smax * (1 + smax), "cross-polytope stability")
            check(poly_at(esym(fr), Fr(1)) < Fr(3) ** d, "perturbed cross-polytope strictly below 3^d")
            # one Gram entry of the regular simplex moved: no longer realisable in R^d
            h = [[Fr(1) if i == j else Fr(-1, d) for j in range(d + 1)] for i in range(d + 1)]
            h[0][1] = h[1][0] = Fr(-1, d) + t / d
            check(det_gauss(h) != 0, "perturbed simplex Gram matrix leaves R^d")
        # d+1 vectors in R^d that are not a regular simplex are strictly below its determinant
        rng = LCG(83 + d)
        for _ in range(6):
            vs = [unit_rational(rng, d, 3) for _ in range(d + 1)]
            fr = frame(vs)
            tight = fr == mscale(Fr(d + 1, d), identity(d))
            val, best = poly_at(esym(fr), Fr(1)), (1 + Fr(d + 1, d)) ** d
            check((val == best) if tight else (val < best), "simplex is the strict maximiser for N=d+1")
    # Negative-lambda exact-deficit regression test (U = {+-e1, +-e2, e3} in R^3, lambda = -1/3):
    # old max(1, (1+lam*mu_1)/tau) yields 3/16 > 5/27 > log(32/27) [false];
    # fixed max(1, max_i (1+lam*mu_i)/tau) = 3/2 yields 1/8 < 5/32 < log(32/27) [holds].
    vs_neg = [[Fr(1), Fr(0), Fr(0)], [Fr(-1), Fr(0), Fr(0)],
              [Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(-1), Fr(0)],
              [Fr(0), Fr(0), Fr(1)]]
    fr_neg, g_neg = frame(vs_neg), gram(vs_neg)
    check(fr_neg == [[Fr(2), Fr(0), Fr(0)], [Fr(0), Fr(2), Fr(0)], [Fr(0), Fr(0), Fr(1)]], "neg-lambda S=diag(2,2,1)")
    lam_neg, m_neg = Fr(-1, 3), Fr(5, 3)
    tau_neg = 1 + lam_neg * m_neg
    det_s = poly_at(esym(fr_neg), lam_neg)
    det_g = det_gauss([[Fr(1) + lam_neg * g_neg[i][j] if i == j else lam_neg * g_neg[i][j] for j in range(5)] for i in range(5)])
    check(tau_neg == Fr(4, 9) and det_s == Fr(2, 27) and det_g == det_s, "neg-lambda Woodbury det match")
    ratio = (tau_neg ** 3) / det_s
    check(ratio == Fr(32, 27), "neg-lambda log ratio argument 32/27")
    frob_sq = frob2(madd(fr_neg, mscale(m_neg, identity(3)), -1))
    check(frob_sq == Fr(2, 3), "neg-lambda ||S - mI||_F^2 = 2/3")
    mus = (Fr(2), Fr(2), Fr(1))
    denom_old = max(Fr(1), (1 + lam_neg * mus[0]) / tau_neg)
    denom_new = max(Fr(1), max((1 + lam_neg * mu) / tau_neg for mu in mus))
    rhs_old = (lam_neg ** 2) * frob_sq / (2 * (tau_neg ** 2) * denom_old)
    rhs_new = (lam_neg ** 2) * frob_sq / (2 * (tau_neg ** 2) * denom_new)
    check(denom_old == Fr(1) and rhs_old == Fr(3, 16) and (ratio - 1) < rhs_old, "old unguarded deficit fails: log(32/27)<5/27<3/16")
    check(denom_new == Fr(3, 2) and rhs_new == Fr(1, 8) and rhs_new < (1 - 1 / ratio), "fixed max_i deficit holds: 1/8<5/32<log(32/27)")


def main():
    for f in (sec_duality, sec_blocks, sec_lp_identity, sec_sharp, sec_window, sec_obtuse,
              sec_multiblock, sec_gap, sec_stability):
        f()
    for k in sorted(COUNT):
        print("PASS  [" + str(COUNT[k]) + " checks]  " + k)
    print("TOTAL " + str(sum(COUNT.values())) + " exact checks, 0 failures")
    print("ORACLE: ALL PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except OracleFailure as exc:
        print("ORACLE FAILURE: " + str(exc))
        sys.exit(1)
