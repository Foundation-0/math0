#!/usr/bin/env python3
"""Exact verifier for: sup ||G9(A,B,C)||^2 = v = (50053 + 95489 sqrt(2329))/6718464 on the Albert algebra,
C of spin-1 type (spectrum 1,0,-1), A and B arbitrary traceless elements of squared norm 2.

Arithmetic: int, Fraction, integer polynomials, Q(sqrt2329).  No floating-point number is used anywhere.
Every check below is an exact identity or an exact inequality; the written proof is in MANUSCRIPT.md.
Usage: verify_j3o_g9_supremum.py [--only GROUP] [--list] [--fail-fast]
"""
import argparse
import sys
from fractions import Fraction as F

BITS = 5
RESULTS = []
FAILFAST = [False]


class Fail(Exception):
    pass


class Stop(Exception):
    """raised after the first failing check when --fail-fast is given"""


def CHECK(name, ok, count, note=""):
    RESULTS.append((name, bool(ok), int(count), note))
    if FAILFAST[0] and not ok:
        raise Stop(name)


def frac(a, b):
    return F(a, b)


# ------------------------------------------------------------------ integer polynomials
class Poly:
    """polynomial with packed exponents (BITS bits per variable)"""
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = t if t is not None else {}

    @staticmethod
    def var(i):
        return Poly({1 << (BITS * i): 1})

    @staticmethod
    def lift(x):
        return x if isinstance(x, Poly) else Poly({0: x} if x else {})

    def __add__(self, o):
        o = Poly.lift(o)
        a, b = (self.t, o.t) if len(self.t) >= len(o.t) else (o.t, self.t)
        r = dict(a)
        for m, c in b.items():
            s = r.get(m, 0) + c
            if s:
                r[m] = s
            else:
                del r[m]
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.t.items()})

    def __sub__(self, o):
        return self + (-Poly.lift(o))

    def __rsub__(self, o):
        return Poly.lift(o) - self

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({m: c * o for m, c in self.t.items()}) if o else Poly()
        a, b = (self.t, o.t) if len(self.t) <= len(o.t) else (o.t, self.t)
        r = {}
        g = r.get
        for m, c in a.items():
            for n, d in b.items():
                k = m + n
                r[k] = g(k, 0) + c * d
        return Poly({m: c for m, c in r.items() if c})

    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly({0: 1})
        for _ in range(n):
            r = r * self
        return r

    def __eq__(self, o):
        return self.t == Poly.lift(o).t

    __hash__ = None


def exps(m, n):
    return tuple((m >> (BITS * i)) & ((1 << BITS) - 1) for i in range(n))


def subst(p, vals):
    r = 0
    for m, c in Poly.lift(p).t.items():
        t = c
        for x, e in zip(vals, exps(m, len(vals))):
            for _ in range(e):
                t = t * x
        r = t + r
    return r


# ------------------------------------------------------------------ octonions and the Albert algebra
def doubling(n):
    """Cayley-Dickson table: T[i][j] = (sign, k) with e_i e_j = sign e_k"""
    if n == 0:
        return [[(1, 0)]]
    h = doubling(n - 1)
    half = 1 << (n - 1)
    T = [[None] * (2 * half) for _ in range(2 * half)]
    for i in range(half):
        for j in range(half):
            cj = -1 if j else 1
            s, k = h[i][j]
            T[i][j] = (s, k)
            T[half + i][j] = (s * cj, half + k)
            s, k = h[j][i]
            T[i][half + j] = (s, half + k)
            T[half + i][half + j] = (-s * cj, k)
    return T


OCT = doubling(3)


def iszero(a):
    return (not a.t) if isinstance(a, Poly) else a == 0


def omul(x, y):
    r = [0] * 8
    for i in range(8):
        if iszero(x[i]):
            continue
        for j in range(8):
            if iszero(y[j]):
                continue
            s, k = OCT[i][j]
            p = x[i] * y[j]
            r[k] = r[k] + p if s > 0 else r[k] - p
    return r


def oconj(x):
    return [x[0]] + [-c for c in x[1:]]


def unit(k, n=8):
    return [1 if i == k else 0 for i in range(n)]


def add(X, Y):
    return [a + b for a, b in zip(X, Y)]


def sub(X, Y):
    return [a - b for a, b in zip(X, Y)]


def sc(k, X):
    return [k * a for a in X]


def mat(X):
    """X = (d1,d2,d3 | x1,x2,x3), x1 = X23, x2 = X31, x3 = X12"""
    d = [[c] + [0] * 7 for c in X[:3]]
    x1, x2, x3 = X[3:11], X[11:19], X[19:27]
    return [[d[0], x3, oconj(x2)], [oconj(x3), d[1], x1], [x2, oconj(x1), d[2]]]


def br_matrix(X, Y):
    """{X,Y} = XY + YX = 2 X o Y from the 3x3 octonion matrix product"""
    M, N = mat(X), mat(Y)

    def ent(i, j):
        r = [0] * 8
        for k in range(3):
            r = add(r, omul(M[i][k], N[k][j]))
            r = add(r, omul(N[i][k], M[k][j]))
        return r

    return [ent(0, 0)[0], ent(1, 1)[0], ent(2, 2)[0]] + ent(1, 2) + ent(2, 0) + ent(0, 1)


def make_table():
    rows = [[] for _ in range(27)]
    for i in range(27):
        for j in range(27):
            for k, c in enumerate(br_matrix(unit(i, 27), unit(j, 27))):
                if c:
                    rows[i].append((j, k, c))
    return rows


TABLE = make_table()


class Word:
    """element of the free associative ring over Z"""
    __slots__ = ("t",)

    def __init__(self, t):
        self.t = {m: c for m, c in t.items() if c}

    def __add__(self, o):
        r = dict(self.t)
        for m, c in o.t.items():
            r[m] = r.get(m, 0) + c
        return Word(r)

    def __sub__(self, o):
        return self + o * -1

    def __mul__(self, o):
        if isinstance(o, int):
            return Word({m: c * o for m, c in self.t.items()})
        r = {}
        for m, c in self.t.items():
            for n, d in o.t.items():
                r[m + n] = r.get(m + n, 0) + c * d
        return Word(r)

    __rmul__ = __mul__


def br_poly(X, Y):
    """same bilinear map with term-by-term accumulation of polynomials"""
    acc = [{} for _ in range(27)]
    ys = [list(Poly.lift(c).t.items()) for c in Y]
    for i in range(27):
        xt = Poly.lift(X[i]).t
        if not xt:
            continue
        prod = {}
        for j, k, c in TABLE[i]:
            if not ys[j]:
                continue
            if j not in prod:
                q = {}
                g = q.get
                for m, u in xt.items():
                    for n, w in ys[j]:
                        q[m + n] = g(m + n, 0) + u * w
                prod[j] = q
            r = acc[k]
            g = r.get
            for m, u in prod[j].items():
                r[m] = g(m, 0) + c * u
    return [Poly({m: u for m, u in r.items() if u}) for r in acc]


def br(X, Y):
    if len(X) == 1:
        return [X[0] * Y[0] + Y[0] * X[0]]
    if any(isinstance(c, Poly) for c in X) or any(isinstance(c, Poly) for c in Y):
        return br_poly(X, Y)
    r = [0] * 27
    for i in range(27):
        if iszero(X[i]):
            continue
        for j, k, c in TABLE[i]:
            if not iszero(Y[j]):
                r[k] = r[k] + X[i] * Y[j] * c
    return r


def ip(X, Y):
    """tr(X o Y)"""
    r = 0
    for i in range(27):
        if not (iszero(X[i]) or iszero(Y[i])):
            r = r + X[i] * Y[i] * (1 if i < 3 else 2)
    return r


def U4(x, y):
    """4 U_x y"""
    return sub(sc(2, br(x, br(x, y))), br(br(x, x), y))


def T2(x, z, y):
    """2 U_{x,z} y,  U_{x,z} = U_{x+z} - U_x - U_z"""
    return sub(add(br(x, br(z, y)), br(z, br(x, y))), br(br(x, z), y))


def H9x128(x, y, z):
    """128 H9,  H9 = {U_x z, U_{y,x} U_z y^2} - U_x U_z U_{x,y} U_y z"""
    return sub(sc(2, br(U4(x, z), T2(y, x, U4(z, br(y, y))))), U4(x, U4(z, T2(x, y, U4(y, z)))))


def G9x128(x, y, z):
    return sub(H9x128(x, y, z), H9x128(y, x, z))


def H8x64(x, y, z):
    """64 H8,  H8 = {U_x U_y z, z, {x,y}} - U_x U_y U_z {x,y},  {x,y} = 2 x o y"""
    w = br(x, y)
    return sub(sc(2, T2(U4(x, U4(y, z)), w, z)), U4(x, U4(y, U4(z, w))))


def G8x64(x, y, z):
    """64 G8 = 128 grad_z Q8 in the trace metric: with W = x o y and K = [U_y,U_x], grad Q8 = K U_z W - U_{Kz,W} z,
    and the bracket {x,y} = 2W in H8 doubles both terms, so G8 = 2 grad_z Q8; Euler gives <G8,z> = 6 Q8"""
    return sub(H8x64(x, y, z), H8x64(y, x, z))


def Q8x128(a, b, c):
    """128 Q8,  Q8 = <C, [U_B,U_A] U_C (A o B)>"""
    w = U4(c, br(a, b))
    return ip(c, sub(U4(b, U4(a, w)), U4(a, U4(b, w))))


# ------------------------------------------------------------------ complex polynomials
class Cx:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Poly.lift(a)
        self.b = Poly.lift(b)

    def __add__(self, o):
        return Cx(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Cx(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return Cx(-self.a, -self.b)

    def __mul__(self, o):
        if not isinstance(o, Cx):
            return Cx(self.a * o, self.b * o)
        return Cx(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def c(self):
        return Cx(self.a, -self.b)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    __hash__ = None

    def n2(self):
        return self.a * self.a + self.b * self.b


CZ = Cx(0)
JU = 2                       # the complex structure is right multiplication by j = e_2
FRAME = (0, 1, 4, 5)         # ordered complex frame (1, e1, e4, e5); it fixes the volume form, hence the phase of D


def complex_pairs():
    out, used = [], set()
    for k in range(8):
        if k not in used:
            s, m = OCT[k][JU]
            out.append((k, s, m))
            used |= {k, m}
    return out


PAIRS = complex_pairs()


def tocx(x):
    return [Cx(x[k], s * x[m]) for k, s, m in PAIRS]


def fromcx(z):
    x = [0] * 8
    for (k, s, m), w in zip(PAIRS, z):
        x[k], x[m] = w.a, s * w.b
    return x


def rj(x):
    return omul(x, unit(JU))


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def cofactor_columns(cols):
    """K_i with  <K_i, w> = conj(K_i).w = det(columns with column i replaced by w)"""
    out = []
    for i in range(4):
        cs = [j for j in range(4) if j != i]
        k = []
        for r in range(4):
            rows = [x for x in range(4) if x != r]
            d = det3([[cols[j][x] for j in cs] for x in rows])
            k.append((d if (i + r) % 2 == 0 else -d).c())
        out.append(k)
    return out


def herm(u, w):
    """conj(u).w"""
    r = CZ
    for a, b in zip(u, w):
        r = r + a.c() * b
    return r


# ------------------------------------------------------------------ Q(sqrt2329)
class Q2:
    __slots__ = ("a", "b")
    D = 2329

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Q2) else Q2(o)))

    def __mul__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a * o.a + self.D * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return 1 if (a > 0 or b > 0) else 0
        if a <= 0 and b <= 0:
            return -1
        d = a * a - self.D * b * b
        return (1 if d > 0 else -1) if a > 0 else (1 if d < 0 else -1)

    def __eq__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return self.a == o.a and self.b == o.b

    __hash__ = None


V = Q2(F(50053, 6718464), F(95489, 6718464))
VLO = F(6933, 10000)                                   # rational lower bound of v used in the strict steps
X0 = Q2(F(5, 128), F(1, 128))                          # (5 + sqrt2329)/128
SMAX, MMAX, YMAX = X0 * F(4, 3), F(2, 3), (Q2(1) - X0) * F(2, 3)
SHARE = (F(3, 10), F(2, 5), F(3, 10))                  # splitting of the determinant deficit over slots 1,2,3


# ================================================================== group N: definition and normalisation
def group_N():
    v = [Poly.var(i) for i in range(16)]
    x, y = v[:8], v[8:]
    n = [sum((c * c for c in w), Poly()) for w in (x, y, omul(x, y))]
    CHECK("N.octonion_norm_is_multiplicative", n[2] == n[0] * n[1], 16)

    X, Y, Z = ([Word({c: 1})] for c in "xyz")
    h9, h8 = H9x128(X, Y, Z)[0], H8x64(X, Y, Z)[0]
    CHECK("N.free_H9_word_coefficients", h9.t == {"xzxxzyyzy": 128, "yzyyzxxzx": 128}, 2,
          "128 H9 = 128 (xzxxzyyzy + yzyyzxxzx)")
    CHECK("N.free_H8_word_coefficients", h8.t == {"xyzyxzxy": 64, "yxzxyzyx": 64}, 2,
          "64 H8 = 64 (xyzyxzxy + yxzxyzyx)")
    CHECK("N.G8_G9_vanish_on_free_associative_ring", not G9x128(X, Y, Z)[0].t and not G8x64(X, Y, Z)[0].t, 2)

    trip = sample_triples(4)
    ok = all([F(c, 128) for c in G9x128(*t)] == oracle_G9(*t) for t in trip)
    CHECK("N.G9x128_is_128_times_textbook_G9", ok and any(G9x128(*trip[0])), len(trip),
          "independent rational evaluation of the textbook definition with X o Y = (XY+YX)/2")
    ok = all([F(c, 64) for c in G8x64(*t)] == oracle_G8(*t) for t in trip)
    CHECK("N.G8x64_is_64_times_textbook_G8", ok and any(G8x64(*trip[0])), len(trip))

    ok = True
    for a, b, c in trip:
        g, q, s = G9x128(a, b, c), Q8x128(a, b, c), [sum(t[:3]) for t in (a, b, c)]
        ok = ok and q != 0 and ip(g, [1] * 3 + [0] * 24) == 6 * q and ip(g, a) == 4 * s[0] * q
        ok = ok and ip(g, b) == 4 * s[1] * q and ip(g, c) == 0
        # G9 = A o G8(B,C,A) + B o G8(C,A,B) - C o G8(A,B,C);  128 G9 = sum br(A, 64 G8)
        r = sub(add(br(a, G8x64(b, c, a)), br(b, G8x64(c, a, b))), br(c, G8x64(a, b, c)))
        ok = ok and r == g and ip(G8x64(a, b, c), c) == 3 * q
    CHECK("N.trace_pairings_and_G8_relation_on_sample", ok, 5 * len(trip),
          "sampled; polynomial proof in group R: <G9,I>=6Q8, <G9,A>=4tr(A)Q8, <G9,B>=4tr(B)Q8, <G9,C>=0, <G8,C>=6Q8")
    # Q8 is cubic in C, so Q8(C+Z) - Q8(C-Z) - 2 Q8(Z) = 2 dQ8[Z];  <64 G8, Z> = 128 dQ8[Z] for all 27 basis directions Z
    a, b, c = trip[0]
    ok = 0
    for i in range(27):
        z = unit(i, 27)
        ok += 2 * ip(G8x64(a, b, c), z) == Q8x128(a, b, add(c, z)) - Q8x128(a, b, sub(c, z)) - 2 * Q8x128(a, b, z)
    CHECK("N.G8x64_is_128_times_gradient_of_Q8", ok == 27, 27, "G8x64 = 64 G8 = 128 grad_C Q8 in the trace metric, one sample triple")


# ================================================================== group R: relations as polynomial identities
def group_R():
    """C diagonal, slots of B equal to (s, t, u + v e1), A arbitrary.  F4 moves every triple to this slice."""
    v = [Poly.var(i) for i in range(37)]
    B = v[0:3] + [v[3]] + [0] * 7 + [v[4]] + [0] * 7 + [v[5], v[6]] + [0] * 6
    A, C = v[7:34], v[34:37] + [0] * 24
    g, q = G9x128(A, B, C), Q8x128(A, B, C)
    gc = G8x64(A, B, C)
    ok = [ip(g, [1] * 3 + [0] * 24) == 6 * q, ip(gc, C) == 3 * q, Poly.lift(ip(g, C)) == 0,
          ip(g, A) == 4 * sum(A[:3], Poly()) * q, ip(g, B) == 4 * sum(B[:3], Poly()) * q]
    CHECK("R.trace_pairings_on_slice", ok == [True] * 5 and bool(q.t), 5,
          "<G9,I>=6Q8, <G8,C>=6Q8, <G9,C>=0, <G9,A>=4tr(A)Q8, <G9,B>=4tr(B)Q8 in 37 variables")
    r = sub(add(br(A, G8x64(B, C, A)), br(B, G8x64(C, A, B))), br(C, gc))
    CHECK("R.cyclic_vector_identity_on_slice", all(Poly.lift(x) == y for x, y in zip(r, g)), 27,
          "G9 = A o G8(B,C,A) + B o G8(C,A,B) - C o G8(A,B,C) in 37 variables")


# ================================================================== group S: the slice
def gauge_point():
    v = [Poly.var(i) for i in range(39)]
    r, al, be = v[0], v[1:4], v[4:7]
    a1, b1, a3c, b3c = v[7:15], v[15:23], v[23:31], v[31:39]
    A = al + a1 + [r * c for c in unit(0)] + oconj(a3c)
    B = be + b1 + [r * c for c in unit(JU)] + oconj(b3c)
    return r, al, be, a1, b1, a3c, b3c, A, B


CDIAG = [1, 0, -1] + [0] * 24


def group_T():
    v = [Poly.var(i) for i in range(34)]
    B = v[0:3] + [v[3]] + [0] * 7 + [v[4]] + [0] * 7 + [v[5], v[6]] + [0] * 6
    A = v[7:34]
    CHECK("T.shear_invariance_on_the_slice", G9x128(add(A, B), B, CDIAG) == G9x128(A, B, CDIAG), 34,
          "G9(A+B,B,C) = G9(A,B,C), hence G9 depends on A,B only through SL2-invariants")


def group_S():
    CHECK("S.ordered_complex_frame", tuple(k for k, _, _ in PAIRS) == FRAME
          and [rj(unit(k)) for k in FRAME] == [unit(2), unit(3), sc(-1, unit(6)), sc(-1, unit(7))], 4,
          "frame (1,e1,e4,e5), times j = e2: (e2,e3,-e6,-e7); D is the determinant in this order")
    r, al, be, a1, b1, a3c, b3c, A, B = gauge_point()
    g = G9x128(A, B, CDIAG)
    p1, m1 = tocx(add(a1, rj(b1))), tocx(sub(a1, rj(b1)))
    p3, m3 = tocx(add(a3c, rj(b3c))), tocx(sub(a3c, rj(b3c)))
    K = cofactor_columns([p1, m1, p3, m3])
    D = herm(K[0], p1)
    e1, e3 = Cx(al[0], be[0]), Cx(al[2], be[2])
    e2 = -(e1 + e3)
    y = r * r
    q = y * D.b
    CHECK("S.diagonal_of_G9", [Poly.lift(c) for c in g[:3]] == [-128 * q, -512 * q, -128 * q], 3,
          "diag G9 = -q(1,4,1), q = y Im D")
    mi = Cx(0, -1)

    def slot(e, Ka, Kb, Kc):
        return [mi * (e.c() * Ka[k] + e * Kb[k] + Kc[k] * (2 * r)) * y * 128 for k in range(4)]

    CHECK("S.slot1_of_G9", tocx(g[3:11]) == slot(e3, K[0], K[1], K[3]), 8,
          "-i y (conj(e3) K0 + e3 K1 + 2 sqrt(y) K3)")
    CHECK("S.slot3_of_G9", tocx(oconj(g[19:27])) == slot(e1, K[2], K[3], K[0]), 8,
          "-i y (conj(e1) K2 + e1 K3 + 2 sqrt(y) K0)")

    def ell(terms):
        out = []
        for k in range(8):
            s = CZ
            for vec, KK in terms:
                s = s + herm(KK, tocx(omul(fromcx(vec), unit(k))))
            out.append(s)
        return out

    lb, la = ell([(m1, K[2]), (p1, K[3])]), ell([(m3, K[0]), (p3, K[1])])
    o1, o3 = ell([(m1, K[0]), (p1, K[1])]), ell([(m3, K[2]), (p3, K[3])])
    ok = 0
    for k in range(8):
        if k == 0:
            ok += 2 * g[11] == 128 * r * D.b * e2.a
        elif k == JU:
            ok += 2 * g[11 + JU] == 128 * r * D.b * e2.b
        else:
            rhs = (lb[k] - la[k]).b * y * 2 - (e2.c() * o1[k] - e2 * o3[k]).b * r
            ok += 4 * g[11 + k] == rhs * -128
    CHECK("S.slot2_of_G9", ok == 8, 8, "-(y/2) Im(b-a) + (sqrt(y)/4) Im(conj(e2) o1 - e2 o3), and (sqrt(y)/2) Im(D) e2")

    # norms and the 2x2 Gram matrix
    t = sum((z.n2() for z in p1 + m1), Poly())
    nn = lambda x: sum((c * c for c in x), Poly())
    ab = sum((c * d for c, d in zip(a1, b1)), Poly())
    G01 = herm(p1, m1)
    CHECK("S.column_norms", t == 2 * (nn(a1) + nn(b1)) and G01.a == nn(a1) - nn(b1)
          and (G01.b == 2 * ab or G01.b == -2 * ab), 3,
          "|p1|^2+|m1|^2 = 2 tr S1 and <p1,m1> = S11 - S22 +- 2i S12, so |p1|^2|m1|^2-|<p1,m1>|^2 = 4 det S1 - mu1^2")
    G23 = herm(p3, m3)
    ab3 = sum((c * d for c, d in zip(a3c, b3c)), Poly())
    CHECK("S.same_orientation_in_slots_1_and_3", G23.a == nn(a3c) - nn(b3c)
          and ((G01.b == 2 * ab) == (G23.b == 2 * ab3)), 2)
    # e^T adj(S) e form: |e|^2(|p|^2+|m|^2) - 2 Re(<p,m> e^2) = 4 e^T adj(S1) e
    d, h = al[2], be[2]
    e = Cx(d, h)
    lhs = e.n2() * t - (G01 * e * e).a * 2
    CHECK("S.adjugate_form", lhs == 4 * (d * d * nn(b1) + h * h * nn(a1) - 2 * d * h * ab), 1,
          "|e m-conj(e) p| form equals 4 e^T adj(S1) e")


# ================================================================== group P: bivector pairings and principal angles
def wedge(u, w):
    return {(i, j): u[i] * w[j] - u[j] * w[i] for i in range(4) for j in range(i + 1, 4)}


def bv_add(*bs):
    out = {}
    for b in bs:
        for k, z in b.items():
            out[k] = out.get(k, CZ) + z
    return out


def bv_scale(z, b):
    return {k: z * w for k, w in b.items()}


def bv_herm(a, b):
    """conj(a).b, conjugate-first like herm"""
    r = CZ
    for k in a:
        r = r + a[k].c() * b[k]
    return r


def bv_dot(a, b):
    """a ^ b against the volume form, symmetric complex-bilinear"""
    r = CZ
    for (i, j), z in a.items():
        k, m = [x for x in range(4) if x not in (i, j)]
        sg = 1 if (i, j, k, m) in ((0, 1, 2, 3), (0, 3, 1, 2), (1, 2, 0, 3), (2, 3, 0, 1)) else -1
        r = r + z * b[(k, m)] * sg
    return r


NV = 20
PAIRSIGN = -1                # sign of the volume form for the chosen complex coordinates


def reduce_tau(p):
    """use tau_i^2 = 1 - rho_i^2 (variables 16,17 = rho; 18,19 = tau)"""
    p = Poly.lift(p)
    for rho, tau in ((16, 18), (17, 19)):
        out = {}
        for m, c in p.t.items():
            h = ((m >> (BITS * tau)) & 31) >> 1
            m -= (2 * h) << (BITS * tau)
            for k in range(h + 1):                             # (1 - rho^2)^h
                key = m + ((2 * k) << (BITS * rho))
                out[key] = out.get(key, 0) + c * binom(h, k) * (-1 if k % 2 else 1)
        p = Poly({m: c for m, c in out.items() if c})
    return p


def ceq(a, b):
    return not reduce_tau(a.a - b.a).t and not reduce_tau(a.b - b.b).t


def req(a, b):
    return not reduce_tau(Poly.lift(a) - Poly.lift(b)).t


def group_P():
    # l(v^K)(x) = <K, v x>; six directions x orthogonal to 1 and j
    six = [k for k in range(8) if k not in (0, JU)]

    def ell(vec, KK):
        return [herm(KK, tocx(omul(fromcx(vec), unit(k)))) for k in six]

    e = [[Cx(1 if i == k else 0) for i in range(4)] for k in range(4)]
    f = [[Cx(0, 1 if i == k else 0) for i in range(4)] for k in range(4)]
    ok = n = 0
    vecs = e + f
    L = [[ell(p, q) for q in vecs] for p in vecs]
    W = [[wedge(p, q) for q in vecs] for p in vecs]
    for i in range(8):
        for j in range(8):
            for k in range(8):
                for m in range(8):
                    if (i % 4, j % 4) > (k % 4, m % 4):
                        continue
                    a, b = L[i][j], L[k][m]
                    # l is conjugate linear in the bivector v ^ K
                    wa, wb = W[i][j], W[k][m]
                    h = d = CZ
                    for s, t in zip(a, b):
                        h, d = h + s * t.c(), d + s * t
                    n += 1
                    ok += h == bv_herm(wa, wb) * 2 and d == bv_dot(wa, wb).c() * PAIRSIGN * 2
    CHECK("P.pairing_of_the_six_components", ok == n and n > 2000, n,
          "sum l(b) conj l(g) = 2 <b,g>, sum l(b) l(g) = %d conj(b.g)" % (2 * PAIRSIGN))

    v = [Poly.var(i) for i in range(NV)]
    cv = [Cx(v[2 * i], v[2 * i + 1]) for i in range(8)]
    A1, A3 = [cv[0:2], cv[2:4]], [cv[4:6], cv[6:8]]          # rows: principal vectors; columns: p,m
    rho, tau = v[16:18], v[18:20]
    p1, m1 = ([A1[0][c], A1[1][c], CZ, CZ] for c in (0, 1))
    p3, m3 = ([A3[0][c] * rho[0], A3[1][c] * rho[1], A3[0][c] * tau[0], A3[1][c] * tau[1]] for c in (0, 1))
    K = cofactor_columns([p1, m1, p3, m3])
    al1 = A1[0][0] * A1[1][1] - A1[0][1] * A1[1][0]
    al3 = A3[0][0] * A3[1][1] - A3[0][1] * A3[1][0]
    D = herm(K[0], p1)
    tt = tau[0] * tau[1]
    CHECK("P.determinant_in_principal_angles", ceq(D, al1 * al3 * tt), 1, "|D|^2 = e n (1-Delta)")
    e_, n_ = al1.n2(), al3.n2()

    def sig(P, Q):                                           # P sigma_z Q^*
        return [[P[i][0] * Q[j][0].c() - P[i][1] * Q[j][1].c() for j in (0, 1)] for i in (0, 1)]

    H1, H3, B = sig(A1, A1), sig(A3, A3), sig(A1, A3)
    mu = [sum((A[i][0].n2() - A[i][1].n2() for i in (0, 1)), Poly()) for A in (A1, A3)]       # 2 mu1, 2 mu3
    dt = [H[0][0] * H[1][1] - H[0][1] * H[1][0] for H in (H1, H3)]
    CHECK("P.trace_and_determinant_of_H", all((H[0][0] + H[1][1]) == Cx(m) for H, m in zip((H1, H3), mu))
          and dt[0] == Cx(-e_) and dt[1] == Cx(-n_), 4, "eigenvalues mu +- sigma, so the norm is h = |mu| + sigma")
    B2 = sum((B[i][j].n2() for i in (0, 1) for j in (0, 1)), Poly())
    nn = lambda u: sum((z.n2() for z in u), Poly())
    P1, M1, P3, M3 = [[A[0][c], A[1][c]] for A in (A1, A3) for c in (0, 1)]
    CHECK("P.norm_of_B", B2 == nn(P1) * nn(P3) + nn(M1) * nn(M3) - (herm(P1, M1) * herm(P3, M3).c()).a * 2, 1)

    b = bv_add(wedge(m1, K[2]), wedge(p1, K[3]))
    a = bv_add(wedge(m3, K[0]), wedge(p3, K[1]))
    g1 = bv_add(wedge(m1, K[0]), wedge(p1, K[1]))
    g3 = bv_add(wedge(m3, K[2]), wedge(p3, K[3]))
    nb = sum((B[i][j].n2() * (1 - rho[j] * rho[j]) for i in (0, 1) for j in (0, 1)), Poly())
    na = sum((B[i][j].n2() * (1 - rho[i] * rho[i]) for i in (0, 1) for j in (0, 1)), Poly())
    CHECK("P.norms_of_a_and_b", req(bv_herm(b, b).a, e_ * nb) and req(bv_herm(a, a).a, n_ * na), 2,
          "|b|^2 <= e|B|^2, |a|^2 <= n|B|^2")
    CHECK("P.squares_of_a_and_b", ceq(bv_dot(b, b).c() * PAIRSIGN, D * e_ * -2)
          and ceq(bv_dot(a, a).c() * PAIRSIGN, D * n_ * -2), 2,
          "|Im l(b)|^2 = |b|^2 + 2 e Re D, |Im l(a)|^2 = |a|^2 + 2 n Re D")

    # eight cross pairings: each equals a unit-modulus-times-alpha multiple of sum B_ij X_ij
    def form(X):
        s = CZ
        for i in (0, 1):
            for j in (0, 1):
                s = s + B[i][j] * X[i][j]
        return s

    def cof(H, i, j):
        z = H[1 - i][1 - j]
        return z if i == j else -z

    R = (0, 1)
    Bs = [[B[j][i].c() for j in R] for i in R]                # exchanging slots 1 and 3 turns B into B^*

    def form(BB, X):
        s = CZ
        for i in R:
            for j in R:
                s = s + BB[i][j] * X(i, j)
        return s

    def cof(H, i, j):
        z = H[1 - i][1 - j]
        return z if i == j else -z

    near = lambda H: lambda i, j: H[j][i] * (rho[1 - j] * tau[j] * tau[j])
    near_c = lambda H: lambda i, j: cof(H, i, j) * (rho[j] * tt)
    far = lambda H: lambda i, j: H[j][i] * (rho[i] * tau[j] * tau[j])
    far_c = lambda H: lambda i, j: cof(H, i, j) * (rho[1 - i] * tt)
    c1, c3 = al1.c(), al3.c()
    table = [
        ("g1,b", bv_herm(g1, b), c1 * al3, -form(B, near(H1))),
        ("b.g1", bv_dot(b, g1), c1 * c3, form(B, near_c(H1))),
        ("g3,b", bv_herm(g3, b), c1 * al1, form(B, far(H3))),
        ("b.g3", bv_dot(b, g3), c1 * c1, -form(B, far_c(H3))),
        ("g1,a", bv_herm(g1, a), c3 * al3, form(Bs, far(H1))),
        ("a.g1", bv_dot(a, g1), c3 * c3, -form(Bs, far_c(H1))),
        ("g3,a", bv_herm(g3, a), c3 * al1, -form(Bs, near(H3))),
        ("a.g3", bv_dot(a, g3), c1 * c3, form(Bs, near_c(H3)))]
    CHECK("P.eight_cross_pairings", [ceq(val, pre * f) for _, val, pre, f in table] == [True] * 8, 8,
          "each is alpha-factor * sum B_ij X_ij with |X| <= h sqrt(Delta)")

    # gamma1 = main + extra
    main = al3.c() * tt * Cx(mu[0])
    g1m = {k: (main if k == (0, 1) else CZ) for k in g1}
    s0 = [s for s in (1, -1) if all(ceq(g1[k], g1m[k] * s) for k in ((0, 1), (2, 3)))]
    ext = sum((g1[k].n2() for k in g1 if k not in ((0, 1), (2, 3))), Poly())
    want = n_ * sum((H1[i][j].n2() * rho[1 - j] * rho[1 - j] * tau[j] * tau[j] for i in R for j in R), Poly())
    CHECK("P.gamma1_main_plus_extra", len(s0) == 1 and req(ext, want), 2)
    main3 = al1.c() * tt * Cx(mu[1])
    o31, o32 = [Cx(rho[0]), CZ, Cx(tau[0]), CZ], [CZ, Cx(rho[1]), CZ, Cx(tau[1])]
    w3 = wedge(o31, o32)
    best = []
    for s in (1, -1):
        diff = bv_add(g3, bv_scale(main3 * -s, w3))
        want = e_ * sum((H3[i][j].n2() * rho[1 - j] * rho[1 - j] * tau[j] * tau[j] for i in R for j in R), Poly())
        best.append(req(bv_herm(diff, diff).a, want))
    CHECK("P.gamma3_main_plus_extra", any(best), 2)

    # slot 1 and 3: Gram matrix and cross term
    for nm, (i, j, k), (Ax, Az), pre, col in (("1", (0, 1, 3), (A1, A3), n_, 0), ("3", (2, 3, 0), (A3, A1), e_, 1)):
        # K_i,K_j Gram = n * adj of a Schur complement: |s K_i + t K_j|^2 <= n |adj(A)^* (s,t)|^2 with explicit deficit
        lhs = [[herm(K[a_], K[b_]) for b_ in (i, j)] for a_ in (i, j)]
        adjA = [[Ax[1][1], -Ax[0][1]], [-Ax[1][0], Ax[0][0]]]  # rows: columns p,m ; entries: principal index
        ok2 = True
        for a_ in R:
            for b_ in R:
                t = CZ
                for h in R:
                    t = t + adjA[a_][h] * adjA[b_][h].c() * (tau[1 - h] * tau[1 - h])
                ok2 = ok2 and ceq(lhs[a_][b_], t * pre)
        CHECK("P.slot%s_quadratic_form" % nm, ok2, 4, "<K_i,K_j> = weight * sum_h adj_ih conj(adj_jh) tau_h'^2")
        adjZ = [[Az[1][1], -Az[0][1]], [-Az[1][0], Az[0][0]]]
        kk = k - (2 if k > 1 else 0)
        ok2 = True
        for a_, src in enumerate((i, j)):
            t = CZ
            for h in R:
                t = t + adjZ[kk][h] * adjA[a_][h].c() * (rho[h] * tau[1 - h] * tau[1 - h])
            pr = (al1 * al3.c()) if nm == "1" else (al1.c() * al3)
            ok2 = ok2 and ceq(herm(K[k], K[src]), -(pr * t))
        CHECK("P.slot%s_cross_term" % nm, ok2, 2, "|<K_k,V>|^2 <= e n Delta c F")


# ================================================================== group I: scalar inequalities
def bernstein_nonneg(p, depth=0, limit=9):
    """p: dict (i,j)->Fraction polynomial on [0,1]^2; True if Bernstein coefficients after subdivision are >= 0"""
    if not any(p.values()):
        return True
    dx = max(k[0] for k in p)
    dy = max(k[1] for k in p)
    M = [[p.get((i, j), F(0)) for j in range(dy + 1)] for i in range(dx + 1)]
    M = [to_bern(row) for row in M]
    cols = [to_bern([M[i][j] for i in range(dx + 1)]) for j in range(dy + 1)]
    return bern_rec([[cols[j][i] for j in range(dy + 1)] for i in range(dx + 1)], depth, limit)


def binom(n, k):
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def to_bern(c):
    n = len(c) - 1
    return [sum((c[k] * F(binom(i, k), binom(n, k)) for k in range(i + 1)), F(0)) for i in range(n + 1)]


def split(c):
    left, right, row = [], [], list(c)
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(a + b) * F(1, 2) for a, b in zip(row, row[1:])]
    return left, right[::-1]


BOXES = [0]


def bern_rec(M, depth, limit):
    BOXES[0] += 1
    if all(x >= 0 for r in M for x in r):
        return True
    if min(M[0][0], M[0][-1], M[-1][0], M[-1][-1]) < 0 or depth >= limit:
        return False
    if depth % 2 == 0:
        a, b = zip(*[split(r) for r in M])
        return bern_rec([list(r) for r in a], depth + 1, limit) and bern_rec([list(r) for r in b], depth + 1, limit)
    T = [split([r[j] for r in M]) for j in range(len(M[0]))]
    a = [[T[j][0][i] for j in range(len(T))] for i in range(len(M))]
    b = [[T[j][1][i] for j in range(len(T))] for i in range(len(M))]
    return bern_rec(a, depth + 1, limit) and bern_rec(b, depth + 1, limit)


def as2(p):
    return {exps(m, 2): F(c) for m, c in Poly.lift(p).t.items()}


def group_I():
    u, w = Poly.var(0), Poly.var(1)
    one = Poly({0: 1})
    CHECK("I.VLO_below_v", (V - VLO).sign() > 0 and 3 * VLO > 2, 2, "v > 6933/10000 > 2/3")
    Dl = u + w - u * w
    cu, cw = one - u, one - w
    fam = [w * cu ** 2 + u * cw ** 2, (u + w) * cu * cw, u * cw + w * cu, u * cw ** 2, w * cu ** 2, u, w]
    CHECK("I.angle_weights_at_most_Delta", all(bernstein_nonneg(as2(Dl - f)) for f in fam), len(fam),
          "Delta = 1-(1-rho1^2)(1-rho2^2)")
    CHECK("I.diagonal_angle_weight", Dl - (u * cu ** 2 + w * cw ** 2) == u * u * cu + w * w * cw + (u - w) ** 2 + u * w, 1,
          "all four summands are nonnegative")

    # Re D elimination: (A1^2/18) - (2 A1 R - 18 R^2) = 18 (R - A1/18)^2
    CHECK("I.phase_elimination", u * u * F(1, 18) - (2 * u * w - 18 * w * w) == 18 * (w - u * F(1, 18)) ** 2, 1)

    # core on the balanced face; variables s,m,alpha,beta
    s, m, al, be, y = (Poly.var(i) for i in range(5))
    a, d, b, c = s * (1 + al), s * (1 - al), m * (1 + be), m * (1 - be)
    core = 18 * a * b * c * d + F(1, 18) * (a * b + c * d) ** 2 + (a * b + c * d) * (a * c + b * d) + 8 * y * b * c * (a + d)
    t = al * be
    want = s * s * m * m * (18 * (1 - al * al) * (1 - be * be) + F(2, 9) * (1 + t) ** 2 + 4 * (1 - t * t)) + 16 * y * s * m * m * (1 - be * be)
    CHECK("I.core_in_symmetric_variables", core == want, 1)
    CHECK("I.product_of_asymmetries", (1 - t) ** 2 - (1 - al * al) * (1 - be * be) == (al - be) ** 2
          and (1 + t) ** 2 - (1 - al * al) * (1 - be * be) == (al + be) ** 2, 2)
    x = Poly.var(0)
    g = F(200, 9) - (18 * (1 - x) ** 2 + F(2, 9) * (1 + x) ** 2 + 4 * (1 - x * x))
    CHECK("I.core_asymmetry_bound", g == x * (F(320, 9) - F(128, 9) * x), 1, "nonnegative on [0,1]")
    # slopes in P, t1, t3:  4 A1 y^2 <= w0^2 and 8 y^2 n <= 2 w0^2, from y*T <= (y+T)^2/4
    CHECK("I.slope_inequality", (y + s) ** 2 - 4 * y * s == (y - s) ** 2 and 3 * VLO > 2, 2)

    # one-variable maximum
    f = x * (1 - x) ** 2 * (16 * x + 9)
    k = F(2048, 6561)
    phi = F(8, 9) * (F(2, 3) * (1 - x)) ** 2 * F(4, 9) * (F(4, 3) * x) * (25 * F(4, 3) * x + 18 * F(2, 3) * (1 - x))
    CHECK("I.core_as_one_variable_quartic", phi == k * f, 1)
    fx0 = X0 * (Q2(1) - X0) * (Q2(1) - X0) * (X0 * 16 + 9)
    CHECK("I.v_is_the_maximum_value", fx0 * k == V, 1)
    # f(x0) - f(x) = -(x-x0)^2 (16 x^2 + b x + c)
    b1 = X0 * 32 - 23
    c1 = X0 * X0 * 48 - X0 * 46 - 2
    cf = [Q2(0), Q2(9), Q2(-2), Q2(-23), Q2(16)]             # f coefficients
    sq = [X0 * X0, X0 * -2, Q2(1)]
    quad = [c1, b1, Q2(16)]
    pr = [Q2(0)] * 5
    for i in range(3):
        for j in range(3):
            pr[i + j] = pr[i + j] + sq[i] * quad[j]
    pr[0] = pr[0] + fx0
    CHECK("I.square_certificate_for_the_quartic", all(p == q for p, q in zip(pr, cf))
          and as1(f) == [0, 9, -2, -23, 16] and c1.sign() < 0 and (b1 + c1 + 16).sign() < 0, 5,
          "f(x0)-f(x) = (x-x0)^2 * (positive on [0,1])")
    CHECK("I.maximiser_parameters_positive", all(z.sign() > 0 for z in (SMAX, YMAX, Q2(1) - X0))
          and SMAX + YMAX * 2 == F(4, 3), 3)

    # slots 1 and 3: Y^2(1-Y)(32 + kY) * 4/27 <= 3v/2
    for i in (0, 2):
        kk = F(32, 9) * F(SHARE[i].denominator, SHARE[i].numerator) * 4
        mx = 32 * F(4, 27) + (kk - 32) * F(27, 256)
        CHECK("I.slot%d_one_variable_bound" % (i + 1), kk > 32 and mx * F(4, 27) < F(3, 2) * VLO, 1)
    g1 = F(4, 27) - x * x * (1 - x)
    g2 = F(27, 256) - x ** 3 * (1 - x)
    CHECK("I.elementary_maxima", g1 == (x - F(2, 3)) ** 2 * (x + F(1, 3))
          and g2 == (x - F(3, 4)) ** 2 * (x * x + F(1, 2) * x + F(3, 16)), 2)

    # trigonometric constants 4/3 and 27/4
    CHECK("I.constant_four_thirds", F(4, 3) - (F(1, 4) * (1 + x) ** 2 + 1 - x * x) == F(3, 4) * (x - F(1, 3)) ** 2, 1)
    CHECK("I.constant_27_over_4", F(27, 4) - 4 * (1 - x) * (1 + x) ** 3 == 4 * (x - F(1, 2)) ** 2 * (x * x + 3 * x + F(11, 4)), 1)
    CHECK("I.slot2_quadratic_constant", F(1, 2) * F(4, 3) + F(1, 4) * F(27, 4) == C_Q2, 1)

    # W bound
    T, G = Poly.var(0), Poly.var(1)
    CHECK("I.W_free_maximum", F(108, 361) * T ** 3 - (4 * T * G ** 2 - F(152, 27) * G ** 3)
          == F(152, 27) * (G - F(9, 19) * T) ** 2 * (G + F(9, 38) * T), 1)
    # k(x) = 4x^2 - (56/5)x^4: k >= 108/361 on [9/19,1/2]; and (152/27) x^3 >= (56/5) x^4 for x <= 1/2
    lo, hi = F(9, 19), F(1, 2)
    kx = lambda z: 4 * z * z - F(56, 5) * z ** 4
    CHECK("I.W_uniform_bound", kx(lo) >= F(108, 361) and kx(hi) >= F(108, 361) and F(152, 27) >= F(56, 5) * hi, 3,
          "k is a quadratic concave in x^2")

    # final two-variable inequality for slot 2
    P, U = Poly.var(0), Poly.var(1)
    DD = 1 + P - 2 * P * U
    gg = (1 - U) * (1 - P * U)
    g4 = gg * gg
    z = U * g4
    s2 = SHARE[1]
    lead = 18 * (1 - s2) + F(72, 17)
    coreD = DD * (VLO - lead * P * U * U * g4 - 32 * P * U ** 3 * DD * gg) + F(448, 5) * P * P * U ** 3 * g4
    J = (F(3, 2) * VLO - C_Q2 * z) * coreD - F(27, 8) * 4 * DD * z * P * U * U * g4
    BOXES[0] = 0
    ok = bernstein_nonneg(as2(J - F(1, 100) * DD))
    CHECK("I.slot2_two_variable_inequality", ok, 1, "Bernstein certificate on [0,1]^2 with %d boxes" % BOXES[0])
    CHECK("I.slot2_bracket_positive", F(3, 2) * VLO - C_Q2 * F(4, 27) > 0, 1)
    CHECK("I.A1_quadratic_maximum", F(72, 17) * T * T - (4 * G * T - F(17, 18) * G * G) == F(17, 18) * (G - F(36, 17) * T) ** 2, 1)
    bad = {(0, 0): F(1, 5), (1, 0): F(-1), (2, 0): F(1), (0, 1): F(1, 100)}          # x^2 - x + 1/5 + y/100
    CHECK("I.bernstein_test_rejects_a_negative_polynomial", not bernstein_nonneg(bad)
          and bernstein_nonneg({(0, 0): F(26, 100), (1, 0): F(-1), (2, 0): F(1)}), 2)
    CHECK("I.shares_sum_to_one", sum(SHARE) == 1 and min(SHARE) > 0, 3)


C_Q2 = F(113, 48)


def as1(p):
    d = {exps(m, 1)[0]: c for m, c in Poly.lift(p).t.items()}
    return [d.get(i, 0) for i in range(max(d) + 1)]


# ================================================================== group C: arbitrary traceless C, bound 3v
def group_C():
    v = [Poly.var(i) for i in range(36)]
    A = v[0:3] + [v[3]] + [0] * 7 + [v[4]] + [0] * 7 + [v[5], v[6]] + [0] * 6
    B = v[7:34]
    c1, c2 = v[34], v[35]
    c3 = -(c1 + c2)
    dg = lambda *c: list(c) + [0] * 24
    g = G9x128(A, B, dg(c1, c2, c3))
    g1, g2, g3 = (G9x128(A, B, dg(*c)) for c in SPIN1)
    d1, d2, d3 = (c1 - c2) * (c1 - c3), (c2 - c1) * (c2 - c3), (c3 - c1) * (c3 - c2)
    ok = [2 * g[k] == -(d1 * (c3 * g2[k] + c2 * g3[k])) for k in range(3, 11)]
    ok += [2 * g[k] == d2 * (c1 * g3[k] - c3 * g1[k]) for k in range(11, 19)]
    ok += [2 * g[k] == d3 * (c2 * g1[k] + c1 * g2[k]) for k in range(19, 27)]
    CHECK("C.slots_from_three_spin1_values", ok == [True] * 24, 24,
          "G9 at diag(c) is a combination of its values at (0,1,-1), (1,0,-1), (1,-1,0)")
    pi = [(c2 - c3) * (c1 * c1 + 2 * c2 * c3), (c3 - c1) * (c2 * c2 + 2 * c3 * c1), (c1 - c2) * (c3 * c3 + 2 * c1 * c2)]
    CHECK("C.diagonal_from_one_value", all(g[k] == g2[0] * pi[k] for k in range(3)) and g2[1] == 4 * g2[0]
          and g1[0] * g1[0] == 16 * g2[0] * g2[0], 5)
    # |c|^2/2 = N;  need  3/2 (|g1|^2 + |g2|^2) N^3 - |G9(c)|^2 >= 0 for c = (1,b,-1-b), 0 <= b <= 1
    b = Poly.var(0)
    c = (Poly({0: 1}), b, -(1 + b))
    N3 = (1 + b + b * b) ** 3
    val = lambda q: sum((t * t for t in q), Poly())
    pb = [(c[1] - c[2]) * (c[0] * c[0] + 2 * c[1] * c[2]), (c[2] - c[0]) * (c[1] * c[1] + 2 * c[2] * c[0]),
          (c[0] - c[1]) * (c[2] * c[2] + 2 * c[0] * c[1])]
    one = lambda q: {(k[0], 0): z for k, z in as2(q).items()}
    CHECK("C.diagonal_bound", bernstein_nonneg(one(2 * CBAR * 18 * N3 - val(pb))), 1)

    def forms(c):
        """2x2 matrices of ||slot||^2 in (u13,u12), (u21,u23), (u32,u31)"""
        d = [(c[0] - c[1]) * (c[0] - c[2]), (c[1] - c[0]) * (c[1] - c[2]), (c[2] - c[0]) * (c[2] - c[1])]
        w = [(c[2], -c[1]), (c[0], -c[2]), (c[1], -c[0])]
        return [[[d[k] * d[k] * w[k][i] * w[k][j] for j in (0, 1)] for i in (0, 1)] for k in range(3)]

    F1, F2, M = forms(SPIN1[0]), forms(SPIN1[1]), forms(c)
    good = []
    for k in range(3):
        S = [[CBAR * (F1[k][i][j] + F2[k][i][j]) * N3 - M[k][i][j] for j in (0, 1)] for i in (0, 1)]
        good += [bernstein_nonneg(one(S[0][0])), bernstein_nonneg(one(S[1][1])),
                 bernstein_nonneg(one(S[0][0] * S[1][1] - S[0][1] * S[1][0]))]
    CHECK("C.dual_certificate_for_3v", good == [True] * 9 and CBAR * 2 == 3, 9,
          "hence v <= sup over all traceless triples <= 3v")


SPIN1 = ((0, 1, -1), (1, 0, -1), (1, -1, 0))
CBAR = F(3, 2)


# ================================================================== group W: attainment
def witness_polys(sign=1):
    """columns sqrt(s) f1, sqrt(m) f2, sqrt(m) f3, sqrt(s) (c + i t) f4 in the ordered frame; variables r,S,M,t; c = 1/9"""
    r, S, M, t = (Poly.var(i) for i in range(4))
    return pair_from_columns(r, Cx(S), Cx(M), Cx(M), Cx(S * F(1, 9), S * t * sign))


def pair_from_columns(r, *entries):
    """(A,B) with zero diagonals, a2 = r, b2 = r j and columns p1,m1,p3,m3 = the given multiples of f1,...,f4"""
    z = [[CZ] * 4 for _ in range(4)]
    for k, x in enumerate(entries):
        z[k][k] = x
    half = F(1, 2)
    mi = Cx(0, -1)
    a1 = fromcx([(p + q) * half for p, q in zip(z[0], z[1])])
    b1 = fromcx([mi * (p - q) * half for p, q in zip(z[0], z[1])])
    a3 = fromcx([(p + q) * half for p, q in zip(z[2], z[3])])
    b3 = fromcx([mi * (p - q) * half for p, q in zip(z[2], z[3])])
    lift = lambda X: [Poly.lift(c) for c in X]
    A = lift([0] * 3 + a1 + [r * c for c in unit(0)] + oconj(a3))
    B = lift([0] * 3 + b1 + [r * c for c in unit(JU)] + oconj(b3))
    return A, B


def eval_even(p):
    """evaluate an even polynomial at r^2=y, S^2=s, M^2=m, t^2=80/81"""
    vals = (YMAX, SMAX, Q2(MMAX), Q2(F(80, 81)))
    tot = Q2(0)
    for m, c in Poly.lift(p).t.items():
        e = exps(m, 4)
        if any(k % 2 for k in e):
            raise Fail("odd monomial")
        t = Q2(c)
        for k, x in zip(e, vals):
            for _ in range(k >> 1):
                t = t * x
        tot = tot + t
    return tot


def group_W():
    signed = []
    for sg, nm in ((1, "plus"), (-1, "minus")):
        A, B = witness_polys(sg)
        g = G9x128(A, B, CDIAG)
        CHECK("W.attainment_%s" % nm, eval_even(ip(g, g)) == V * (128 * 128), 27, "||G9||^2 = v by direct evaluation")
        CHECK("W.constraints_%s" % nm, eval_even(ip(A, A)) == 2 and eval_even(ip(B, B)) == 2 and Poly.lift(ip(A, B)) == 0
              and Poly.lift(ip(A, br(A, A))) == 0 and Poly.lift(ip(B, br(B, B))) == 0, 5,
              "tr A^2 = tr B^2 = 2, <A,B> = 0, tr A^3 = tr B^3 = 0: all three elements are spin-1")
        q = Poly.lift(Q8x128(A, B, CDIAG))
        q2 = eval_even(q * q)
        want = YMAX * SMAX * MMAX * YMAX * SMAX * MMAX * F(80, 81) * (128 * 128)
        CHECK("W.Q8_%s" % nm, q2 == want, 1, "Q8^2 = (80/81) (y s m)^2")
        signed.append(q)
    r, S, M, t = (Poly.var(i) for i in range(4))
    CHECK("W.Q8_opposite_signs", signed == [(r * S * M) ** 2 * t * k for k in (-128, 128)], 2,
          "Q8 = -y Im D = -+ y s m sin(theta): the two witnesses lie in different orbits")
    CHECK("W.minimal_polynomial_of_v", V * V * 272097792 - V * 4054293 - 128000000 == 0, 1)


# ================================================================== group K: the witnesses are critical points in all directions
NDIR = [1, -2, 1] + [0] * 24                           # the traceless diagonal direction orthogonal to C
MULT = 3                                               # Lagrange multiplier in units of v (F has degree 6, ||X||^2 = 2)


def coefficient(p, i, k):
    """coefficient of var(i)^k, i the last variable in use"""
    return Poly({m - (k << (BITS * i)): c for m, c in Poly.lift(p).t.items() if exps(m, i + 1)[i] == k})


def reduce_circle(p, c, t, it):
    """use t^2 = 1 - c^2 for t = var(it), the last variable in use"""
    return sum((coefficient(p, it, k) * (1 - c * c) ** (k >> 1) * (t if k % 2 else 1) for k in range(1 << BITS)), Poly())


def residue_classes(p):
    """values at r^2=y, S^2=s, M^2=m, t^2=80/81, sorted by the parities of the exponents"""
    out = {}
    for m, c in Poly.lift(p).t.items():
        odd = tuple(k % 2 for k in exps(m, 4))
        low = sum(k << (BITS * i) for i, k in enumerate(odd))
        out[odd] = out.get(odd, Q2(0)) + eval_even(Poly({m - low: c}))
    return out


def critical_defects(sign):
    """number of the 78 traceless coordinate directions in which dF differs from 3v <X, .>, and of nonzero dF"""
    A, B = witness_polys(sign)
    pt = [A, B, [Poly.lift(c) for c in CDIAG]]
    h = Poly.var(4)
    g0 = G9x128(*pt)
    bad = nonzero = 0
    for w in range(3):
        d = []
        for i in range(27):
            X = [list(x) for x in pt]
            X[w][i] = X[w][i] + h
            d.append(ip(g0, [coefficient(c, 4, 1) for c in G9x128(*X)]) * 2)
        rows = [(d[i], pt[w][i] * 2) for i in range(3, 27)] + [(d[i] - d[i + 1], pt[w][i] - pt[w][i + 1]) for i in (0, 1)]
        for lhs, x in rows:
            a, b = residue_classes(lhs), residue_classes(x)
            z = Q2(0)
            bad += any(not a.get(k, z) == b.get(k, z) * V * (MULT * 128 * 128) for k in set(a) | set(b))
            nonzero += any(not q == 0 for q in a.values())
    return bad, nonzero


def group_K():
    r, S1, M1, M3, S3, c, h, t = (Poly.var(i) for i in range(8))
    A, B = pair_from_columns(r, Cx(S1), Cx(M1), Cx(M3), Cx(S3 * c, S3 * t))
    g0 = G9x128(A, B, CDIAG)
    # G9 at C + h N; t is eliminated last, so h has to be extracted by its own exponent
    gh = G9x128(A, B, add(CDIAG, sc(h, NDIR)))
    g1 = [Poly({m - (1 << (BITS * 6)): x for m, x in Poly.lift(p).t.items() if exps(m, 7)[6] == 1}) for p in gh]
    d = reduce_circle(ip(g0, g1) * 2, c, t, 7)
    y, n1, n2, n3, n4 = (x * x for x in (r, S1, M1, M3, S3))
    R = S1 * M1 * M3 * S3 * c
    want = y * y * (32 * y * n2 * n3 * (n1 - n4) + n1 * n4 * (n3 * n3 - n2 * n2) + n2 * n3 * (n4 * n4 - n1 * n1)
                    + 8 * n2 * n3 * (n2 * n4 - n1 * n3) + 2 * R * (n3 * n4 - n1 * n2 + 4 * (n1 * n3 - n2 * n4)))
    CHECK("K.N_derivative_for_orthogonal_columns", d == want * (128 * 128) and len(d.t) == 12, 12,
          "d/dt ||G9(A,B,C+tN)||^2 at t=0, N = diag(1,-2,1), four free lengths and free angle")
    ok = [not Poly.lift(subst(d, (r, S1, M1, M1, S1, c, Poly(), Poly()))).t]
    for sg in (1, -1):
        A, B = witness_polys(sg)
        gh = G9x128(A, B, add(CDIAG, sc(h, NDIR)))
        g1 = [Poly({m - (1 << (BITS * 6)): x for m, x in Poly.lift(p).t.items() if exps(m, 7)[6] == 1}) for p in gh]
        ok.append(all(q == 0 for q in residue_classes(ip(G9x128(A, B, CDIAG), g1)).values()))
    CHECK("K.N_derivative_vanishes_at_both_witnesses", ok == [True] * 3, 3,
          "zero for lengths (s,m,m,s) at every angle, in particular at both witnesses")
    for sg, nm in ((1, "plus"), (-1, "minus")):
        CHECK("K.critical_in_all_78_directions_%s" % nm, critical_defects(sg) == (0, 14), 78,
              "dF = 3v <X, .> on traceless directions of A, B and C; 14 of the components are nonzero")


# ================================================================== group H: Hessian inertia at the maximiser
PIV = [4, 52, 20, 22, 47, 49, 3, 51, 13, 46, 48, 19, 21, 50, 40, 11, 53, 1, 28, 31, 29, 2, 54]


def isqrt_frac(x, bits):
    """rational approximation of sqrt(x) from below with error < 2^-bits"""
    n = (x.numerator << (2 * bits)) // x.denominator
    if n == 0:
        return F(0)
    a = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        b = (a + n // a) >> 1
        if b >= a:
            return F(a, 1 << bits)
        a = b


def jbr(X, Y):
    """bracket of 2-jets with integer entries: X = (X0,X1,X2)"""
    r = [[0] * 27 for _ in range(3)]
    for i in range(27):
        x0, x1, x2 = X[0][i], X[1][i], X[2][i]
        if not (x0 or x1 or x2):
            continue
        for j, k, c in TABLE[i]:
            y0, y1, y2 = Y[0][j], Y[1][j], Y[2][j]
            if y0 or y1 or y2:
                r[0][k] += c * x0 * y0
                r[1][k] += c * (x0 * y1 + x1 * y0)
                r[2][k] += c * (x0 * y2 + x1 * y1 + x2 * y0)
    return r


def jadd(X, Y, s=1, t=1):
    return [[s * a + t * b for a, b in zip(p, q)] for p, q in zip(X, Y)]


def jU4(x, y):
    return jadd(jbr(x, jbr(x, y)), jbr(jbr(x, x), y), 2, -1)


def jT2(x, z, y):
    return jadd(jadd(jbr(x, jbr(z, y)), jbr(z, jbr(x, y))), jbr(jbr(x, z), y), 1, -1)


def jG9(x, y, z):
    def H(x, y, z):
        return jadd(jbr(jU4(x, z), jT2(y, x, jU4(z, jbr(y, y)))), jU4(x, jU4(z, jT2(x, y, jU4(y, z)))), 2, -1)
    return jadd(H(x, y, z), H(y, x, z), 1, -1)


def negative_definite(M):
    """exact fraction-free LDL^T: all pivots of -M positive"""
    n = len(M)
    A = [[-x for x in r] for r in M]
    prev = 1
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return True


FLOOR_BITS = 120                                       # entries of the tested matrix are rounded down to this precision
SHIFT_BITS = 20                                        # the tested matrix is Hessian + 2^-SHIFT_BITS I
POINT_BITS = 180                                       # norm error of the point and of the projected directions
NODES = range(-6, 7)


def second_from_values(values):
    """p''(0) of a polynomial p of degree <= 12 from its values at -6,...,6 (exact Lagrange interpolation)"""
    tot = F(0)
    for k, val in zip(NODES, values):
        num, den = [F(1)], 1
        for m in NODES:
            if m != k:
                num = [a - m * b for a, b in zip([F(0)] + num, num + [F(0)])]
                den *= k - m
        tot += num[2] * F(val, den)
    return 2 * tot


def group_H():
    """Riemannian Hessian of ||G9||^2 on the product of three spheres, restricted to 23 explicit tangent directions.
    Two separate errors: (a) the rational point and the projected directions are within 2^-180 of the exact ones,
    which changes the matrix by less than 2^-130 in operator norm; (b) rounding the entries down to 120 bits costs at
    most 23 * 2^-120.  The test shifts by 2^-20, which exceeds the sum (H.perturbation_budget)."""
    CHECK("H.LDL_test_rejects_indefinite_matrices", not negative_definite([[-2, 3], [3, -4]])
          and not negative_definite([[-1, 0], [0, 0]]) and negative_definite([[-2, 1], [1, -2]]), 3)
    bits = 200
    s5 = isqrt_frac(F(2329), bits)
    x0 = (5 + s5) * F(1, 128)
    r, S, M = (isqrt_frac(t, bits) for t in (F(2, 3) * (1 - x0), F(4, 3) * x0, MMAX))
    t = isqrt_frac(F(80, 81), bits)
    A, B = witness_polys(1)
    pt = [[subst(p, (r, S, M, t)) for p in X] for X in (A, B)] + [[F(c) for c in CDIAG]]
    sc_ = 1 << 230
    rnd = lambda q: (q.numerator * sc_ * 2 + q.denominator) // (2 * q.denominator)
    PT = [[rnd(c) for c in X] for X in pt]
    met = [1 if i < 3 else 2 for i in range(27)]
    # tangent directions: basis vector, minus trace part, minus component along the point (norms are 2)
    dirs = []
    for p in PIV:
        w, i = divmod(p, 27)
        X = [F(1 if k == i else 0) for k in range(27)]
        if i < 3:
            X = [x - (F(1, 3) if k < 3 else 0) for k, x in enumerate(X)]
        c = sum(a * b * g for a, b, g in zip(X, pt[w], met)) * F(1, 2)
        X = [rnd(a - c * b) for a, b in zip(X, pt[w])]
        dirs.append((w, X))
    n = len(dirs)
    zero = [0] * 27

    def second(ds):
        """d^2/dt^2 of <G,G> along sum of ds, times 128^2, scaled by sc_^18"""
        J = []
        for w in range(3):
            d = zero
            for w2, X in ds:
                if w2 == w:
                    d = [a + b for a, b in zip(d, X)]
            J.append([PT[w], d, zero])
        g = jG9(*J)
        return sum(m * (2 * g[0][k] * g[2][k] + g[1][k] * g[1][k]) for k, m in enumerate(met)) * 2, sum(
            m * g[0][k] * g[0][k] for k, m in enumerate(met))

    diag = []
    for d in dirs:
        diag.append(second([d])[0])
    val = second([dirs[0]])[1]
    scale18 = sc_ ** 18
    v128 = V.a + V.b * s5
    CHECK("H.rational_point_value", abs(F(val, scale18) - v128 * 16384) < F(1, 1 << 150), 1)

    # (a) point and direction error, (b) entrywise floor, against the shift
    eps = F(1, 1 << 190)
    near = all((x - (q - eps) * (q - eps)).sign() > 0 and (-x + (q + eps) * (q + eps)).sign() > 0
               for q, x in ((r, YMAX), (S, SMAX), (M, Q2(MMAX)), (t, Q2(F(80, 81)))))
    wP, wV, wT = 2, 3 * 2 * 2, 3 * 2 * 2                      # norm weights of P, V = 2PP - PP, T = PP + PP - PP
    weight = F(2 * (2 * wP * wV * wT * wV * wP + wV * wV * wT * wV), 128)
    third = weight ** 2 * 18 * 17 * 16 * F(3, 2) ** 15        # third derivative of F for factors of norm <= 3/2
    entry = (third * F(9, 4) + 2 * weight ** 2 * 18 * 17 * F(3, 2) ** 17 + 16) * F(1, 1 << POINT_BITS)
    err_a, err_b = n * entry, n * F(1, 1 << FLOOR_BITS)
    CHECK("H.perturbation_budget", near and weight == 540 and third < 1 << 40 and err_a < F(1, 1 << 130)
          and err_a + err_b < F(1, 1 << SHIFT_BITS), 8,
          "540^2*18*17*16*(3/2)^15 < 2^40; (a) < 2^-130, (b) <= 23*2^-120, (a)+(b) < 2^-20")

    # second derivatives once more from values of F alone: plain evaluator, 13 nodes, no jets; exact equality of integers
    def by_values(ds):
        vals = []
        for k in NODES:
            X = [list(x) for x in PT]
            for w, d in ds:
                X[w] = [a + k * b for a, b in zip(X[w], d)]
            g = G9x128(*X)
            vals.append(sum(m * c * c for m, c in zip(met, g)))
        return second_from_values(vals)

    first = [next(d for d in dirs if d[0] == w) for w in range(3)]
    sets = [[d] for d in first] + [[first[0], first[1]], [first[0], first[2]], [first[1], first[2]]]
    CHECK("H.second_derivative_from_values", all(by_values(ds) == second(ds)[0] for ds in sets), len(sets),
          "4<g0,g2> + 2<g1,g1> equals the second derivative interpolated from 13 values of ||G9||^2")

    def riemannian(euclid, inner):
        """second derivative along great circles: spheres of squared radius 2, radial derivative 6 v, so -(6 v / 2) <X,X>"""
        return euclid - 3 * v128 * inner

    ab = lambda X, Y: F(sum(m * a * b for m, a, b in zip(met, X, Y)), sc_ * sc_)
    good = []
    for sg, want in ((1, -6), (-1, 0)):                       # tangents (B,A,0) and (B,-A,0), squared speed 4
        X, Y = PT[1], [sg * a for a in PT[0]]
        inner = ab(X, X) + ab(Y, Y)
        z = riemannian(F(second([(0, X), (1, Y)])[0], scale18 * 16384), inner)
        good.append(abs(inner - 4) < F(1, 1 << 150) and abs(z - want * v128 * inner) < F(1, 1 << 150))
    CHECK("H.tangent_values_minus_6v_and_0", good == [True, True], 2,
          "Rayleigh quotients: -6v along (B,A,0) (F = v cos^6 2x), 0 along the SL2 rotation (B,-A,0)")
    Hs = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            q = diag[i] if i == j else (second([dirs[i], dirs[j]])[0] - diag[i] - diag[j]) // 2
            same = dirs[i][0] == dirs[j][0]
            Hs[i][j] = Hs[j][i] = riemannian(F(q, scale18 * 16384), ab(dirs[i][1], dirs[j][1]) if same else 0)
    den = 1 << FLOOR_BITS
    # the shift exceeds errors (a) + (b): negativity of the rounded H + 2^-20 I gives negativity of the exact H
    Mi = [[(q.numerator * den) // q.denominator + (den >> SHIFT_BITS if i == j else 0) for j, q in enumerate(r)] for i, r in enumerate(Hs)]
    CHECK("H.negative_on_23_dimensions", n == 23 and len(set(PIV)) == 23 and negative_definite(Mi), 23,
          "exact LDL^T pivots; 75 - 23 = 52 = dim F4, so the inertia is (0,23,52)")
    AB = [i for i in range(n) if dirs[i][0] < 2]
    sub_ = [[Mi[i][j] for j in AB] for i in AB]
    CHECK("H.negative_on_22_dimensions_C_fixed", len(AB) == 22 and negative_definite(sub_), 22,
          "50 - 22 = 28 = dim Spin(8), so the inertia with C fixed is (0,22,28)")


# ================================================================== group O: independent oracle (no shared code)
def sample_triples(n):
    seed, out = 20240917, []
    for _ in range(n):
        t = []
        for _ in range(3):
            X = []
            for _ in range(27):
                seed = (seed * 1103515245 + 12345) % (1 << 31)
                X.append((seed >> 16) % 7 - 3)
            t.append(X)
        out.append(t)
    return out


ORACLE_LINES = ((1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7), (1, 7, 6), (2, 5, 7), (3, 6, 5))


def oracle_times(p, q):
    """octonion product from the seven oriented lines: Re/Im split, cross product"""
    out = [p[0] * q[0] - sum(p[i] * q[i] for i in range(1, 8))] + [p[0] * q[i] + p[i] * q[0] for i in range(1, 8)]
    for i, j, k in ORACLE_LINES:
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            out[c] += p[a] * q[b] - p[b] * q[a]
    return out


def oracle_circ(X, Y):
    """X o Y from the component formula of the Albert algebra"""
    x, y = [X[3:11], X[11:19], X[19:27]], [Y[3:11], Y[11:19], Y[19:27]]
    dots = [sum(a * b for a, b in zip(x[i], y[i])) for i in range(3)]
    diag = [X[i] * Y[i] + dots[(i + 1) % 3] + dots[(i + 2) % 3] for i in range(3)]
    bar = lambda o: [o[0]] + [-c for c in o[1:]]
    out = diag
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        p, q = oracle_times(bar(y[k]), bar(x[j])), oracle_times(bar(x[k]), bar(y[j]))
        out = out + [F(1, 2) * ((X[j] + X[k]) * y[i][t] + (Y[j] + Y[k]) * x[i][t] + p[t] + q[t]) for t in range(8)]
    return out


def oracle_U(X, Y, Z=None):
    lin = lambda s, P, t, Q: [s * a + t * b for a, b in zip(P, Q)]
    if Z is None:
        return lin(2, oracle_circ(X, oracle_circ(X, Y)), -1, oracle_circ(oracle_circ(X, X), Y))
    w = lin(1, X, 1, Z)
    return lin(1, lin(1, oracle_U(w, Y), -1, oracle_U(X, Y)), -1, oracle_U(Z, Y))


def oracle_G9(A, B, C):
    def H(x, y, z):
        p = [2 * t for t in oracle_circ(oracle_U(x, z), oracle_U(y, oracle_U(z, oracle_circ(y, y)), x))]
        q = oracle_U(x, oracle_U(z, oracle_U(x, oracle_U(y, z), y)))
        return [a - b for a, b in zip(p, q)]
    return [a - b for a, b in zip(H(A, B, C), H(B, A, C))]


def oracle_G8(A, B, C):
    def H(x, y, z):
        w = [2 * t for t in oracle_circ(x, y)]
        p = oracle_U(oracle_U(x, oracle_U(y, z)), z, w)
        q = oracle_U(x, oracle_U(y, oracle_U(z, w)))
        return [a - b for a, b in zip(p, q)]
    return [a - b for a, b in zip(H(A, B, C), H(B, A, C))]


def oracle_norm(X, Y):
    return sum(X[i] * Y[i] for i in range(3)) + 2 * sum(X[i] * Y[i] for i in range(3, 27))


def oracle_le_v(num, den):
    """num/den <= (50053 + 95489 sqrt2329)/6718464, decided by integers"""
    d = 6718464 * num - 50053 * den
    return d <= 0 or d * d <= 95489 ** 2 * 2329 * den * den


def group_O():
    ts = sample_triples(12)
    n = 0
    for A, B, C in ts:
        for X in (A, B):
            X[2] = -X[0] - X[1]
        g = oracle_G9(A, B, [1, 0, -1] + [0] * 24)
        f = oracle_norm(g, g)
        w = F(oracle_norm(A, A) * oracle_norm(B, B) - oracle_norm(A, B) ** 2, 4)
        n += f > 0 and oracle_le_v(f, w ** 3)
    CHECK("O.bound_on_independent_rational_triples", n == len(ts), len(ts), "a consistency test, not part of the proof")
    # rational point close to the maximiser: more than 99.99% of v, evaluated by the oracle alone
    r, S, M, t = F(6239, 10000), F(7448, 10000), F(8165, 10000), F(9938, 10000)
    A, B = witness_polys(1)
    A, B = ([subst(p, (r, S, M, t)) for p in X] for X in (A, B))
    r2 = [x + 0 for x in A]
    g = oracle_G9(r2, B, [1, 0, -1] + [0] * 24)
    w = F(oracle_norm(A, A) * oracle_norm(B, B) - oracle_norm(A, B) ** 2) * F(1, 4)
    f = oracle_norm(g, g)
    CHECK("O.near_maximiser", oracle_le_v(f, w ** 3) and not oracle_le_v(f * 10001, w ** 3 * 10000), 2,
          "0.9999 v < value <= v")
    A, B, C = sample_triples(1)[0]
    g = oracle_G9(A, B, C)
    ok = g == [F(c, 128) for c in G9x128(A, B, C)] and any(g)
    CHECK("O.agrees_with_main_evaluator", ok, 27)
    # quaternionic triples: units 1,e1,e2,e3 only
    kill = lambda X: X[:3] + [c if k % 8 < 4 else 0 for k, c in enumerate(X[3:])]
    q = [kill(X) for X in (A, B, C)]
    CHECK("O.G8_and_G9_vanish_on_quaternionic_triple", not any(oracle_G9(*q)) and not any(oracle_G8(*q)), 54)


GROUPS = (("N", group_N, 8), ("R", group_R, 2), ("T", group_T, 1), ("S", group_S, 8), ("P", group_P, 13), ("I", group_I, 25), ("C", group_C, 4), ("W", group_W, 8),
          ("K", group_K, 4), ("H", group_H, 7), ("O", group_O, 4))


def main(argv=None):
    ap = argparse.ArgumentParser(description="exact verifier", allow_abbrev=False)
    ap.add_argument("--only", action="append", choices=[g[0] for g in GROUPS])
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--fail-fast", action="store_true")
    a = ap.parse_args(argv)
    if a.only and len(a.only) > 1:
        ap.error("--only may be given once")
    if a.list:
        for g in GROUPS:
            print(g[0], g[2])
        return 0
    bad = 0
    FAILFAST[0] = a.fail_fast
    for name, fn, want in GROUPS:
        if a.only and name not in a.only:
            continue
        start = len(RESULTS)
        try:
            fn()
        except Stop:
            pass
        except Fail as ex:
            CHECK(name + ".exception", False, 0, str(ex))
        got = RESULTS[start:]
        for nm, ok, cnt, note in got:
            print("%s %-50s %5d  %s" % ("PASS" if ok else "FAIL", nm, cnt, note))
            bad += not ok
        if len(got) != want or len({x[0] for x in got}) != want:
            print("FAIL %s.completeness expected %d checks, saw %d" % (name, want, len(got)))
            bad += 1
    print("checks: %d  items: %d  failed: %d  %s" % (len(RESULTS), sum(x[2] for x in RESULTS), bad,
          "PARTIAL RUN" if a.only else "FULL RUN"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
