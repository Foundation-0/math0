#!/usr/bin/env python3
"""Exact finite-dimensional ratchet: retraced cycle R = U^-1 D U D, D a diagonal contraction.

Exact arithmetic only (int / Fraction / integer-coefficient polynomials). No floats.

Conventions. D = diag(a,b), a = exp(-nu*lam1), b = exp(-nu*lam2), 0 < a,b <= 1.
Every pair (a,b) of rationals in (0,1] is realised by nu*lam1 = -log a, nu*lam2 = -log b, so
algebraic identities and inequalities in (a,b) are statements about all (nu,lam1,lam2) >= 0.

THEOREMS (each verified below as a polynomial identity and/or on exhaustive rational grids)
T1 inviscid null      D = I  =>  R = I for every invertible U.
T2 sharp null         U^-1 D U is self-adjoint (hence a contraction, so |R| <= 1) as soon as
                      D commutes with U U^T.  Covers U orthogonal and U normal commuting with D.
                      Normality ALONE is not enough: U = [[2,1],[1,1]] is symmetric and amplifies.
T3 shear, norm        U = [[1,s],[0,1]]:  R = [[a^2, s b (a-b)],[0,b^2]] and
                      |R| > 1  <=>  s^2 b^2 (a-b)^2 > (1-a^4)(1-b^4)
                               <=>  s^2 > exp(nu(lam2-lam1)) sinh(2 nu lam1) sinh(2 nu lam2)
                                          / sinh(nu(lam2-lam1)/2)^2 .
                      nu -> 0+ : |s| > 4 sqrt(lam1 lam2)/|lam2-lam1|.  If lam1 = 0 < lam2 every
                      s != 0 and every nu > 0 amplifies.  Non-normality alone does NOT suffice.
T4 SL2, spectral      U = [[p,q],[r,t]], det 1, g = q r :  tr R = a^2+b^2+g(a-b)^2, det R = a^2 b^2;
                      for g >= 0, rho(R) > 1 <=> g (a-b)^2 > (1-a^2)(1-b^2)
                               <=> g > sinh(nu lam1) sinh(nu lam2)/sinh(nu(lam2-lam1)/2)^2 .
                      A pure shear has g = 0, so rho(R) = max(a^2,b^2) <= 1: one-cycle norm gain only.
T5 signed area        Paper I's circular displacement on the seed S = (-y2,y1)/2.dy, frozen slow
                      variables, q = exp(-nu k^2 t):  R S = r^2 k (1-q) dz + S + (oscillation).
                      q = 1 gives exactly S;  q -> 0 gives the full impulse r^2 k dz.
                      Repeating the cycle grows only linearly, r^2 k tanh(nu k^2 t/2) per cycle.
"""
import itertools
import sys
from fractions import Fraction as F

CHECKS = 0


def need(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        sys.stderr.write("FAILED: " + msg + "\n")
        raise SystemExit(1)


# ---------------------------------------------------------------- polynomials: {exponents: Fraction}
class P:
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = {k: v for k, v in c.items() if v != 0}

    @staticmethod
    def of(x):
        return x if isinstance(x, P) else P({(): F(x)})

    @staticmethod
    def var(name):
        return P({((name, 1),): F(1)})

    def __add__(self, o):
        r = dict(self.c)
        for k, v in P.of(o).c.items():
            r[k] = r.get(k, 0) + v
        return P(r)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        return self + (-P.of(o))

    def __rsub__(self, o):
        return P.of(o) - self

    def __mul__(self, o):
        r = {}
        for k, v in self.c.items():
            for m, w in P.of(o).c.items():
                d = dict(k)
                for n, e in m:
                    d[n] = d.get(n, 0) + e
                key = tuple(sorted((n, e) for n, e in d.items() if e))
                r[key] = r.get(key, 0) + v * w
        return P(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        r = P.of(1)
        for _ in range(n):
            r = r * self
        return r

    def zero(self):
        return not self.c


def same(x, y):
    return P.of(x - y).zero()


def mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), F(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def tr_(A):
    return [list(c) for c in zip(*A)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def diag(*d):
    return [[d[i] if i == j else F(0) for j in range(len(d))] for i in range(len(d))]


def inv2(U):
    (p, q), (r, t) = U
    e = p * t - q * r
    return [[t / e, -q / e], [-r / e, p / e]]


def cycle(U, D):
    return mul(mul(inv2(U), D), mul(U, D))


def frob2(A):
    return sum(x * x for row in A for x in row)


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def norm_gt_1(A):
    """|A|_2 > 1 exactly: is I - A^T A not positive semidefinite?  (2x2 principal minors)"""
    G = mul(tr_(A), A)
    m = [[int(i == j) - G[i][j] for j in range(2)] for i in range(2)]
    return m[0][0] < 0 or m[1][1] < 0 or det2(m) < 0


def rho_gt_1(A):
    """Spectral radius > 1 for a real 2x2 matrix (Schur-Cohn, non-strict complement)."""
    t, d = A[0][0] + A[1][1], det2(A)
    return not (abs(d) <= 1 and abs(t) <= 1 + d)


GRID = [F(n, 12) for n in range(1, 13)]

# ---------------------------------------------------------------- T1
print("T1  inviscid null: D = I gives R = I")
n1 = 0
for ent in itertools.product(range(-3, 4), repeat=4):
    U = [[F(ent[0]), F(ent[1])], [F(ent[2]), F(ent[3])]]
    if det2(U) != 0:
        need(cycle(U, eye(2)) == eye(2), "T1")
        n1 += 1
print(f"    exact on {n1} invertible integer matrices; amplification identically 0")

# ---------------------------------------------------------------- T2
print("T2  sharp null: [D, U U^T] = 0  =>  U^-1 D U symmetric contraction  =>  |R| <= 1")
rot = []
for m, n in [(1, 0), (2, 1), (3, 2), (4, 1), (5, 2)]:
    h = F(m * m + n * n)
    c, s = F(m * m - n * n) / h, F(2 * m * n) / h
    rot += [[[c, -s], [s, c]], [[c, s], [s, -c]]]
n2 = 0
for Q in rot:
    need(mul(Q, tr_(Q)) == eye(2), "T2 orthogonal")
    for a, b in itertools.product(GRID, repeat=2):
        need(not norm_gt_1(cycle(Q, diag(a, b))), "T2 orthogonal null")
        for p0, p1 in [(F(5), F(1, 3)), (F(1, 7), F(2))]:      # U = P Q, P diagonal: U U^T = P^2
            U = mul(diag(p0, p1), Q)
            C = mul(mul(inv2(U), diag(a, b)), U)
            need(C == tr_(C), "T2 self-adjoint")
            need(not norm_gt_1(cycle(U, diag(a, b))), "T2 commuting-gram null")
            n2 += 1
for a, b in itertools.product(GRID, repeat=2):                 # normal and commuting: U diagonal
    need(cycle(diag(F(7), F(1, 5)), diag(a, b)) == diag(a * a, b * b), "T2 commuting null")
print(f"    0 amplifications on {n2} non-orthogonal U = PQ cases, {len(rot) * 144} orthogonal, 144 commuting")
CAT = [[F(2), F(1)], [F(1), F(1)]]
need(mul(CAT, tr_(CAT)) == mul(tr_(CAT), CAT), "cat map normal")
R = cycle(CAT, diag(F(1), F(1, 2)))
need(norm_gt_1(R) and rho_gt_1(R), "normal counterexample")
print("    COUNTEREXAMPLE to 'normal => no gain': U=[[2,1],[1,1]] (symmetric), D=diag(1,1/2): "
      f"tr R={R[0][0] + R[1][1]}, det R={det2(R)}, rho(R)>1")

# ---------------------------------------------------------------- T3
print("T3  shear: |R|>1  <=>  s^2 b^2 (a-b)^2 > (1-a^4)(1-b^4)")
a, b, s = P.var("a"), P.var("b"), P.var("s")
Us, Ui = [[P.of(1), s], [P.of(0), P.of(1)]], [[P.of(1), -s], [P.of(0), P.of(1)]]
D = [[a, P.of(0)], [P.of(0), b]]
R = mul(mul(Ui, D), mul(Us, D))
need(same(R[0][0], a ** 2) and same(R[0][1], s * b * (a - b)) and same(R[1][0], 0)
     and same(R[1][1], b ** 2), "T3 closed form")
# det(I - R^T R) = 1 - |R|_F^2 + det(R)^2 = (1-a^4)(1-b^4) - s^2 b^2 (a-b)^2
need(same(1 - frob2(R) + det2(R) ** 2, (1 - a ** 4) * (1 - b ** 4) - s ** 2 * b ** 2 * (a - b) ** 2), "T3 minor")
SH = [F(n, 4) for n in range(-40, 41)]
amp = quiet = 0
for x, y in itertools.product(GRID, repeat=2):
    for z in SH:
        got = norm_gt_1(cycle([[F(1), z], [F(0), F(1)]], diag(x, y)))
        need(got == (z * z * y * y * (x - y) ** 2 > (1 - x ** 4) * (1 - y ** 4)), "T3 criterion")
        amp, quiet = amp + got, quiet + (not got)
        if x == y or z == 0:
            need(not got, "T3 matched null lam1=lam2 or s=0")
        if (x == 1) != (y == 1) and z != 0:
            need(got, "T3 one undamped mode: every shear amplifies")
print(f"    polynomial identity verified; grid: {amp} amplifying, {quiet} non-amplifying, 0 mismatches")
# hyperbolic form: a = A^2, b = B^2 so every sinh below is rational in A, B
for A_, B_ in itertools.product(GRID[:-1], repeat=2):
    if A_ != B_:
        x, y = A_ ** 2, B_ ** 2
        sh2x, sh2y = (x ** -2 - x ** 2) / 2, (y ** -2 - y ** 2) / 2       # sinh(2 nu lam_i)
        half = (A_ / B_ - B_ / A_) / 2                                    # sinh(nu(lam2-lam1)/2)
        need((1 - x ** 4) * (1 - y ** 4) / (y * y * (x - y) ** 2) == x / y * sh2x * sh2y / half ** 2, "T3 sinh")
        need((1 - x * x) * (1 - y * y) / (x - y) ** 2
             == ((1 / x - x) / 2) * ((1 / y - y) / 2) / half ** 2, "T4 sinh")


def expser(c, N=6):
    out, t = [], F(1)
    for i in range(N):
        out.append(t)
        t = t * c / (i + 1)
    return out


def smul(u, v):
    return [sum(u[i] * v[n - i] for i in range(n + 1)) for n in range(len(u))]


def ssub(u, v):
    return [i - j for i, j in zip(u, v)]


ONE = [F(1)] + [F(0)] * 5
for l1, l2 in itertools.product(range(0, 6), repeat=2):                   # nu -> 0+ by exact power series
    if l1 != l2:
        ea, eb = expser(F(-l1)), expser(F(-l2))
        num = smul(ssub(ONE, expser(F(-4 * l1))), ssub(ONE, expser(F(-4 * l2))))
        df = ssub(ea, eb)
        den = smul(smul(eb, eb), smul(df, df))
        need(num[:2] == [0, 0] and den[:2] == [0, 0] and num[2] == 16 * l1 * l2
             and den[2] == (l2 - l1) ** 2, "T3 small-viscosity limit")
print("    sinh form verified; nu->0+ threshold s_c^2 = 16 lam1 lam2/(lam2-lam1)^2 (exact series, 30 pairs)")
x, y = F(1, 2), F(1, 4)                                                   # lam2 = 2 lam1, nu lam1 = log 2
sc2 = (1 - x ** 4) * (1 - y ** 4) / (y * y * (x - y) ** 2)
need(sc2 == F(3825, 16), "T3 sample")
need(not norm_gt_1(cycle([[F(1), F(15)], [F(0), F(1)]], diag(x, y))), "T3 below")
need(norm_gt_1(cycle([[F(1), F(16)], [F(0), F(1)]], diag(x, y))), "T3 above")
print(f"    sample a=1/2,b=1/4: s_c^2={sc2} (15 < s_c < 16); s=15 non-normal yet NOT amplifying; s=16 amplifying")

# ---------------------------------------------------------------- T4
print("T4  SL2 spectral threshold: rho(R)>1  <=>  g(a-b)^2 > (1-a^2)(1-b^2),  g = U12 U21 >= 0")
q, r, h = P.var("q"), P.var("r"), P.var("h")
# det 1 with p t = 1 + q r; the trace involves p,t only through p t, so take p = 1, t = 1 + q r
U = [[P.of(1), q], [r, 1 + q * r]]
V = [[1 + q * r, -q], [-r, P.of(1)]]
R = mul(mul(V, D), mul(U, D))
g = q * r
need(same(R[0][0] + R[1][1], a ** 2 + b ** 2 + g * (a - b) ** 2) and same(det2(R), a ** 2 * b ** 2), "T4 identity")
need(same(1 - (R[0][0] + R[1][1]) + det2(R), (1 - a ** 2) * (1 - b ** 2) - g * (a - b) ** 2), "T4 char poly")
n4 = sp = 0
for p_, q_, r_ in itertools.product([1, 2, 3], range(0, 5), range(0, 5)):
    t_ = F(1 + q_ * r_, p_)
    U = [[F(p_), F(q_)], [F(r_), t_]]
    for x, y in itertools.product(GRID, repeat=2):
        got = rho_gt_1(cycle(U, diag(x, y)))
        need(got == (q_ * r_ * (x - y) ** 2 > (1 - x * x) * (1 - y * y)), "T4 criterion")
        need(not (got and q_ * r_ == 0), "T4 shear never spectrally unstable")
        n4, sp = n4 + 1, sp + got
print(f"    identity verified; grid {n4} cases, {sp} with rho>1, 0 mismatches; pure shear (g=0): never")
R = cycle(CAT, diag(F(1), F(1, 2)))
M, sizes = eye(2), []
for _ in range(12):
    M = mul(R, M)
    sizes.append(max(abs(v) for row in M for v in row))
need(all(v > u for u, v in zip(sizes, sizes[1:])), "T4 growth")
print(f"    hyperbolic U=[[2,1],[1,1]], D=diag(1,1/2): entry growth over 12 cycles {sizes[0]} -> {sizes[-1]}")

# ---------------------------------------------------------------- T5
print("T5  Paper I signed-area ratchet (exact one-form calculus)")
# one-form f1 dy1 + f2 dy2 + f3 dz; f = polynomial in y1,y2,C=cos(kz),S=sin(kz) with S^2 = 1-C^2,
# r,k symbolic.  Outward/return maps: y -> y + sg*r*(C,S), z -> z.
y1, y2, C, S, rr, kk, qq = (P.var(v) for v in ("y1", "y2", "C", "S", "r", "k", "q"))


def reduce_trig(f):
    out = P.of(0)
    for key, v in f.c.items():
        d = dict(key)
        n = d.pop("S", 0)
        base = P({tuple(sorted(d.items())): v})
        out = out + base * (1 - C * C) ** (n // 2) * (S if n % 2 else P.of(1))
    return out


def subst(f, sg):
    out = P.of(0)
    for key, v in f.c.items():
        term = P.of(v)
        for n, e in key:
            term = term * ({"y1": y1 + sg * rr * C, "y2": y2 + sg * rr * S}.get(n, P.var(n))) ** e
        out = out + term
    return out


def pullback(w, sg):
    f = [subst(c, sg) for c in w]
    dz = f[2] + f[0] * (-sg * rr * kk * S) + f[1] * (sg * rr * kk * C)
    return [reduce_trig(f[0]), reduce_trig(f[1]), reduce_trig(dz)]


def lin(*terms):
    return [reduce_trig(sum((c * w[i] for c, w in terms), P.of(0))) for i in range(3)]


Z = P.of(0)
half = F(1, 2)
SEED = [-half * y2, half * y1, Z]          # curl_y = 1, i.e. psi = 1
O1 = [-S, C, Z]                            # oscillating, phase harmonic 1
O2 = [Z, Z, y1 * C + y2 * S]               # oscillating, harmonic 1, y-harmonic
DZ = [Z, Z, P.of(1)]
for sg in (1, -1):
    im = pullback(SEED, sg)
    want = lin((P.of(1), SEED), (half * sg * rr, O1), (half * sg * rr * kk, O2), (half * rr * rr * kk, DZ))
    need(all(same(i, j) for i, j in zip(im, want)), "T5 seed image; mean r^2 k/2 for BOTH signs")
    need(all(same(i, j) for i, j in zip(pullback(O1, sg), lin((P.of(1), O1), (sg * rr * kk, DZ)))), "T5 O1")
    need(all(same(i, j) for i, j in zip(pullback(O2, sg), lin((P.of(1), O2), (sg * rr, DZ)))), "T5 O2")
    need(all(same(i, j) for i, j in zip(pullback(DZ, sg), DZ)), "T5 dz")
out = lin((P.of(1), SEED), (half * rr * qq, O1), (half * rr * kk * qq, O2), (half * rr * rr * kk, DZ))
back = pullback(out, -1)
gain = rr * rr * kk * (1 - qq)
want = lin((P.of(1), SEED), (gain, DZ), (-half * rr * (1 - qq), O1), (-half * rr * kk * (1 - qq), O2))
need(all(same(i, j) for i, j in zip(back, want)), "T5 net gain")
print("    both signs give mean +r^2 k/2;  R(S) = S + r^2 k (1-q) dz - (1-q)(r/2)(O1 + k O2)   [identity in r,k,q]")


def mat4(sg, r_, k_):                      # columns = images of S, O1, O2, dz
    h_ = F(1, 2)
    return [[F(1), F(0), F(0), F(0)], [h_ * sg * r_, F(1), F(0), F(0)],
            [h_ * sg * r_ * k_, F(0), F(1), F(0)], [h_ * r_ * r_ * k_, sg * r_ * k_, sg * r_, F(1)]]


n5 = 0
for m in range(1, 7):                      # paper scaling r = k^(-1/4): k = m^4, r = 1/m, lam = 1/(k r^2) = 1/m^2
    k_, r_ = F(m ** 4), F(1, m)
    lam = 1 / (k_ * r_ * r_)
    need(lam == F(1, m * m), "T5 seed amplitude")
    Up, Um = mat4(1, r_, k_), mat4(-1, r_, k_)
    need(mul(Um, Up) == eye(4), "T5 exact cancellation at q=1")
    for q_ in GRID + [F(0)]:
        Dq = diag(F(1), q_, q_, F(1))
        Rm = mul(mul(Um, Dq), mul(Up, Dq))
        need(lam * Rm[3][0] == 1 - q_, "T5 impulse 1-q")
        need((Rm[3][0] > 0) == (q_ < 1), "T5 gain iff diffusion acts on the oscillation")
        M = eye(4)
        for j in range(1, 6):
            M = mul(Rm, M)
            tail = q_ * sum((q_ ** (2 * i) for i in range(j)), F(0))
            need(M[3][0] * (1 + q_) == r_ * r_ * k_ * (1 - q_) * (j + tail), "T5 n-cycle law")
        need(all(Rm[i][j] == 0 for i in range(4) for j in range(i + 1, 4))
             and [Rm[i][i] for i in range(4)] == [1, q_ * q_, q_ * q_, 1], "T5 triangular, rho = 1")
        n5 += 1
    need(mul(mul(Um, diag(*[F(1, 2)] * 4)), mul(Up, diag(*[F(1, 2)] * 4))) == diag(*[F(1, 4)] * 4),
         "T5 matched null: mode-blind damping gives pure decay")
print(f"    scaling k=m^4, r=1/m, lam=1/(k r^2)=1/m^2: impulse = 1-q exactly ({n5} cases);"
      " seed lam -> 0 at fixed output")
print("    n cycles: gain = r^2 k (1-q)/(1+q) [n + q(1-q^(2n))/(1-q^2)], i.e. ~ n r^2 k tanh(nu k^2 t/2);"
      " triangular with rho=1, so growth is linear, never exponential")
print("    matched nulls: q=1 -> 0; mode-blind damping cI -> c^2 I (no gain)")
# Paper I exponent bookkeeping: r=k^-1/4, t=k^-7/4  =>  (k sqrt t)^-1 = k r sqrt t = k^-1/8
rexp, texp = F(-1, 4), F(-7, 4)
need(-(1 + texp / 2) == F(-1, 8) and 1 + rexp + texp / 2 == F(-1, 8), "Paper I window")
print("    Paper I window check: (k t^1/2)^-1 = k r t^1/2 = k^(-1/8) at r=k^(-1/4), t=k^(-7/4)")
print(f"ALL {CHECKS} CHECKS PASS")
