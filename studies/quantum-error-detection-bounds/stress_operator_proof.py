"""Explicit-matrix stress test of every operator step in REPORT.md.

Pure stdlib.  Exact Gaussian-rational arithmetic (class GQ) for structured codes,
complex floating point (tolerance 1e-8) for randomly searched impure codes.
Every identity is checked as an identity, every inequality as an inequality, on
real 2^n x 2^n matrices for n = 3 and n = 5.

Usage: python3 -I -B stress_operator_proof.py [--quick]
"""
import cmath
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

TOL = 1e-8


# ----------------------------------------------------------------- numbers
class GQ:
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = Fr(re)
        self.im = Fr(im)

    @staticmethod
    def lift(x):
        return x if isinstance(x, GQ) else GQ(x, 0)

    def __add__(self, o):
        o = GQ.lift(o)
        return GQ(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __sub__(self, o):
        o = GQ.lift(o)
        return GQ(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return GQ.lift(o) - self

    def __neg__(self):
        return GQ(-self.re, -self.im)

    def __mul__(self, o):
        o = GQ.lift(o)
        return GQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def inv(self):
        d = self.re * self.re + self.im * self.im
        return GQ(self.re / d, -self.im / d)

    def __truediv__(self, o):
        return self * GQ.lift(o).inv()

    def conjugate(self):
        return GQ(self.re, -self.im)

    @property
    def real(self):
        return self.re

    @property
    def imag(self):
        return self.im

    def __eq__(self, o):
        o = GQ.lift(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return "GQ(%s,%s)" % (self.re, self.im)


class Ctx:
    """Arithmetic context: exact (GQ) or float (complex)."""

    def __init__(self, exact):
        self.exact = exact
        self.zero = GQ(0) if exact else 0j
        self.one = GQ(1) if exact else 1 + 0j
        self.I = GQ(0, 1) if exact else 1j

    def num(self, x):
        return GQ(x) if self.exact else complex(x)

    def iszero(self, z, scale=1.0):
        if self.exact:
            return z == 0
        return abs(z) <= TOL * max(1.0, scale)

    def le(self, a, b, scale=1.0):
        """a <= b for real numbers (exact or with tolerance)."""
        a, b = re(a), re(b)
        if self.exact and isinstance(a, Fr) and isinstance(b, Fr):
            return a <= b
        return float(a) <= float(b) + TOL * max(1.0, scale)


def re(z):
    if isinstance(z, GQ):
        return z.re
    if isinstance(z, complex):
        return z.real
    return z


def fl(z):
    return float(re(z))


# ----------------------------------------------------------------- matrices
def zeros(ctx, d):
    return [[ctx.zero] * d for _ in range(d)]


def eye(ctx, d):
    m = zeros(ctx, d)
    for i in range(d):
        m[i][i] = ctx.one
    return m


def mm(A, B):
    d = len(A)
    Bt = list(zip(*B))
    out = []
    for i in range(d):
        Ai = A[i]
        nz = [(k, a) for k, a in enumerate(Ai) if a != 0]
        row = []
        for j in range(len(Bt)):
            col = Bt[j]
            s = 0
            for k, a in nz:
                b = col[k]
                if b != 0:
                    s = a * b + s
            row.append(s)
        out.append(row)
    return out


def add(A, B, ca=1, cb=1):
    return [[ca * a + cb * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scal(c, A):
    return [[c * a for a in r] for r in A]


def dag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def trace(A):
    s = 0
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def tau(A):
    return trace(A) * frac_or_float(1, len(A))


def frac_or_float(a, b):
    return Fr(a, b)


def mat_close(ctx, A, B):
    scale = max(1.0, max(abs(complex(fl(x), fl(getattr(x, "imag", 0)))) for r in A for x in r))
    for ra, rb in zip(A, B):
        for a, b in zip(ra, rb):
            if not ctx.iszero(a - b, scale):
                return False
    return True


def hs2(A):
    """normalized Hilbert-Schmidt norm squared tau(A^dag A)."""
    s = 0
    for r in A:
        for x in r:
            s = s + (x * x.conjugate())
    return re(s) * frac_or_float(1, len(A))


def tau_prod(A, B):
    """tau(A B) without forming the product."""
    d = len(A)
    s = 0
    for i in range(d):
        Ai = A[i]
        for k in range(d):
            if Ai[k] != 0 and B[k][i] != 0:
                s = Ai[k] * B[k][i] + s
    return s * Fr(1, d)


def is_psd_herm(ctx, A):
    """Hermitian LDL^dag with semidefinite faces (exact) / tolerance (float)."""
    d = len(A)
    a = [list(r) for r in A]
    for k in range(d):
        p = a[k][k]
        if not ctx.le(0, p):
            return False
        if ctx.iszero(p):
            if any(not ctx.iszero(a[k][j]) for j in range(k + 1, d)):
                return False
            continue
        pinv = p.inv() if ctx.exact else 1 / p
        for i in range(k + 1, d):
            if a[i][k] != 0:
                f = a[i][k] * pinv
                for j in range(k + 1, d):
                    a[i][j] = a[i][j] - f * a[k][j]
    return True


# ----------------------------------------------------------------- Paulis
# letter codes 0=I 1=X 2=Y 3=Z ; site k <-> bit k of the basis index.
def word_masks(word):
    xm = zm = ny = 0
    for k, l in enumerate(word):
        if l in (1, 2):
            xm |= 1 << k
        if l in (2, 3):
            zm |= 1 << k
        if l == 2:
            ny += 1
    return xm, zm, ny


IPOW = [1, 1j, -1, -1j]


def word_phase(ctx, ny, zm, y):
    ph = [ctx.one, ctx.I, -ctx.one, -ctx.I][ny % 4]
    return -ph if bin(zm & y).count("1") % 2 else ph


def apply_word_left(ctx, word, A):
    """F A for Pauli word F:  (F A)[x][*] = phase * A[x^xm][*] with F|y>=ph(y)|y^xm>."""
    xm, zm, ny = word_masks(word)
    d = len(A)
    out = [None] * d
    for y in range(d):
        ph = word_phase(ctx, ny, zm, y)
        out[y ^ xm] = [ph * v for v in A[y]]
    return out


def apply_word_right(ctx, word, A):
    """A F :  (A F)[*][y] = A[*][y^xm] * ph(y)."""
    xm, zm, ny = word_masks(word)
    d = len(A)
    phs = [word_phase(ctx, ny, zm, y) for y in range(d)]
    return [[r[y ^ xm] * phs[y] for y in range(d)] for r in A]


def word_matrix(ctx, word, d):
    return apply_word_left(ctx, word, eye(ctx, d))


def coeff(ctx, A, word):
    """tau(A F) for Pauli word F (A expressed in basis sum c_F F, c_F = tau(A F))."""
    xm, zm, ny = word_masks(word)
    d = len(A)
    s = 0
    for y in range(d):
        v = A[y][y ^ xm]  # (A F)[y][y] = A[y][y^xm] * ph(y)
        if v != 0:
            s = v * word_phase(ctx, ny, zm, y) + s
    return s * Fr(1, d)


def all_words(n):
    return list(itertools.product(range(4), repeat=n))


def weight(word):
    return sum(1 for l in word if l)


def pauli_expand(ctx, A, n):
    return {w: coeff(ctx, A, w) for w in all_words(n)}


def from_coeffs(ctx, cdict, n):
    d = 1 << n
    M = zeros(ctx, d)
    for w, c in cdict.items():
        if c == 0 or (not ctx.exact and abs(c) < 1e-15):
            continue
        xm, zm, ny = word_masks(w)
        for y in range(d):
            M[y ^ xm][y] = M[y ^ xm][y] + c * word_phase(ctx, ny, zm, y)
    return M


def spin_flip(ctx, A, n):
    """Y^{(x)n} A^T Y^{(x)n} computed from the monomial form of Y^{(x)n}."""
    d = 1 << n
    full = d - 1
    ipn = [ctx.one, ctx.I, -ctx.one, -ctx.I][n % 4]
    def ycoef(col):  # Y^n |col> = i^n (-1)^{pop(col)} |~col>
        return -ipn if bin(col).count("1") % 2 else ipn
    out = zeros(ctx, d)
    for a in range(d):
        for b in range(d):
            # (Yn A^T Yn)[a][b] = Yn[a][~a] A^T[~a][~b] Yn[~b][b] = c(~a) A[~b][~a] c(b)
            out[a][b] = ycoef(full ^ a) * A[full ^ b][full ^ a] * ycoef(b)
    return out


def partial_trace_site(ctx, A, n, j):
    """Tr_j A as an operator on the other N=n-1 sites (site order preserved)."""
    d = 1 << n
    dn = d >> 1
    def squeeze(x):
        lo = x & ((1 << j) - 1)
        hi = x >> (j + 1)
        return lo | (hi << j)
    out = zeros(ctx, dn)
    for x in range(d):
        if (x >> j) & 1:
            continue
        for y in range(d):
            if (y >> j) & 1:
                continue
            v = A[x][y] + A[x | (1 << j)][y | (1 << j)]
            out[squeeze(x)][squeeze(y)] = v
    return out


def block(ctx, A, n, j, s, t):
    """<s|_j A |t>_j on the other sites."""
    d = 1 << n
    dn = d >> 1
    def squeeze(x):
        lo = x & ((1 << j) - 1)
        hi = x >> (j + 1)
        return lo | (hi << j)
    out = zeros(ctx, dn)
    for x in range(d):
        if ((x >> j) & 1) != s:
            continue
        for y in range(d):
            if ((y >> j) & 1) != t:
                continue
            out[squeeze(x)][squeeze(y)] = A[x][y]
    return out


def embed(ctx, A, n, j):
    """A (on N sites) tensor I_j."""
    d = 1 << n
    def squeeze(x):
        lo = x & ((1 << j) - 1)
        hi = x >> (j + 1)
        return lo | (hi << j)
    out = zeros(ctx, d)
    for x in range(d):
        for y in range(d):
            if ((x >> j) & 1) == ((y >> j) & 1):
                out[x][y] = A[squeeze(x)][squeeze(y)]
    return out


def insert_site(word, j, letter):
    return word[:j] + (letter,) + word[j:]


# ----------------------------------------------------------------- MacWilliams
def kraw_poly(n, j, i, qq=4):
    # [z^j] (1+(qq-1)z)^(n-i) (1-z)^i  by explicit polynomial product
    p = [1]
    for _ in range(n - i):
        p = [a + (qq - 1) * b for a, b in zip(p + [0], [0] + p)]
    for _ in range(i):
        p = [a - b for a, b in zip(p + [0], [0] + p)]
    return p[j] if j < len(p) else 0


# ----------------------------------------------------------------- report
class Log:
    def __init__(self):
        self.n_checks = 0
        self.fails = []

    def ok(self, cond, label):
        self.n_checks += 1
        if not cond:
            self.fails.append(label)
            print("    FAIL", label)
        return cond


LOG = Log()


def sqrt_f(x):
    x = fl(x)
    return math.sqrt(max(x, 0.0))


# ----------------------------------------------------------------- the audit
def audit_code(ctx, name, P, n, K, rotate_test=None):
    print("== %s  n=%d K=%d exact=%s" % (name, n, K, ctx.exact))
    d = 1 << n
    N = n - 1
    h = Fr(2 ** (n - 2), K) if ctx.exact else 2 ** (n - 2) / K
    LOG.ok(ctx.le(1, h), name + ": h >= 1")
    # projector sanity
    LOG.ok(mat_close(ctx, mm(P, P), P), name + ": P^2 = P")
    LOG.ok(mat_close(ctx, dag(P), P), name + ": P Hermitian")
    LOG.ok(ctx.iszero(trace(P) - K), name + ": Tr P = K")
    W = scal(Fr(d, K) if ctx.exact else d / K, P)
    wc = pauli_expand(ctx, W, n)
    a = [0] * (n + 1)
    for w, c in wc.items():
        a[weight(w)] = a[weight(w)] + re(c * c.conjugate())
    LOG.ok(ctx.iszero(a[0] - 1), name + ": a_0 = 1")
    LOG.ok(all(ctx.iszero(getattr(c, "imag", 0)) for c in wc.values()), name + ": real Pauli coefficients")
    s = a[1]
    # ---- detection equations P E P = w_E P for all weight-1 E
    singles = [tuple(l if k == j else 0 for k in range(n)) for j in range(n) for l in (1, 2, 3)]
    det_ok = True
    for E in singles:
        EP = apply_word_left(ctx, E, P)
        PEP = mm(P, EP)
        if not mat_close(ctx, PEP, scal(wc[E], P)):
            det_ok = False
    LOG.ok(det_ok, name + ": distance-2 detection P E P = w_E P (all 3n single-site E)")
    # ---- Eq.(1): MacWilliams rows and spin shadow, computed directly from Tr(P E P E)
    Bj = [0] * (n + 1)
    Sj = [0] * (n + 1)
    Pt = spin_flip(ctx, P, n)
    for E in all_words(n):
        EPE = apply_word_right(ctx, E, apply_word_left(ctx, E, P))
        Bj[weight(E)] = Bj[weight(E)] + tau_prod(P, EPE) * d
        EPtE = apply_word_right(ctx, E, apply_word_left(ctx, E, Pt))
        Sj[weight(E)] = Sj[weight(E)] + tau_prod(P, EPtE) * d
    for j in range(n + 1):
        pred = sum(kraw_poly(n, j, i) * a[i] for i in range(n + 1)) * (Fr(K * K, d) if ctx.exact else K * K / d)
        LOG.ok(ctx.iszero(Bj[j] - pred, 1e3), name + ": B_%d = K^2 2^-n sum M a" % j)
        LOG.ok(ctx.le(0, Sj[j]), name + ": shadow S_%d >= 0" % j)
    LOG.ok(ctx.iszero(Bj[1] - K * a[1]), name + ": B_1 = K a_1")
    LOG.ok(ctx.iszero(sum(a) - 4 * h), name + ": (1) sum a_i = 4h")
    LOG.ok(ctx.iszero(sum(i * a[i] for i in range(n + 1)) - (3 * n * h - h * s)), name + ": (1) sum i a_i = 3nh - hs")
    Wt = spin_flip(ctx, W, n)
    e = re(tau_prod(W, Wt))
    LOG.ok(ctx.iszero(e - sum((-1) ** i * a[i] for i in range(n + 1))), name + ": (1) e = sum (-1)^i a_i")
    LOG.ok(ctx.le(0, e), name + ": (1) e >= 0")
    wtc = pauli_expand(ctx, Wt, n)
    LOG.ok(all(ctx.iszero(wtc[w] - (-1) ** weight(w) * wc[w]) for w in wc), name + ": spin flip = (-1)^|F| on coefficients")
    # ---- optional local-unitary invariance test
    if rotate_test is not None:
        U = rotate_test  # full local unitary (d x d)
        P2 = mm(mm(U, P), dag(U))
        W2c = pauli_expand(ctx, scal(Fr(d, K) if ctx.exact else d / K, P2), n)
        a2 = [0] * (n + 1)
        for w, c in W2c.items():
            a2[weight(w)] = a2[weight(w)] + re(c * c.conjugate())
        LOG.ok(all(ctx.iszero(x - y) for x, y in zip(a, a2)), name + ": local unitary preserves every a_i")
        det2 = True
        for E in singles:
            PEP = mm(P2, apply_word_left(ctx, E, P2))
            if not mat_close(ctx, PEP, scal(W2c[E], P2)):
                det2 = False
        LOG.ok(det2, name + ": local unitary preserves detection")
    # ---- frame: Bloch vectors along +Z
    r = []
    for j in range(n):
        X_ = wc[tuple(1 if k == j else 0 for k in range(n))]
        Y_ = wc[tuple(2 if k == j else 0 for k in range(n))]
        Z_ = wc[tuple(3 if k == j else 0 for k in range(n))]
        LOG.ok(ctx.iszero(X_) and ctx.iszero(Y_) and ctx.le(0, Z_) and ctx.le(Z_, 1),
               name + ": site %d Bloch vector (0,0,r), 0<=r<=1" % j)
        r.append(re(Z_))
    LOG.ok(ctx.iszero(s - sum(x * x for x in r)), name + ": s = sum r_j^2")
    print("    h=%s r=%s a=%s e=%s" % (fmt(h), [fmt(x) for x in r], [fmt(x) for x in a], fmt(e)))

    # ---- Section 2 per site
    lam = [(-1) ** i * (3 * N - 4 * i) for i in range(N + 1)]
    f = [lam[i] + N for i in range(N + 1)]
    Bw, Cw = 7 * N, 6 * N
    price = [None]
    for i in range(1, N + 1):
        if i % 2:
            price.append(Fr(f[i] * f[i], Cw - f[i]))
        else:
            price.append(Fr(f[i] * f[i], Bw))
    summed_rhs = 0
    tsq_by_w = [0] * (n + 1)
    usq_by_w = [0] * (n + 1)
    cost_scaled = 0
    for j in range(n):
        rj = r[j]
        P00 = block(ctx, P, n, j, 0, 0)
        P11 = block(ctx, P, n, j, 1, 1)
        P01 = block(ctx, P, n, j, 0, 1)
        # U_+^dag U_+ = (1+r)/2 I_K etc  <=>  P Pi P relations (Pi = |s><t|_j)
        for (s_, t_, val) in ((0, 0, (1 + rj) * Fr(1, 2)), (1, 1, (1 - rj) * Fr(1, 2)), (0, 1, 0)):
            Pi = zeros(ctx, d)
            for x in range(d):
                if ((x >> j) & 1) == t_:
                    Pi[x ^ ((s_ ^ t_) << j)][x] = ctx.one
            LOG.ok(mat_close(ctx, mm(P, mm(Pi, P)), scal(val, P)),
                   name + ": site %d  U_%s^dag U_%s = %s I_K" % (j, "+-"[s_], "+-"[t_], fmt(val)))
        # Q_+, Q_- (zero for a vanishing branch)
        Qp = scal(2 * inv_num(ctx, 1 + rj), P00)
        Qm = scal(2 * inv_num(ctx, 1 - rj), P11) if not ctx.iszero(1 - rj) else zeros(ctx, d >> 1)
        if ctx.iszero(1 - rj):
            LOG.ok(mat_close(ctx, P11, zeros(ctx, d >> 1)), name + ": site %d r=1 => U_- = 0" % j)
        LOG.ok(mat_close(ctx, mm(Qp, Qp), Qp), name + ": site %d Q_+ projector" % j)
        LOG.ok(mat_close(ctx, mm(Qm, Qm), Qm), name + ": site %d Q_- projector" % j)
        LOG.ok(mat_close(ctx, mm(Qp, Qm), zeros(ctx, d >> 1)), name + ": site %d Q_+ Q_- = 0" % j)
        LOG.ok(ctx.iszero(trace(Qp) - K), name + ": site %d rank Q_+ = K" % j)
        LOG.ok(ctx.iszero(trace(Qm) - (0 if ctx.iszero(1 - rj) else K)), name + ": site %d rank Q_- = K or 0" % j)
        # cross block vanishes against Q's ranges: P01 = U_+ U_-^dag ; Q_+ P01 Q_- = P01
        LOG.ok(mat_close(ctx, mm(Qp, mm(P01, Qm)), P01), name + ": site %d U_+U_-^dag maps range(Q_-) -> range(Q_+)" % j)
        T = scal(2, partial_trace_site(ctx, P, n, j))
        ZP = apply_word_left(ctx, tuple(3 if k == j else 0 for k in range(n)), P)
        V = scal(2, partial_trace_site(ctx, ZP, n, j))
        LOG.ok(mat_close(ctx, T, add(Qp, Qm, 1 + rj, 1 - rj)), name + ": site %d T = (1+r)Q+ + (1-r)Q-" % j)
        LOG.ok(mat_close(ctx, V, add(Qp, Qm, 1 + rj, -(1 - rj))), name + ": site %d V = (1+r)Q+ - (1-r)Q-" % j)
        dn = d >> 1
        R = add(add(scal(1 - rj * rj, eye(ctx, dn)), T, 1, -1), V, 1, rj)
        Rform = scal(1 - rj * rj, add(add(eye(ctx, dn), Qp, 1, -1), Qm, 1, -1))
        LOG.ok(mat_close(ctx, R, Rform), name + ": site %d (2) R = (1-r^2)(I-Q+-Q-)" % j)
        LOG.ok(is_psd_herm(ctx, R), name + ": site %d (2) R >= 0 (LDL)" % j)
        # t_F, u_F as coefficients of hT, hV on N sites vs w on n sites
        hT = scal(h, T)
        hV = scal(h, V)
        tc = pauli_expand(ctx, hT, N)
        uc = pauli_expand(ctx, hV, N)
        coef_ok = True
        for F in tc:
            if not ctx.iszero(tc[F] - wc[insert_site(F, j, 0)]) or not ctx.iszero(uc[F] - wc[insert_site(F, j, 3)]):
                coef_ok = False
        LOG.ok(coef_ok, name + ": site %d coefficients of hT,hV are w_F, w_{Z_j F}" % j)
        Id = tuple([0] * N)
        St = sum(re(x * x.conjugate()) for x in tc.values())
        Su = sum(re(x * x.conjugate()) for x in uc.values())
        Stu = sum(re(tc[F] * uc[F].conjugate()) for F in tc)
        LOG.ok(ctx.iszero(St - h * (1 + rj * rj)) and ctx.iszero(Su - h * (1 + rj * rj)), name + ": site %d (3) sum t^2 = sum u^2 = h(1+r^2)" % j)
        LOG.ok(ctx.iszero(Stu - 2 * h * rj), name + ": site %d (3) sum t u = 2hr" % j)
        LOG.ok(ctx.iszero(tc[Id] - 1) and ctx.iszero(uc[Id] - rj), name + ": site %d (3) (t_I,u_I) = (1,r)" % j)
        # weight-one shadow of hR, computed DIRECTLY on N sites
        hR = scal(h, R)
        hRt = spin_flip(ctx, hR, N)
        S1 = 0
        for E in all_words(N):
            if weight(E) != 1:
                continue
            S1 = S1 + tau_prod(hR, apply_word_right(ctx, E, apply_word_left(ctx, E, hRt)))
        S1 = re(S1)
        LOG.ok(ctx.le(0, S1), name + ": site %d weight-one shadow of hR >= 0 (direct)" % j)
        formula = 3 * N * (h - 1) ** 2 * (1 - rj * rj) ** 2 + sum(
            lam[weight(F)] * re((tc[F] - rj * uc[F]) * (tc[F] - rj * uc[F]).conjugate()) for F in tc if F != Id)
        LOG.ok(ctx.iszero(S1 - formula), name + ": site %d shadow(hR) = 3N(h-1)^2(1-r^2)^2 + sum lam (t-ru)^2" % j)
        # -N contribution
        negN = sum(-N * re(-2 * rj * tc[F] * uc[F].conjugate() + rj * rj * uc[F] * uc[F].conjugate()) for F in tc if F != Id)
        LOG.ok(ctx.iszero(negN - (N * (3 * h - 2) * rj ** 2 - N * (h - 1) * rj ** 4)), name + ": site %d -N term = N(3h-2)r^2 - N(h-1)r^4" % j)
        LOG.ok(ctx.le(negN, N * (3 * h - 2) * rj ** 2), name + ": site %d -N term <= N(3h-2)r^2" % j)
        # Gram per-word bounds
        gram_ok = True
        site_rhs = 3 * N * (h - 1) ** 2 + N * (3 * h - 2) * rj ** 2
        cost_C = 0
        cost_B = 0
        for F in tc:
            if F == Id:
                continue
            i = weight(F)
            t_ = re(tc[F])
            u_ = re(uc[F])
            corr = f[i] * (-2 * rj * t_ * u_ + rj * rj * u_ * u_)
            if i % 2:
                ub = price[i] * t_ * t_ + Cw * rj * rj * u_ * u_
                cost_C += Cw * rj * rj * u_ * u_
                site_rhs += lam[i] * t_ * t_ + price[i] * t_ * t_
            else:
                ub = Bw * rj * rj * t_ * t_ + price[i] * u_ * u_ + Cw * rj * rj * u_ * u_
                cost_C += Cw * rj * rj * u_ * u_
                cost_B += Bw * rj * rj * t_ * t_
                site_rhs += lam[i] * t_ * t_ + price[i] * u_ * u_
            if not ctx.le(corr, ub):
                gram_ok = False
            tsq_by_w[i] += t_ * t_
            if i % 2 == 0:
                usq_by_w[i] += u_ * u_
        LOG.ok(gram_ok, name + ": site %d per-word Gram bounds on the correction f_i(-2rtu+r^2u^2)" % j)
        LOG.ok(ctx.le(Su - rj * rj, 2 * h - 1) and ctx.le(St - 1, 2 * h - 1), name + ": site %d nonidentity square sums <= 2h-1" % j)
        LOG.ok(ctx.le(cost_C + cost_B, (Bw + Cw) * (2 * h - 1) * rj * rj), name + ": site %d bias-scaled cost <= (B+C)(2h-1)r^2" % j)
        site_rhs += cost_C + cost_B
        LOG.ok(ctx.le(0, site_rhs), name + ": site %d full per-site upper bound >= 0" % j)
        LOG.ok(ctx.le(S1, site_rhs), name + ": site %d shadow(hR) <= per-site upper bound" % j)
        cost_scaled += cost_C + cost_B
        summed_rhs += site_rhs
    # ---- summation over sites
    for i in range(1, N + 1):
        LOG.ok(ctx.iszero(tsq_by_w[i] - (n - i) * a[i]), name + ": sum_j sum_{|F|=%d} t_F^2 = (n-i) a_i" % i)
        if i % 2 == 0:
            LOG.ok(ctx.le(usq_by_w[i], (i + 1) * a[i + 1]), name + ": sum_j sum_{|F|=%d} u_F^2 <= (i+1) a_{i+1}" % i)
    raw = n * 3 * N * (h - 1) ** 2 + sum((n - i) * lam[i] * a[i] for i in range(1, N + 1)) \
        + N * (3 * h - 2) * s + (Bw + Cw) * (2 * h - 1) * s \
        + sum((n - i) * price[i] * a[i] for i in range(1, N + 1) if i % 2) \
        + sum((i + 1) * price[i] * a[i + 1] for i in range(1, N + 1) if i % 2 == 0)
    LOG.ok(ctx.le(summed_rhs, raw), name + ": summed per-site bounds <= shell-level upper bound")
    LOG.ok(ctx.le(0, raw), name + ": summed shell inequality (pre-interpolation form) >= 0")
    if n >= 5:
        alpha, beta, gamma = 3 * N * N - 3 * N - 2, 4 - 3 * N, 2 * (N - 1)
        Phi = [alpha + beta * i - gamma * (-1) ** i - (n - i) * (lam[i] if i <= N else 0) for i in range(n + 1)]
        LOG.ok(Phi[2] == 0 and Phi[N] == 0 and Phi[n] == 0, name + ": Phi zeros at 2,N,n")
        b = 3 * N * n * h * h - (3 * N * N + 15 * N - 4) * h + 8 * N
        lhs_id = n * lam[0] * (h - 1) ** 2 + sum((n - i) * lam[i] * a[i] for i in range(1, N + 1))
        rhs_id = b - gamma * e - beta * h * s - sum(Phi[i] * a[i] for i in range(1, n + 1))
        LOG.ok(ctx.iszero(lhs_id - rhs_id), name + ": base-term identity with b closed form")
        psi = [None] * (n + 1)
        psi[1] = Phi[1] + beta * h - N * (3 * h - 2) - N * price[1] - (Bw + Cw) * (2 * h - 1)
        for i in range(2, n + 1):
            if i % 2 == 0:
                psi[i] = Phi[i]
            else:
                psi[i] = Phi[i] - (n - i) * (price[i] if i <= N else 0) - i * price[i - 1]
        boxed_lhs = gamma * e + sum(psi[i] * a[i] for i in range(1, n + 1))
        LOG.ok(ctx.le(boxed_lhs, b), name + ": (4) gamma e + sum psi_i a_i <= b   [%s <= %s]" % (fmt(boxed_lhs), fmt(b)))
        LOG.ok(ctx.iszero((b - boxed_lhs) - raw), name + ": (4) slack equals the summed shell bound exactly")

    # ---- Section 3
    Wi = [None] * (n + 1)
    for i in range(n + 1):
        Wi[i] = from_coeffs(ctx, {w: c for w, c in wc.items() if weight(w) == i}, n)
    W1_pred = zeros(ctx, d)
    for j in range(n):
        W1_pred = add(W1_pred, word_matrix(ctx, tuple(3 if k == j else 0 for k in range(n)), d), 1, r[j])
    LOG.ok(mat_close(ctx, Wi[1], W1_pred), name + ": W_1 = sum r_j Z_j")
    sumT = zeros(ctx, d)
    Tok = True
    for j in range(n):
        Tj = embed(ctx, scal(2, partial_trace_site(ctx, P, n, j)), n, j)
        Zj = word_matrix(ctx, tuple(3 if k == j else 0 for k in range(n)), d)
        if not mat_close(ctx, mm(Tj, P), add(P, mm(Zj, P), 1, r[j])):
            Tok = False
        sumT = add(sumT, Tj)
    LOG.ok(Tok, name + ": T_j P = (I + r_j Z_j) P  (all j)")
    lin = zeros(ctx, d)
    for i in range(n + 1):
        lin = add(lin, Wi[i], 1, n - i)
    LOG.ok(mat_close(ctx, scal(h, sumT), lin), name + ": h sum_j T_j = sum (n-i) W_i")
    Wev = zeros(ctx, d)
    for i in range(0, n + 1, 2):
        Wev = add(Wev, Wi[i])
    LOG.ok(mat_close(ctx, Wev, scal(Fr(1, 2), add(W, Wt))), name + ": W_ev = (W + W~)/2")
    LOG.ok(mat_close(ctx, mm(W, W), scal(4 * h, W)), name + ": W^2 = 4h W")
    c = N - 2
    t = (N - 1) * h - N
    ci = [None] + [n - i - (1 if i % 2 == 0 else 0) - (h if i == 1 else 0) for i in range(1, n + 1)]
    Ystar = zeros(ctx, d)
    for i in range(1, n + 1):
        Ystar = add(Ystar, Wi[i], 1, ci[i])
    lhs5 = mm(Ystar, P)
    rhs5 = mm(add(scal(t, eye(ctx, d)), Wt, 1, Fr(-1, 2)), P)
    LOG.ok(mat_close(ctx, lhs5, rhs5), name + ": (5) Y_* P = (t I - W~/2) P")
    LOG.ok(ctx.iszero(sum(ci[i] * a[i] for i in range(1, n + 1)) - (t - e * Fr(1, 2))), name + ": (5) sum c_i a_i = t - e/2")
    H = Wi[2]
    aa = a[2]
    if ctx.iszero(aa):
        print("    a_2 = 0: Section-3 moment inequalities vacuous (L undefined); skipped")
        return
    H2 = mm(H, H)
    H2c = pauli_expand(ctx, H2, n)
    LOG.ok(all(ctx.iszero(H2c[w], 10) for w in H2c if weight(w) % 2 == 1 or weight(w) > 4), name + ": H^2 has only weights 0,2,4")
    H3 = re(tau_prod(H2, H))
    H2_4 = sum(re(c_ * c_.conjugate()) for w, c_ in H2c.items() if weight(w) == 4)
    H2n = hs2(H2)
    C3sq = 8 - 23 / (2 * n)
    C4sq = 6 * (1 - 2 / n)
    LOG.ok(fl(H3) ** 2 <= C3sq * fl(aa) ** 3 * (1 + 1e-9) + 1e-12, name + ": (7) tau(H^3)^2 <= C3^2 a^3  [%.6g <= %.6g]" % (fl(H3) ** 2, C3sq * fl(aa) ** 3))
    LOG.ok(fl(H2_4) <= C4sq * fl(aa) ** 2 * (1 + 1e-9) + 1e-12, name + ": (7) ||(H^2)_4||^2 <= C4^2 a^2")
    LOG.ok(fl(H2n) <= 25 * fl(aa) ** 2 + 1e-12, name + ": (7) ||H^2||^2 <= 25 a^2")
    WH2 = re(tau_prod(W, H2))
    L = WH2 / aa if not ctx.exact else WH2 * Fr(1, 1) / aa
    W4H2 = re(tau_prod(Wi[4], H2)) if n >= 4 else 0
    LOG.ok(ctx.iszero(L - (1 + (H3 + W4H2) / aa)), name + ": L = 1 + (tau(H^3) + tau(W_4 H^2))/a")
    LOG.ok(ctx.le(0, L), name + ": L >= 0")
    # J and its projections
    WH = mm(W, H)
    HW = mm(H, W)
    J = scal(Fr(1, 2), add(WH, HW))
    Jt = spin_flip(ctx, J, n)
    Je = scal(Fr(1, 2), add(J, Jt))
    Jo = scal(Fr(1, 2), add(J, Jt, 1, -1))
    LOG.ok(ctx.iszero(tau(J) - aa), name + ": tau(J) = a")
    LOG.ok(ctx.iszero(re(tau_prod(J, H)) - L * aa), name + ": tau(J H) = L a")
    Jres = add(add(Je, eye(ctx, d), 1, -aa), H, 1, -L)
    X = hs2(Jres) / aa
    Y = hs2(Jo) / aa
    LOG.ok(ctx.le(hs2(J), hs2(WH)), name + ": ||(WH+HW)/2|| <= ||WH||")
    LOG.ok(ctx.iszero(hs2(WH) - 4 * h * L * aa), name + ": ||WH||^2 = 4hLa")
    LOG.ok(ctx.le(X + Y, 4 * h * L - aa - L * L), name + ": (9a) X+Y <= 4hL - a - L^2")
    WWt = mm(W, Wt)
    LOG.ok(ctx.iszero(hs2(WWt) - 16 * h * h * e), name + ": ||W W~||^2 = 16 h^2 e")
    Je2 = hs2(Je)
    LOG.ok(fl(Je2) <= fl(2 * h * aa * L) + 2 * fl(h) * 5 * fl(aa) * sqrt_f(e) + 1e-9, name + ": ||J_e||^2 <= 2haL + 2hDa sqrt(e)")
    LOG.ok(fl(X) <= fl(2 * h * L - aa - L * L) + 2 * fl(h) * 5 * sqrt_f(e) + 1e-9, name + ": (9b) X <= 2hL + 2hD sqrt(e) - a - L^2")
    # (10): exact identity then Cauchy-Schwarz
    Re_ = zeros(ctx, d)
    Ro_ = zeros(ctx, d)
    for i in range(1, n + 1):
        if i == 2:
            continue
        if i % 2:
            Ro_ = add(Ro_, Wi[i], 1, ci[i])
        else:
            Re_ = add(Re_, Wi[i], 1, ci[i])
    LOG.ok(mat_close(ctx, Ystar, add(add(scal(c, H), Re_), Ro_)), name + ": Y_* = cH + R_e + R_o")
    t1 = re(tau_prod(Jres, Re_))
    t2 = re(tau_prod(Jo, Ro_))
    t3 = re(tau_prod(mm(Wt, W), H))
    LOG.ok(ctx.iszero((c * L - t) * aa - (-t1 - t2 - t3 * Fr(1, 2))), name + ": (10) (cL-t)a = -tau(J_e' R_e) - tau(J_o R_o) - Re tau(W~WH)/2")
    LOG.ok(abs(fl(t3)) / 2 <= sqrt_f(h * aa * L * e) + 1e-9, name + ": (10) |tau(W~WH)|/2 <= sqrt(haLe)")
    rhs10 = sqrt_f(hs2(Re_) * X) + sqrt_f(hs2(Ro_) * Y) + sqrt_f(h * e * L)
    LOG.ok(abs(fl(c * L - t)) * sqrt_f(aa) <= rhs10 + 1e-9, name + ": (10) |cL-t| sqrt(a) <= sqrt(|R_e|^2 X)+sqrt(|R_o|^2 Y)+sqrt(heL)")
    # Young / tangent chain with arbitrary positive weights (pure algebra on actual values)
    rng = random.Random(7)
    chain_ok = True
    for _ in range(50):
        p_ = rng.uniform(0.05, 3)
        r_ = rng.uniform(0.01, p_)
        lg = rng.uniform(0.05, 5)
        lhs = 2 * fl(c * L - t) * sqrt_f(aa)
        rhs = p_ * fl(X) + r_ * fl(Y) + fl(hs2(Re_)) / p_ + fl(hs2(Ro_)) / r_ + lg * fl(e) + fl(h * L) / lg
        if lhs > rhs + 1e-9:
            chain_ok = False
    LOG.ok(chain_ok, name + ": (11) Young-weighted form of (10) for 50 random (p>=r>0, l*gamma>0)")
    print("    a2=%s L=%s X=%s Y=%s cL-t=%s" % (fmt(aa), fmt(L), fmt(X), fmt(Y), fmt(c * L - t)))


def inv_num(ctx, x):
    return Fr(1, 1) / x if ctx.exact else 1 / x


def fmt(x):
    x = re(x)
    if isinstance(x, Fr):
        return str(x) if x.denominator < 10 ** 6 else "%.6g" % float(x)
    return "%.6g" % x


# ----------------------------------------------------------------- codes
def projector_from_vectors(ctx, vecs):
    d = len(vecs[0])
    P = zeros(ctx, d)
    for v in vecs:
        for x in range(d):
            if v[x] != 0:
                for y in range(d):
                    if v[y] != 0:
                        P[x][y] = P[x][y] + v[x] * v[y].conjugate()
    return P


def basis_vec(ctx, d, entries):
    v = [ctx.zero] * d
    for idx, val in entries.items():
        v[idx] = v[idx] + val
    return v


def bits(s):
    """'b0 b1 ... ' string -> index with site k = bit k (s[k] is site k)."""
    return sum(int(ch) << k for k, ch in enumerate(s))


def rank_one_real(ctx, n, amp):
    """normalized |psi><psi| for integer amplitude dict {bitstring: int}."""
    d = 1 << n
    norm = sum(v * v for v in amp.values())
    v = basis_vec(ctx, d, {bits(k): ctx.num(x) for k, x in amp.items()})
    P = projector_from_vectors(ctx, [v])
    return scal(Fr(1, norm), P)


def code_422_vectors(ctx, sign):
    """[[4,2,2]] codewords (|a>+sign|~a>) scaled by sqrt(2) (integer vectors)."""
    pairs = ["0000", "0011", "0101", "0110"]
    out = []
    for a in pairs:
        ab = "".join("1" if ch == "0" else "0" for ch in a)
        out.append({a: 1, ab: sign})
    return out


def coset_mix(ctx, alpha_num, beta_num, den, mix=None, K=4):
    """n=5: V|k> = (alpha/den)|phi_k>|0> + (beta/den)|chi'_k>|1>, phi,chi in [[4,2,2]] cosets.
    amplitudes carry an extra 1/sqrt2 which is restored in P by the factor 1/2."""
    n = 5
    d = 1 << n
    phis = code_422_vectors(ctx, +1)
    chis = code_422_vectors(ctx, -1)
    vecs = []
    for k in range(K):
        v = [ctx.zero] * d
        for s, c in phis[k].items():
            v[bits(s + "0")] += ctx.num(Fr(alpha_num * c, den))
        coeffs = mix[k] if mix is not None else [1 if l == k else 0 for l in range(4)]
        for l, m in enumerate(coeffs):
            if m == 0:
                continue
            for s, c in chis[l].items():
                v[bits(s + "1")] += (m if isinstance(m, GQ) else ctx.num(m)) * ctx.num(Fr(beta_num * c, den))
        vecs.append(v)
    return scal(Fr(1, 2), projector_from_vectors(ctx, vecs))


def code_422_times_state(ctx, K):
    n = 5
    d = 1 << n
    vecs = []
    for amp in code_422_vectors(ctx, +1)[:K]:
        vecs.append(basis_vec(ctx, d, {bits(s + "0"): ctx.num(c) for s, c in amp.items()}))
    return scal(Fr(1, 2), projector_from_vectors(ctx, vecs))


def ring_cws_562(ctx):
    n = 5
    d = 1 << n
    adj = [((i - 1) % n, (i + 1) % n) for i in range(n)]
    shifts = set()
    for i in range(n):
        z = 1 << i
        x = (1 << adj[i][0]) | (1 << adj[i][1])
        shifts |= {z, x, z ^ x}
    found = None
    for combo in itertools.combinations(range(1, d), 5):
        C = (0,) + combo
        if all((u ^ v) not in shifts for u in C for v in C if u != v):
            found = C
            break
    if found is None:
        raise RuntimeError("no ((5,6,2)) CWS code on the ring")
    def qf(x):
        return sum(((x >> i) & 1) * ((x >> ((i + 1) % n)) & 1) for i in range(n)) % 2
    P = zeros(ctx, d)
    for cw in found:
        for x in range(d):
            for y in range(d):
                sgn = (-1) ** (qf(x) + qf(y) + bin(cw & (x ^ y)).count("1"))
                P[x][y] = P[x][y] + ctx.num(Fr(sgn, d))
    return P, found


def local_unitary_exact(ctx, n, seed):
    """tensor product of rational SU(2) matrices [[a,b],[-b*,a*]] with |a|^2+|b|^2=1."""
    choices = [(GQ(Fr(1, 3), Fr(2, 3)), GQ(Fr(2, 3), 0)), (GQ(Fr(3, 5), 0), GQ(0, Fr(4, 5))),
               (GQ(Fr(5, 13), Fr(0)), GQ(Fr(12, 13), 0)), (GQ(Fr(2, 7), Fr(3, 7)), GQ(Fr(6, 7), 0))]
    rng = random.Random(seed)
    U = [[GQ(1)]]
    for _ in range(n):
        a_, b_ = rng.choice(choices)
        u = [[a_, b_], [-b_.conjugate(), a_.conjugate()]]
        # kron(u, U): new site is the most significant bit
        dU = len(U)
        newU = [[GQ(0)] * (2 * dU) for _ in range(2 * dU)]
        for s in range(2):
            for t_ in range(2):
                for x in range(dU):
                    for y in range(dU):
                        newU[s * dU + x][t_ * dU + y] = u[s][t_] * U[x][y]
        U = newU
    return U


# ---------------- random impure codes by projected gradient descent (floats)
def rand_isometry(rng, d, K):
    V = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(K)] for _ in range(d)]
    return orthonormalize(V)


def orthonormalize(V):
    d, K = len(V), len(V[0])
    cols = [[V[x][k] for x in range(d)] for k in range(K)]
    out = []
    for v in cols:
        for u in out:
            ip = sum(u[x].conjugate() * v[x] for x in range(d))
            v = [v[x] - ip * u[x] for x in range(d)]
        nr = math.sqrt(sum(abs(z) ** 2 for z in v))
        out.append([z / nr for z in v])
    return [[out[k][x] for k in range(K)] for x in range(d)]


def find_code(rng, n, K, iters=4000):
    ctx = Ctx(False)
    d = 1 << n
    singles = [tuple(l if k == j else 0 for k in range(n)) for j in range(n) for l in (1, 2, 3)]
    V = rand_isometry(rng, d, K)
    eta = 0.25
    obj = None
    for it in range(iters):
        G = [[0j] * K for _ in range(d)]
        obj = 0.0
        for E in singles:
            EV = apply_word_left(ctx, E, V)
            A = [[sum(V[x][k].conjugate() * EV[x][l] for x in range(d)) for l in range(K)] for k in range(K)]
            c = sum(A[k][k] for k in range(K)) / K
            Bm = [[A[k][l] - (c if k == l else 0) for l in range(K)] for k in range(K)]
            obj += sum(abs(Bm[k][l]) ** 2 for k in range(K) for l in range(K))
            for x in range(d):
                for l in range(K):
                    G[x][l] += sum(EV[x][k] * Bm[k][l] for k in range(K))
        if obj < 1e-26:
            break
        V = orthonormalize([[V[x][k] - eta * G[x][k] for k in range(K)] for x in range(d)])
    P = [[sum(V[x][k] * V[y][k].conjugate() for k in range(K)) for y in range(d)] for x in range(d)]
    return P, obj, it


def align_frame(n, P, K):
    """apply single-site SU(2) rotations so every Bloch vector is (0,0,r>=0)."""
    ctx = Ctx(False)
    d = 1 << n
    U_sites = []
    for j in range(n):
        m = []
        for l in (1, 2, 3):
            w = tuple(l if k == j else 0 for k in range(n))
            m.append(coeff(ctx, P, w).real * d / K)
        mx, my, mz = m
        rr = math.sqrt(mx * mx + my * my + mz * mz)
        if rr < 1e-14:
            U_sites.append([[1, 0], [0, 1]])
            continue
        ux, uy, uz = mx / rr, my / rr, mz / rr
        kx, ky, kz = uy, -ux, 0.0  # m x z
        kn = math.sqrt(kx * kx + ky * ky)
        th = math.acos(max(-1.0, min(1.0, uz)))
        if kn < 1e-14:
            kx, ky, kn = 1.0, 0.0, 1.0
        kx, ky = kx / kn, ky / kn
        c_, s_ = math.cos(th / 2), math.sin(th / 2)
        # U = cos I - i sin (kx X + ky Y)
        U = [[c_, -1j * s_ * (kx - 1j * ky)], [-1j * s_ * (kx + 1j * ky), c_]]
        U_sites.append(U)
    U = [[1 + 0j]]
    for j in range(n):  # site j = bit j => kron(U_j, U_prev)
        u = U_sites[j]
        dU = len(U)
        newU = [[0j] * (2 * dU) for _ in range(2 * dU)]
        for s in range(2):
            for t_ in range(2):
                for x in range(dU):
                    for y in range(dU):
                        newU[s * dU + x][t_ * dU + y] = u[s][t_] * U[x][y]
        U = newU
    return mm(mm(U, P), dag(U)), U


def random_state(rng, n):
    d = 1 << n
    v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)]
    nr = math.sqrt(sum(abs(z) ** 2 for z in v))
    v = [z / nr for z in v]
    return [[v[x] * v[y].conjugate() for y in range(d)] for x in range(d)]


def subcode_projector(ctx, P, K, Kp):
    """rank-Kp subprojector: image of the first Kp columns spanning range(P) (exact Gram-Schmidt)."""
    d = len(P)
    cols = []
    for y in range(d):
        v = [P[x][y] for x in range(d)]
        for u in cols:
            ip = sum((u[x].conjugate() * v[x] for x in range(d)), ctx.zero)
            nu = sum((u[x].conjugate() * u[x] for x in range(d)), ctx.zero)
            if ctx.iszero(nu):
                continue
            f = ip / nu
            v = [v[x] - f * u[x] for x in range(d)]
        if not all(ctx.iszero(z) for z in v):
            cols.append(v)
        if len(cols) == Kp:
            break
    Pp = zeros(ctx, d)
    for u in cols:
        nu = sum((u[x].conjugate() * u[x] for x in range(d)), ctx.zero)
        for x in range(d):
            if u[x] != 0:
                for y in range(d):
                    if u[y] != 0:
                        Pp[x][y] = Pp[x][y] + u[x] * u[y].conjugate() / nu
    return Pp


def main():
    quick = "--quick" in sys.argv
    ex = Ctx(True)
    flt = Ctx(False)
    # ---------- n = 3 exact rank-one codes (impure, inhomogeneous, maximal bias)
    audit_code(ex, "n3_product_000(r=1,1,1)", rank_one_real(ex, 3, {"000": 1}), 3, 1)
    audit_code(ex, "n3_GHZ(r=0)", rank_one_real(ex, 3, {"000": 1, "111": 1}), 3, 1,
               rotate_test=local_unitary_exact(ex, 3, 1))
    audit_code(ex, "n3_W(r=1/3)", rank_one_real(ex, 3, {"100": 1, "010": 1, "001": 1}), 3, 1)
    audit_code(ex, "n3_inhomog(r=29/39,19/39,13/39)",
               rank_one_real(ex, 3, {"000": 5, "011": 3, "101": 2, "110": 1}), 3, 1,
               rotate_test=local_unitary_exact(ex, 3, 2))
    # ---------- n = 5 exact codes
    P562, words = ring_cws_562(ex)
    print("ring CWS ((5,6,2)) words:", words)
    audit_code(ex, "n5_((5,6,2))_ring_CWS(nonadditive,pure)", P562, 5, 6,
               rotate_test=None if quick else local_unitary_exact(ex, 5, 3))
    P422 = code_422_times_state(ex, 4)
    audit_code(ex, "n5_[[4,2,2]]x|0>(K=4,r5=1)", P422, 5, 4)
    if not quick:
        audit_code(ex, "n5_[[4,2,2]]x|0>_sub(K=2,r5=1)", code_422_times_state(ex, 2), 5, 2)
    Pmix = coset_mix(ex, 4, 3, 5)
    audit_code(ex, "n5_coset_mix(K=4,r5=7/25,impure)", Pmix, 5, 4,
               rotate_test=None if quick else local_unitary_exact(ex, 5, 4))
    mixM = [[GQ(Fr(3, 5)), GQ(Fr(4, 5)), 0, 0], [GQ(Fr(-4, 5)), GQ(Fr(3, 5)), 0, 0],
            [0, 0, GQ(Fr(5, 13)), GQ(0, Fr(12, 13))], [0, 0, GQ(0, Fr(12, 13)), GQ(Fr(5, 13))]]
    Ptw = coset_mix(ex, 4, 3, 5, mix=mixM, K=3)
    audit_code(ex, "n5_twisted_coset_mix(K=3,r5=7/25,nonadditive,impure)", Ptw, 5, 3)
    # subcode P' <= P keeps detection with the same constants
    Psub = subcode_projector(ex, P562, 6, 4)
    audit_code(ex, "n5_((5,6,2))_rank4_subcode", Psub, 5, 4)
    # ---------- floating point: random impure codes, aligned frames
    rng = random.Random(20261230)
    for trial in range(2 if quick else 4):
        P = random_state(rng, 3)
        Pa, _ = align_frame(3, P, 1)
        audit_code(flt, "n3_random_state_%d" % trial, Pa, 3, 1)
    neg = None
    for K in ((2,) if quick else (2, 3, 4)):
        for attempt_ in range(4):
            P, obj, it = find_code(rng, 5, K, iters=4000 if K < 4 else 12000)
            print("search n=5 K=%d attempt %d: detection residual %.2e after %d iters" % (K, attempt_, obj, it))
            if obj < 1e-20:
                break
            if neg is None:
                neg = (P, K, obj)
        if obj < 1e-20:
            Pa, _ = align_frame(5, P, K)
            audit_code(flt, "n5_random_impure_K%d" % K, Pa, 5, K)
        else:
            print("  no converged K=%d code found; not audited as a code" % K)
    if neg is not None and not quick:
        # Negative control: a non-converged (non-code) projector must FAIL detection,
        # showing the harness is sensitive.  Run it in a separate log context.
        global LOG
        saved = LOG
        LOG = Log()
        P, K, obj = neg
        Pa, _ = align_frame(5, P, K)
        audit_code(flt, "NEGATIVE_CONTROL_noncode_K%d_residual_%.1e" % (K, obj), Pa, 5, K)
        detfail = any("detection" in f_ for f_ in LOG.fails)
        print("NEGATIVE CONTROL: %d checks, %d failures, detection failure detected: %s"
              % (LOG.n_checks, len(LOG.fails), detfail))
        LOG = saved
        LOG.ok(detfail, "negative control (non-code) is rejected by the detection check")
    print()
    print("TOTAL CHECKS %d  FAILURES %d" % (LOG.n_checks, len(LOG.fails)))
    for f_ in LOG.fails:
        print("  FAILED:", f_)
    sys.exit(1 if LOG.fails else 0)


if __name__ == "__main__":
    main()
