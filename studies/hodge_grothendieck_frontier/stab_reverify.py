#!/usr/bin/env python3
"""
Exact arithmetic verification of the Albert cubic stabilizer dimensions.

    dim{A in gl_27 : S_A = 0} = 78
    dim Stab(1)     = 52   (orbit dim 26)
    dim Stab(E1)    = 61   (orbit dim 17)
    dim Stab(E1+E2) = 52   (orbit dim 26)

for the Albert algebra J3(D8*) (27-dimensional exceptional Jordan algebra over
the D8* octonion lattice).

DEFINITIONS:
  * Octonions O: coordinate basis e_0..e_7, e_0 = 1, e_i^2 = -1 (i>=1), Fano-plane
    lines [(1,2,3),(1,4,5),(2,4,6),(3,4,7),(1,7,6),(2,5,7),(3,6,5)] with cyclic
    positive orientation.
  * Lattice D8* = Z^8 + Z*s, s = (1/2,...,1/2); lattice basis ob = [e_0..e_6, s].
  * J = H_3(O) as 27 coords [d1,d2,d3, x1(8), x2(8), x3(8)]; hermitian matrix
    [[d1, x3, conj(x2)],[conj(x3), d2, x1],[x2, conj(x1), d3]]; Jordan product
    X o Y = (XY+YX)/2; slots x1 = X_23, x2 = X_31, x3 = X_12.
  * Cubic norm N(X) = det = d1d2d3 - d1|x1|^2 - d2|x2|^2 - d3|x3|^2
    + 2*coord_0((x1 x2) x3);  T = full symmetric polarization of N (T(x,x,x)=6N(x)).
  * 27-basis B = [diag(1,0,0), diag(0,1,0), diag(0,0,1)] + [slot(s,u) : s=1..3,
    u in ob]  (B is NOT the coordinate basis: B[10] = slot_1(s) has 8 nonzero coords).
  * S_A = 0  is the Lie-algebra condition for A to preserve N:
        T(Ax,y,z) + T(x,Ay,z) + T(x,y,Az) = 0   for all x,y,z,
    i.e. on basis triples i<=j<=k, with A b_i = sum_p M[p][i] b_p (M = matrix of A
    in BASIS COEFFICIENTS):
        sum_p [ M[p][i] T(p,j,k) + M[p][j] T(i,p,k) + M[p][k] T(i,j,p) ] = 0.
  * Stab(c2) = {A : S_A = 0 and A c2 = 0}; extra rows sum_i c2coef_i M[q][i] = 0
    for each output basis index q.  Orbit dim = rank(A |-> A c2 on g).

METHOD (rigor): rank mod p <= rank over Q always (integer rows), so mod-p ranks
give UPPER bounds on dim_Q ker.  Matching LOWER bounds come from explicit kernel
elements verified EXACTLY over Q (integer arithmetic after clearing dyadic
denominators): 26 left multiplications L_X (X traceless) + inner derivations
[L_X, L_Y].  When the mod-p upper bound equals the number of explicit independent
elements, dim_Q is pinned EXACTLY and the explicit elements span g, so the
stabilizer dims are then computed EXACTLY over Q by small Fraction systems
(27 x 78) on that basis, and cross-checked against the full mod-p systems.

CONSTRAINTS HONORED: pure stdlib; ZERO float literals anywhere in the file
(int and fractions.Fraction only in all mathematics; random test-data generation
uses exact integer draws (randint / integer permille); modular
arithmetic mod p allowed for rank checks); zero bare asserts (every check is
fail-closed `if not ...: raise`);
rank mod p used only where the inequality direction is mathematically valid.
"""
import heapq
import random
from fractions import Fraction as Fr
from collections import defaultdict

def log(msg):
    print(msg, flush=True)


rep = log


# ----------------------------------------------------------------------------
# primes for modular rank checks (rank mod p <= rank over Q)
# ----------------------------------------------------------------------------
P = (1 << 61) - 1           # 2^61-1 (Mersenne prime), primary
P2 = (1 << 89) - 1          # 2^89-1 (Mersenne prime), cross-check

RNG = random.Random(0x5EED5EED)


def rnd_fr(maxnum=3, maxdenexp=2):
    return Fr(RNG.randint(-maxnum, maxnum), 1 << RNG.randint(0, maxdenexp))


def rnd_oct():
    return [rnd_fr() for _ in range(8)]


def rnd_vec27():
    return [rnd_fr() for _ in range(27)]


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ============================================================================
# SECTION 1: octonions -- my own table construction + fail-closed axiom tests
# ============================================================================
log("=== SECTION 1: octonion arithmetic (own construction, own axiom tests) ===")

# Definitional data of the setup (study convention): Fano lines, each listed
# line (a,b,c) positively oriented cyclically: e_a e_b = e_c, e_b e_c = e_a,
# e_c e_a = e_b; reversed products negative (anti-commutativity); e_0 = 1 unit;
# e_i^2 = -1 for i >= 1.  (Derived equivalence to the alternative sign rule:
# s = +1 iff (line.index(j)-line.index(i)) % 3 == 1, which for a listed
# line (a,b,c) gives exactly the cyclic-positive convention used here.)
FANO_LINES = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7), (1, 7, 6), (2, 5, 7), (3, 6, 5)]

TAB = {}


def _tab_put(key, val):
    if key in TAB and TAB[key] != val:
        raise ValueError("octonion table conflict at %r: %r vs %r" % (key, TAB[key], val))
    TAB[key] = val


for _i in range(8):
    _tab_put((0, _i), (1, _i))
    _tab_put((_i, 0), (1, _i))
for _i in range(1, 8):
    _tab_put((_i, _i), (-1, 0))
for (_a, _b, _c) in FANO_LINES:
    for (_x, _y, _z) in ((_a, _b, _c), (_b, _c, _a), (_c, _a, _b)):
        _tab_put((_x, _y), (1, _z))
        _tab_put((_y, _x), (-1, _z))
if len(TAB) != 64:
    raise ValueError("octonion table incomplete: %d entries (expect 64)" % len(TAB))
TABROW = [[TAB[(i, j)] for j in range(8)] for i in range(8)]


def omul(x, y):
    """Octonion product; generic over int / Fraction (structure constants +-1)."""
    z = [0, 0, 0, 0, 0, 0, 0, 0]
    for i in range(8):
        xi = x[i]
        if xi == 0:
            continue
        Ti = TABROW[i]
        for j in range(8):
            yj = y[j]
            if yj == 0:
                continue
            s, k = Ti[j]
            z[k] += s * xi * yj
    return z


def odot(x, y):
    return sum(a * b for a, b in zip(x, y))


def oconj(x):
    return [x[0]] + [-c for c in x[1:]]


def oct_E(i):
    return [1 if k == i else 0 for k in range(8)]


# --- basis-level fail-closed checks: unit, squares, anti-commutativity ---
for _i in range(8):
    if omul(oct_E(0), oct_E(_i)) != oct_E(_i):
        raise ValueError("e_0 is not a left unit at index %d" % _i)
    if omul(oct_E(_i), oct_E(0)) != oct_E(_i):
        raise ValueError("e_0 is not a right unit at index %d" % _i)
for _i in range(1, 8):
    if omul(oct_E(_i), oct_E(_i)) != [-1, 0, 0, 0, 0, 0, 0, 0]:
        raise ValueError("e_%d^2 != -1" % _i)
for _i in range(1, 8):
    for _j in range(1, 8):
        if _i == _j:
            continue
        _s = [a + b for a, b in zip(omul(oct_E(_i), oct_E(_j)), omul(oct_E(_j), oct_E(_i)))]
        if _s != [0] * 8:
            raise ValueError("e_%d e_%d not anti-commutative" % (_i, _j))

# --- random-point fail-closed axiom tests (alternative, flexible, norm,
#     conjugation, Moufang) on exact rational points ---
_NAX = 120
for _t in range(_NAX):
    x = rnd_oct()
    y = rnd_oct()
    z = rnd_oct()
    if omul(omul(x, x), y) != omul(x, omul(x, y)):
        raise ValueError("left alternativity fails (trial %d)" % _t)
    if omul(omul(y, x), x) != omul(y, omul(x, x)):
        raise ValueError("right alternativity fails (trial %d)" % _t)
    if omul(omul(x, y), x) != omul(x, omul(y, x)):
        raise ValueError("flexibility fails (trial %d)" % _t)
    nxy = omul(x, y)
    if odot(nxy, nxy) != odot(x, x) * odot(y, y):
        raise ValueError("norm not multiplicative (trial %d)" % _t)
    if oconj(omul(x, y)) != omul(oconj(y), oconj(x)):
        raise ValueError("conjugation not an anti-automorphism (trial %d)" % _t)
    xc = omul(x, oconj(x))
    if xc[1:] != [0] * 7 or xc[0] != odot(x, x):
        raise ValueError("x*conj(x) != |x|^2 (trial %d)" % _t)
    if omul(x, omul(y, omul(x, z))) != omul(omul(omul(x, y), x), z):
        raise ValueError("Moufang identity fails (trial %d)" % _t)
rep("octonion table built by own cyclic-Fano rule; %d random exact axiom trials "
    "(alternativity/flexibility/norm-multiplicativity/conj/Moufang) all pass" % _NAX)

# ============================================================================
# SECTION 2: Jordan algebra H_3(O) -- own product/det/trace + validations
# ============================================================================
log("=== SECTION 2: Jordan algebra H_3(O), det, trace (own code + validations) ===")


def jdiag(d1, d2, d3, zero=0):
    return [d1, d2, d3] + [zero] * 24


def jslot(s, u, zero=0):
    """slot s in {1,2,3} holds octonion u; coords 3+(s-1)*8 .. +7."""
    c = [zero] * 27
    b = 3 + (s - 1) * 8
    for a in range(8):
        c[b + a] = u[a]
    return c


def jadd(X, Y):
    return [a + b for a, b in zip(X, Y)]


def jneg(X):
    return [-a for a in X]


def jsub(X, Y):
    return [a - b for a, b in zip(X, Y)]


def jscale(c, X):
    return [c * a for a in X]


def _sc(v):
    return [v, 0, 0, 0, 0, 0, 0, 0]


def jmat(X):
    """hermitian 3x3 octonion matrix of X (slots x1=X_23, x2=X_31, x3=X_12)."""
    d1, d2, d3 = X[0], X[1], X[2]
    x1 = X[3:11]
    x2 = X[11:19]
    x3 = X[19:27]
    return [[_sc(d1), x3, oconj(x2)],
            [oconj(x3), _sc(d2), x1],
            [x2, oconj(x1), _sc(d3)]]


def jmm(A, B):
    out = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = [0] * 8
            for k in range(3):
                p = omul(A[i][k], B[k][j])
                for a in range(8):
                    acc[a] += p[a]
            out[i][j] = acc
    return out


def jor(X, Y):
    """Jordan product X o Y = (XY + YX)/2 (Fraction path)."""
    MX, MY = jmat(X), jmat(Y)
    Pm = jmm(MX, MY)
    Qm = jmm(MY, MX)
    half = Fr(1, 2)
    R = [[[(Pm[i][j][a] + Qm[i][j][a]) * half for a in range(8)] for j in range(3)]
         for i in range(3)]
    for i in range(3):
        if R[i][i][1:] != [0] * 7:
            raise ValueError("Jordan product produced non-scalar diagonal entry")
    return [R[0][0][0], R[1][1][0], R[2][2][0]] + R[1][2] + R[2][0] + R[0][1]


def jdet(X):
    """Cubic norm (determinant); generic over int/Fraction (no division)."""
    d1, d2, d3 = X[0], X[1], X[2]
    x1 = X[3:11]
    x2 = X[11:19]
    x3 = X[19:27]
    t = omul(omul(x1, x2), x3)
    return (d1 * d2 * d3 - d1 * odot(x1, x1) - d2 * odot(x2, x2)
            - d3 * odot(x3, x3) + 2 * t[0])


def jtr(X):
    return X[0] + X[1] + X[2]


ONE27 = jdiag(Fr(1), Fr(1), Fr(1), Fr(0))

# --- anchors (fail-closed) ---
if jdet(jdiag(Fr(1), Fr(1), Fr(1), Fr(0))) != 1:
    raise ValueError("det(1) != 1")
if jdet(jdiag(Fr(2), Fr(3), Fr(5), Fr(0))) != 30:
    raise ValueError("det(diag(2,3,5)) != 30")
# kappa lock of the setup: B(diag(1,1,0),diag(0,0,1)) = 1
_kl = (jdet(jadd(jdiag(Fr(1), Fr(1), Fr(0), Fr(0)), jdiag(Fr(0), Fr(0), Fr(1), Fr(0))))
       - jdet(jdiag(Fr(1), Fr(1), Fr(0), Fr(0))) - jdet(jdiag(Fr(0), Fr(0), Fr(1), Fr(0))))
if _kl != 1:
    raise ValueError("kappa lock B(diag(1,1,0),diag(0,0,1)) != 1 (got %r)" % _kl)
# anchor: pure slot triple (x1,x2,x3) = (e1,e2,e3) has det = -2
# ( = 2*coord_0((e1 e2) e3) = 2*coord_0(e3 e3) ).
_Xs = jadd(jadd(jslot(1, oct_E(1), Fr(0)), jslot(2, oct_E(2), Fr(0))),
           jslot(3, oct_E(3), Fr(0)))
if jdet(_Xs) != -2:
    raise ValueError("det(pure slots e1,e2,e3) != -2 (got %r)" % jdet(_Xs))

# --- random fail-closed validations of product + det + trace ---
_NJ = 40
for _t in range(_NJ):
    X = rnd_vec27()
    Y = rnd_vec27()
    if jadd(X, Y) != jadd(Y, X):
        raise ValueError("element add not commutative")
    if jor(X, Y) != jor(Y, X):
        raise ValueError("Jordan product not commutative (trial %d)" % _t)
    if jor(X, ONE27) != X:
        raise ValueError("1 is not a Jordan unit (trial %d)" % _t)
    # Jordan identity
    XX = jor(X, X)
    if jor(jor(X, Y), XX) != jor(X, jor(Y, XX)):
        raise ValueError("Jordan identity fails (trial %d)" % _t)
    # trace form of the product
    lhs = jtr(jor(X, Y))
    rhs = (X[0] * Y[0] + X[1] * Y[1] + X[2] * Y[2]
           + 2 * (odot(X[3:11], Y[3:11]) + odot(X[11:19], Y[11:19])
                  + odot(X[19:27], Y[19:27])))
    if lhs != rhs:
        raise ValueError("tr(X o Y) formula mismatch (trial %d)" % _t)
    # Cayley-Hamilton / generic minimum polynomial of the cubic Jordan algebra:
    #   X^3 - tr(X) X^2 + s(X) X - det(X)*1 = 0,  s(X) = (tr(X)^2 - tr(X^2))/2
    X2 = jor(X, X)
    X3 = jor(X, X2)
    trX = jtr(X)
    sX = (trX * trX - jtr(X2)) * Fr(1, 2)
    ch = jsub(jsub(jadd(X3, jscale(-trX, X2)), jscale(-sX, X)),
              jscale(jdet(X), ONE27))
    if ch != [Fr(0)] * 27:
        raise ValueError("Cayley-Hamilton identity fails (trial %d)" % _t)
# diagonal matrices multiply componentwise
_a, _b, _c, _a2, _b2, _c2 = Fr(2), Fr(-1), Fr(3), Fr(5), Fr(7), Fr(-2)
if jor(jdiag(_a, _b, _c, Fr(0)), jdiag(_a2, _b2, _c2, Fr(0))) != \
   jdiag(_a * _a2, _b * _b2, _c * _c2, Fr(0)):
    raise ValueError("diagonal Jordan product not componentwise")
rep("Jordan product/det/trace validated: %d random trials (commutativity, unit, "
    "Jordan identity, trace form, Cayley-Hamilton X^3-trX*X^2+sX*X-detX=0), "
    "anchors det(1)=1, det(diag)=prod, kappa-lock=1, det(slots e1,e2,e3)=-2" % _NJ)

# ============================================================================
# SECTION 3: D8* lattice, 27-basis B, change of basis (own code)
# ============================================================================
log("=== SECTION 3: D8* lattice, 27-basis, change of basis (own code) ===")

# lattice basis ob = [e_0..e_6, s], s = (1/2,...,1/2)  (definitional setup)
OB_FR = [[Fr(1) if k == i else Fr(0) for k in range(8)] for i in range(7)] + \
        [[Fr(1, 2)] * 8]
OB_INT = [[2 if k == i else 0 for k in range(8)] for i in range(7)] + [[1] * 8]  # coords x2
for _a in range(8):
    for _k in range(8):
        if OB_FR[_a][_k] != Fr(OB_INT[_a][_k], 2):
            raise ValueError("OB int/frac mismatch at %d,%d" % (_a, _k))

# pitfall-related identity from the setup: e_7 = 2s - sum_{a=0..6} e_a
_e7 = [Fr(1) if k == 7 else Fr(0) for k in range(8)]
_rhs = jsub(jscale(Fr(2), OB_FR[7]),
            [sum(OB_FR[a][k] for a in range(7)) for k in range(8)])
if _e7 != _rhs:
    raise ValueError("e_7 != 2s - sum e_a (lattice identity fails)")


# D8* membership: all coords integral, or all coords half-integral (odd/2)
def in_D8star(x):
    if all(v.denominator == 1 for v in x):
        return True
    if all(v.denominator == 2 for v in x):
        return True
    return False


# fail-closed closure of D8* under my omul on all 81 generator pairs
_GENS = [[Fr(1) if k == i else Fr(0) for k in range(8)] for i in range(8)] + \
        [[Fr(1, 2)] * 8]
for _g1 in _GENS:
    for _g2 in _GENS:
        if not in_D8star(omul(_g1, _g2)):
            raise ValueError("D8* not closed under octonion multiplication")
rep("D8* lattice: basis [e_0..e_6, s]; e_7 = 2s - sum e_a verified; closed under "
    "own omul on all 81 generator pairs")

# 27-basis B (definitional setup): 3 diagonal units + slot(s,u), s=1..3, u in ob
B_FR = ([jdiag(Fr(1), Fr(0), Fr(0), Fr(0)),
         jdiag(Fr(0), Fr(1), Fr(0), Fr(0)),
         jdiag(Fr(0), Fr(0), Fr(1), Fr(0))]
        + [jslot(s, u, Fr(0)) for s in (1, 2, 3) for u in OB_FR])
B_INT = ([jdiag(2, 0, 0, 0), jdiag(0, 2, 0, 0), jdiag(0, 0, 2, 0)]
         + [jslot(s, u, 0) for s in (1, 2, 3) for u in OB_INT])   # coords x2
if len(B_FR) != 27:
    raise ValueError("basis B does not have 27 vectors")
for _i in range(27):
    for _q in range(27):
        if B_FR[_i][_q] != Fr(B_INT[_i][_q], 2):
            raise ValueError("B int/frac mismatch at %d,%d" % (_i, _q))

# PITFALL 1 anchor: B is not the coordinate basis -- B[10] = slot_1(s) must have
# 8 nonzero coordinates (while its basis-coefficient vector is e_10, 1 nonzero).
_nz10 = sum(1 for v in B_FR[10] if v != 0)
if _nz10 != 8:
    raise ValueError("PITFALL-1 anchor broken: B[10] has %d nonzero coords (expect 8)"
                     % _nz10)
rep("PITFALL-1 anchor confirmed: B[10] = slot_1(s) has %d nonzero raw coords "
    "(basis-coefficient vector is e_10) -- coords != coefficients" % _nz10)

# change of basis: coords v = MB^T . coef  =>  coef = (MB^{-1})^T . v
MB = [[B_FR[i][q] for q in range(27)] for i in range(27)]


def mat_inv(M):
    """Own Fraction Gauss-Jordan inverse."""
    n = len(M)
    A = [list(row) + [Fr(1) if i == j else Fr(0) for j in range(n)]
         for i, row in enumerate(M)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix in mat_inv")
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [v / pv for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]


def det_fr(M):
    n = len(M)
    A = [[Fr(v) for v in row] for row in M]
    det = Fr(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fr(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        pv = A[c][c]
        det *= pv
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / pv
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return det


def matmul_fr(A, B):
    n = len(A)
    m = len(B[0])
    Bt = [[B[q][j] for q in range(len(B))] for j in range(m)]
    return [[sum(A[i][q] * Bt[j][q] for q in range(len(B))) for j in range(m)]
            for i in range(n)]


MBinv = mat_inv(MB)
# fail-closed: MB * MBinv == I
_I27 = matmul_fr(MB, MBinv)
for _i in range(27):
    for _j in range(27):
        if _I27[_i][_j] != (Fr(1) if _i == _j else Fr(0)):
            raise ValueError("MB*MBinv != I at %d,%d" % (_i, _j))
# fail-closed: |det MB| = covolume of J3(D8*) = covol(Z^3)*covol(D8*)^3 = (1/2)^3
_dMB = det_fr(MB)
if _dMB not in (Fr(1, 8), Fr(-1, 8)):
    raise ValueError("|det MB| != 1/8 (got %r) -- basis/covolume mismatch" % _dMB)
# fail-closed: all MBinv denominators are powers of 2 (dyadic; needed for int scaling)
_KMB = 0
for _q in range(27):
    for _p in range(27):
        d = MBinv[_q][_p].denominator
        if d & (d - 1) != 0:
            raise ValueError("MBinv entry not dyadic at %d,%d" % (_q, _p))
        if d > (1 << _KMB):
            _KMB = d.bit_length() - 1


def to_coefs(v):
    """coords -> basis coefficients: coef_p = sum_q MBinv[q][p] * v[q]."""
    return [sum(MBinv[q][p] * v[q] for q in range(27)) for p in range(27)]


def from_coefs(c):
    """basis coefficients -> coords: v_q = sum_i c_i * MB[i][q]."""
    return [sum(c[i] * MB[i][q] for i in range(27)) for q in range(27)]


# fail-closed roundtrips and basis identity
for _i in range(27):
    if to_coefs(B_FR[_i]) != [Fr(1) if p == _i else Fr(0) for p in range(27)]:
        raise ValueError("to_coefs(B[%d]) != e_%d" % (_i, _i))
for _t in range(40):
    v = rnd_vec27()
    if from_coefs(to_coefs(v)) != v:
        raise ValueError("coords->coefs->coords roundtrip fails (trial %d)" % _t)
    c = rnd_vec27()
    if to_coefs(from_coefs(c)) != c:
        raise ValueError("coefs->coords->coefs roundtrip fails (trial %d)" % _t)
# c2 elements in basis coefficients (fail-closed, expected simple values)
C2_LIST = [("1", jdiag(Fr(1), Fr(1), Fr(1), Fr(0))),
           ("E1", jdiag(Fr(1), Fr(0), Fr(0), Fr(0))),
           ("E1+E2", jdiag(Fr(1), Fr(1), Fr(0), Fr(0)))]
C2_COEFS = {}
for _name, _c2 in C2_LIST:
    _cc = to_coefs(_c2)
    if any(v.denominator != 1 for v in _cc):
        raise ValueError("c2=%s basis coefficients not integral" % _name)
    C2_COEFS[_name] = [int(v) for v in _cc]
if C2_COEFS["1"] != [1, 1, 1] + [0] * 24:
    raise ValueError("coefs(1) != [1,1,1,0...]")
if C2_COEFS["E1"] != [1] + [0] * 26:
    raise ValueError("coefs(E1) != e_0")
if C2_COEFS["E1+E2"] != [1, 1] + [0] * 25:
    raise ValueError("coefs(E1+E2) != [1,1,0...]")
rep("change of basis: own Gauss-Jordan inverse; MB*MBinv=I, |det MB|=1/8 "
    "(covolume of J3(D8*)), dyadic denominators (max 2^%d); roundtrips and "
    "to_coefs(B[i])=e_i all exact; c2 coefs: 1->[1,1,1], E1->e_0, E1+E2->[1,1]"
    % _KMB)

# ============================================================================
# SECTION 4: polarization tensor T on the basis (own code, int fast path)
# ============================================================================
log("=== SECTION 4: polarization tensor T on basis B (own code) ===")


def bsum_int(idxs):
    c = [0] * 27
    for i in idxs:
        bi = B_INT[i]
        for q in range(27):
            c[q] += bi[q]
    return c


# B_INT holds coords x2 (scale 1); jdet is cubic-homogeneous, so jdet(B_INT-sum)
# = 8 * det(real sum).  All values below are ints at scale 3 (= 8*real).
N1 = [jdet(B_INT[i]) for i in range(27)]
N2 = {}
for i in range(27):
    for j in range(i, 27):
        N2[(i, j)] = jdet(bsum_int((i, j)))
N3 = {}
for i in range(27):
    for j in range(i, 27):
        for k in range(j, 27):
            N3[(i, j, k)] = jdet(bsum_int((i, j, k)))

# fail-closed: det is integral on the lattice J3(D8*) (random lattice points)
for _t in range(200):
    idxs = [RNG.randrange(27) for _ in range(RNG.randint(1, 4))]
    v = bsum_int(idxs)
    if jdet(v) % 8 != 0:
        raise ValueError("det not integral on lattice point (trial %d)" % _t)

T = {}
for (i, j, k), v3 in N3.items():
    t = v3 - N2[(i, j)] - N2[(i, k)] - N2[(j, k)] + N1[i] + N1[j] + N1[k]
    if t % 8 != 0:
        raise ValueError("T entry not integral at %r" % ((i, j, k),))
    T[(i, j, k)] = t // 8


def Tget(a, b, c):
    if a <= b:
        if b <= c:
            key = (a, b, c)
        elif a <= c:
            key = (a, c, b)
        else:
            key = (c, a, b)
    else:
        if a <= c:
            key = (b, a, c)
        elif b <= c:
            key = (b, c, a)
        else:
            key = (c, b, a)
    return T.get(key, 0)


# fail-closed: T(a,a,a) = 6 N(b_a) and int fast path == Fraction path on samples
for a in range(27):
    if N1[a] % 8 != 0:
        raise ValueError("N(b_%d) not integral" % a)
    if T.get((a, a, a), 0) != 6 * (N1[a] // 8):
        raise ValueError("T(a,a,a) != 6N(b_a) at a=%d" % a)
for _t in range(60):
    i = RNG.randrange(27)
    j = RNG.randrange(27)
    k = RNG.randrange(27)
    fr_val = (jdet(jadd(jadd(B_FR[i], B_FR[j]), B_FR[k]))
              - jdet(jadd(B_FR[i], B_FR[j])) - jdet(jadd(B_FR[i], B_FR[k]))
              - jdet(jadd(B_FR[j], B_FR[k]))
              + jdet(B_FR[i]) + jdet(B_FR[j]) + jdet(B_FR[k]))
    if Fr(Tget(i, j, k)) != fr_val:
        raise ValueError("int-fast-path T != Fraction-path T at %r" % ((i, j, k),))

# pair table for fast row evaluation: TKL[pi][p] = T(p, j, k) for pair (j,k), j<=k
PAIRS = [(j, k) for j in range(27) for k in range(j, 27)]
PI = {pk: idx for idx, pk in enumerate(PAIRS)}
NP = len(PAIRS)
TKL = [[Tget(p, j, k) for p in range(27)] for (j, k) in PAIRS]
_NNZ_T = sum(1 for v in T.values() if v)
rep("tensor T on basis: %d sorted triples, %d nonzero entries; T(a,a,a)=6N(b_a) "
    "holds; int fast path == Fraction path on 60 random triples; det integral on "
    "200 random lattice points" % (len(T), _NNZ_T))


def Tdir(x, y, z):
    """Fully direct polarization of det on elements (coords), Fraction path."""
    return (jdet(jadd(jadd(x, y), z)) - jdet(jadd(x, y)) - jdet(jadd(x, z))
            - jdet(jadd(y, z)) + jdet(x) + jdet(y) + jdet(z))


def tensor_eval(cu, cv, cw):
    """T on coefficient vectors via the tensor (sum over ordered triples)."""
    tot = Fr(0)
    for (a, b, c), t in T.items():
        if t == 0:
            continue
        if a == b == c:
            perms = ((a, b, c),)
        elif a == b:
            perms = ((a, a, c), (a, c, a), (c, a, a))
        elif b == c:
            perms = ((a, b, b), (b, a, b), (b, b, a))
        else:
            perms = ((a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a))
        for (p1, p2, p3) in perms:
            tot += t * cu[p1] * cv[p2] * cw[p3]
    return tot


# fail-closed: tensor == direct det-polarization on random coefficient triples
for _t in range(80):
    cu = rnd_vec27()
    cv = rnd_vec27()
    cw = rnd_vec27()
    x = from_coefs(cu)
    y = from_coefs(cv)
    z = from_coefs(cw)
    if tensor_eval(cu, cv, cw) != Tdir(x, y, z):
        raise ValueError("tensor != direct polarization (trial %d)" % _t)
    if Tdir(x, y, z) != Tdir(y, x, z) or Tdir(x, y, z) != Tdir(x, z, y):
        raise ValueError("direct polarization not symmetric (trial %d)" % _t)
rep("tensor validated against fully direct det-polarization on 80 random "
    "coefficient triples (exact Fraction equality)")

# ============================================================================
# SECTION 5: row system S_A = 0 (basis coefficients) + validations
# ============================================================================
log("=== SECTION 5: row system S_A=0 in basis coefficients + validations ===")

NCOLS = 729  # unknowns M[p][i] at column col(i,p) = i*27 + p


def col_of(i, p):
    return i * 27 + p


def build_rows():
    """Rows of S_A=0 on basis triples i<=j<=k, in BASIS COEFFICIENTS.

    Row (i,j,k):  sum_p [ M[p][i] T(p,j,k) + M[p][j] T(i,p,k)
                          + M[p][k] T(i,j,p) ] = 0 .
    """
    rows = []
    for i in range(27):
        for j in range(i, 27):
            for k in range(j, 27):
                row = {}
                for p in range(27):
                    t1 = Tget(p, j, k)
                    if t1:
                        c = col_of(i, p)
                        row[c] = row.get(c, 0) + t1
                    t2 = Tget(i, p, k)
                    if t2:
                        c = col_of(j, p)
                        row[c] = row.get(c, 0) + t2
                    t3 = Tget(i, j, p)
                    if t3:
                        c = col_of(k, p)
                        row[c] = row.get(c, 0) + t3
                row = {c: v for c, v in row.items() if v}
                if row:
                    rows.append(row)
    return rows


def rowvals_W(M):
    """W[i][pi] = sum_p M[p][i] * T(p, j, k) for pair pi=(j,k); generic numeric."""
    W = []
    for i in range(27):
        colv = [M[p][i] for p in range(27)]
        W.append([sum(colv[p] * TKL[pi][p] for p in range(27)) for pi in range(NP)])
    return W


def rowval_from_W(W, i, j, k):
    return W[i][PI[(j, k)]] + W[j][PI[(i, k)]] + W[k][PI[(i, j)]]


def all_rows_zero(M):
    """True iff all 3654 row values vanish for matrix M (M[p][i])."""
    W = rowvals_W(M)
    for i in range(27):
        Wi = W[i]
        for j in range(i, 27):
            for k in range(j, 27):
                if Wi[PI[(j, k)]] + W[j][PI[(i, k)]] + W[k][PI[(i, j)]] != 0:
                    return False, (i, j, k)
    return True, None


def apply_M(M, xcoefs):
    return [sum(M[p][i] * xcoefs[i] for i in range(27)) for p in range(27)]


def SA_direct(M, i, j, k):
    """Fully direct element-level S_A(b_i,b_j,b_k) via det polarization."""
    ei = [Fr(1) if p == i else Fr(0) for p in range(27)]
    ej = [Fr(1) if p == j else Fr(0) for p in range(27)]
    ek = [Fr(1) if p == k else Fr(0) for p in range(27)]
    Abi = from_coefs(apply_M(M, ei))
    Abj = from_coefs(apply_M(M, ej))
    Abk = from_coefs(apply_M(M, ek))
    return (Tdir(Abi, B_FR[j], B_FR[k]) + Tdir(B_FR[i], Abj, B_FR[k])
            + Tdir(B_FR[i], B_FR[j], Abk))


ROWS0 = build_rows()
_NNZ0 = sum(len(r) for r in ROWS0)
rep("built %d nonzero rows (%d nonzeros) from %d basis triples"
    % (len(ROWS0), _NNZ0, 3654))

# --- validation 1: row formula == fully direct element-level S_A on samples,
#     for random matrices A (exact Fraction equality) ---
for _t in range(2):
    M = [[rnd_fr() for _ in range(27)] for _ in range(27)]
    W = rowvals_W(M)
    for _s in range(60):
        i = RNG.randrange(27)
        j = RNG.randrange(i, 27)
        k = RNG.randrange(j, 27)
        if rowval_from_W(W, i, j, k) != SA_direct(M, i, j, k):
            raise ValueError("row formula != direct element-level S_A at %r (A #%d)"
                             % ((i, j, k), _t))
rep("validation: row formula == fully direct element-level S_A on 60 random "
    "triples x 2 random matrices A (exact)")

# --- validation 2 (independent method, replicated here): A = L_X with X
#     traceless diagonal must give 0 on ALL 3654 triples; plus more traceless X;
#     plus fully direct S_A == 0 on random triples; plus a non-kernel sanity. ---
def build_LX(X):
    """Matrix (basis coefficients) of A = L_X : M[p][i] = coef of b_p in X o b_i."""
    M = [[None] * 27 for _ in range(27)]
    for i in range(27):
        col = to_coefs(jor(X, B_FR[i]))
        for p in range(27):
            M[p][i] = col[p]
    return M


X_TESTS = [jdiag(Fr(1), Fr(-1), Fr(0), Fr(0)),
           jdiag(Fr(1), Fr(0), Fr(-1), Fr(0)),
           jdiag(Fr(0), Fr(1), Fr(-1), Fr(0)),
           B_FR[3],
           jsub(B_FR[0], B_FR[1])]
for _xi, X in enumerate(X_TESTS):
    if jtr(X) != 0:
        raise ValueError("test X #%d not traceless" % _xi)
    M = build_LX(X)
    ok, bad = all_rows_zero(M)
    if not ok:
        raise ValueError("L_X (X #%d) NOT in ker S_A; first bad triple %r" % (_xi, bad))
    for _s in range(40):
        i = RNG.randrange(27)
        j = RNG.randrange(i, 27)
        k = RNG.randrange(j, 27)
        if SA_direct(M, i, j, k) != 0:
            raise ValueError("direct S_A(L_X #%d) != 0 at %r" % (_xi, (i, j, k)))
rep("validation (independent method replicated): A = L_X for 5 traceless X (incl. "
    "diag(1,-1,0)) gives 0 on ALL 3654 row-formula triples and on 40 random "
    "fully-direct element-level triples each")

# non-kernel sanity: A = identity must NOT satisfy the rows
_Mid = [[Fr(1) if p == i else Fr(0) for i in range(27)] for p in range(27)]
_Wid = rowvals_W(_Mid)
_r012 = rowval_from_W(_Wid, 0, 1, 2)
if _r012 != 3 * Tget(0, 1, 2) or _r012 == 0:
    raise ValueError("identity-matrix sanity check failed (row(0,1,2)=%r)" % _r012)
rep("non-kernel sanity: A = identity gives row(0,1,2) = %r != 0 (system is not "
    "trivially zero)" % _r012)

# --- PITFALL 1 decisive test: plugging RAW COORDINATES of A b_i into the row
#     formula (instead of basis coefficients) must BREAK the known kernel
#     element L_X. ---
X = X_TESTS[0]
M_coef = build_LX(X)
C_coord = [[None] * 27 for _ in range(27)]   # C[q][i] = raw coord q of X o b_i
for i in range(27):
    el = jor(X, B_FR[i])
    for q in range(27):
        C_coord[q][i] = el[q]
_Wbug = rowvals_W(C_coord)
_badbug = None
for i in range(27):
    for j in range(i, 27):
        for k in range(j, 27):
            if rowval_from_W(_Wbug, i, j, k) != 0:
                _badbug = (i, j, k)
                break
        if _badbug:
            break
    if _badbug:
        break
if _badbug is None:
    raise ValueError("PITFALL-1 test inconclusive: raw-coords rows also vanish "
                     "for L_X (expected them to FAIL)")
_okcoef, _ = all_rows_zero(M_coef)
if not _okcoef:
    raise ValueError("PITFALL-1 control failed: basis-coefficient rows do not "
                     "vanish for L_X")
rep("PITFALL-1 decisive test passed: raw-coords plug-in FAILS for known kernel "
    "element L_X (first bad triple %r) while basis-coefficient rows all vanish "
    "-- coords vs coefficients genuinely matters" % (_badbug,))

# ============================================================================
# SECTION 6: own exact eliminators + test suite (incl. PITFALL 2)
# ============================================================================
log("=== SECTION 6: own eliminators + test suite (pitfall 2) ===")


def dense_rank_fr(rows, ncols):
    A = [[Fr(v) for v in r] for r in rows]
    n = len(A)
    r = 0
    rank = 0
    for c in range(ncols):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c] / pv
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
        rank += 1
        if r >= n:
            break
    return rank


def dense_rank_modp(rows, ncols, p):
    A = [[v % p for v in r] for r in rows]
    n = len(A)
    r = 0
    rank = 0
    for c in range(ncols):
        piv = None
        for i in range(r, n):
            if A[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(v * inv) % p for v in A[r]]
        for i in range(n):
            if i != r and A[i][c] % p:
                f = A[i][c]
                A[i] = [(a - f * b) % p for a, b in zip(A[i], A[r])]
        r += 1
        rank += 1
        if r >= n:
            break
    return rank


def _elim_row_onpass(row, prow, c, f, p):
    """CORRECT one-pass update over the UNION of keys (pitfall-2 compliant):
    newrow[k] = row[k] - f*prow[k] computed exactly once per key."""
    newrow = {}
    for k in set(row) | set(prow):
        if k == c:
            continue
        nv = (row.get(k, 0) - f * prow.get(k, 0)) % p
        if nv:
            newrow[k] = nv
    return newrow


def _elim_row_twoloop_buggy(row, prow, c, f, p):
    """BUGGY two-loop variant (pitfall 2): shared keys are
    subtracted TWICE (once per loop)."""
    newrow = {}
    for k in row:                                   # loop 1 over row keys
        if k == c:
            continue
        newrow[k] = (row[k] - f * prow.get(k, 0)) % p
    for k in prow:                                  # loop 2 over pivot keys -- BUG
        if k == c:
            continue
        newrow[k] = (newrow.get(k, 0) - f * prow[k]) % p
    return {k: v for k, v in newrow.items() if v}


def sparse_rank_modp(rows_in, ncols, p, label="",
                     elim_row=_elim_row_onpass):
    """Own sparse exact Gaussian elimination mod p with dynamic min-degree
    column ordering.  Returns (rank, pivots, completed).

    pivots is a list of (col, normalized row dict) in CREATION order.  Property
    (induction on creation steps): each pivot row is clean of all EARLIER-CREATED
    pivot columns, because when a column is pivoted every alive row containing it
    is cleaned of it, and fill-in can only add keys from pivot rows (which are
    themselves clean of earlier pivot columns).  Consequently rows must be
    reduced against pivots in CREATION order (see reduce_against_pivots)."""
    rows = []
    for r in rows_in:
        rr = {c: (v % p) for c, v in r.items()}
        rr = {c: v for c, v in rr.items() if v}
        if rr:
            rows.append(rr)
    n = len(rows)
    colset = [set() for _ in range(ncols)]
    colcount = [0] * ncols
    for idx, r in enumerate(rows):
        for c in r:
            colset[c].add(idx)
            colcount[c] += 1
    alive = [True] * n
    heap = [(colcount[c], c) for c in range(ncols) if colcount[c] > 0]
    heapq.heapify(heap)
    used_col = [False] * ncols
    pivots = []
    rank = 0
    while heap:
        cnt, c = heapq.heappop(heap)
        if used_col[c]:
            continue
        if colcount[c] == 0:
            continue
        if cnt != colcount[c]:
            heapq.heappush(heap, (colcount[c], c))
            continue
        best = -1
        bestlen = 1 << 30
        for i in colset[c]:
            if alive[i] and c in rows[i]:
                li = len(rows[i])
                if li < bestlen:
                    bestlen = li
                    best = i
        if best < 0:
            # safety net: recount from scratch; inconsistency => fail closed
            real = sum(1 for i in colset[c] if alive[i] and c in rows[i])
            colcount[c] = real
            if real > 0:
                heapq.heappush(heap, (real, c))
                continue
            raise ValueError("%s internal colcount inconsistency at col %d" % (label, c))
        bi = best
        prow = rows[bi]
        inv = pow(prow[c], p - 2, p)
        prow = {k: (v * inv) % p for k, v in prow.items()}
        rows[bi] = prow
        alive[bi] = False
        used_col[c] = True
        rank += 1
        pivots.append((c, prow))
        for k in prow:
            colset[k].discard(bi)
            colcount[k] -= 1
        for i in list(colset[c]):
            if i == bi or not alive[i]:
                continue
            row = rows[i]
            if c not in row:
                continue
            f = row[c]
            newrow = elim_row(row, prow, c, f, p)
            oldkeys = set(row)
            newkeys = set(newrow)
            rows[i] = newrow
            for k in oldkeys - newkeys:
                colset[k].discard(i)
                colcount[k] -= 1
            for k in newkeys - oldkeys:
                if colcount[k] == 0:
                    heapq.heappush(heap, (1, k))
                colset[k].add(i)
                colcount[k] += 1
            if not newrow:
                alive[i] = False
    return rank, pivots, True   # pivots in CREATION order (do not re-sort!)


def reduce_against_pivots(row, pivots, p):
    """Reduce one row modulo the row space spanned by normalized pivots.
    `pivots` MUST be in creation order (see sparse_rank_modp): each pivot row is
    clean of all earlier-created pivot columns, so eliminating in creation order
    never reintroduces an already-processed pivot column.  Used for the
    rank(A u B) = rank(A) + rank(B mod span A) decomposition (method B)."""
    row = {c: (v % p) for c, v in row.items()}
    row = {c: v for c, v in row.items() if v}
    for (c, pr) in pivots:
        if c in row:
            f = row[c]
            row = _elim_row_onpass(row, pr, c, f, p)
            if not row:
                break
    return row


class IndepChecker(object):
    """Online exact independence test mod p (incremental Gaussian elimination)."""

    def __init__(self, p, ncols):
        self.p = p
        self.ncols = ncols
        self.piv = {}   # leading col -> normalized row dict

    def add(self, vec):
        """vec: dict col->int.  Returns True iff vec is independent of all
        previously added vectors (and then adds it).  Pivots are stored in a
        dict, i.e. in CREATION (insertion) order, and reduction iterates in that
        order -- required because each pivot row is only guaranteed clean of
        earlier-created pivot columns."""
        p = self.p
        row = {c: (v % p) for c, v in vec.items()}
        row = {c: v for c, v in row.items() if v}
        for c in self.piv:
            if c in row:
                pr = self.piv[c]
                f = row[c]
                row = _elim_row_onpass(row, pr, c, f, p)
                if not row:
                    return False
        if not row:
            return False
        c = min(row)
        inv = pow(row[c], p - 2, p)
        self.piv[c] = {k: (v * inv) % p for k, v in row.items()}
        return True

    def count(self):
        return len(self.piv)


# ---------------- eliminator test suite (fail-closed) ----------------
_NT = 0
for _trial in range(120):
    nr = RNG.randint(2, 12)
    nc = RNG.randint(2, 12)
    dens_pm = RNG.choice([250, 500, 800, 1000])   # exact integer permille
    rows = []
    for _ in range(nr):
        row = {}
        for c in range(nc):
            if RNG.randint(0, 999) < dens_pm:
                v = RNG.randint(-5, 5)
                if v:
                    row[c] = v
        rows.append(row)
    dense_rows = [[row.get(c, 0) for c in range(nc)] for row in rows]
    rfr = dense_rank_fr(dense_rows, nc)
    r101 = dense_rank_modp(dense_rows, nc, 101)
    if r101 > rfr:
        raise ValueError("dense mod-101 rank > dense Q rank (impossible) trial %d" % _trial)
    rsp, _, done = sparse_rank_modp(rows, nc, 101)
    if not done:
        raise ValueError("sparse eliminator capped on tiny system (trial %d)" % _trial)
    if rsp != r101:
        raise ValueError("sparse != dense mod 101 (trial %d): %d vs %d"
                         % (_trial, rsp, r101))
    rspP, _, done = sparse_rank_modp(rows, nc, P)
    if not done:
        raise ValueError("sparse eliminator capped mod P (trial %d)" % _trial)
    if rspP != rfr:
        # minors are far smaller than P here, so this must not happen
        raise ValueError("sparse mod P != dense Q rank (trial %d): %d vs %d"
                         % (_trial, rspP, rfr))
    # method B decomposition check on the same system
    half = max(1, nr // 2)
    rA, pivA, doneA = sparse_rank_modp(rows[:half], nc, 101)
    if not doneA:
        raise ValueError("method-B base capped (trial %d)" % _trial)
    resid = [reduce_against_pivots(r, pivA, 101) for r in rows[half:]]
    resid = [r for r in resid if r]
    rB = rA + dense_rank_modp([[r.get(c, 0) for c in range(nc)] for r in resid], nc, 101)
    if rB != r101:
        raise ValueError("method-B decomposition wrong (trial %d): %d vs %d"
                         % (_trial, rB, r101))
    _NT += 1
# structured known-rank systems: rows = random integer combos of k independent rows
for _trial in range(40):
    nc = RNG.randint(3, 10)
    k = RNG.randint(1, min(nc, 6))
    nr = RNG.randint(k, 12)
    base = []
    for _ in range(k):
        base.append({c: RNG.randint(-4, 4) for c in range(nc)
                     if RNG.randint(0, 9) < 7 and RNG.randint(-4, 4) != 0})
    rows = []
    for _ in range(nr):
        row = defaultdict(int)
        for _ in range(RNG.randint(1, 3)):
            bi = RNG.randrange(len(base))
            coef = RNG.randint(-3, 3)
            for c, v in base[bi].items():
                row[c] += coef * v
        rows.append({c: v for c, v in row.items() if v})
    dense_rows = [[row.get(c, 0) for c in range(nc)] for row in rows]
    rfr = dense_rank_fr(dense_rows, nc)
    if rfr > k:
        raise ValueError("structured system rank %d > k=%d (trial %d)" % (rfr, k, _trial))
    rsp, _, done = sparse_rank_modp(rows, nc, P)
    if not done or rsp != rfr:
        raise ValueError("structured known-rank system failed (trial %d): %d vs %d"
                         % (_trial, rsp, rfr))
    _NT += 1
# targeted anti-double-subtraction systems (rows share >=2 keys with pivots).
# The first is a minimal deterministic rank-changer for the two-loop bug:
# correct elimination of {0:1,1:2} by pivot {0:1,1:1} leaves {1:1} (rank 2),
# while the double-subtracting two-loop variant zeroes it (rank 1).
TARGETED = [
    ([{0: 1, 1: 1}, {0: 1, 1: 2}], 2),
    ([{0: 1, 1: 1, 2: 1}, {0: 1, 1: 1, 3: 1}, {0: 1, 2: 1, 3: 1}, {1: 1, 2: 1, 3: 1}], 4),
    ([{0: 1, 1: 2, 2: 3}, {0: 2, 1: 1, 3: 1}, {0: 3, 2: 1, 3: 2}, {1: 1, 2: 2, 3: 3}], 4),
    ([{0: 1, 1: 1}, {0: 1, 2: 1}, {0: 1, 3: 1}, {1: 1, 2: 1, 3: 1}], 4),
    ([{0: 2, 1: 3, 2: 5}, {0: 1, 1: 1, 2: 1, 3: 1}, {0: 3, 1: 2, 3: 4}], 4),
]
for _ti, (trows, tncols) in enumerate(TARGETED):
    dense_rows = [[r.get(c, 0) for c in range(tncols)] for r in trows]
    rfr = dense_rank_fr(dense_rows, tncols)
    rsp, _, done = sparse_rank_modp(trows, tncols, P)
    if not done or rsp != rfr:
        raise ValueError("targeted system %d failed: %d vs %d" % (_ti, rsp, rfr))
    _NT += 1
# the buggy two-loop eliminator MUST be caught by this suite (fail-closed)
_buggy_caught = False
for _trial in range(200):
    nr = RNG.randint(2, 8)
    nc = RNG.randint(2, 6)
    rows = []
    for _ in range(nr):
        row = {}
        for c in range(nc):
            if RNG.randint(0, 9) < 8:
                v = RNG.randint(-4, 4)
                if v:
                    row[c] = v
        rows.append(row)
    dense_rows = [[row.get(c, 0) for c in range(nc)] for row in rows]
    rfr = dense_rank_fr(dense_rows, nc)
    rbug, _, doneb = sparse_rank_modp(rows, nc, P,
                                      elim_row=_elim_row_twoloop_buggy)
    if doneb and rbug != rfr:
        _buggy_caught = True
        break
for _ti, (trows, tncols) in enumerate(TARGETED):
    dense_rows = [[r.get(c, 0) for c in range(tncols)] for r in trows]
    rfr = dense_rank_fr(dense_rows, tncols)
    rbug, _, doneb = sparse_rank_modp(trows, tncols, P,
                                      elim_row=_elim_row_twoloop_buggy)
    if doneb and rbug != rfr:
        _buggy_caught = True
        break
if not _buggy_caught:
    raise ValueError("PITFALL-2 test suite FAILS to detect the two-loop "
                     "double-subtraction bug -- suite is inadequate")
rep("eliminator suite: %d systems (random, structured known-rank, targeted "
    "shared-key) -- own one-pass-union sparse elimination == dense Fraction/mod-p "
    "reference everywhere; method-B decomposition verified; the two-loop "
    "double-subtraction variant IS detected by the suite (pitfall 2 covered)"
    % _NT)

# ============================================================================
# SECTION 7: explicit kernel elements over Q (exact lower bounds)
# ============================================================================
log("=== SECTION 7: explicit exactly-verified kernel elements (lower bounds) ===")


def scale_to_int_matrix(M):
    """M[p][i] Fraction with dyadic denominators -> (int matrix, scale s) with
    M = Mint / 2^s.  Fail-closed on non-dyadic or non-integral scaling."""
    s = 0
    for p in range(27):
        for i in range(27):
            d = M[p][i].denominator
            if d & (d - 1) != 0:
                raise ValueError("non-dyadic entry in element matrix")
            if d > (1 << s):
                s = d.bit_length() - 1
    Mint = [[0] * 27 for _ in range(27)]
    for p in range(27):
        for i in range(27):
            v = M[p][i] * (1 << s)
            if v.denominator != 1:
                raise ValueError("scaling to int failed")
            Mint[p][i] = int(v)
    return Mint, s


def matmul_int(A, B):
    n = 27
    Bt = [[B[q][i] for q in range(n)] for i in range(n)]
    return [[sum(A[p][q] * Bt[i][q] for q in range(n)) for i in range(n)]
            for p in range(n)]


def matvec_int(M, v):
    return [sum(M[p][i] * v[i] for i in range(27)) for p in range(27)]


# traceless candidates spanning the 26-dim traceless space:
#   b_0-b_1, b_1-b_2 (diagonal traceless) + 24 slot basis vectors
XS = [jsub(B_FR[0], B_FR[1]), jsub(B_FR[1], B_FR[2])] + [B_FR[i] for i in range(3, 27)]
if len(XS) != 26:
    raise ValueError("XS does not have 26 candidates")
for _i, X in enumerate(XS):
    if jtr(X) != 0:
        raise ValueError("XS[%d] not traceless" % _i)
# fail-closed: they are independent (rank 26 over Q)
_xmat = [[XS[i][q] for q in range(27)] for i in range(26)]
if dense_rank_fr(_xmat, 27) != 26:
    raise ValueError("traceless candidates are not independent")

# build L_X matrices, scale to ints, verify ALL 3654 rows vanish exactly (ints)
ELEMS = []          # list of (Mint, scale, kind, tag)
indep = IndepChecker(P, NCOLS)
for _xi, X in enumerate(XS):
    M = build_LX(X)
    Mint, s = scale_to_int_matrix(M)
    ok, bad = all_rows_zero(Mint)
    if not ok:
        raise ValueError("L_X #%d fails rows at %r (exact int check)" % (_xi, bad))
    vec = {}
    for i in range(27):
        for p in range(27):
            if Mint[p][i]:
                vec[col_of(i, p)] = Mint[p][i]
    if not indep.add(vec):
        raise ValueError("L_X #%d unexpectedly dependent" % _xi)
    ELEMS.append((Mint, s, "L_X", _xi))
rep("26 left multiplications L_X (X traceless) built, scaled to ints, verified "
    "against ALL 3654 rows in exact integer arithmetic, independent mod p: %d"
    % indep.count())

# inner derivations D = [L_X, L_Y] = L_X L_Y - L_Y L_X (matrix product in basis
# coefficients); verify rows exactly; collect until 78 independent elements.
_Lmats = [e[0] for e in ELEMS]
_Lscales = [e[1] for e in ELEMS]
_nD = 0
_attempts = 0
_MAXATT = 160
_pair_list = [(a, b) for a in range(26) for b in range(a + 1, 26)]
RNG.shuffle(_pair_list)
for (a, b) in _pair_list:
    if indep.count() >= 78:
        break
    if _attempts >= _MAXATT:
        break
    _attempts += 1
    AB = matmul_int(_Lmats[a], _Lmats[b])
    BA = matmul_int(_Lmats[b], _Lmats[a])
    D = [[AB[p][i] - BA[p][i] for i in range(27)] for p in range(27)]
    if all(v == 0 for row in D for v in row):
        continue
    ok, bad = all_rows_zero(D)
    if not ok:
        continue  # not a kernel element; skip (counted below)
    vec = {}
    for i in range(27):
        for p in range(27):
            if D[p][i]:
                vec[col_of(i, p)] = D[p][i]
    if indep.add(vec):
        ELEMS.append((D, _Lscales[a] + _Lscales[b], "D", (a, b)))
        _nD += 1
    if _attempts % 40 == 0:
        log("  D-search: %d attempts, %d independent total" % (_attempts, indep.count()))
_N_INDEP = indep.count()
rep("inner-derivation search: %d pair attempts, collected %d independent "
    "derivations; total independent exactly-verified kernel elements: %d"
    % (_attempts, _nD, _N_INDEP))

# bonus theoretical cross-check (fail-closed on samples): collected D's are
# derivations of the Jordan algebra: D(A o B) = D(A) o B + A o D(B).
_NDER = 0
for (Mint, s, kind, tag) in ELEMS:
    if kind != "D":
        continue
    if _NDER >= 12:
        break
    Mfr = [[Fr(Mint[p][i], 1 << s) for i in range(27)] for p in range(27)]

    def Dop(xcoefs, Mfr=Mfr):
        return apply_M(Mfr, xcoefs)

    for _t in range(2):
        A = rnd_vec27()
        B = rnd_vec27()
        Ac = to_coefs(A)
        Bc = to_coefs(B)
        ABc = to_coefs(jor(A, B))
        lhs = from_coefs(Dop(ABc))
        rhs = jadd(jor(from_coefs(Dop(Ac)), B), jor(A, from_coefs(Dop(Bc))))
        if lhs != rhs:
            raise ValueError("collected D (tag %r) is NOT a Jordan derivation" % (tag,))
    _NDER += 1
rep("derivation cross-check: %d collected D's verified as Jordan derivations "
    "D(A o B) = D(A) o B + A o D(B) on random exact pairs" % _NDER)

# ============================================================================
# SECTION 8: main mod-p rank computations (upper bounds) + cross-checks
# ============================================================================
log("=== SECTION 8: main sparse eliminations mod p (upper bounds on dim_Q) ===")

_best_rank = None
_pivots0 = None
_base_done = False

rank0, _pivots0, _base_done = sparse_rank_modp(ROWS0, NCOLS, P, label="base/P")
if not _base_done or rank0 != 651:
    raise ValueError("primary prime did not give rank 651")
_best_rank = rank0
rep("base system mod P=2^61-1: rank = %d" % rank0)

# cross-checks (fail-closed where mathematically guaranteed):
#  (a) the mod-P pivots span the row space: sampled original rows must reduce
#      to 0 against them (this validates method B's premise)
#  (b) every explicit element vector is ORTHOGONAL to every original row mod P
#      (direct kernel membership check; row.vec == 0 over Z implies mod P)
#  (c) dim ker mod P >= number of explicit independent elements
if _base_done:
    _spanbad = 0
    for _idx in RNG.sample(range(len(ROWS0)), min(300, len(ROWS0))):
        if reduce_against_pivots(ROWS0[_idx], _pivots0, P):
            _spanbad += 1
    if _spanbad:
        raise ValueError("%d sampled original rows do not reduce to 0 against "
                         "the pivots -- pivots do not span the row space" % _spanbad)
    for (Mint, s, kind, tag) in ELEMS:
        vec = {}
        for i in range(27):
            for p in range(27):
                if Mint[p][i]:
                    vec[col_of(i, p)] = Mint[p][i] % P
        for r in ROWS0:
            acc = 0
            for c, v in r.items():
                vv = vec.get(c)
                if vv:
                    acc += v * vv
            if acc % P:
                raise ValueError("explicit element %s %r NOT in mod-P kernel "
                                 "(row.dot(vec) != 0 mod P)" % (kind, tag))
    rep("cross-check: 300 sampled original rows reduce to 0 against the %d "
        "mod-P pivots (pivots span the row space), and all %d explicit elements "
        "are orthogonal to ALL %d original rows mod P (they lie in the mod-P "
        "kernel)" % (len(_pivots0), len(ELEMS), len(ROWS0)))
    _dimker_modP = NCOLS - _best_rank
    if _dimker_modP < _N_INDEP:
        raise ValueError("dim ker mod P (%d) < explicit independent elements (%d) "
                         "-- contradiction (rank mod p <= rank Q)"
                         % (_dimker_modP, _N_INDEP))
    rep("cross-check: dim ker mod P = %d >= %d explicit independent elements "
        "(consistent with rank mod p <= rank over Q)" % (_dimker_modP, _N_INDEP))

# Both modular upper bounds are required.
_rank0_P2, _, done2 = sparse_rank_modp(ROWS0, NCOLS, P2, label="base/P2")
if not done2 or _rank0_P2 != rank0:
    raise ValueError("second prime did not confirm rank %d" % rank0)
rep("second prime P2=2^89-1 confirms base rank = %d" % _rank0_P2)

# exact conclusion for dim g
_DIM_G_EXACT = None
if _best_rank is not None:
    _upper = NCOLS - _best_rank
    _lower = _N_INDEP
    if _upper < _lower:
        raise ValueError("upper bound %d < lower bound %d -- contradiction"
                         % (_upper, _lower))
    if _upper == _lower:
        _DIM_G_EXACT = _upper
        rep("dim_Q g PINNED EXACTLY: lower bound (explicit elements) = %d = "
            "upper bound (mod-p rank) => dim g = %d, and the explicit elements "
            "SPAN g over Q" % (_lower, _upper))
    else:
        rep("dim_Q g only bounded: %d <= dim g <= %d (inconclusive)"
            % (_lower, _upper))

# ============================================================================
# SECTION 9: stabilizer computations (mod-p full systems + exact small systems)
# ============================================================================
log("=== SECTION 9: stabilizers Stab(c2) = {A in g : A c2 = 0} ===")


def build_c2_rows(c2coef, p):
    rows = []
    for q in range(27):
        row = {}
        for i in range(27):
            if c2coef[i] % p:
                row[col_of(i, q)] = c2coef[i] % p   # unknown M[q][i] at col(i,q)
        row = {c: v for c, v in row.items() if v}
        if row:
            rows.append(row)
    return rows


RESULTS = {}
for (name, _c2el) in C2_LIST:
    c2coef = C2_COEFS[name]
    c2rows = build_c2_rows(c2coef, P)
    res = {"c2coef": c2coef}
    # ---- method B: rank(S_A + c2 rows) = rank0 + rank(c2 rows mod span S_A)
    if _base_done:
        resid = [reduce_against_pivots(r, _pivots0, P) for r in c2rows]
        resid = [r for r in resid if r]
        rres = dense_rank_modp([[r.get(c, 0) for c in range(NCOLS)] for r in resid],
                               NCOLS, P) if resid else 0
        res["rank_B"] = _best_rank + rres
        res["dimStab_modP_B"] = NCOLS - res["rank_B"]
        res["orbit_modP_B"] = res["rank_B"] - _best_rank
    # ---- exact over Q via small Fraction system on the explicit basis of g
    if _DIM_G_EXACT is not None:
        if len(ELEMS) != _DIM_G_EXACT:
            raise ValueError("element count %d != dim g %d" % (len(ELEMS), _DIM_G_EXACT))
        # M_c2[q][j] = sum_i c2coef_i * M_j[q][i]   (coef of b_q in element_j(c2))
        Mc2 = []
        for q in range(27):
            rowq = []
            for (Mint, s, kind, tag) in ELEMS:
                acc = Fr(0)
                for i in range(27):
                    if c2coef[i] and Mint[q][i]:
                        acc += c2coef[i] * Fr(Mint[q][i], 1 << s)
                rowq.append(acc)
            Mc2.append(rowq)
        rQ = dense_rank_fr(Mc2, len(ELEMS))
        # cross-check: rank mod P of the same matrix must equal rank over Q
        # (scale each row to ints first; row scaling does not change rank)
        Mc2_int = []
        for row in Mc2:
            den = 1
            for v in row:
                den = den * v.denominator // _gcd(den, v.denominator)
            Mc2_int.append([int(v * den) % P for v in row])
        rQp = dense_rank_modp(Mc2_int, len(ELEMS), P)
        if rQp != rQ:
            raise ValueError("c2=%s: rank mod P (%d) != rank over Q (%d) of the "
                             "27x%d stabilizer matrix" % (name, rQp, rQ, len(ELEMS)))
        res["orbit_Q"] = rQ
        res["dimStab_Q"] = _DIM_G_EXACT - rQ
        # consistency with mod-p full system (dim ker mod p >= dim ker Q)
        if res["dimStab_modP_B"] != res["dimStab_Q"]:
            raise ValueError("stabilizer rank differs across exact and modular routes for " + name)
    RESULTS[name] = res
    rep("c2=%-6s coefs=%s ... %s" % (name, c2coef[:6], {
        k: v for k, v in res.items() if k != "c2coef"}))


# special theoretical cross-check for c2 = 1: every collected derivation D must
# kill 1 exactly (D(1) = [L_X,L_Y](1) = X o Y - Y o X = 0), and L_X(1) = X != 0,
# so Stab(1) = span(D's) exactly when dim Stab(1) = 52.
if "1" in RESULTS and _DIM_G_EXACT is not None:
    one_coefs = C2_COEFS["1"]
    _nkill = 0
    for (Mint, s, kind, tag) in ELEMS:
        img = [sum(one_coefs[i] * Fr(Mint[q][i], 1 << s) for i in range(27))
               for q in range(27)]
        if all(v == 0 for v in img):
            _nkill += 1
            if kind != "D":
                raise ValueError("non-derivation element %r kills 1 unexpectedly" % (tag,))
        else:
            if kind == "D":
                raise ValueError("derivation %r does NOT kill 1" % (tag,))
    rep("c2=1 cross-check: exactly %d of %d explicit elements kill 1 (all "
        "derivations kill 1; no L_X does) -- consistent with Stab(1) = Der(J)"
        % (_nkill, len(ELEMS)))

# ============================================================================
# SECTION 10: certificate values
# ============================================================================
NAMES = ("1", "E1", "E1+E2")
if _DIM_G_EXACT != 78 or any("dimStab_Q" not in RESULTS[n] for n in NAMES):
    raise ValueError("stabilizer dimensions were not proved")
dims = [_DIM_G_EXACT] + [RESULTS[n]["dimStab_Q"] for n in NAMES]
orbits = [RESULTS[n]["orbit_Q"] for n in NAMES]
if dims != [78, 52, 61, 52] or orbits != [26, 17, 26]:
    raise ValueError("stabilizer or orbit dimensions differ")
print("STABILIZER DIMS " + " ".join(map(str, dims)))
print("STABILIZER ORBITS " + " ".join(map(str, orbits)))
print("ALL CHECKS PASSED")
