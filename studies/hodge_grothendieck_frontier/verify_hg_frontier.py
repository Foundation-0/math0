#!/usr/bin/env python3
"""Exact rational regression checks and certificate recomputation.

A full invocation compares the freshly computed certificate to the sealed file.
The explicit --write PATH mode emits a candidate for the R4 sealing runner.
Group invocations run only the selected assertions and leave files untouched.
"""
import hashlib
import json
import os
import random
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
F = Fraction


# =====================================================================
# check registry: every check is (group, label, fn); fn returns the number
# of verified items and raises ValueError (fail-closed) on any failure.
# =====================================================================
REGISTRY = []
EVIDENCE = {}


def claim(group, label):
    def deco(fn):
        REGISTRY.append((group, label, fn))
        return fn
    return deco


# FIXED expected-check registry (group, label) - must match REGISTRY exactly.
# (Generated once from the final registry; this file re-verifies the match at startup.)
EXPECTED_CHECKS = (
    ('v1_polpos', 'V1 PolPos W1/W2: alternating J-compatible forms, fixed Hodge structure and Q_S inertias (2,2)/(4,0) and (1,1)/(2,0)'),
    ('v1_purity', 'V1 purity bridge W3/W4/W5/W6: commutation, similitude q, charpoly two routes, corrected verdicts'),
    ('v1_orthotoys', 'V1 orthogonality toys: trace/charpoly blindness, rho_0 not iso rho_1, rho_1 iso rho_2 via diag(2,1)'),
    ('v1_strike3_data', 'V1 strike-3 separation: 20 numbers agree, 84-dataset has 12 diffs and zero-based entry 22 is -12 vs -8'),
    ('v1_t6', 'V1 T6 Glennie obstruction: H8 word identity exact, G8=0 free ring, Q8=-4, T(G8,C)=-12, |G8|^2=72=bound extremal, Sym_3 controls'),
    ('v1_seidel', 'B1 Seidel cubic wall: (S^3)_ii identity, switching invariance, triangle sum on sampled matrices, mod-4 congruence, det proliferation 3/7/16'),
    ('v2_violator', 'V2 trace witness: exact arc identities, sampled trace-square formula and unit Hessian inertia'),
    ('v2_rrlock', 'V2 RR lock: 4 lattices exactly FANO-closed, unitality, Gram dets, index [D8*:E8]=2'),
    ('v2_rrlock', 'V2 integral trace covector and norm samples on four lattices'),
    ('v2_rrlock', 'V2 N mod 2 and mod 3 non-linearity witnesses on all 4 lattices'),
    ('v2_rrlock', 'V2 RR additivity: computed diagonal defect, CRT on sampled defects, scan through 30'),
    ('v2_rankdict', 'V2 rank dictionary + arc identity + quadric cone X(a,m,b)^#=(ab-m^2)D3 exact'),
    ('v2_rankdict', 'V2 Re-term order 2Re((x1x2)x3) confirmed, swapped order falsified'),
    ('v2_rankdict', 'V2 trace-form Gram det = 2^18 (rank-dictionary nondegeneracy)'),
    ('v2_rrlock', 'V2 J3(Z): integral norm samples and RR additivity scan in 1..12'),
    ('v3_truthtable', 'V3 GOOD (P1)^4: ambient PD, HL, Hdg0/1/2, D and Frobenius tests pass'),
    ('v3_truthtable', 'V3 W1 witness from relations Q[l,x]/(l^3+lx^2, x^3+2l^2x): Hdg1 holds, Hdg2 fails, D holds and the chosen map fails W'),
    ('v3_truthtable', 'V3 W2 hyperbolic witness: Hdg1 fails, D holds and the chosen endomorphism is impure on A^1'),
    ('v3_seidel3a', 'V3 Target 3A: exactly 3 iso classes / 8 labeled at a=7, det Gram in {2048,2112,2160}/2401 one per class'),
    ('v3_seidel3a', 'V3 pair-disjointness spectrum {-(n-3), +1} on primitive subspace, n=4..7'),
    ('v3_seidel3a', 'V3 det-Gram switching invariance on random rational Gram matrices (16 flip patterns)'),
    ('v1_jacartifact', 'V1 artifact: exact Strike-3 differential ranks and axis slopes'),
    ('v1_unitcorner', 'V1 artifact: exact unit-corner gauge witness'),
    ('v1_posartifact', 'V1 artifact: positivity, purity and extension witness computations'),
    ('v1_q8sq', 'V1 exact three-direction parity by tensor interpolation and finite search'),
    ('v2_stabartifact', 'V2 artifact: exact stabilizer dimensions and two modular ranks'),
    ('v2_rr3artifact', 'V2 artifact: integral RR analyses'),
    ('v2_rr3artifact', 'V2 artifact: exact rank dictionary and polynomial interpolation'),
    ('v3_purityartifact', 'V3 artifact: 19-case squarefree and quartic purity battery'),
    ('v3_purityartifact', 'V3 independent purity battery: 18 exact cases via poly_pure_full (Yun squarefree + quartic resolvent folded in), incl. repeated factors and fail-closed irreducibles'),
    ('v3_verifyartifact', 'V3 artifact: every truth-table cell verified with the RREF quotient'),
    ('v3_compute3a', 'V3 artifact: det-Gram switching and pair disjointness'),
    ('v3_compute3a', 'V3 artifact: cubic-diagonal identity and mod-4 congruence'),
    ('v3_compute3a', 'V3 artifact: small principal minors and mod-4 congruence'),
    ('v3_compute3a', 'V3 artifact: t_i formula exhaustive at n=4,5 and on switching representatives at n=6'),
    ('x_b1', 'X/B1 clause-3 rank-refinement witness pair: X1=D1+D2 and X2=diag(1,1,0)+slot3(1) both det=0 yet X1^#=D3!=0 vs X2^#=0'),
    ('x_b1', 'X/B1 negative certificate: ambient B and Hdg_all do not force D on Q[L,h1h2]'),
    ('x_b1', 'X/B1 clause-3 identity-sub-type exact witness: dataset(p0+v)==dataset(p0-v) (all 84) with Q8 distinct at v=(1,1,-1)'),
    ('v1_stratum', 'V1 strike-3 stratum p0 RIGOROUS GRID: Q8=0, |G8|^2=24, Q8(p0+t*e_j)=slope*t and all 84 dataset deltas equal c_i*t^2 (degree<=3 grid), c_18=-2, dirs 60/70/80'),
    ('prose_bind', 'Prose statement pins'),
    ('prose_bind', 'Prose section digests'),
)


def registry_mismatch():
    got = [(g, l) for g, l, _ in REGISTRY]
    want = list(EXPECTED_CHECKS)
    if len(got) != len(want):
        return "registry size %d != EXPECTED_CHECKS size %d" % (len(got), len(want))
    for i, (a, b) in enumerate(zip(got, want)):
        if a != b:
            return "registry entry %d %r != EXPECTED_CHECKS %r" % (i, a, b)
    if len(set(got)) != len(got):
        return "duplicate (group, label) in registry"
    return None


def run_group(name):
    """Report named comparison failures separately from unexpected exceptions."""
    result = []
    EVIDENCE.clear()
    for group, label, fn in REGISTRY:
        if group != name:
            continue
        try:
            n = fn()
            if type(n) is not int or n < 0:
                raise ValueError("invalid item count %r" % (n,))
            result.append((label, n, "ok", ""))
        except VerificationFailure as err:
            result.append((label, 0, "FAIL", str(err)))
        except Exception as err:
            result.append((label, 0, "ERROR", "%s: %s" % (type(err).__name__, err)))
    return result, dict(EVIDENCE)


def run_artifact(script, markers, timeout=900):
    """Require a successful exit, empty stderr, and the specified output lines."""
    path = os.path.join(HERE, script)
    mode = ["-I", "-B"]
    if sys.flags.optimize:
        mode.append("-O")
    if "error" in sys.warnoptions:
        mode.extend(("-W", "error"))
    proc = subprocess.run([sys.executable, *mode, path], capture_output=True,
                          cwd=HERE, timeout=timeout)
    if proc.returncode or proc.stderr:
        raise RuntimeError("artifact %s exit %d: %s" %
                           (script, proc.returncode, proc.stderr.decode()[-700:]))
    lines = proc.stdout.decode().splitlines()
    for marker in markers:
        if marker not in lines:
            raise VerificationFailure("artifact %s missing line %r" % (script, marker))
    EVIDENCE[script] = hashlib.sha256(proc.stdout).hexdigest()
    return lines


# =====================================================================
# TOOLKIT (extracted from the development harness; zero floats, fail-closed)
# =====================================================================
HALF = Fraction(1, 2)
THIRD = Fraction(1, 3)

def check(cond, msg):
    if not cond:
        raise ValueError('CHECK FAILED: ' + msg)
ORIENTED_LINES = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))

def _structure_constants():
    t = [[None] * 8 for _ in range(8)]
    for i in range(8):
        t[0][i] = (1, i)
        t[i][0] = (1, i)
    for i in range(1, 8):
        t[i][i] = (-1, 0)
    for a, b, c in ORIENTED_LINES:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            t[x][y] = (1, z)
            t[y][x] = (-1, z)
    for i in range(8):
        for j in range(8):
            check(t[i][j] is not None, 'Fano table incomplete at (%d,%d)' % (i, j))
    return t
SC = _structure_constants()

def omul(x, y):
    out = [Fraction(0)] * 8
    for i in range(8):
        a = Fraction(x[i])
        if a:
            row = SC[i]
            for j in range(8):
                b = Fraction(y[j])
                if b:
                    s, k = row[j]
                    out[k] += s * a * b
    return out

def oconj(x):
    return [Fraction(x[0])] + [-Fraction(t) for t in x[1:]]

def odot(x, y):
    return sum((Fraction(a) * Fraction(b) for a, b in zip(x, y)))

def onorm(x):
    return odot(x, x)

def ounit(k):
    v = [Fraction(0)] * 8
    v[k] = Fraction(1)
    return v

def nullspace(rows, n):
    """Basis of {x in Q^n : row.x = 0 for all rows} (reduced echelon route)."""
    m = [[Fraction(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = (m[p], m[r])
        t = m[r][c]
        m[r] = [Fraction(x, t) for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
        if r == len(m):
            break
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][f]
        out.append(v)
    return out

def det_q(mat):
    """Determinant by exact Fraction Gaussian elimination with row pivoting."""
    m = [[Fraction(x) for x in row] for row in mat]
    n = len(m)
    det = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p] = (m[p], m[c])
            det = -det
        piv = m[c][c]
        det *= piv
        for i in range(c + 1, n):
            f = Fraction(m[i][c], piv)
            if f:
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return det

def inertia(mat):
    """Exact inertia (pos, neg, zero) of a symmetric rational matrix by congruent
    Gaussian elimination (LDL^T sign counting) with symmetric pivoting and the
    off-diagonal 2x2 pivot trick. ZERO floats."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    for i in range(n):
        for j in range(i + 1, n):
            check(A[i][j] == A[j][i], 'inertia: matrix not symmetric')
    pos = neg = zero = 0
    k = 0
    while k < n:
        p = next((i for i in range(k, n) if A[i][i] != 0), None)
        if p is None:
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        found = (i, j)
                        break
                if found:
                    break
            if found is None:
                zero += n - k
                break
            i, j = found
            for c in range(n):
                A[i][c] += A[j][c]
            for c in range(n):
                A[c][i] += A[c][j]
            p = i
        if p != k:
            A[k], A[p] = (A[p], A[k])
            for r in range(n):
                A[r][k], A[r][p] = (A[r][p], A[r][k])
        piv = A[k][k]
        check(piv != 0, 'inertia: zero pivot after pivoting')
        if piv > 0:
            pos += 1
        else:
            neg += 1
        for i in range(k + 1, n):
            f = Fraction(A[i][k], piv)
            if f:
                for c in range(n):
                    A[i][c] -= f * A[k][c]
                for c in range(n):
                    A[c][i] -= f * A[c][k]
        k += 1
    return (pos, neg, zero)

def transpose(A):
    return [list(row) for row in zip(*A)]

def mk(d, x0=None, x1=None, x2=None):
    z = [Fraction(0)] * 8
    out = [Fraction(v) for v in d]
    for x in (x0, x1, x2):
        out += [Fraction(v) for v in (x if x is not None else z)]
    check(len(out) == 27, 'mk: bad length')
    return out

def slots(X):
    return (X[0:3], [X[3:11], X[11:19], X[19:27]])
ONE = mk((1, 1, 1))

def basis(a=8):
    """Coordinate basis of J3 of the composition subalgebra of dimension a in {1,2,4,8}."""
    out = []
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        v = [Fraction(0)] * 27
        v[i] = Fraction(1)
        out.append(v)
    return out

def add(X, Y):
    return [a + b for a, b in zip(X, Y)]

def sub(X, Y):
    return [a - b for a, b in zip(X, Y)]

def scale(c, X):
    return [Fraction(c) * a for a in X]

def to_mat(X):
    """Hermitian 3x3 matrix of octonions (each entry an 8-vector)."""
    d, x = slots(X)
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        r = [Fraction(0)] * 8
        r[0] = d[i]
        M[i][i] = r
    M[1][2] = list(x[0])
    M[2][1] = oconj(x[0])
    M[2][0] = list(x[1])
    M[0][2] = oconj(x[1])
    M[0][1] = list(x[2])
    M[1][0] = oconj(x[2])
    return M

def from_mat(M):
    """Flat 27-vector from a Hermitian matrix; fail-closed on non-Hermitian input."""
    for i in range(3):
        check(all((v == 0 for v in M[i][i][1:])), 'from_mat: diagonal entry not real')
    for i, j in ((0, 1), (0, 2), (1, 2)):
        check(M[j][i] == oconj(M[i][j]), 'from_mat: not Hermitian at (%d,%d)' % (i, j))
    return mk([M[i][i][0] for i in range(3)], M[1][2], M[2][0], M[0][1])

def mmul(A, B):
    """3x3 matrix product over the octonions (order: A[i][k] * B[k][j])."""
    C = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = [Fraction(0)] * 8
            for k in range(3):
                p = omul(A[i][k], B[k][j])
                for t in range(8):
                    acc[t] += p[t]
            C[i][j] = acc
    return C

def jordan(X, Y):
    """X o Y = (XY + YX)/2 via FULL 3x3 octonion matrix multiplication (primary route)."""
    A, B = (to_mat(X), to_mat(Y))
    P, Q = (mmul(A, B), mmul(B, A))
    H = [[[(P[i][j][t] + Q[i][j][t]) * HALF for t in range(8)] for j in range(3)] for i in range(3)]
    return from_mat(H)

def tr(X):
    return X[0] + X[1] + X[2]

def T(X, Y):
    """Trace form tr(X o Y) via the matrix-route Jordan product (primary)."""
    return tr(jordan(X, Y))

def T_direct(X, Y):
    """Trace form by the direct bilinear formula (independent secondary route)."""
    return sum((a * b for a, b in zip(X[0:3], Y[0:3]))) + 2 * sum((a * b for a, b in zip(X[3:27], Y[3:27])))

def sharp(X):
    """Adjoint X# = X^2 - tr(X) X + S(X) E via matrix square (primary route)."""
    A = to_mat(X)
    X2 = from_mat(mmul(A, A))
    t = tr(X)
    S = (t * t - tr(X2)) * HALF
    return add(sub(X2, scale(t, X)), scale(S, ONE))

def norm(X):
    """Cubic norm N = det by the component formula (primary route)."""
    d, x = slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * odot(x[i], x[i])
    n += 2 * omul(omul(x[0], x[1]), x[2])[0]
    return n

def cross(X, Y):
    """X x Y = (X+Y)# - X# - Y# (the cup product H^2 x H^2 -> H^4)."""
    return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))

def cup3(X, Y, Z):
    """Symmetric trilinear form with cup3(X,X,X) = 6 N(X)."""
    return T(cross(X, Y), Z)

def U(X, Y):
    """Quadratic operator U_X Y = 2 X o (X o Y) - (X o X) o Y."""
    XY = jordan(X, Y)
    return sub(scale(2, jordan(X, XY)), jordan(jordan(X, X), Y))

def lefschetz_inverse(E, Z):
    """Y with E x Y = Z (inverse Lefschetz at E): Y = T(Z,E) E /(2N(E)) - U_E Z / N(E)."""
    n = norm(E)
    check(n != 0, 'lefschetz_inverse: E not invertible')
    return sub(scale(Fraction(T(Z, E), 2 * n), E), scale(Fraction(1, n), U(E, Z)))

def hodge_gram(E, Xs):
    """Minus the Hodge-Riemann form on E-primitive parts, from the 2-jet of N at E."""
    v = cup3(E, E, E)
    t = [Fraction(3 * cup3(E, E, X), v) for X in Xs]
    return [[Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v) for j in range(len(Xs))] for i in range(len(Xs))]

def g8_generic(A, B, C, mul, quad, gadd, gsub, gscale):
    """Glennie tensor G8 = H8(A,B,C) - H8(B,A,C) with
    H8(X,Y,Z) = {U_X U_Y Z, Z, X o Y} - U_X U_Y U_Z (X o Y),
    {P,Q,R} = 2((P o Q) o R + (R o Q) o P - (P o R) o Q)."""

    def triple(P, Q, R):
        a = mul(mul(P, Q), R)
        b = mul(mul(R, Q), P)
        c = mul(mul(P, R), Q)
        return gscale(2, gsub(gadd(a, b), c))

    def h8(X, Y, Z):
        XY = mul(X, Y)
        return gsub(triple(quad(X, quad(Y, Z)), Z, XY), quad(X, quad(Y, quad(Z, XY))))
    return gsub(h8(A, B, C), h8(B, A, C))

def G8(A, B, C):
    return g8_generic(A, B, C, jordan, U, add, sub, scale)

def Q8(A, B, C):
    """Scalar Glennie invariant Q8 = T(G8(A,B,C), C)/3."""
    return Fraction(T(G8(A, B, C), C), 3)

def glennie_bound(E, A, B, C):
    """companion study B Thm 4 shape: |G8|^2 <= det Gamma2 (det Gamma3)^2 / 2592."""
    return Fraction(det_q(hodge_gram(E, [A, B])) * det_q(hodge_gram(E, [A, B, C])) ** 2, 2592)
# =====================================================================
# exact polynomial toolkit (Yun squarefree + purity test with hr quartic
# resolvent factorization folded in; zero floats, fail-closed)
# =====================================================================
F = Fraction

def rref_rows(rows, ncols):
    """Dense RREF over Q. Returns (R, pivots)."""
    M = [[F(x) for x in r[:ncols]] + [F(0)] * (ncols - len(r)) for r in rows]
    M = [r for r in M if any((x != 0 for x in r))]
    pivots = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = (M[p], M[r])
        t = M[r][c]
        M[r] = [Fraction(x, t) for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == len(M):
            break
    return (M[:r], pivots)

def mat_mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B)))) for j in range(len(B[0]))] for i in range(len(A))]

def transpose(A):
    return [list(r) for r in zip(*A)]

def eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]

def charpoly_crosscheck(A):
    """Cross-check charpoly against det(xI - A) at n+1 rational points."""
    n = len(A)
    cp = charpoly_fl(A)
    for x in [F(t) for t in range(-1, n + 2)]:
        M = [[(x if i == j else F(0)) - A[i][j] for j in range(n)] for i in range(n)]
        val = F(0)
        for i, c in enumerate(cp):
            val += c * x ** i
        check(val == det_q(M), 'charpoly crosscheck failed at x=%s' % x)
    return cp

def poly_eval(cp, x):
    r = F(0)
    for c in reversed(cp):
        r = r * x + c
    return r

def rational_roots_mine(cp):
    """All rational roots with multiplicity (exact, rational root theorem)."""
    from math import gcd
    cs = [F(c) for c in cp]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    roots = []
    while len(cs) > 1 and cs[0] == 0:
        roots.append(F(0))
        cs = cs[1:]
    if len(cs) <= 1:
        return (roots, cs)
    dens = [c.denominator for c in cs if c != 0]
    l = 1
    for d in dens:
        l = l * d // gcd(l, d)
    ints = [int(c * l) for c in cs]
    a0, an = (ints[0], ints[-1])

    def divs(x):
        x = abs(x)
        if x == 0:
            return [1]
        out = []
        i = 1
        while i * i <= x:
            if x % i == 0:
                out.append(i)
                if i != x // i:
                    out.append(x // i)
            i += 1
        return out
    cands = set()
    for p in divs(a0):
        for q in divs(an):
            for s in (1, -1):
                cands.add(F(s * p, q))
    for r in sorted(cands):
        while len(cs) > 1 and poly_eval(cs, r) == 0:
            roots.append(r)
            n = len(cs) - 1
            q = [F(0)] * n
            acc = cs[n]
            q[n - 1] = acc
            for i in range(n - 1, 0, -1):
                acc = cs[i] + acc * r
                q[i - 1] = acc
            cs = q
            while len(cs) > 1 and cs[-1] == 0:
                cs.pop()
    return (roots, cs)

def pstrip(p):
    p = [F(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def pdivmod(a, b):
    """a = q*b + r over Q (ascending coeffs)."""
    a, b = (pstrip(a), pstrip(b))
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError('poly division by zero')
    if len(a) < len(b):
        return ([F(0)], a)
    q = [F(0)] * (len(a) - len(b) + 1)
    r = a[:]
    db = len(b) - 1
    lb = b[-1]
    for i in range(len(a) - 1, db - 1, -1):
        c = Fraction(r[i], lb)
        q[i - db] = c
        if c != 0:
            for j in range(db + 1):
                r[i - db + j] -= c * b[j]
    return (pstrip(q), pstrip(r[:db] if db > 0 else [F(0)]))

def pgcd(a, b):
    """Monic GCD over Q."""
    a, b = (pstrip(a), pstrip(b))
    while not (len(b) == 1 and b[0] == 0):
        _, r = pdivmod(a, b)
        a, b = (b, r)
    if len(a) == 1 and a[0] == 0:
        return [F(1)]
    lead = a[-1]
    return [Fraction(c, lead) for c in a]

def pderiv(p):
    d = [F(i) * p[i] for i in range(1, len(p))]
    return pstrip(d) if d else [F(0)]

def squarefree_factors(f):
    """Yun squarefree factorization over Q: f = prod z_i**i with z_i squarefree,
    pairwise coprime, monic. Returns [(z_i, i)] with i >= 1, deg z_i >= 1.
    Fail-closed: raises ValueError if the reconstruction does not equal f."""
    f = pstrip(f)
    if len(f) <= 1:
        return []
    lead = f[-1]
    f = [Fraction(c, lead) for c in f]
    g = pgcd(f, pderiv(f))
    w = pdivmod(f, g)[0]
    out = []
    i = 1
    while len(pstrip(w)) > 1:
        y = pgcd(w, g)
        z = pdivmod(w, y)[0]
        if len(pstrip(z)) > 1:
            out.append((z, i))
        w = y
        g = pdivmod(g, y)[0]
        i += 1
        if i > len(f) + 2:
            raise ValueError("squarefree factorization did not terminate")
    recon = [Fraction(1)]
    for z, m in out:
        for _ in range(m):
            recon = poly_mul(recon, z)
    if pstrip(recon) != pstrip(f):
        raise ValueError("squarefree reconstruction mismatch")
    return out


def pure_squarefree(f, Q):
    """Purity test for a SQUAREFREE monic factor f against target Q>0."""
    roots, rem = rational_roots_mine(f)
    for r in roots:
        if r * r != Q:
            return (False, 'rational root r=%s, r^2=%s != Q=%s' % (r, r * r, Q))
    rem = pstrip(rem)
    deg = len(rem) - 1
    if deg <= 0:
        return (True, 'all rational roots pure')
    if deg == 1:
        r = -rem[0]
        return (r * r == Q, 'linear root r=%s, r^2=%s vs Q=%s' % (r, r * r, Q))
    if deg == 2:
        n, t = (rem[0], -rem[1])
        if n == Q and t * t - 4 * n < 0:
            return (True, 'complex pair |alpha|^2 = n = Q')
        if n == -Q and t == 0:
            return (True, 'real pair +-sqrt(Q)')
        return (False, 'quadratic impure: n=%s t=%s Q=%s' % (n, t, Q))
    return (False, 'unproven squarefree factor of degree %d (fail-closed)' % deg)

def poly_pure_mine(cp, Q):
    """Corrected exact purity test (independent cross-check), upgraded with exact squarefree
    factorization so REPEATED pure factors (e.g. (x^2-6x/5+1)^2) are handled exactly.
    Sufficient test, not an iff: returns True only when every irreducible factor is
    linear (x-r) with r^2==Q, or quadratic x^2-tx+n with (n==Q and t^2-4n<0) or
    (n==-Q and t==0). False may mean undecided (fail-closed), not necessarily impure;
    e.g. the pure irreducible x^4+1 at Q=1 returns False."""
    cs = pstrip(cp)
    if len(cs) <= 1:
        return (True, 'constant')
    lead = cs[-1]
    cs = [Fraction(c, lead) for c in cs]
    for fac, mult in squarefree_factors(cs):
        ok, why = pure_squarefree(fac, Q)
        if not ok:
            return (False, 'factor (mult %d) [%s]: %s' % (mult, ','.join((str(c) for c in fac)), why))
    return (True, 'all squarefree factors pure')
def poly_trim(cs):
    """Strip high-degree zero coefficients (ascending convention)."""
    cs = cs[:]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    return cs

def poly_mul(a, b):
    """Exact product of ascending-coeff polynomials over Q."""
    res = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            res[i + j] += x * y
    return poly_trim(res)

def poly_divmod_general(a, b):
    """Exact division over Q (ascending coeffs). Returns (quo, rem)."""
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    if len(b) == 1 and b[0] == 0:
        raise ValueError('poly_divmod_general: division by zero polynomial')
    rem = a[:]
    quo = [F(0)] * max(1, len(a) - len(b) + 1)
    while len(rem) >= len(b) and (not (len(rem) == 1 and rem[0] == 0)):
        k = len(rem) - len(b)
        factor = Fraction(rem[-1], b[-1])
        quo[k] += factor
        for j in range(len(b)):
            rem[k + j] -= factor * b[j]
        rem = poly_trim(rem)
    return (poly_trim(quo), poly_trim(rem))

def is_rational_square(f):
    """Is the Fraction f a square in Q? Returns (bool, root_or_None). Exact."""
    from math import isqrt
    if f < 0:
        return (False, None)
    if f == 0:
        return (True, F(0))
    n, d = (f.numerator, f.denominator)
    rn, rd = (isqrt(n), isqrt(d))
    if rn * rn == n and rd * rd == d:
        return (True, F(rn, rd))
    return (False, None)

def quartic_quadratic_factors(cs):
    """Exact factorization of a MONIC quartic (ascending [d,c,b,a,1]) into two
    monic quadratics over Q, via the resolvent cubic
        R(U) = U^3 - b U^2 + (ac - 4d) U - (a^2 d - 4 b d + c^2)
    in U = q + s (sum of the constant terms of the two quadratic factors).
    Returns a list of (f1, f2) ascending-coeff quadratic pairs, [] if none.
    Every returned pair is verified by exact multiplication."""
    cs = poly_trim(cs[:])
    if len(cs) != 5 or cs[4] != 1:
        return []
    d, c, b, a = (cs[0], cs[1], cs[2], cs[3])
    R = [-(a * a * d - 4 * b * d + c * c), a * c - 4 * d, -b, F(1)]
    out = []
    for U in rational_roots(R):
        ok_u, u = is_rational_square(a * a - 4 * b + 4 * U)
        ok_v, v = is_rational_square(U * U - 4 * d)
        if not (ok_u and ok_v):
            continue
        for su in (u, -u):
            for sv in (v, -v):
                if su * sv != a * U - 2 * c:
                    continue
                p = Fraction(a + su, 2)
                r = Fraction(a - su, 2)
                q = Fraction(U + sv, 2)
                s = Fraction(U - sv, 2)
                f1 = [q, p, F(1)]
                f2 = [s, r, F(1)]
                if poly_mul(f1, f2) == cs:
                    if (f1, f2) not in out and (f2, f1) not in out:
                        out.append((f1, f2))
    return out

def rational_roots(coeffs):
    """All distinct rational roots of a polynomial with rational coefficients
    (exact, via rational root theorem after clearing denominators)."""
    from math import gcd
    cs = coeffs[:]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    roots = []
    while len(cs) > 1 and cs[0] == 0:
        roots.append(F(0))
        cs = cs[1:]
    if len(cs) <= 1:
        return roots
    dens = [c.denominator for c in cs if c != 0]
    l = 1
    for d in dens:
        l = l * d // gcd(l, d)
    int_coeffs = [int(c * l) for c in cs]
    a0 = int_coeffs[0]
    an = int_coeffs[-1]

    def divisors(x):
        x = abs(x)
        if x == 0:
            return [1]
        ds = []
        i = 1
        while i * i <= x:
            if x % i == 0:
                ds.append(i)
                if i != x // i:
                    ds.append(x // i)
            i += 1
        return ds
    for p in divisors(a0):
        for qq in divisors(an):
            for sgn in (1, -1):
                r = F(sgn * p, qq)
                if r not in roots and poly_eval(cs, r) == 0:
                    roots.append(r)
    return roots

def poly_pure_full(cp, Q):
    """Upgraded exact purity test (corrected test + repeated-factor upgrade folded
    in). Sufficient test, not an iff: returns True only when every irreducible factor
    is linear (x-r) with r^2 == Q, or quadratic x^2-tx+n with (n == Q and t^2-4n < 0)
    or (n == -Q and t == 0). False may mean undecided, not necessarily impure.
    Repeated factors handled via Yun squarefree factorization; squarefree deg-4
    products of two quadratics handled via the exact resolvent-cubic
    factorization (hr core quartic_quadratic_factors, ported). Fail-closed
    (returns (False, 'unproven ...')) for anything not exactly decided."""
    cs = pstrip(cp)
    if len(cs) <= 1:
        return True, "constant"
    lead = cs[-1]
    cs = [Fraction(c, lead) for c in cs]
    for fac, mult in squarefree_factors(cs):
        ok, why = _pure_squarefree_full(fac, Q)
        if not ok:
            return False, "factor (mult %d): %s" % (mult, why)
    return True, "all squarefree factors pure"


def _pure_squarefree_full(f, Q):
    """Purity of one SQUAREFREE monic factor, with quartic resolvent support."""
    roots, rem = rational_roots_mine(f)
    for r in roots:
        if r * r != Q:
            return False, "rational root r=%s, r^2=%s != Q=%s" % (r, r * r, Q)
    rem = pstrip(rem)
    deg = len(rem) - 1
    if deg <= 0:
        return True, "all rational roots pure"
    if deg <= 2:
        return pure_squarefree(rem, Q)
    if deg == 4:
        facs = quartic_quadratic_factors(rem)
        if not facs:
            return False, "unproven squarefree quartic (no exact quadratic factorization)"
        for pair in facs:
            if len(pair) != 2:
                return False, "malformed quartic factorization"
            recon = poly_mul(pstrip(pair[0]), pstrip(pair[1]))
            if pstrip(recon) != pstrip(rem):
                return False, "quartic factorization reconstruction mismatch"
            for q in pair:
                ok, why = pure_squarefree(pstrip(q), Q)
                if not ok:
                    return False, "quadratic factor impure: %s" % why
        return True, "quartic = product of pure quadratics"
    return False, "unproven squarefree factor of degree %d (fail-closed)" % deg


# ===GROUP SECTIONS===


# ---------------------------------------------------------------- group implementations
# (extracted from the development attack harnesses; prints stripped; fail-closed)
F = Fraction
e = ounit

def test_polpos():
    J0 = [[F(0), F(-1)], [F(1), F(0)]]
    om = [[F(0), F(-1)], [F(1), F(0)]]

    def kron2(A, B):
        n, m = (len(A), len(B))
        return [[A[i // m][j // m] * B[i % m][j % m] for j in range(n * m)] for i in range(n * m)]

    def block(A, B):
        n, m = (len(A), len(B))
        M = [[F(0)] * (n + m) for _ in range(n + m)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A[i][j]
        for i in range(m):
            for j in range(m):
                M[n + i][n + j] = B[i][j]
        return M

    def mscale(c, A):
        return [[c * x for x in row] for row in A]

    def mT(A):
        return transpose(A)

    def mm(A, B):
        return mat_mul(A, B)
    J = block(J0, J0)
    w = om
    S_A = mscale(HALF, block(w, mscale(F(-1), w)))
    S_B = mscale(HALF, block(w, w))
    for S in (S_A, S_B):
        expect(mT(S) == mscale(F(-1), S), 'S not alternating')
    for nm, S in (('A', S_A), ('B', S_B)):
        expect(mm(mm(mT(J), S), J) == S, 'S_%s: J^T S J != S (Hodge-form condition fails)' % nm)

    def QS(S):
        return mm(mT(J), S)
    iA = inertia(QS(S_A))
    iB = inertia(QS(S_B))
    expect(iA == (2, 2, 0), 'Q_{S_A} inertia %s != (2,2,0)' % (iA,))
    expect(iB == (4, 0, 0), 'Q_{S_B} inertia %s != (4,0,0)' % (iB,))
    expect(inertia(QS(S_A))[0] != 4 and inertia(QS(S_A))[1] != 4, 'W1-A unexpectedly polarized')
    expect(inertia(QS(S_B)) == (4, 0, 0), 'W1-B not positive definite')
    expect(inertia(mscale(F(-1), QS(S_B))) == (0, 4, 0), '-S_B should be neg def Q')
    S2a = [[F(1), F(0)], [F(0), F(-1)]]
    S2b = [[F(1), F(0)], [F(0), F(1)]]
    expect(inertia(S2a) == (1, 1, 0) and inertia(S2b) == (2, 0, 0), 'W2 inertias wrong')
    pass
    pass

def test_purity_witnesses():
    J0 = [[F(0), F(-1)], [F(1), F(0)]]

    def block(A, B):
        n, m = (len(A), len(B))
        M = [[F(0)] * (n + m) for _ in range(n + m)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A[i][j]
        for i in range(m):
            for j in range(m):
                M[n + i][n + j] = B[i][j]
        return M

    def mscale(c, A):
        return [[c * x for x in row] for row in A]
    J = block(J0, J0)
    w = [[F(0), F(-1)], [F(1), F(0)]]
    S_A = mscale(HALF, block(w, mscale(F(-1), w)))
    S_B = mscale(HALF, block(w, w))

    def commutes(A, B):
        return mat_mul(A, B) == mat_mul(B, A)

    def similitude(P, S, q):
        return mat_mul(mat_mul(transpose(P), S), P) == mscale(q, S)

    def eig_report(P, q, weightQ):
        cp = charpoly_crosscheck(P)
        roots, rem = rational_roots_mine(cp)
        ok, why = poly_pure_mine(cp, weightQ)
        return (cp, roots, rem, ok, why)
    P3 = mscale(F(1, 3), [[F(5), F(0), F(4), F(0)], [F(0), F(5), F(0), F(4)], [F(4), F(0), F(5), F(0)], [F(0), F(4), F(0), F(5)]])
    expect(commutes(P3, J), 'W3: phi J != J phi')
    expect(similitude(P3, S_A, F(1)), 'W3: not an S_A-similitude q=1')
    cp, roots, rem, ok, why = eig_report(P3, F(1), F(1))
    expect(sorted(roots) == [F(1, 3), F(1, 3), F(3), F(3)] and len(rem) <= 1, 'W3 eigenvalues %s != {3,3,1/3,1/3}' % roots)
    expect(not ok, 'W3 unexpectedly pure')
    pass
    P5 = [[F(2), F(0), F(0), F(0)], [F(0), F(1, 2), F(0), F(0)], [F(0), F(0), F(1), F(0)], [F(0), F(0), F(0), F(1)]]
    expect(not commutes(P5, J), "W5: phi' unexpectedly commutes with J")
    expect(similitude(P5, S_B, F(1)), 'W5: not an S_B-similitude q=1')
    cp, roots, rem, ok, why = eig_report(P5, F(1), F(1))
    expect(sorted(roots) == [F(1, 2), F(1), F(1), F(2)] and len(rem) <= 1, 'W5 eigenvalues %s wrong' % roots)
    expect(not ok, 'W5 unexpectedly pure')
    pass
    P6 = eye(4)
    expect(similitude(P6, S_A, F(1)), 'W6: id not similitude')
    cp, roots, rem, ok, why = eig_report(P6, F(1), F(1))
    expect(ok, 'W6: id should be pure')
    pass
    P4 = mscale(F(1, 5), [[F(3), F(0), F(4), F(0)], [F(0), F(3), F(0), F(4)], [F(-4), F(0), F(3), F(0)], [F(0), F(-4), F(0), F(3)]])
    expect(commutes(P4, J), 'W4: phi_B J != J phi_B')
    expect(similitude(P4, S_B, F(1)), 'W4: not an S_B-similitude q=1')
    cp, roots, rem, ok, why = eig_report(P4, F(1), F(1))
    expect(ok, 'W4: corrected purity test says impure: %s' % why)
    expect(len(roots) == 0, 'W4: unexpected rational roots %s' % roots)
    deg = len(rem) - 1
    expect(deg == 4, 'W4 rem degree %d != 4' % deg)

    def polymul(p, q):
        out = [F(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out
    quad = [F(1), F(-6, 5), F(1)]
    expected = polymul(quad, quad)
    expect(rem == expected, 'W4 rem %s != (x^2-6x/5+1)^2 = %s' % (rem, expected))
    P4b = mscale(F(2), P4)
    expect(similitude(P4b, S_B, F(4)), 'W4b: 2phi_B not similitude q=4')
    cp2, roots2, rem2, ok2, why2 = eig_report(P4b, F(4), F(4))
    expect(ok2, 'W4b: 2phi_B should be pure at q=4: %s' % why2)
    pass
    pass

def test_orthogonality_toys():
    for c in (F(0), F(1), F(2), F(-3)):
        for n in (F(1), F(2), F(-1)):
            R = [[F(1), c * n], [F(0), F(1)]]
            expect(R[0][0] + R[1][1] == 2, 'tr != 2')
            cp = charpoly_crosscheck(R)
            expect(cp == [F(1), F(-2), F(1)], 'charpoly != (x-1)^2 for c=%s n=%s' % (c, n))
    # Intertwiner equations built from T rho_0(n) = rho_1(n) T, not typed in:
    # each row is the coefficient vector of one entry of T rho_0(n) - rho_1(n) T
    # in the unknowns (a, b, c, d) of T = [[a,b],[c,d]] (row-major order).
    unknowns = [(i, j) for i in range(2) for j in range(2)]
    rows = []
    for n in (F(1), F(2)):
        r0 = [[F(1), F(0)], [F(0), F(1)]]
        r1 = [[F(1), n], [F(0), F(1)]]
        cols = []
        for (i, j) in unknowns:
            E = [[F(1) if (p, q) == (i, j) else F(0) for q in range(2)] for p in range(2)]
            left = mat_mul(E, r0)
            right = mat_mul(r1, E)
            cols.append([[left[r][c] - right[r][c] for c in range(2)] for r in range(2)])
        for r in range(2):
            for c in range(2):
                row = [col[r][c] for col in cols]
                if any(x != 0 for x in row):
                    rows.append(row)
    ker = nullspace(rows, 4)
    expect(len(ker) == 2, 'intertwiner kernel dim %d != 2' % len(ker))
    for v in ker:
        a, b, c, d = v
        expect(c == 0 and d == 0, 'intertwiner with nonzero c/d found')
        expect(a * d - b * c == 0, 'nonsingular intertwiner found!')
    T = [[F(2), F(0)], [F(0), F(1)]]
    for n in (F(1), F(2), F(-3), F(1, 2)):
        r1 = [[F(1), F(1) * n], [F(0), F(1)]]
        r2 = [[F(1), F(2) * n], [F(0), F(1)]]
        expect(mat_mul(T, r1) == mat_mul(r2, T), 'gauge T=diag(2,1) fails at n=%s' % n)
    pass
    pass

def strike3_triples():
    A = mk((0, 0, 0), e(0), e(0), e(1))
    B = mk((0, 0, 0), e(2), e(4), e(7))
    C = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), scale(-1, e(1)))
    return ((A, B, C), (A2, B2, C))

def star(X, Y):
    """Their star: L_1^{-1}(X×Y) = 1/2 tr(X×Y)·1 − X×Y.  Cross-check vs my lefschetz_inverse."""
    Z = cross(X, Y)
    mine = lefschetz_inverse(ONE, Z)
    theirs = sub(scale(HALF * tr(Z), ONE), Z)
    check(mine == theirs, 'star formula != my lefschetz_inverse at ONE')
    return theirs

def dataset(triple):
    A, B, C = triple
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    trips = list(combinations_with_replacement(range(7), 3))
    check(len(trips) == 84, 'dataset size %d != 84' % len(trips))
    return ([cup3(V[i], V[j], V[k]) for i, j, k in trips], trips)

def test_strike3_dataset():
    T1, T2 = strike3_triples()
    d1, trips = dataset(T1)
    d2, _ = dataset(T2)
    diffs = [(idx, d1[idx], d2[idx]) for idx in range(84) if d1[idx] != d2[idx]]
    pass
    expect(len(diffs) == 12, 'expected 12 differing entries, got %d: %s' % (len(diffs), [(i, str(a), str(b)) for i, a, b in diffs]))
    expect(trips[22] == (0, 4, 4) and (d1[22], d2[22]) == (F(-12), F(-8)),
          'zero-based Strike-3 entry 22 is not the documented star square')
    V1 = [ONE, T1[0], T1[1], T1[2]]
    V2 = [ONE, T2[0], T2[1], T2[2]]
    same20 = all((cup3(V1[i], V1[j], V1[k]) == cup3(V2[i], V2[j], V2[k]) for i, j, k in combinations_with_replacement(range(4), 3)))
    expect(same20, '20 intersection numbers differ')
    pass

def test_t6():

    def wmul(p, q):
        out = {}
        for u, a in p.items():
            for v, b in q.items():
                out[u + v] = out.get(u + v, F(0)) + a * b
        return {w: c for w, c in out.items() if c}

    def wadd(p, q):
        out = dict(p)
        for w, c in q.items():
            out[w] = out.get(w, F(0)) + c
        return {w: c for w, c in out.items() if c}

    def wsub(p, q):
        return wadd(p, {w: -c for w, c in q.items()})

    def wscale(c, p):
        return {w: F(c) * x for w, x in p.items() if F(c) * x}

    def wjordan(p, q):
        return wscale(HALF, wadd(wmul(p, q), wmul(q, p)))

    def wU(p, q):
        return wmul(wmul(p, q), p)

    def triple_w(P, Q, R):
        a = wjordan(wjordan(P, Q), R)
        b = wjordan(wjordan(R, Q), P)
        c = wjordan(wjordan(P, R), Q)
        return wscale(2, wsub(wadd(a, b), c))

    def h8_w(X, Y, Z):
        XY = wjordan(X, Y)
        return wsub(triple_w(wU(X, wU(Y, Z)), Z, XY), wU(X, wU(Y, wU(Z, XY))))
    x, y, z = ({'x': F(1)}, {'y': F(1)}, {'z': F(1)})
    h8 = h8_w(x, y, z)
    g8 = wsub(h8_w(x, y, z), h8_w(y, x, z))
    expect_h8 = {'xyzyxzxy': HALF, 'yxzxyzyx': HALF}
    expect(h8 == expect_h8, 'H8 word expansion %s != %s' % (h8, expect_h8))
    expect(g8 == {}, 'G8 != 0 in free associative ring: %s' % g8)
    pass
    T1, T2 = strike3_triples()
    A, B, C = T1
    G = G8(A, B, C)
    q8 = Q8(A, B, C)
    tgc = T(G, C)
    nG = T(G, G)
    bnd = glennie_bound(ONE, A, B, C)
    expect(q8 == F(-4) and tgc == F(-12) and (nG == F(72)) and (bnd == F(72)), 'T6 invariants wrong: Q8=%s T(G8,C)=%s |G8|^2=%s bound=%s' % (q8, tgc, nG, bnd))
    pass
    rng = random.Random(99)

    def sym_jordan(A, B):
        P, Q = (mat_mul(A, B), mat_mul(B, A))
        n = len(A)
        return [[(P[i][j] + Q[i][j]) * HALF for j in range(n)] for i in range(n)]

    def sym_U(A, B):
        return mat_mul(mat_mul(A, B), A)

    def sm_add(A, B):
        return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_sub(A, B):
        return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_scale(c, A):
        return [[F(c) * a for a in row] for row in A]

    def g8_generic(A, B, C, mul, quad, gadd, gsub, gscale):

        def triple(P, Q, R):
            a = mul(mul(P, Q), R)
            b = mul(mul(R, Q), P)
            c = mul(mul(P, R), Q)
            return gscale(2, gsub(gadd(a, b), c))

        def h8(X, Y, Z):
            XY = mul(X, Y)
            return gsub(triple(quad(X, quad(Y, Z)), Z, XY), quad(X, quad(Y, quad(Z, XY))))
        return gsub(h8(A, B, C), h8(B, A, C))
    for _ in range(4):
        Ms = []
        for _ in range(3):
            M = [[F(rng.randint(-2, 2)) for _ in range(3)] for _ in range(3)]
            Ms.append([[M[i][j] + M[j][i] for j in range(3)] for i in range(3)])
        G = g8_generic(Ms[0], Ms[1], Ms[2], sym_jordan, sym_U, sm_add, sm_sub, sm_scale)
        expect(all((v == 0 for row in G for v in row)), 'G8 != 0 on Sym_3(Q)')
    pass

def test_b1_seidel_cubic():

    def seidel(n, bits):
        edges = list(combinations(range(n), 2))
        S = [[F(0)] * n for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = F(bits[k])
            S[j][i] = F(bits[k])
        return S

    def cubic_diag(S):
        n = len(S)
        S2 = mat_mul(S, S)
        S3 = mat_mul(S2, S)
        return [S3[i][i] for i in range(n)]

    def switch(S, d):
        n = len(S)
        return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(n)] for i in range(n)]
    rng = random.Random(5)
    for n in (4, 5, 6):
        edges = list(combinations(range(n), 2))
        for _ in range(30):
            bits = [rng.choice([1, -1]) for _ in edges]
            S = seidel(n, bits)
            cd = cubic_diag(S)
            for i in range(n):
                s = F(0)
                for j, k in combinations([x for x in range(n) if x != i], 2):
                    s += S[i][j] * S[j][k] * S[k][i]
                expect(cd[i] == 2 * s, '(S^3)_ii identity fails n=%d i=%d' % (n, i))
            d = [rng.choice([1, -1]) for _ in range(n)]
            expect(cubic_diag(switch(S, d)) == cd, 'cubic diag not switching invariant')
    pass
    edges4 = list(combinations(range(4), 2))

    def canon_iso(S):
        best = None
        for d in product([1, -1], repeat=4):
            S2 = switch(S, d)
            for p in permutations(range(4)):
                t = tuple((tuple(r) for r in [[S2[p[i]][p[j]] for j in range(4)] for i in range(4)]))
                if best is None or t < best:
                    best = t
        return best
    from itertools import permutations
    class_data = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(4, bits)
        c = canon_iso(S)
        M = [[(F(7) if i == j else F(0)) + S[i][j] for j in range(4)] for i in range(4)]
        d = det_q(M)
        cd = tuple(sorted(cubic_diag(S)))
        class_data.setdefault(c, (set(), set()))
        class_data[c][0].add(d)
        class_data[c][1].add(cd)
    pass
    for c, (dsets, cdsets) in class_data.items():
        pass
    expect(len(class_data) == 3, 'expected 3 iso classes')
    seen = {}
    for c, (dsets, cdsets) in class_data.items():
        expect(len(dsets) == 1 and len(cdsets) == 1, 'class data not unique')
        d = next(iter(dsets))
        cd = next(iter(cdsets))
        seen[d] = cd
    expect(seen.get(F(2048)) == (F(-6),) * 4, 'det 2048 class cubdiag %s != {-6x4}' % (seen.get(F(2048)),))
    expect(seen.get(F(2112)) == (F(-2), F(-2), F(2), F(2)), 'det 2112 class cubdiag %s != {-2,-2,2,2}' % (seen.get(F(2112)),))
    expect(seen.get(F(2160)) == (F(6),) * 4, 'det 2160 class cubdiag %s != {6x4}' % (seen.get(F(2160)),))
    pass

    def class_reps(n):
        edges = [(i, j) for i in range(1, n) for j in range(i + 1, n)]
        for bits in product([1, -1], repeat=len(edges)):
            S = [[F(0)] * n for _ in range(n)]
            for j in range(1, n):
                S[0][j] = F(1)
                S[j][0] = F(1)
            for k, (i, j) in enumerate(edges):
                S[i][j] = F(bits[k])
                S[j][i] = F(bits[k])
            yield S

    def check_mod4_reps(n):
        bad = 0
        cnt = 0
        for S in class_reps(n):
            cnt += 1
            cd = cubic_diag(S)
            want = F((n - 1) * (n - 2)) % 4
            for v in cd:
                if v % 4 != want:
                    bad += 1
        return (bad, cnt)
    for n, expect_classes in ((4, 8), (5, 64), (6, 1024)):
        bad, cnt = check_mod4_reps(n)
        expect(cnt == expect_classes, 'n=%d class reps %d != %d' % (n, cnt, expect_classes))
        expect(bad == 0, 'mod-4 congruence fails at n=%d (%d)' % (n, bad))
        pass

    for n, expected in ((4, 3), (5, 7), (6, 16)):
        dets = set()
        cnt = 0
        for S in class_reps(n):
            cnt += 1
            M = [[(F(7) if i == j else F(0)) + S[i][j] for j in range(n)] for i in range(n)]
            dets.add(det_q(M))
        pass
        expect(len(dets) == expected, 'n=%d det values %d != %d' % (n, len(dets), expected))

def test_b1_violator():
    rng = random.Random(11)
    for _ in range(300):
        Y = [F(rng.randint(-3, 3)) for _ in range(27)]
        YY = jordan(Y, Y)
        lhs = tr(YY)
        d, x = (Y[0:3], [Y[3:11], Y[11:19], Y[19:27]])
        rhs = sum((di * di for di in d)) + 2 * sum((odot(xi, xi) for xi in x))
        expect(lhs == rhs, 'tr(Y∘Y) identity fails')
    B = basis()
    trs = set((tr(b) for b in B))
    expect(trs <= {F(0), F(1)}, 'tr(b_i) not in {0,1}: %s' % trs)
    for m in range(5):
        fm = trace_arc(m)
        expect(not any(sharp(fm)), 'trace arc is not rank one at m=%d' % m)
        expect(12 * tr(fm) == 12 * (1 + m * m), 'c2 growth differs at m=%d' % m)
    B = basis()
    H = [[cup3(ONE, B[i], B[j]) for j in range(27)] for i in range(27)]
    expect(inertia(H) == (1, 26, 0), 'unit Hessian inertia differs')


def trace_arc(m):
    f1, f2 = mk((1, 0, 0)), mk((0, 1, 0))
    w = mk((0, 0, 0), None, None, e(0))
    return add(add(f1, scale(m, w)), scale(m * m, f2))


E = [ounit(i) for i in range(8)]
SVEC = [Fraction(1, 2)] * 8

def in_Z8(v):
    return all((c.denominator == 1 for c in v))

def _even_sum(v):
    t = sum(v)
    return t.denominator == 1 and int(t) % 2 == 0

def in_D8(v):
    return in_Z8(v) and _even_sum(v)

def in_E8(v):
    if in_Z8(v):
        return _even_sum(v)
    if all((c.denominator == 2 for c in v)):
        return _even_sum(v)
    return False

def in_D8star(v):
    return in_Z8(v) or all((c.denominator == 2 for c in v))
D8_GENS = [add(E[0], E[1])] + [add(E[i], E[i + 1]) for i in range(1, 7)] + [sub(E[0], E[1])]
LATTICES = {'Z8': (E, in_Z8), 'D8*': (E + [SVEC], in_D8star), 'E8': (D8_GENS + [SVEC], in_E8), 'D8': (D8_GENS, in_D8)}

def rnd_point(rng, gens, h=2):
    v = [Fraction(0)] * 8
    for g in gens:
        c = rng.randint(-h, h)
        if c:
            v = add(v, scale(c, g))
    return v

def rnd_j3(rng, gens, h=2):
    d = [Fraction(rng.randint(-h, h)) for _ in range(3)]
    return mk(d, rnd_point(rng, gens, h), rnd_point(rng, gens, h), rnd_point(rng, gens, h))

def gram_det(vecs):
    n = len(vecs)
    G = [[odot(vecs[i], vecs[j]) for j in range(n)] for i in range(n)]
    return det_q(G)

def test_A_lattices():
    rng = random.Random(20260101)
    for name, (gens, member) in LATTICES.items():
        bad = [(i, j) for i in range(len(gens)) for j in range(len(gens)) if not member(omul(gens[i], gens[j]))]
        expect(not bad, '%s not closed under FANO product at gen pairs %s' % (name, bad[:3]))
        pass
    for name in ('E8', 'D8'):
        gens, member = LATTICES[name]
        for _ in range(200):
            v = rnd_point(rng, gens)
            expect(onorm(v) % 2 == 0, '%s not even at %s' % (name, v))
    gens, _ = LATTICES['D8*']
    odd = [v for v in (rnd_point(rng, gens) for _ in range(200)) if onorm(v) % 2 == 1]
    expect(odd, 'D8* unexpectedly even')
    pass
    gE, mE = LATTICES['E8']
    gS, mS = LATTICES['D8*']
    expect(all((mS(g) for g in gE)), 'E8 not subset of D8*')
    expect(not mE(E[0]) and mS(E[0]), 'index argument broken (e0)')
    expect(all((mE(scale(2, g)) for g in gS)), '2*D8* not subset of E8')
    pass
    d8basis = D8_GENS
    d8sbasis = E[:7] + [SVEC]
    e8basis = [SVEC] + D8_GENS[1:]
    pass
    expect(gram_det(d8basis) == 4, 'D8 Gram det != 4')
    expect(gram_det(d8sbasis) == Fraction(1, 4), 'D8* Gram det != 1/4')
    expect(gram_det(e8basis) == 1, 'E8 Gram det != 1')

def test_B_integrality():
    rng = random.Random(20260102)
    for name, (gens, member) in LATTICES.items():
        for _ in range(200):
            X = rnd_j3(rng, gens)
            expect(norm(X).denominator == 1, '%s: det not integral at %s' % (name, X[:3]))
        basis27 = [mk((1, 0, 0)), mk((0, 1, 0)), mk((0, 0, 1))]
        for s in range(3):
            for g in gens:
                x = [None, None, None]
                x[s] = g
                basis27.append(mk((0, 0, 0), x[0], x[1], x[2]))
        expect(all(tr(b).denominator == 1 for b in basis27), name + ': trace is not integral on generators')
        bad = [b for b in basis27 if norm(b) != 0]
        expect(not bad, '%s: N nonzero on a standard basis vector' % name)
        pass

def test_C_mod23():
    rng = random.Random(20260103)
    D1 = mk((1, 1, 0))
    D2 = mk((0, 0, 1))
    B = norm(add(D1, D2)) - norm(D1) - norm(D2)
    expect(B == 1, 'diagonal witness B != 1')
    pass
    for name, (gens, member) in LATTICES.items():
        w2 = w3 = None
        for _ in range(4000):
            X = rnd_j3(rng, gens, 1)
            Y = rnd_j3(rng, gens, 1)
            b = norm(add(X, Y)) - norm(X) - norm(Y)
            if w2 is None and b % 2 == 1:
                w2 = (X, Y, b)
            if w3 is None and b % 3 != 0:
                w3 = (X, Y, b)
            if w2 and w3:
                break
        expect(w2 is not None, '%s: no mod-2 non-additivity witness found' % name)
        expect(w3 is not None, '%s: no mod-3 non-additivity witness found' % name)
        pass
    gens, _ = LATTICES['D8']
    for _ in range(300):
        X = rnd_j3(rng, gens)
        d = X[0:3]
        expect(norm(X) % 2 == d[0] * d[1] * d[2] % 2, 'D8 mod-2 one-monomial claim fails')
    pass
    gens, _ = LATTICES['E8']
    found = None
    for _ in range(4000):
        X = rnd_j3(rng, gens, 1)
        d = X[0:3]
        if norm(X) % 2 != d[0] * d[1] * d[2] % 2:
            found = X
            break
    expect(found is not None, 'E8: no second mod-2 monomial found')
    pass

def rr_defect(X, Y):
    return norm(add(X, Y)) - norm(X) - norm(Y)


def diagonal_rr_witness():
    return mk((1, 1, 0)), mk((0, 0, 1))


def rr_scan(defects, stop):
    return [k for k in range(1, stop + 1)
            if all(2 * k * defect % 12 == 0 for defect in defects)]


def test_D_kappa():
    rng = random.Random(20260104)
    X0, Y0 = diagonal_rr_witness()
    diagonal = rr_defect(X0, Y0)
    expect(diagonal == 1, 'RR diagonal defect differs from one')
    for name, (gens, _) in LATTICES.items():
        defects = [diagonal]
        defects.extend(rr_defect(rnd_j3(rng, gens, 1), rnd_j3(rng, gens, 1))
                       for _ in range(12))
        expect(all(b.denominator == 1 for b in defects), name + ': nonintegral RR defect')
        for k in range(31):
            for b in defects:
                direct = 2 * k * b % 12 == 0
                crt = (k % 3 == 0 or b % 3 == 0) and (k % 2 == 0 or b % 2 == 0)
                expect(direct == crt, '%s: CRT differs at k=%d, B=%s' % (name, k, b))
        expect(rr_scan(defects, 30) == [6, 12, 18, 24, 30],
              name + ': RR scan differs in 1..30')


def test_E_dictionary_arc():
    rng = random.Random(20260105)
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    D3 = mk((0, 0, 1))
    w = mk((0, 0, 0), None, None, E[0])
    expect(sharp(D1) == [Fraction(0)] * 27 and sharp(D2) == [Fraction(0)] * 27 and (sharp(D3) == [Fraction(0)] * 27), 'rank-1 idempotents have nonzero sharp')
    expect(cross(D1, D2) == D3, 'D1 x D2 != D3')
    X = mk((1, 1, 0), None, None, E[0])
    expect(sharp(X) == [Fraction(0)] * 27 and norm(X) == 0, 'rank-1 non-idempotent witness fails')
    Y = add(D1, D2)
    expect(norm(Y) == 0 and sharp(Y) == D3, 'rank-2 witness Y = D1+D2 fails')
    for _ in range(60):
        Xr = mk([Fraction(rng.randint(-2, 2)) for _ in range(3)], [Fraction(rng.randint(-2, 2)) for _ in range(8)], [Fraction(rng.randint(-2, 2)) for _ in range(8)], [Fraction(rng.randint(-2, 2)) for _ in range(8)])
        expect(cross(Xr, Xr) == scale(2, sharp(Xr)), 'X x X != 2X^#')
        expect(cup3(Xr, Xr, Xr) == 6 * norm(Xr), 'cup3 != 6N')
    pass
    pass
    expect(cross(D1, w) == [Fraction(0)] * 27 and cross(D2, w) == [Fraction(0)] * 27, 'f_i x w != 0')
    expect(cross(w, w) == scale(-2, D3), 'w x w != -2 D3')
    for m in range(0, 7):
        fm = add(add(D1, scale(m, w)), scale(m * m, D2))
        expect(sharp(fm) == [Fraction(0)] * 27, 'f(%d)^# != 0' % m)
        expect(norm(fm) == 0, 'det f(%d) != 0' % m)
        expect(tr(fm) == 1 + m * m, 'tr f(%d) != 1+m^2' % m)
    pass

    def Xamb(a, m, b):
        return add(add(scale(a, D1), scale(m, w)), scale(b, D2))
    for a in range(-2, 3):
        for m in range(-2, 3):
            for b in range(-2, 3):
                expect(sharp(Xamb(a, m, b)) == scale(a * b - m * m, D3), 'quadric identity fails at (%d,%d,%d)' % (a, m, b))
    for _ in range(200):
        a = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        m = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        b = Fraction(rng.randint(-3, 3), rng.randint(1, 3))
        expect(sharp(Xamb(a, m, b)) == scale(a * b - m * m, D3), 'quadric identity fails at random point')
    pass

def test_F_reorder():
    X = mk((0, 0, 0), E[1], E[2], E[3])
    n_correct = norm(X)
    d, x = (X[0:3], [X[3:11], X[11:19], X[19:27]])
    n_swapped = d[0] * d[1] * d[2] - sum((d[i] * odot(x[i], x[i]) for i in range(3))) + 2 * omul(omul(x[0], x[2]), x[1])[0]
    c3 = cup3(X, X, X)
    expect(n_correct == -2, 'norm with (x0x1)x2 order != -2 (got %s)' % n_correct)
    expect(n_swapped == 2, 'swapped order != +2 (got %s)' % n_swapped)
    expect(c3 == 6 * n_correct, 'cup3 != 6N for correct order')
    expect(c3 != 6 * n_swapped, 'swapped order accidentally satisfies cup3 = 6N')
    pass

def test_G_gram():
    gens, _ = LATTICES['D8*']
    slot_basis = E[:7] + [SVEC]
    basis27 = [mk((1, 0, 0)), mk((0, 1, 0)), mk((0, 0, 1))]
    for s in range(3):
        for g in slot_basis:
            x = [None, None, None]
            x[s] = g
            basis27.append(mk((0, 0, 0), x[0], x[1], x[2]))
    check(len(basis27) == 27, 'basis27 wrong size')
    G = [[T_direct(basis27[i], basis27[j]) for j in range(27)] for i in range(27)]
    d = det_q(G)
    expect(d == 2 ** 18, 'trace-form Gram det on J3(D8*) = %s != 2^18' % d)
    pass

def test_H_j3Z():
    rng = random.Random(20260106)

    def rnd_j3z():
        d = [Fraction(rng.randint(-2, 2)) for _ in range(3)]
        return mk(d, scale(rng.randint(-2, 2), E[0]), scale(rng.randint(-2, 2), E[0]), scale(rng.randint(-2, 2), E[0]))
    defects = [rr_defect(*diagonal_rr_witness())]
    defects.extend(rr_defect(rnd_j3z(), rnd_j3z()) for _ in range(20))
    expect(rr_scan(defects, 12) == [6, 12], 'J3(Z) RR scan differs in 1..12')
    for _ in range(200):
        X = rnd_j3z()
        expect(norm(X).denominator == 1, 'J3(Z) norm is nonintegral')

F = Fraction

def charpoly_fl(A):
    """My own Faddeev-LeVerrier charpoly (ascending coeffs, monic)."""
    n = len(A)
    coeffs = [F(0)] * (n + 1)
    coeffs[n] = F(1)
    B = eye(n)
    for k in range(1, n + 1):
        AB = mat_mul(A, B)
        tr = sum((AB[i][i] for i in range(n)))
        c = Fraction(-tr, F(k))
        coeffs[n - k] = c
        B = [[AB[i][j] + (c if i == j else F(0)) for j in range(n)] for i in range(n)]
    return coeffs

class GA:
    """My own minimal graded commutative PD algebra with Lefschetz operator."""

    def __init__(self, d, degs, mult, L, pair, name=''):
        """degs: list of degrees per basis index. mult: (i,j)->{k:coeff}.
        L: i->{j:coeff} (cup with L). pair: (i,j)->coeff (S)."""
        self.d = d
        self.degs = degs
        self.n = len(degs)
        self.mult = mult
        self.L = L
        self.pair = pair
        self.name = name
        self.idx_of_deg = {}
        for i, k in enumerate(degs):
            self.idx_of_deg.setdefault(k, []).append(i)

    def cup(self, u, v):
        """u, v: dicts index->coeff. Returns dict."""
        out = {}
        for i, a in u.items():
            for j, b in v.items():
                for k, c in self.mult.get((i, j), {}).items():
                    out[k] = out.get(k, F(0)) + a * b * c
        return {k: c for k, c in out.items() if c != 0}

    def cup_basis(self, i, j):
        return self.mult.get((i, j), {})

    def L_vec(self, u):
        out = {}
        for i, a in u.items():
            for j, c in self.L.get(i, {}).items():
                out[j] = out.get(j, F(0)) + a * c
        return {k: c for k, c in out.items() if c != 0}

    def L_power_vec(self, u, e):
        for _ in range(e):
            u = self.L_vec(u)
        return u

    def S(self, u, v):
        s = F(0)
        for i, a in u.items():
            for j, b in v.items():
                s += a * b * self.pair.get((i, j), self.pair.get((j, i), F(0)))
        return s

    def basis_vec(self, i):
        return {i: F(1)}

    def check_assoc(self):
        for i in range(self.n):
            for j in range(self.n):
                for k in range(self.n):
                    lhs = self.cup(self.cup_basis(i, j), self.basis_vec(k))
                    rhs = self.cup(self.basis_vec(i), self.cup_basis(j, k))
                    if lhs != rhs:
                        return (False, (i, j, k))
        return (True, None)

    def check_comm(self):
        for i in range(self.n):
            for j in range(self.n):
                if self.cup_basis(i, j) != self.cup_basis(j, i):
                    return (False, (i, j))
        return (True, None)

    def pairing_matrix(self, k):
        I = self.idx_of_deg.get(k, [])
        J = self.idx_of_deg.get(self.d - k, [])
        M = [[self.pair.get((i, j), self.pair.get((j, i), F(0))) for j in J] for i in I]
        return (M, I, J)

    def check_PD(self):
        for k in range(self.d + 1):
            M, I, J = self.pairing_matrix(k)
            if len(I) != len(J):
                return (False, ('dim mismatch', k, len(I), len(J)))
            if I and det_q(M) == 0:
                return (False, ('degenerate pairing', k))
        for i in range(self.n):
            for j in range(self.n):
                if self.degs[i] + self.degs[j] != self.d:
                    if self.pair.get((i, j), self.pair.get((j, i), F(0))) != 0:
                        return (False, ('off-degree pairing', i, j))
        return (True, None)

    def L_matrix(self, k, e):
        """Matrix of L^e : A^k -> A^{k+e} (rows = target, cols = source)."""
        I = self.idx_of_deg.get(k, [])
        J = self.idx_of_deg.get(k + e, [])
        M = [[F(0)] * len(I) for _ in range(len(J))]
        for a, i in enumerate(I):
            w = self.L_power_vec(self.basis_vec(i), e)
            for j, c in w.items():
                if j in J:
                    M[J.index(j)][a] += c
                else:
                    return (None, I, J)
        return (M, I, J)

    def check_HL(self):
        for k in range(0, self.d // 2 + 1):
            e = self.d - 2 * k
            M, I, J = self.L_matrix(k, e)
            if M is None:
                return (False, ('L^e leaves grade', k))
            if len(I) != len(J):
                return (False, ('dim mismatch', k, len(I), len(J)))
            if I and det_q(M) == 0:
                return (False, 'L^%d not iso at k=%d' % (e, k))
        return (True, None)

    def primitive_basis(self, k):
        """Basis of P^k = ker(L^{d-2k+1} : A^k -> A^{d-k+1}) as coord vectors over A^k basis."""
        e = self.d - 2 * k + 1
        I = self.idx_of_deg.get(k, [])
        if not I:
            return ([], I)
        if e <= 0:
            return ([], I)
        M, I2, J = self.L_matrix(k, e)
        if M is None:
            return (None, I)
        rows = [[M[r][c] for c in range(len(I))] for r in range(len(J))]
        ker = nullspace(rows, len(I))
        return (ker, I)

    def HR_form_matrix(self, k, prim, I):
        """Q_k on primitive basis: Q_k(a,b) = S(a*b*L^{d-2k})."""
        e = self.d - 2 * k
        if e < 0:
            return None
        m = len(prim)
        M = [[F(0)] * m for _ in range(m)]
        for a in range(m):
            va = {I[t]: prim[a][t] for t in range(len(I)) if prim[a][t] != 0}
            for b in range(a, m):
                vb = {I[t]: prim[b][t] for t in range(len(I)) if prim[b][t] != 0}
                prod = self.cup(va, vb)
                prodL = self.L_power_vec(prod, e)
                s = self.S(prodL, {i: F(1) for i in self.idx_of_deg.get(0, [])})
                M[a][b] = s
                M[b][a] = s
        return M

    def check_HR(self, k):
        """(Hdg_k): (-1)^k Q_k pos def on P^k. Returns (holds, inertia, dimP, status)."""
        if 2 * k > self.d:
            return (False, None, 0, 'undefined:k>d/2')
        prim, I = self.primitive_basis(k)
        if prim is None:
            return (False, None, 0, 'L-power leaves grade')
        if len(prim) == 0:
            return (True, (0, 0, 0), 0, 'vacuous')
        M = self.HR_form_matrix(k, prim, I)
        if k % 2 == 1:
            M = [[-x for x in row] for row in M]
        ine = inertia(M)
        holds = ine[1] == 0 and ine[2] == 0
        return (holds, ine, len(prim), 'ok')

    def check_similitude(self, Phi, factor):
        """Phi: i->{j:coeff}. Verify S(Phi x, Phi y) = factor * S(x,y) on all basis pairs."""
        for i in range(self.n):
            for j in range(self.n):
                Pi = Phi.get(i, {})
                Pj = Phi.get(j, {})
                s = F(0)
                for a, ca in Pi.items():
                    for b, cb in Pj.items():
                        s += ca * cb * self.pair.get((a, b), self.pair.get((b, a), F(0)))
                rhs = factor * self.pair.get((i, j), self.pair.get((j, i), F(0)))
                if s != rhs:
                    return (False, (i, j, s, rhs))
        return (True, None)

    def Phi_matrix(self, Phi, k):
        I = self.idx_of_deg.get(k, [])
        Iset = set(I)
        M = [[F(0)] * len(I) for _ in range(len(I))]
        for a, i in enumerate(I):
            for j, cj in Phi.get(i, {}).items():
                if cj == 0:
                    continue
                if j not in Iset:
                    raise ValueError('Phi off-degree component %d->%d' % (self.degs[i], self.degs[j]))
                M[I.index(j)][a] += cj
        return (M, I)

    def check_D(self, graded_basis=None):
        """Zero left radical in every degree. The table sets A_alg = A."""
        if graded_basis is None:
            graded_basis = {k: [self.basis_vec(i) for i in indices]
                            for k, indices in self.idx_of_deg.items()}
        return all(not nullspace([[self.S(u, v) for u in vectors]
                                  for v in graded_basis.get(self.d - k, [])], len(vectors))
                   for k, vectors in graded_basis.items())

    def frobenius_law(self, Phi, q):
        one, = self.idx_of_deg[0]

        def image(v):
            return {j: c for j in range(self.n)
                    if (c := sum(a * Phi.get(i, {}).get(j, 0) for i, a in v.items()))}

        graded = all(self.degs[i] == self.degs[j] for i, v in Phi.items()
                     for j, c in v.items() if c)
        multiplicative = graded and image(self.basis_vec(one)) == self.basis_vec(one) and all(
            image(self.cup_basis(i, j)) == self.cup(Phi.get(i, {}), Phi.get(j, {}))
            for i in range(self.n) for j in range(self.n))
        L = self.L.get(one, {})
        return multiplicative, image(L) == {j: q * c for j, c in L.items()}

    def check_spectral_purity(self, Phi, q, weight):
        """Return spectral purity of the specified degree-preserving map."""
        problems = []
        for k in range(0, self.d + 1):
            I = self.idx_of_deg.get(k, [])
            if not I:
                continue
            M, _ = self.Phi_matrix(Phi, k)
            Q = q ** weight(k)
            cp = charpoly_crosscheck(M)
            ok, reason = poly_pure_mine(cp, Q)
            if not ok:
                problems.append((k, reason, 'Q=%s' % Q))
        return (len(problems) == 0, problems)

def build_good():
    N = 4
    basis = []
    for k in range(0, N + 1):
        for S in combinations(range(N), k):
            basis.append((k, S))
    idx = {S: i for i, (k, S) in enumerate(basis)}
    degs = [k for k, S in basis]
    mult = {}
    for i, (ki, si) in enumerate(basis):
        for j, (kj, sj) in enumerate(basis):
            u = set(si) | set(sj)
            if len(u) == ki + kj:
                mult[i, j] = {idx[tuple(sorted(u))]: F(1)}
            else:
                mult[i, j] = {}
    L = {}
    for i, (ki, si) in enumerate(basis):
        d = {}
        for a in range(N):
            if a not in si:
                d[idx[tuple(sorted(si + (a,)))]] = F(1)
        L[i] = d
    FULL = tuple(range(N))
    pair = {}
    for i, (ki, si) in enumerate(basis):
        for j, (kj, sj) in enumerate(basis):
            if ki + kj == N:
                u = set(si) | set(sj)
                pair[i, j] = F(1) if len(u) == ki + kj and tuple(sorted(u)) == FULL else F(0)
    q = F(2)
    Phi = {i: {i: q ** k} for i, (k, S) in enumerate(basis)}
    return (GA(N, degs, mult, L, pair, name='GOOD'), Phi, q, lambda k: 2 * k, q ** N)

def test_good():
    g, Phi, q, weight, factor = build_good()
    ok, info = g.check_assoc()
    expect(ok, 'GOOD not associative: %s' % (info,))
    ok, info = g.check_comm()
    expect(ok, 'GOOD not commutative')
    ok, info = g.check_PD()
    expect(ok, 'GOOD PD fails: %s' % (info,))
    dims = [len(g.idx_of_deg.get(k, [])) for k in range(g.d + 1)]
    expect(dims == [1, 4, 6, 4, 1], 'GOOD dims %s != (1,4,6,4,1)' % dims)
    ok, info = g.check_HL()
    expect(ok, 'GOOD hard Lefschetz fails: %s' % (info,))
    h0, i0, d0, s0 = g.check_HR(0)
    expect(h0 and d0 == 1, 'GOOD Hdg0 fails')
    h1, i1, d1, s1 = g.check_HR(1)
    expect(h1 and d1 == 3 and (i1 == (3, 0, 0)), 'GOOD Hdg1: holds=%s inertia=%s dimP=%s (want True,(3,0,0),3)' % (h1, i1, d1))
    h2, i2, d2, s2 = g.check_HR(2)
    expect(h2 and d2 == 2 and (i2 == (2, 0, 0)), 'GOOD Hdg2: holds=%s inertia=%s dimP=%s (want True,(2,0,0),2)' % (h2, i2, d2))
    ok, info = g.check_similitude(Phi, factor)
    expect(ok, 'GOOD similitude factor %s fails: %s' % (factor, info))
    wok, probs = g.check_spectral_purity(Phi, q, weight)
    expect(wok, 'GOOD W fails: %s' % probs)
    expect(g.check_D(), 'GOOD D fails on the full algebra')
    expect(g.frobenius_law(Phi, q) == (True, True), 'GOOD Frobenius law fails')


def build_w1_mine():
    """A* = Q[l,x]/(l^3+lx^2, x^3+2l^2x), d=4, top=l^2x^2, L=l+x.
    Built by degree-wise exact linear algebra (NO rewriting)."""

    def mons(k):
        return [(k - a, a) for a in range(k + 1)]
    rels = [{(3, 0): F(1), (1, 2): F(1)}, {(0, 3): F(1), (2, 1): F(2)}]

    def rel_rows(k):
        """Rows of I ∩ Mon_k over monomial basis mons(k)."""
        mk = mons(k)
        pos = {m: i for i, m in enumerate(mk)}
        rows = []
        if k >= 3:
            for m in mons(k - 3):
                for rel in rels:
                    row = [F(0)] * len(mk)
                    for rm, rc in rel.items():
                        mm = (m[0] + rm[0], m[1] + rm[1])
                        row[pos[mm]] += rc
                    rows.append(row)
        return (rows, mk)
    quot = {}
    for k in range(0, 7):
        rows, mk = rel_rows(k)
        R, pivots = rref_rows(rows, len(mk))
        free = [c for c in range(len(mk)) if c not in pivots]
        check(len(free) + len(pivots) == len(mk), 'rref pivot count mismatch')
        quot[k] = (mk, R, pivots, free)
    dims = {k: len(quot[k][3]) for k in quot}
    check([dims[k] for k in range(5)] == [1, 2, 3, 2, 1], 'W1 dims %s != (1,2,3,2,1)' % [dims[k] for k in range(5)])
    check(dims[5] == 0 and dims[6] == 0, 'W1 A^5/A^6 not zero: %s' % dims)

    def reduce_poly(k, poly):
        """poly: dict mon->coeff over mons(k). Returns coords over free cols."""
        mk, R, pivots, free = quot[k]
        pos = {m: i for i, m in enumerate(mk)}
        v = [F(0)] * len(mk)
        for m, c in poly.items():
            v[pos[m]] += c
        for row, p in zip(R, pivots):
            if v[p] != 0:
                f = v[p]
                v = [a - f * b for a, b in zip(v, row)]
        return {mk[free[t]]: v[free[t]] for t in range(len(free)) if v[free[t]] != 0}
    basis = []
    for k in range(0, 5):
        for m in quot[k][3]:
            basis.append((k, quot[k][0][m]))
    degs = [k for k, m in basis]
    bidx = {(k, m): i for i, (k, m) in enumerate(basis)}

    def mon_mul(m1, m2):
        return (m1[0] + m2[0], m1[1] + m2[1])
    mult = {}
    for i, (ki, mi) in enumerate(basis):
        for j, (kj, mj) in enumerate(basis):
            k = ki + kj
            if k > 4:
                mult[i, j] = {}
                continue
            red = reduce_poly(k, {mon_mul(mi, mj): F(1)})
            out = {}
            for m, c in red.items():
                out[bidx[k, m]] = out.get(bidx[k, m], F(0)) + c
            mult[i, j] = {kk: c for kk, c in out.items() if c != 0}
    L = {}
    for i, (ki, mi) in enumerate(basis):
        acc = {}
        for g in ((1, 0), (0, 1)):
            k = ki + 1
            if k > 4:
                continue
            red = reduce_poly(k, {mon_mul(mi, g): F(1)})
            for m, c in red.items():
                acc[bidx[k, m]] = acc.get(bidx[k, m], F(0)) + c
        L[i] = {kk: c for kk, c in acc.items() if c != 0}
    topk = 4
    topfree = quot[4][3]
    check(len(topfree) == 1, 'W1 top not 1-dim')
    topmon = quot[4][0][topfree[0]]
    pair = {}
    for i, (ki, mi) in enumerate(basis):
        for j, (kj, mj) in enumerate(basis):
            if ki + kj != 4:
                continue
            red = reduce_poly(4, {mon_mul(mi, mj): F(1)})
            c = red.get(topmon, F(0))
            if c != 0:
                pair[i, j] = c
    g = GA(4, degs, mult, L, pair, name='W1-mine')
    idx1 = bidx[0, (0, 0)]
    red_top = reduce_poly(4, {(2, 2): F(1)})
    c = F(0)
    for m, coeff in red_top.items():
        j = bidx[4, m]
        c += coeff * pair.get((idx1, j), pair.get((j, idx1), F(0)))
    check(c != 0, 'W1: S(1, [l^2x^2]) = 0 - top class not paired')
    scale = Fraction(F(1), c)
    pair = {k: v * scale for k, v in pair.items()}
    g = GA(4, degs, mult, L, pair, name='W1-mine')
    L4 = g.L_power_vec({idx1: F(1)}, 4)
    vol = g.S(L4, {idx1: F(1)})
    check(vol == 3, 'W1 volume S(L^4) = %s != 3' % vol)
    return (g, basis, bidx, reduce_poly, quot, vol)

def test_w1():
    g, basis, bidx, reduce_poly, quot, vol = build_w1_mine()
    pass
    names = {(k, m): 'l' * m[0] + 'x' * m[1] if m != (0, 0) else '1' for k, m in basis}
    ok, info = g.check_assoc()
    expect(ok, 'W1 not associative: %s' % (info,))
    ok, info = g.check_comm()
    expect(ok, 'W1 not commutative')
    ok, info = g.check_PD()
    expect(ok, 'W1 PD fails: %s' % (info,))
    ok, info = g.check_HL()
    expect(ok, 'W1 hard Lefschetz fails: %s' % (info,))
    idx = {names[k, m]: i for i, (k, m) in enumerate(basis)}
    M2, I2, J2 = g.pairing_matrix(2)
    expect(I2 == [idx['ll'], idx['lx'], idx['xx']], 'W1 A^2 basis order unexpected: %s' % [names[g.degs[i], basis[i][1]] for i in I2])
    expect(M2 == [[F(-1), F(0), F(1)], [F(0), F(1), F(0)], [F(1), F(0), F(-2)]], 'W1 A^2 form M = %s != [[-1,0,1],[0,1,0],[1,0,-2]]' % M2)
    expect(inertia(M2) == (1, 2, 0), 'W1 A^2 form inertia %s != (1,2,0)' % (inertia(M2),))
    M13, I1, J3 = g.pairing_matrix(1)
    expect(det_q(M13) != 0, 'W1 A^1xA^3 pairing degenerate (PD fails)')

    def Sb(a, b):
        return g.pair.get((idx[a], idx[b]), g.pair.get((idx[b], idx[a]), F(0)))
    expect(Sb('l', 'lxx') == 1, 'W1 S(l,lx^2) = %s != 1' % Sb('l', 'lxx'))
    expect(Sb('x', 'xxx') == -2, 'W1 S(x,x^3) = %s != -2' % Sb('x', 'xxx'))
    expect(Sb('l', 'xxx') == 0 and Sb('x', 'lxx') == 0, 'W1 off-pairings nonzero')
    h0, i0, d0, _ = g.check_HR(0)
    expect(h0 and d0 == 1, 'W1 Hdg0 fails')
    h1, i1, d1, _ = g.check_HR(1)
    expect(h1 and d1 == 1 and (i1 == (1, 0, 0)), 'W1 Hdg1: holds=%s inertia=%s dimP=%s (want True,(1,0,0),1)' % (h1, i1, d1))
    h2, i2, d2, _ = g.check_HR(2)
    expect(not h2 and d2 == 1 and (i2 == (0, 1, 0)), 'W1 Hdg2: holds=%s inertia=%s dimP=%s (want False,(0,1,0),1)' % (h2, i2, d2))
    one = {idx['1']: F(1)}
    v1 = {idx['l']: F(1), idx['x']: F(-2)}
    expect(not g.L_power_vec(v1, 3), 'W1: l-2x not in ker(L^3)')
    q1 = g.S(g.L_power_vec(g.cup(v1, v1), 2), one)
    expect(q1 == F(-12), 'W1 Q1(l-2x,l-2x) = %s != -12' % q1)
    v2 = {idx['ll']: F(3), idx['lx']: F(1), idx['xx']: F(2)}
    expect(not g.L_vec(v2), 'W1: 3ll+lx+2xx not in ker(L)')
    q2 = g.S(g.cup(v2, v2), one)
    expect(q2 == F(-4), 'W1 Q2(3ll+lx+2xx) = %s != -4' % q2)
    expect(g.check_D(), 'W1 D fails on the full algebra')
    Phi, Po = build_w1_phi(g, idx)
    q = F(2)
    expect(g.frobenius_law(Phi, q) == (False, False),
          'W1 Frobenius law: expected failures of multiplication and L scaling')
    check_scalar_frobenius(g, q)
    ok, info = g.check_similitude(Phi, q ** g.d)
    expect(ok, 'W1 Phi similitude fails: %s' % (info,))
    Pmat, _ = g.Phi_matrix(Phi, 2)
    roots, rem = rational_roots_mine(charpoly_crosscheck(Pmat))
    expect(sorted(roots) == [F(2), F(4), F(8)] and len(rem) <= 1,
          'W1 A^2 Phi eigenvalues differ from {2,4,8}')
    Dg = [[F(1), F(0), F(0)], [F(0), F(-1), F(0)], [F(0), F(0), F(-1)]]
    expect(mat_mul(mat_mul(transpose(Po), Dg), Po) == [[16 * x for x in row] for row in Dg],
          'W1 orthogonal-block similitude fails')
    wok, probs = g.check_spectral_purity(Phi, q, lambda k: 2 * k)
    expect(not wok and [p[0] for p in probs] == [1, 2, 3], 'W1 impure degrees differ')


def build_w1_phi(g, idx):
    B = [[F(0), F(1), F(1)], [F(1), F(0), F(0)], [F(0), F(0), F(1)]]
    Po = [[F(5), F(3), F(0)], [F(3), F(5), F(0)], [F(0), F(0), F(4)]]
    Aug = [B[i][:] + [F(1) if j == i else F(0) for j in range(3)] for i in range(3)]
    R, piv = rref_rows(Aug, 6)
    Binv = [[R[i][3 + j] for j in range(3)] for i in range(3)]
    check(mat_mul(B, Binv) == eye(3), 'B inverse wrong')
    PA2 = transpose(mat_mul(mat_mul(B, Po), Binv))
    Phi = {}
    Phi[idx['1']] = {idx['1']: F(1)}
    for i in g.idx_of_deg[1]:
        Phi[i] = {i: F(1)}
    for i in g.idx_of_deg[3]:
        Phi[i] = {i: F(16)}
    for i in g.idx_of_deg[4]:
        Phi[i] = {i: F(16)}
    I2mine = g.idx_of_deg[2]
    for a, i in enumerate(I2mine):
        Phi[i] = {j: PA2[a][b] for b, j in enumerate(I2mine) if PA2[a][b] != 0}
    return Phi, Po


def check_scalar_frobenius(g, q):
    scalar = {i: {i: q ** k} for i, k in enumerate(g.degs)}
    expect(g.frobenius_law(scalar, q) == (True, True)
          and g.check_similitude(scalar, q ** g.d)[0]
          and g.check_spectral_purity(scalar, q, lambda k: 2 * k)[0],
          'degree-scaling Frobenius fails')


def build_w2_mine():
    basis = [(0, '1'), (1, 'h1'), (1, 'h2'), (1, 'h3'), (2, 't')]
    idx = {nm: i for i, (k, nm) in enumerate(basis)}
    degs = [k for k, nm in basis]
    ONE, H1, H2, H3, T = (idx['1'], idx['h1'], idx['h2'], idx['h3'], idx['t'])
    B = {(H1, H2): F(1), (H2, H1): F(1), (H3, H3): F(1)}
    mult = {}

    def setcup(i, j, tgt, c):
        mult[i, j] = {tgt: c} if c != 0 else {}
        mult[j, i] = {tgt: c} if c != 0 else {}
    for i in range(5):
        setcup(ONE, i, i, F(1))
    for (i, j), b in B.items():
        setcup(i, j, T, b)
    L = {i: dict(mult.get((i, H3), {})) for i in range(5)}
    pair = {(ONE, T): F(1), (T, ONE): F(1)}
    for (i, j), b in B.items():
        pair[i, j] = b
    q = F(4)
    Phi = {ONE: {ONE: F(1)}, H1: {H1: F(1)}, H2: {H2: F(16)}, H3: {H3: F(4)}, T: {T: F(16)}}
    return (GA(2, degs, mult, L, pair, name='W2-mine'), Phi, q, lambda k: 2 * k, q ** 2, idx)

def test_w2():
    g, Phi, q, weight, factor, idx = build_w2_mine()
    ok, info = g.check_assoc()
    expect(ok, 'W2 not associative: %s' % (info,))
    ok, info = g.check_comm()
    expect(ok, 'W2 not commutative')
    ok, info = g.check_PD()
    expect(ok, 'W2 PD fails: %s' % (info,))
    ok, info = g.check_HL()
    expect(ok, 'W2 hard Lefschetz fails: %s' % (info,))
    h0, i0, d0, _ = g.check_HR(0)
    expect(h0 and d0 == 1, 'W2 Hdg0 fails')
    h1, i1, d1, _ = g.check_HR(1)
    expect(not h1 and d1 == 2 and (i1 == (1, 1, 0)), 'W2 Hdg1: holds=%s inertia=%s dimP=%s (want False,(1,1,0),2)' % (h1, i1, d1))
    h2, i2, d2, st2 = g.check_HR(2)
    expect(st2 == 'undefined:k>d/2', 'W2 Hdg2 status %s != undefined' % st2)
    M1, I1, J1 = g.pairing_matrix(1)
    expect(g.check_D(), 'W2 D fails on the full algebra')
    expect(inertia(M1) == (2, 1, 0), 'W2 A^1 form inertia %s != (2,1,0)' % (inertia(M1),))
    ok, info = g.check_similitude(Phi, factor)
    expect(ok, 'W2 similitude factor 16 fails: %s' % (info,))
    expect(g.frobenius_law(Phi, q) == (True, True), 'W2 Frobenius law fails')
    check_scalar_frobenius(g, q)
    wok, probs = g.check_spectral_purity(Phi, q, weight)
    expect(not wok, 'W2 W unexpectedly holds')
    ks = sorted((p[0] for p in probs))
    expect(ks == [1], 'W2 W impure degrees %s != [1]' % ks)
    M, I = g.Phi_matrix(Phi, 1)
    cp = charpoly_crosscheck(M)
    roots, rem = rational_roots_mine(cp)
    expect(sorted(roots) == [F(1), F(4), F(16)] and len(rem) <= 1, 'W2 A^1 eigenvalues %s != {1,4,16}' % roots)
    pass
    pass
    pass

def test_seidel():
    a = F(7)
    edges = list(combinations(range(4), 2))

    def seidel(bits):
        S = [[F(0)] * 4 for _ in range(4)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = F(bits[k])
            S[j][i] = F(bits[k])
        return S

    def switch(S, d):
        return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(4)] for i in range(4)]

    def permute(S, p):
        return [[S[p[i]][p[j]] for j in range(4)] for i in range(4)]

    def canon_flip(S):
        best = None
        for d in product([1, -1], repeat=4):
            t = tuple((tuple(r) for r in switch(S, d)))
            if best is None or t < best:
                best = t
        return best

    def canon_iso(S):
        best = None
        for d in product([1, -1], repeat=4):
            S2 = switch(S, d)
            for p in permutations(range(4)):
                t = tuple((tuple(r) for r in permute(S2, p)))
                if best is None or t < best:
                    best = t
        return best
    classes_flip = {}
    classes_iso = {}
    dets = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(bits)
        cf = canon_flip(S)
        ci = canon_iso(S)
        M = [[(F(1) if i == j else F(0)) + Fraction(S[i][j], a) for j in range(4)] for i in range(4)]
        d = det_q(M)
        S2 = switch(S, [1, -1, 1, -1])
        M2 = [[(F(1) if i == j else F(0)) + Fraction(S2[i][j], a) for j in range(4)] for i in range(4)]
        expect(det_q(M2) == d, 'det Gram not switching-invariant')
        expect(inertia(M)[1] == 0 and inertia(M)[2] == 0, 'Gram not PD for bits %s' % (bits,))
        classes_flip.setdefault(cf, set()).add(d)
        classes_iso.setdefault(ci, set()).add(d)
        dets.setdefault(d, 0)
        dets[d] += 1
    pass
    expect(len(classes_flip) == 8, 'expected 8 labeled switching classes (two-graphs on 4 labeled vertices), got %d' % len(classes_flip))
    expect(len(classes_iso) == 3, 'expected 3 iso classes, got %d' % len(classes_iso))
    expect(all((len(s) == 1 for s in classes_flip.values())), 'det not constant within a labeled switching class')
    expect(all((len(s) == 1 for s in classes_iso.values())), 'det not constant within an iso class')
    vals = sorted(set((d for s in classes_iso.values() for d in s)))
    pass
    expected = {F(2048, 2401), F(2112, 2401), F(2160, 2401)}
    expect(set(vals) == expected, 'det values %s != %s' % (set(vals), expected))
    expect(all((v > 0 for v in vals)), 'some det Gram <= 0')
    pass
    pass
    pass

def test_disjointness():
    for n in (4, 5, 6, 7):
        pairs = list(combinations(range(n), 2))
        m = len(pairs)
        pidx = {p: i for i, p in enumerate(pairs)}
        D = [[F(1) if set(pairs[i]).isdisjoint(set(pairs[j])) else F(0) for j in range(m)] for i in range(m)]
        P0 = pairs[0]
        basis = []
        for p in pairs[1:]:
            v = [F(0)] * m
            v[pidx[p]] = F(1)
            v[pidx[P0]] = F(-1)
            basis.append(v)

        def applyD(v):
            return [sum((D[i][j] * v[j] for j in range(m))) for i in range(m)]
        rb = [applyD(v) for v in basis]
        Mrestr = [[rb[b][pidx[p]] for b in range(len(basis))] for p in pairs[1:]]
        cp = charpoly_crosscheck(Mrestr)
        roots, rem = rational_roots_mine(cp)
        expect(len(rem) <= 1, 'n=%d: disjointness restricted charpoly has irrational factor deg %d' % (n, len(rem) - 1))
        from collections import Counter
        cnt = Counter(roots)
        expected = {F(-(n - 3)): n - 1, F(1): m - 1 - (n - 1)}
        expect(dict(cnt) == expected, 'n=%d: eigenvalues %s != %s' % (n, dict(cnt), expected))
        pass

def test_switching_invariance_random():
    rng = random.Random(7)
    for _ in range(20):
        dim = 5
        vecs = [[F(rng.randint(-3, 3)) for _ in range(dim)] for _ in range(4)]
        G = [[sum((vecs[i][k] * vecs[j][k] for k in range(dim))) for j in range(4)] for i in range(4)]
        d0 = det_q(G)
        for flips in product([1, -1], repeat=4):
            G2 = [[F(flips[i]) * G[i][j] * F(flips[j]) for j in range(4)] for i in range(4)]
            expect(det_q(G2) == d0, 'switching invariance fails')
    pass

# Only explicit test-body comparisons enter the mathematical item total.
ITEM_COUNT = [0]


class VerificationFailure(Exception):
    """A named verification comparison failed."""


def expect(cond, msg):
    if not cond:
        raise VerificationFailure(msg)
    ITEM_COUNT[0] += 1


# ---------------------------------------------------------------- claim wrappers

@claim('v1_polpos', 'V1 PolPos W1/W2: alternating J-compatible forms, fixed Hodge structure and Q_S inertias (2,2)/(4,0) and (1,1)/(2,0)')
def _claim_00():
    ITEM_COUNT[0] = 0
    test_polpos()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_purity', 'V1 purity bridge W3/W4/W5/W6: commutation, similitude q, charpoly two routes, corrected verdicts')
def _claim_01():
    ITEM_COUNT[0] = 0
    test_purity_witnesses()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_orthotoys', 'V1 orthogonality toys: trace/charpoly blindness, rho_0 not iso rho_1, rho_1 iso rho_2 via diag(2,1)')
def _claim_02():
    ITEM_COUNT[0] = 0
    test_orthogonality_toys()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_strike3_data', 'V1 strike-3 separation: 20 numbers agree, 84-dataset has 12 diffs and zero-based entry 22 is -12 vs -8')
def _claim_03():
    ITEM_COUNT[0] = 0
    test_strike3_dataset()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_t6', 'V1 T6 Glennie obstruction: H8 word identity exact, G8=0 free ring, Q8=-4, T(G8,C)=-12, |G8|^2=72=bound extremal, Sym_3 controls')
def _claim_05():
    ITEM_COUNT[0] = 0
    test_t6()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v1_seidel', 'B1 Seidel cubic wall: (S^3)_ii identity, switching invariance, triangle sum on sampled matrices, mod-4 congruence, det proliferation 3/7/16')
def _claim_06():
    ITEM_COUNT[0] = 0
    test_b1_seidel_cubic()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_violator', 'V2 trace witness: exact arc identities, sampled trace-square formula and unit Hessian inertia')
def _claim_07():
    ITEM_COUNT[0] = 0
    test_b1_violator()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 RR lock: 4 lattices exactly FANO-closed, unitality, Gram dets, index [D8*:E8]=2')
def _claim_08():
    ITEM_COUNT[0] = 0
    test_A_lattices()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 integral trace covector and norm samples on four lattices')
def _claim_09():
    ITEM_COUNT[0] = 0
    test_B_integrality()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 N mod 2 and mod 3 non-linearity witnesses on all 4 lattices')
def _claim_10():
    ITEM_COUNT[0] = 0
    test_C_mod23()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 RR additivity: computed diagonal defect, CRT on sampled defects, scan through 30')
def _claim_11():
    ITEM_COUNT[0] = 0
    test_D_kappa()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rankdict', 'V2 rank dictionary + arc identity + quadric cone X(a,m,b)^#=(ab-m^2)D3 exact')
def _claim_12():
    ITEM_COUNT[0] = 0
    test_E_dictionary_arc()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rankdict', 'V2 Re-term order 2Re((x1x2)x3) confirmed, swapped order falsified')
def _claim_13():
    ITEM_COUNT[0] = 0
    test_F_reorder()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rankdict', 'V2 trace-form Gram det = 2^18 (rank-dictionary nondegeneracy)')
def _claim_14():
    ITEM_COUNT[0] = 0
    test_G_gram()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v2_rrlock', 'V2 J3(Z): integral norm samples and RR additivity scan in 1..12')
def _claim_15():
    ITEM_COUNT[0] = 0
    test_H_j3Z()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_truthtable', 'V3 GOOD (P1)^4: ambient PD, HL, Hdg0/1/2, D and Frobenius tests pass')
def _claim_16():
    ITEM_COUNT[0] = 0
    test_good()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_truthtable', 'V3 W1 witness from relations Q[l,x]/(l^3+lx^2, x^3+2l^2x): Hdg1 holds, Hdg2 fails, D holds and the chosen map fails W')
def _claim_17():
    ITEM_COUNT[0] = 0
    test_w1()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_truthtable', 'V3 W2 hyperbolic witness: Hdg1 fails, D holds and the chosen endomorphism is impure on A^1')
def _claim_18():
    ITEM_COUNT[0] = 0
    test_w2()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_seidel3a', 'V3 Target 3A: exactly 3 iso classes / 8 labeled at a=7, det Gram in {2048,2112,2160}/2401 one per class')
def _claim_19():
    ITEM_COUNT[0] = 0
    test_seidel()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_seidel3a', 'V3 pair-disjointness spectrum {-(n-3), +1} on primitive subspace, n=4..7')
def _claim_20():
    ITEM_COUNT[0] = 0
    test_disjointness()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


@claim('v3_seidel3a', 'V3 det-Gram switching invariance on random rational Gram matrices (16 flip patterns)')
def _claim_21():
    ITEM_COUNT[0] = 0
    test_switching_invariance_random()
    n = ITEM_COUNT[0]
    if n < 1:
        raise ValueError('no items verified')
    return n


# ---------------------------------------------------------------- small helpers
def _flat(X):
    return list(X)


def _unflat(v):
    return mk(tuple(v[0:3]), tuple(v[3:11]), tuple(v[11:19]), tuple(v[19:27]))


def _p0():
    """The companion study B collision-stratum point p0 (doc ordering A=diag, B,C slots)."""
    A = mk((1, 0, -1))
    B = mk((0, 0, 0), ounit(0), ounit(0), ounit(1))
    C = mk((0, 0, 0), ounit(2), ounit(4), ounit(6))
    return A, B, C


def _perturbed(C, coeffs, dirs=(6, 16, 26), sign=1):
    v = _flat(C)
    for c, j in zip(coeffs, dirs):
        v[j] = v[j] + F(sign * c)
    return _unflat(v)


# ---------------------------------------------------------------- artifact folds
@claim("v1_jacartifact", "V1 artifact: exact Strike-3 differential ranks and axis slopes")
def _claim_jacartifact():
    run_artifact("vector1_strike3_jacobian.py",
                 ["SUMMARY: 10 PASS, 0 FAIL", "RESULT: ALL CHECKS PASS"])
    return 0


@claim("v1_unitcorner", "V1 artifact: exact unit-corner gauge witness")
def _claim_unitcorner():
    run_artifact("vector1_unitcorner.py", ["SUMMARY: 17 PASS, 0 FAIL"])
    return 0


@claim("v1_posartifact", "V1 artifact: positivity, purity and extension witness computations")
def _claim_posartifact():
    run_artifact("vector1_positivity.py", ["RESULT: ALL CHECKS PASS"])
    return 0


@claim("v1_q8sq", "V1 exact three-direction parity by tensor interpolation and finite search")
def _claim_q8sq():
    ITEM_COUNT[0] = 0
    A, B, C = _p0()
    # Every dataset entry and Q8 has degree <= 3 in each coordinate of C.
    # Four nodes per coordinate suffice. Negation permutes this grid.
    grid = {}
    for v in product((-2, -1, 1, 2), repeat=3):
        Cv = _perturbed(C, v)
        grid[v] = dataset((A, B, Cv))[0], Q8(A, B, Cv)
    for v, (d, q) in grid.items():
        if v[0] < 0:
            continue  # one comparison per opposite pair tests both grid points
        opposite, opposite_q = grid[tuple(-c for c in v)]
        expect(d == opposite, "dataset parity fails at v=%s" % (v,))
        expect(q == -opposite_q, "Q8 parity fails at v=%s" % (v,))
    run_artifact("vector1_q8sq_hunt.py",
                 ["RESULT: no distinct-Q8^2 collision found in tested families"])
    return ITEM_COUNT[0]


@claim("v2_stabartifact", "V2 artifact: exact stabilizer dimensions and two modular ranks")
def _claim_stabartifact():
    lines = run_artifact("stab_reverify.py", [
        "ALL CHECKS PASSED", "base system mod P=2^61-1: rank = 651",
        "second prime P2=2^89-1 confirms base rank = 651",
    ])
    for label in ("DIMS", "ORBITS"):
        prefix = "STABILIZER " + label + " "
        row, = (line for line in lines if line.startswith(prefix))
        EVIDENCE["stab." + label.lower()] = [int(v) for v in row[len(prefix):].split()]
    return 0


@claim("v2_rr3artifact", "V2 artifact: integral RR analyses")
def _claim_rr3artifact():
    lines = run_artifact("vector2_rr3.py", [])
    expect(lines and lines[-1].startswith("RR lock analysis complete:"), "RR artifact incomplete")
    return 0


@claim("v2_rr3artifact", "V2 artifact: exact rank dictionary and polynomial interpolation")
def _claim_part5artifact():
    lines = run_artifact("vector2_part5.py", [])
    expect(lines and lines[-1].startswith("PART 5 analysis complete:"), "rank artifact incomplete")
    return 0


@claim("v3_purityartifact", "V3 artifact: 19-case squarefree and quartic purity battery")
def _claim_purityartifact():
    run_artifact("test_poly_pure_upgrade.py", ["ALL 19 BATTERY CASES PASS"])
    return 0


@claim("v3_purityartifact", "V3 independent purity battery: 18 exact cases via poly_pure_full (Yun squarefree + quartic resolvent folded in), incl. repeated factors and fail-closed irreducibles")
def _claim_puritybattery():
    W4 = [F(1), F(-6, 5), F(1)]
    X2 = [F(1), F(0), F(1)]
    IMPQ = [F(1), F(-3), F(1)]
    cases = [
        (poly_mul(W4, W4), F(1), True),
        (poly_mul(poly_mul(X2, X2), X2), F(1), True),
        (poly_mul(X2, W4), F(1), True),
        (poly_mul(poly_mul(W4, W4), poly_mul(X2, X2)), F(1), True),
        (poly_mul(poly_mul(W4, W4), [F(-1), F(1)]), F(1), True),
        (poly_mul([F(-2), F(1)], [F(-2), F(1)]), F(1), False),
        (poly_mul(IMPQ, IMPQ), F(1), False),
        (poly_mul(X2, IMPQ), F(1), False),
        ([F(2), F(0), F(0), F(0), F(1)], F(1), False),
        ([F(-2), F(0), F(0), F(1)], F(1), False),
        ([F(4), F(0), F(-5), F(0), F(1)], F(1), False),
        (poly_mul([F(-1), F(0), F(1)], [F(-1), F(0), F(1)]), F(1), True),
        (W4, F(1), True),
        (X2, F(1), True),
        ([F(4), F(-2), F(1)], F(4), True),
        ([F(-2), F(1)], F(1), False),
        ([F(-2), F(0), F(1)], F(2), True),
        ([F(-3), F(0), F(1)], F(2), False),
    ]
    for i, (poly, Q, want) in enumerate(cases):
        got, why = poly_pure_full(poly, Q)
        expect(got == want, "purity battery case %d: want %s got %s (%s)" % (i, want, got, why))
    return len(cases)


@claim("v3_verifyartifact", "V3 artifact: every truth-table cell verified with the RREF quotient")
def _claim_verifyartifact():
    run_artifact("verify_vector3.py", [
        "GOOD 1 1 1 1 1 1 1 1 1 1 1 1",
        "W1 1 1 1 1 1 0 1 1 0 0 1 0",
        "W2 1 1 1 1 0 - 1 1 1 1 1 0",
        "VECTOR3 TABLE PASS",
    ])
    return 0


@claim("v3_compute3a", "V3 artifact: det-Gram switching and pair disjointness")
def _claim_compute3a():
    run_artifact("compute_3a.py", ["  det Gram invariant under all 16 sign-flip patterns: True", "ALL CHECKS PASSED"])
    return 0


@claim("v3_compute3a", "V3 artifact: cubic-diagonal identity and mod-4 congruence")
def _claim_cubic():
    run_artifact("compute_3a_cubic.py", ["ALL CHECKS PASSED"])
    return 0


@claim("v3_compute3a", "V3 artifact: small principal minors and mod-4 congruence")
def _claim_cubic2():
    run_artifact("compute_3a_cubic2.py", ["ALL CHECKS PASSED"])
    return 0


@claim("v3_compute3a", "V3 artifact: t_i formula exhaustive at n=4,5 and on switching representatives at n=6")
def _claim_tiformula_artifact():
    run_artifact("compute_3a_tiformula.py", ["ALL CHECKS PASSED"])
    return 0


# ---------------------------------------------------------------- cross-vector B1
@claim("x_b1", "X/B1 clause-3 rank-refinement witness pair: X1=D1+D2 and X2=diag(1,1,0)+slot3(1) both det=0 yet X1^#=D3!=0 vs X2^#=0")
def _claim_rankrefinement():
    ITEM_COUNT[0] = 0
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    D3 = mk((0, 0, 1))
    zero8 = (F(0),) * 8
    X1 = add(D1, D2)
    X2 = mk((1, 1, 0), zero8, zero8, ounit(0))
    expect(norm(X1) == 0, "X1 det != 0")
    expect(norm(X2) == 0, "X2 det != 0")
    expect(sharp(X1) == D3, "X1^# != D3")
    expect(sharp(X2) == mk((0, 0, 0)), "X2^# != 0")
    return ITEM_COUNT[0]


@claim("x_b1", "X/B1 negative certificate: ambient B and Hdg_all do not force D on Q[L,h1h2]")
def _claim_restriction():
    ITEM_COUNT[0] = 0
    g, *_ = build_good()
    one = g.basis_vec(0)
    L = g.L_vec(one)
    n = g.cup(g.basis_vec(1), g.basis_vec(2))  # h1 h2
    Ln = g.L_vec(n)
    L2, L3, L4 = (g.L_power_vec(one, k) for k in range(2, 5))
    graded = {0: [one], 1: [L], 2: [L2, n], 3: [L3, Ln], 4: [L4]}
    expect(g.check_HL()[0] and all(g.check_HR(k)[0] for k in range(3)),
          "GOOD fails the ambient Lefschetz or Hodge-Riemann hypotheses")
    expect(g.check_D(), "GOOD ambient pairing has a radical")
    expect(n and not g.cup(n, n), "h1 h2 must be nonzero and square-zero")
    for k, vectors in graded.items():
        rows = [[v.get(i, F(0)) for i in g.idx_of_deg[k]] for v in vectors]
        expect(len(rref_rows(rows, len(rows[0]))[1]) == len(vectors),
              "restricted basis is dependent in degree %d" % k)
        for l, others in graded.items():
            target = g.idx_of_deg.get(k + l, [])
            basis = graded.get(k + l, [])
            base = [[v.get(i, F(0)) for i in target] for v in basis]
            for u in vectors:
                for v in others:
                    uv = g.cup(u, v)
                    expect(set(uv) <= set(target) and
                          len(rref_rows(base + [[uv.get(i, F(0)) for i in target]], len(target))[1])
                          == len(base), "restricted space is not closed under cup product")
    radical = {i: 12 * Ln.get(i, 0) - L3.get(i, 0) for i in g.idx_of_deg[3]}
    expect(any(radical.values()) and g.S(L, radical) == 0,
          "degree-three radical witness fails")
    expect(not g.check_D(graded), "restricted pairing unexpectedly perfect")
    return ITEM_COUNT[0]


@claim("x_b1", "X/B1 clause-3 identity-sub-type exact witness: dataset(p0+v)==dataset(p0-v) (all 84) with Q8 distinct at v=(1,1,-1)")
def _claim_identityshadow():
    ITEM_COUNT[0] = 0
    A, B, C = _p0()
    coeffs = (1, 1, -1)
    Cp = _perturbed(C, coeffs, sign=1)
    Cm = _perturbed(C, coeffs, sign=-1)
    dp, _t1 = dataset((A, B, Cp))
    dm, _t2 = dataset((A, B, Cm))
    expect(dp == dm, "dataset pair differs")
    qp = Q8(A, B, Cp)
    qm = Q8(A, B, Cm)
    expect(qp != qm, "Q8 not distinct on the pair")
    return ITEM_COUNT[0]


def _pert(C, j, t):
    v = _flat(C)
    v[j] = v[j] + F(t)
    return _unflat(v)


@claim("v1_stratum", "V1 strike-3 stratum p0 RIGOROUS GRID: Q8=0, |G8|^2=24, Q8(p0+t*e_j)=slope*t and all 84 dataset deltas equal c_i*t^2 (degree<=3 grid), c_18=-2, dirs 60/70/80")
def _claim_stratum_rigorous():
    ITEM_COUNT[0] = 0
    A, B, C = _p0()
    expect(Q8(A, B, C) == 0, "p0 Q8 != 0")
    G0 = G8(A, B, C)
    expect(T(G0, G0) == F(24), "p0 |G8|^2 != 24")
    d0, _trips = dataset((A, B, C))
    for j, slope_want in ((6, F(4)), (16, F(4)), (26, F(-4))):
        qs = [Q8(A, B, _pert(C, j, t)) for t in range(4)]
        slope = qs[1] - qs[0]
        expect(slope == slope_want, "dir %d slope %s != %s" % (j, slope, slope_want))
        expect(all(qs[t] == slope * t for t in range(4)),
               "dir %d Q8 not linear on grid" % j)
        ds = []
        for t in range(4):
            dt, _t2 = dataset((A, B, _pert(C, j, t)))
            ds.append(dt)
        for i in range(84):
            c = ds[1][i] - d0[i]
            expect(all(ds[t][i] - d0[i] == c * t * t for t in range(4)),
                   "dir %d entry %d delta not exactly c*t^2 on grid" % (j, i))
        expect(ds[1][18] - d0[18] == F(-2), "dir %d c_18 != -2" % (j,))
    return ITEM_COUNT[0]



# ---------------------------------------------------------------- prose binding
# Text integrity covers selected statements and every named raw section.
# These checks contribute no mathematical items.


def _read_doc(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as f:
        return f.read()


def parse_sections(text):
    """Split a document into (key, raw) sections. A new section starts at a
    line beginning with '## '; the preamble has key ''. A named section's raw
    text includes its header line. One trailing newline is dropped."""
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    sections = []
    key, cur = "", []
    for ln in lines:
        if ln.startswith("## "):
            sections.append((key, "\n".join(cur)))
            key, cur = ln, [ln]
        else:
            cur.append(ln)
    sections.append((key, "\n".join(cur)))
    return sections


def _norm(s):
    return " ".join(s.split())


TEMPLATE = (
    ("MANUSCRIPT.md", "the connected component of `{det > 0}` containing the unit `E`"),
    ("MANUSCRIPT.md", "exactly 12 of 84 dataset entries differ"),
    ("MANUSCRIPT.md", "the admissible integers are `kappa in 6Z`"),
    ("MANUSCRIPT.md", "Thus `k_m` divides `I`"),
    ("MANUSCRIPT.md", "Every row declares `A_alg = A`"),
    ("MANUSCRIPT.md", "its nonzero degree-three class `12 L n - L^3` pairs to zero"),
    ("STUDY_REPORT.md", "This is a conditional geometric proof."),
    ("STUDY_REPORT.md", "All three have (D)."),
)


SECTION_DIGESTS = {'MANUSCRIPT.md': {'': 'd196f64d81e3112adc67f5d238c532d95e51a50aec7bee3e2a057423ba48fec9',
                   '## Source map and relation to preceding results': 'a48c063cd0cc95eb1054d4dc351ad81e7fc4a936261ffe811b501bef89564b44',
                   '## Part 0 - Certified bedrock': 'fffe3372a8582c68e80ac8991124393e29d221a3e57808f3170077ae9cd6b334',
                   '## Part 1 - Vector 1: positivity and extension invariants': '8ddd6ecd03523f823238881d673539aa695d062f456fcaf4665f9a311be8d304',
                   '## Part 2 - Vector 2: Albert CY3 beyond the full cone': 'cbdab5f085ae56f9bf546171aab543081a763d08d7596131a4c7f34c66e15a14',
                   '## Part 3 - Vector 3: degree-2 HR and the standard-conjecture axiom laboratory': 'd70a2200b36af058df9ea694a6dfb6e772151fb4db1a6de3d1cc9419f11f2dd8',
                   '## Part 4 - The B1 shadow principle (cross-vector braid)': '9cf3655fd420172bfa536514dbd61d2603db50a3c9595e11deec2870d1a3737c',
                   '## Part 5 - Falsified ledger (12 items; none may enter as verified)': 'bd12fe1794f5f5ce434ccf8950e8e950a13999c1ae53a23f8c3083b2c3c34c30',
                   '## Part 6 - Open problems (7 items, recorded as open inside this study)': '5f13a39a6358cbc1c68cda46d5851e2b5c1092584b90ca9c390076ec42e8ae69',
                   '## Part 7 - Certification record': '83d0e410b58cb575aaa003c2da78e4d5fc360889583b45aa6a5f2808e985066c'},
 'STUDY_REPORT.md': {'': 'fdcc76b6ac5bae9c6642e56516f1ccbf59c2d103179512d5f1bd1ec9989e00ba',
                     '## Results': '036ecf170de81cf9e495161b3e159e3197eb1dcf454d80000d84d347d70de6c6',
                     '## The nef arc threshold': '5449b89efdc92ac5a699820aa7239a149e982cb8d72f874de45c383ddab4ad03',
                     '## The finite algebra table': '73da6a801f73261ff96298cc0d010f0e551c5dc3214ec4dcbee8214fab73d628',
                     '## Open questions': 'c26015d3b574421d8e79f49be5ad08928b5961ce0528fe0d25623c8de54aeec5',
                     '## Certification record': '008151cfc290dd3b6a4dc71bcdae7b5bc03aa88659e622f06651b2e8c80bdc05'}}


@claim("prose_bind", "Prose statement pins")
def _claim_theorem_statements():
    docs = {name: _norm(_read_doc(name)) for name in SECTION_DIGESTS}
    for name, phrase in TEMPLATE:
        if phrase not in docs[name]:
            raise VerificationFailure("statement changed in %s: %s" % (name, phrase))
    return 0


@claim("prose_bind", "Prose section digests")
def _claim_reviewed_text():
    for name, sections in SECTION_DIGESTS.items():
        parsed = parse_sections(_read_doc(name))
        if len(parsed) != len(sections) or set(dict(parsed)) != set(sections):
            raise VerificationFailure("section set drift in " + name)
        for key, raw in parsed:
            digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
            if digest != sections[key]:
                raise VerificationFailure("section digest mismatch in %s: %s" % (name, key))
    return 0


# ---------------------------------------------------------------- certificates
CERT_SCHEME = "hg-frontier-r4-certificates-v1"
CERT_FILE = "hg_frontier_certificates.json"


def _cert_value(v):
    """Serialize an exact value: int/Fraction -> [num, den]; list/tuple -> list."""
    if isinstance(v, Fraction):
        return [v.numerator, v.denominator]
    if isinstance(v, bool):
        raise ValueError("bool is not an exact certificate value")
    if isinstance(v, int):
        return [v, 1]
    if isinstance(v, (list, tuple)):
        return [_cert_value(x) for x in v]
    raise ValueError("non-exact certificate value %r" % (v,))


def build_certificates(evidence):
    """Recompute the headline exact certificates with this file's own toolkit.
    Returns {name: (value, verified_by_label)}."""
    out = {}

    def put(name, value, label):
        out[name] = (value, label)

    L_T6 = "V1 T6 Glennie obstruction: H8 word identity exact, G8=0 free ring, Q8=-4, T(G8,C)=-12, |G8|^2=72=bound extremal, Sym_3 controls"
    T1, T2 = strike3_triples()
    A, B, C = T1
    G = G8(A, B, C)
    put("v1_t6.q8", Q8(A, B, C), L_T6)
    put("v1_t6.t_g8_c", T(G, C), L_T6)
    put("v1_t6.norm_g8_sq", T(G, G), L_T6)
    put("v1_t6.glennie_bound", glennie_bound(ONE, A, B, C), L_T6)

    L_S3 = "V1 strike-3 separation: 20 numbers agree, 84-dataset has 12 diffs and zero-based entry 22 is -12 vs -8"
    d1, _t1 = dataset(T1)
    d2, _t2 = dataset(T2)
    diffs = [(i, d1[i], d2[i]) for i in range(84) if d1[i] != d2[i]]
    put("v1_strike3.diff_count", len(diffs), L_S3)
    hit = [(i, a, b) for i, a, b in diffs if (a, b) == (F(-12), F(-8))]
    if not hit:
        raise ValueError("no -12 vs -8 diff entry found")
    i22, a22, b22 = hit[0]
    put("v1_strike3.entry22_index", i22, L_S3)
    put("v1_strike3.entry22_pair", [a22, b22], L_S3)

    L_ST = "V1 strike-3 stratum p0 RIGOROUS GRID: Q8=0, |G8|^2=24, Q8(p0+t*e_j)=slope*t and all 84 dataset deltas equal c_i*t^2 (degree<=3 grid), c_18=-2, dirs 60/70/80"
    A0, B0, C0 = _p0()
    put("v1_stratum.p0_q8", Q8(A0, B0, C0), L_ST)
    G0 = G8(A0, B0, C0)
    put("v1_stratum.p0_norm_g8_sq", T(G0, G0), L_ST)
    slopes = []
    for j in (6, 16, 26):
        slopes.append(Q8(A0, B0, _pert(C0, j, 1)) - Q8(A0, B0, C0))
    put("v1_stratum.slopes", slopes, L_ST)
    d0, _t3 = dataset((A0, B0, C0))
    d1p, _t4 = dataset((A0, B0, _pert(C0, 6, 1)))
    put("v1_stratum.c18_dir60", d1p[18] - d0[18], L_ST)

    L_PP = "V1 PolPos W1/W2: alternating J-compatible forms, fixed Hodge structure and Q_S inertias (2,2)/(4,0) and (1,1)/(2,0)"
    J0 = [[F(0), F(-1)], [F(1), F(0)]]

    def block(A2, B2):
        n, m = len(A2), len(B2)
        M = [[F(0)] * (n + m) for _ in range(n + m)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A2[i][j]
        for i in range(m):
            for j in range(m):
                M[n + i][n + j] = B2[i][j]
        return M

    def mscale(c, A2):
        return [[c * x for x in row] for row in A2]

    J = block(J0, J0)
    w = [[F(0), F(-1)], [F(1), F(0)]]
    S_A = mscale(HALF, block(w, mscale(F(-1), w)))
    S_B = mscale(HALF, block(w, w))
    put("v1_polpos.inertia_a", list(inertia(mat_mul(transpose(J), S_A))), L_PP)
    put("v1_polpos.inertia_b", list(inertia(mat_mul(transpose(J), S_B))), L_PP)
    put("v1_polpos.inertia_w2a", list(inertia([[F(1), F(0)], [F(0), F(-1)]])), L_PP)
    put("v1_polpos.inertia_w2b", list(inertia([[F(1), F(0)], [F(0), F(1)]])), L_PP)

    L_PU = "V1 purity bridge W3/W4/W5/W6: commutation, similitude q, charpoly two routes, corrected verdicts"
    P3 = mscale(F(1, 3), [[F(5), F(0), F(4), F(0)], [F(0), F(5), F(0), F(4)],
                          [F(4), F(0), F(5), F(0)], [F(0), F(4), F(0), F(5)]])
    roots3, _rem3 = rational_roots_mine(charpoly_crosscheck(P3))
    put("v1_purity.w3_eigenvalues", sorted(roots3), L_PU)
    P4 = mscale(F(1, 5), [[F(3), F(0), F(4), F(0)], [F(0), F(3), F(0), F(4)],
                          [F(-4), F(0), F(3), F(0)], [F(0), F(-4), F(0), F(3)]])
    _r4, rem4 = rational_roots_mine(charpoly_crosscheck(P4))
    put("v1_purity.w4_irreducible_factor", rem4, L_PU)

    L_VI = "V2 trace witness: exact arc identities, sampled trace-square formula and unit Hessian inertia"
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    D3 = mk((0, 0, 1))
    put("v2_violator.tr_f", [tr(trace_arc(m)) for m in range(4)], L_VI)
    put("v2_violator.c2_fm_at_m1", 12 * tr(trace_arc(1)), L_VI)
    B27 = basis()
    H = [[cup3(ONE, B27[i], B27[j]) for j in range(27)] for i in range(27)]
    put("v2_violator.hess_one_inertia", list(inertia(H)), L_VI)

    L_RR = "V2 RR lock: 4 lattices exactly FANO-closed, unitality, Gram dets, index [D8*:E8]=2"
    put("v2_rrlock.gram_det_d8", gram_det(D8_GENS), L_RR)
    put("v2_rrlock.gram_det_d8star", gram_det(E[:7] + [SVEC]), L_RR)
    put("v2_rrlock.gram_det_e8", gram_det([SVEC] + D8_GENS[1:]), L_RR)
    L_KAP = "V2 RR additivity: computed diagonal defect, CRT on sampled defects, scan through 30"
    put("v2_rrlock.admissible_kappa", rr_scan([rr_defect(*diagonal_rr_witness())], 24), L_KAP)

    L_GR = "V2 trace-form Gram det = 2^18 (rank-dictionary nondegeneracy)"
    slot_basis = E[:7] + [SVEC]
    basis27 = [mk((1, 0, 0)), mk((0, 1, 0)), mk((0, 0, 1))]
    for s in range(3):
        for g in slot_basis:
            x = [None, None, None]
            x[s] = g
            basis27.append(mk((0, 0, 0), x[0], x[1], x[2]))
    Gm = [[T_direct(basis27[i], basis27[j]) for j in range(27)] for i in range(27)]
    put("v2_rankdict.trace_form_gram_det", det_q(Gm), L_GR)

    L_SD = "V3 Target 3A: exactly 3 iso classes / 8 labeled at a=7, det Gram in {2048,2112,2160}/2401 one per class"
    a7 = F(7)
    edges = list(combinations(range(4), 2))

    def seidel(bits):
        S = [[F(0)] * 4 for _ in range(4)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = F(bits[k])
            S[j][i] = F(bits[k])
        return S

    def switch(S, d):
        return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(4)] for i in range(4)]

    def permute(S, p):
        return [[S[p[i]][p[j]] for j in range(4)] for i in range(4)]

    def canon_flip(S):
        best = None
        for d in product([1, -1], repeat=4):
            t = tuple(tuple(r) for r in switch(S, d))
            if best is None or t < best:
                best = t
        return best

    def canon_iso(S):
        best = None
        for d in product([1, -1], repeat=4):
            S2 = switch(S, d)
            for p in permutations(range(4)):
                t = tuple(tuple(r) for r in permute(S2, p))
                if best is None or t < best:
                    best = t
        return best

    classes_flip = {}
    classes_iso = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(bits)
        M = [[(F(1) if i == j else F(0)) + Fraction(S[i][j], a7) for j in range(4)] for i in range(4)]
        d = det_q(M)
        classes_flip.setdefault(canon_flip(S), set()).add(d)
        classes_iso.setdefault(canon_iso(S), set()).add(d)
    put("v3_seidel.labeled_classes", len(classes_flip), L_SD)
    put("v3_seidel.iso_classes", len(classes_iso), L_SD)
    put("v3_seidel.det_gram_values", sorted(set(d for s in classes_iso.values() for d in s)), L_SD)

    L_DJ = "V3 pair-disjointness spectrum {-(n-3), +1} on primitive subspace, n=4..7"
    n = 7
    pairs = list(combinations(range(n), 2))
    m = len(pairs)
    pidx = {p: i for i, p in enumerate(pairs)}
    Dm = [[F(1) if set(pairs[i]).isdisjoint(set(pairs[j])) else F(0) for j in range(m)] for i in range(m)]
    P0 = pairs[0]
    bas = []
    for p in pairs[1:]:
        v = [F(0)] * m
        v[pidx[p]] = F(1)
        v[pidx[P0]] = F(-1)
        bas.append(v)

    def applyD(v):
        return [sum(Dm[i][j] * v[j] for j in range(m)) for i in range(m)]

    rb = [applyD(v) for v in bas]
    Mrestr = [[rb[b][pidx[p]] for b in range(len(bas))] for p in pairs[1:]]
    rootsd, _remd = rational_roots_mine(charpoly_crosscheck(Mrestr))
    from collections import Counter
    cnt = Counter(rootsd)
    put("v3_disjointness.spectrum_n7", sorted([[r, c] for r, c in cnt.items()]), L_DJ)

    L_XB = "X/B1 clause-3 rank-refinement witness pair: X1=D1+D2 and X2=diag(1,1,0)+slot3(1) both det=0 yet X1^#=D3!=0 vs X2^#=0"
    X1 = add(D1, D2)
    zero8 = (F(0),) * 8
    X2 = mk((1, 1, 0), zero8, zero8, ounit(0))
    put("x_b1.norm_x1", norm(X1), L_XB)
    put("x_b1.norm_x2", norm(X2), L_XB)
    put("x_b1.sharp_x1", list(sharp(X1)), L_XB)
    put("x_b1.sharp_x2", list(sharp(X2)), L_XB)

    L_STAB = "V2 artifact: exact stabilizer dimensions and two modular ranks"
    put("v2_stab.dims", evidence["stab.dims"], L_STAB)
    put("v2_stab.orbits", evidence["stab.orbits"], L_STAB)
    return out


def certificate_bytes(evidence):
    certs = {name: {"value": _cert_value(value), "verified_by": label,
                    "recomputed_at_emit": True}
             for name, (value, label) in build_certificates(evidence).items()}
    labels = {label for _, label, _ in REGISTRY}
    if any(entry["verified_by"] not in labels for entry in certs.values()):
        raise ValueError("certificate refers to an unregistered check")
    doc = {"scheme": CERT_SCHEME,
           "emitted_by": "verify_hg_frontier.py full passing run",
           "exact_values": "rationals as [numerator, denominator] integer pairs; zero floats",
           "certificates": certs}
    return (json.dumps(doc, indent=1, sort_keys=True) + "\n").encode()


# ---------------------------------------------------------------- driver
GROUP_ORDER = []
for _g, _l, _f in REGISTRY:
    if _g not in GROUP_ORDER:
        GROUP_ORDER.append(_g)


def parse(argv):
    jobs, group, target = 2, None, None
    i = 0
    while i + 1 < len(argv):
        flag, value = argv[i:i + 2]
        if flag == "--jobs" and value in ("1", "2"):
            jobs = int(value)
        elif flag == "--group" and value in GROUP_ORDER:
            group = value
        elif flag == "--write" and target is None:
            target = value
        else:
            break
        i += 2
    if i != len(argv) or (group is not None and target is not None):
        sys.stderr.write("usage: verify_hg_frontier.py [--jobs 1..2] [--group NAME | --write PATH]\n")
        raise SystemExit(2)
    return jobs, group, target


def print_group(group, result):
    for label, n, status, detail in result:
        print("%-4s %s: %s [%d]" % (status, group, label, n))
        if detail:
            print("     " + detail)


def main():
    jobs, group, target = parse(sys.argv[1:])
    mismatch = registry_mismatch()
    if mismatch:
        print("FAIL: registry mismatch: " + mismatch)
        return 1
    names = [group] if group else [n for n in GROUP_ORDER if n != "prose_bind"]
    completed = []
    if group is None:
        pre, evidence = run_group("prose_bind")
        completed.append(("prose_bind", pre, evidence))
        if any(status != "ok" for _, _, status, _ in pre):
            print_group("prose_bind", pre)
            return 1
    if jobs > 1 and len(names) > 1:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(run_group, names))
    else:
        results = [run_group(n) for n in names]
    completed.extend((name, result, evidence) for name, (result, evidence) in zip(names, results))
    good = checks = items = 0
    evidence = {}
    for name, result, group_evidence in completed:
        print_group(name, result)
        good += sum(status == "ok" for _, _, status, _ in result)
        checks += len(result)
        items += sum(n for _, n, _, _ in result)
        evidence.update(group_evidence)
    if good == checks and group is None:
        for script in sorted(k for k in evidence if k.endswith(".py")):
            print("artifact stdout %s %s" % (script, evidence[script]))
        payload = certificate_bytes(evidence)
        if target is None:
            with open(os.path.join(HERE, CERT_FILE), "rb") as f:
                if f.read() != payload:
                    print("FAIL: freshly recomputed certificate differs from " + CERT_FILE)
                    return 1
        else:
            with open(target, "wb") as f:
                f.write(payload)
    status = "PASS" if good == checks else "FAIL"
    print("%s: %d/%d checks, %d items, %d groups" % (status, good, checks, items, len(completed)))
    return int(good != checks)


if __name__ == "__main__":
    sys.exit(main())
