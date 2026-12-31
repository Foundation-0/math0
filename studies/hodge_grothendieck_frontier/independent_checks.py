#!/usr/bin/env python3
"""independent_checks.py - zero-shared-code independent recomputation of the
exact certificates recorded in hg_frontier_certificates.json (scheme
hg-frontier-r4-certificates-v1).

This file shares NO code with verify_hg_frontier.py or any other bundle
script: it never imports or reads any bundle .py file at runtime.  Every
octonion product, Hermitian matrix product, Jordan product, adjugate, cubic
norm, determinant, inertia, characteristic polynomial and rational-root
extraction below is implemented from first principles inside this file, and
each independently derived value is compared exactly (as rational [num, den]
pairs) against the JSON. The two stabilizer entries are value-checked against
stated reference dimensions. Their exact derivation runs in stab_reverify.py.


Discipline: pure Python standard library; integer + fractions.Fraction
arithmetic only (zero float literals, zero true division of ints); zero bare
assert statements (every check is fail-closed via check(), which raises
ValueError); deterministic output (own fixed-seed LCG for sampling, sorted
output order).

Usage: independent_checks.py [--jobs N]      N in {1, 2} (accepted, ignored)
Exit codes: 0 all verified, 1 any failure, 2 usage error.
"""

import json
import os
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_FILE = os.path.join(HERE, "hg_frontier_certificates.json")
CERT_SCHEME = "hg-frontier-r4-certificates-v1"

HALF = Fraction(1, 2)


def check(cond, msg):
    """Fail-closed check (never a bare assert): raises ValueError."""
    if not cond:
        raise ValueError("CHECK FAILED: " + msg)


def div_exact(a, b):
    """Exact rational division a/b without the / operator (hygiene gate).

    Both operands are coerced to Fraction; the result is always an exact
    Fraction.  Equivalent to Fraction(a) / Fraction(b) but uses only
    multiplication and negative exponentiation so the AST contains no
    true-division node.
    """
    return Fraction(a) * Fraction(b) ** -1


class LCG:
    """Own tiny deterministic PRNG (fixed seeds only; no library randomness)."""

    def __init__(self, seed):
        self.state = seed & 0xFFFFFFFFFFFFFFFF

    def next_u64(self):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        return self.state

    def randint(self, lo, hi):
        return lo + (self.next_u64() >> 33) % (hi - lo + 1)


# =====================================================================
# small exact vector / matrix helpers
# =====================================================================

def vadd(a, b):
    return [x + y for x, y in zip(a, b)]


def vsub(a, b):
    return [x - y for x, y in zip(a, b)]


def vscale(c, a):
    return [Fraction(c) * x for x in a]


def vneg(a):
    return [-x for x in a]


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        Ai = A[i]
        row = []
        for j in range(p):
            s = Fraction(0)
            for k in range(m):
                a = Ai[k]
                if a:
                    s += a * B[k][j]
            row.append(s)
        out.append(row)
    return out


def mat_T(A):
    return [list(row) for row in zip(*A)]


def mat_eye(n):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def mat_scale(c, A):
    return [[Fraction(c) * x for x in row] for row in A]


def block_diag(A, B):
    n, m = len(A), len(B)
    M = [[Fraction(0)] * (n + m) for _ in range(n + m)]
    for i in range(n):
        for j in range(n):
            M[i][j] = Fraction(A[i][j])
    for i in range(m):
        for j in range(m):
            M[n + i][n + j] = Fraction(B[i][j])
    return M


# =====================================================================
# octonions O: own multiplication table built from the oriented Fano lines,
# cross-validated against an independent Cayley-Dickson doubling product.
# =====================================================================

FANO_LINES = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))


def build_fano_table():
    """tab[i][j] = (sign, k) with e_i * e_j = sign * e_k, from the oriented lines."""
    tab = [[None] * 8 for _ in range(8)]
    for i in range(8):
        tab[0][i] = (1, i)
        tab[i][0] = (1, i)
    for i in range(1, 8):
        tab[i][i] = (-1, 0)
    for (a, b, c) in FANO_LINES:
        for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
            check(tab[x][y] is None, "Fano table conflict at (%d,%d)" % (x, y))
            check(tab[y][x] is None, "Fano table conflict at (%d,%d)" % (y, x))
            tab[x][y] = (1, z)
            tab[y][x] = (-1, z)
    for i in range(8):
        for j in range(8):
            check(tab[i][j] is not None, "Fano table incomplete at (%d,%d)" % (i, j))
    return tab


O_TAB = build_fano_table()


def omul(x, y):
    out = [Fraction(0)] * 8
    for i in range(8):
        xi = x[i]
        if xi:
            row = O_TAB[i]
            for j in range(8):
                yj = y[j]
                if yj:
                    s, k = row[j]
                    out[k] += s * xi * yj
    return out


def oconj(x):
    return [x[0]] + [-t for t in x[1:]]


def odot(x, y):
    s = Fraction(0)
    for a, b in zip(x, y):
        s += a * b
    return s


def onorm(x):
    return odot(x, x)


def ounit(k):
    v = [Fraction(0)] * 8
    v[k] = Fraction(1)
    return v


def cd_mul(x, y):
    """Independent recursive Cayley-Dickson product (a,b)(c,d) = (ac - conj(d)b, da + b conj(c))."""
    n = len(x)
    if n == 1:
        return [x[0] * y[0]]
    h = n // 2
    a, b = x[:h], x[h:]
    c, d = y[:h], y[h:]
    left = vsub(cd_mul(a, c), cd_mul(oconj(d), b))
    right = vadd(cd_mul(d, a), cd_mul(b, oconj(c)))
    return left + right


# =====================================================================
# J3(O): 27-coordinate Hermitian 3x3 matrices over O.
# flat layout: (d0, d1, d2, x0[0..7], x1[0..7], x2[0..7]) with
# M[0][0]=d0, M[1][1]=d1, M[2][2]=d2, M[1][2]=x0, M[2][0]=x1, M[0][1]=x2
# (lower triangle = conjugates).
# =====================================================================

def j3(d, x0=None, x1=None, x2=None):
    zero8 = [Fraction(0)] * 8
    out = [Fraction(v) for v in d]
    check(len(out) == 3, "j3: bad diagonal length")
    for x in (x0, x1, x2):
        src = zero8 if x is None else x
        check(len(src) == 8, "j3: bad slot length")
        out.extend(Fraction(v) for v in src)
    check(len(out) == 27, "j3: bad total length")
    return out


ONE = j3((1, 1, 1))
ZERO27 = [Fraction(0)] * 27


def oct_slots(X):
    return (X[0:3], (X[3:11], X[11:19], X[19:27]))


def to_herm(X):
    d, xs = oct_slots(X)
    M = [[None] * 3 for _ in range(3)]
    for i in range(3):
        r = [Fraction(0)] * 8
        r[0] = d[i]
        M[i][i] = r
    M[1][2] = list(xs[0])
    M[2][1] = oconj(xs[0])
    M[2][0] = list(xs[1])
    M[0][2] = oconj(xs[1])
    M[0][1] = list(xs[2])
    M[1][0] = oconj(xs[2])
    return M


def from_herm(M):
    for i in range(3):
        check(all(v == 0 for v in M[i][i][1:]), "from_herm: diagonal entry not real")
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        check(M[j][i] == oconj(M[i][j]), "from_herm: not Hermitian at (%d,%d)" % (i, j))
    return j3([M[i][i][0] for i in range(3)], M[1][2], M[2][0], M[0][1])


def herm_mul(A, B):
    """3x3 matrix product over the octonions: C[i][j] = sum_k A[i][k] * B[k][j]."""
    C = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = [Fraction(0)] * 8
            for k in range(3):
                a = A[i][k]
                b = B[k][j]
                if any(a) and any(b):
                    p = omul(a, b)
                    for t in range(8):
                        acc[t] += p[t]
            C[i][j] = acc
    return C


def jordan(X, Y):
    """X o Y = (XY + YX)/2 via full Hermitian octonion matrix products."""
    A = to_herm(X)
    B = to_herm(Y)
    P = herm_mul(A, B)
    Q = herm_mul(B, A)
    H = [[[(P[i][j][t] + Q[i][j][t]) * HALF for t in range(8)] for j in range(3)] for i in range(3)]
    return from_herm(H)


def tr(X):
    return X[0] + X[1] + X[2]


def T(X, Y):
    """Trace form T(X,Y) = tr(X o Y) via the matrix-route Jordan product (primary)."""
    return tr(jordan(X, Y))


def T_direct(X, Y):
    """Trace form by the direct bilinear formula (secondary route)."""
    s = Fraction(0)
    for i in range(3):
        s += X[i] * Y[i]
    t = Fraction(0)
    for i in range(3, 27):
        t += X[i] * Y[i]
    return s + 2 * t


def sharp(X):
    """Adjugate X# = X^2 - tr(X) X + S(X) E with S(X) = (tr(X)^2 - tr(X^2))/2 (matrix route)."""
    A = to_herm(X)
    X2 = from_herm(herm_mul(A, A))
    t = tr(X)
    S = (t * t - tr(X2)) * HALF
    return [X2[i] - t * X[i] + S * ONE[i] for i in range(27)]


def sharp_cofactor(X):
    """Adjugate by the cofactor formula (secondary route)."""
    d, xs = oct_slots(X)
    out = [Fraction(0)] * 27
    for i in range(3):
        out[i] = d[(i + 1) % 3] * d[(i + 2) % 3] - odot(xs[i], xs[i])
    for i in range(3):
        u = oconj(omul(xs[(i + 1) % 3], xs[(i + 2) % 3]))
        base = 3 + 8 * i
        di = d[i]
        xi = xs[i]
        for t in range(8):
            out[base + t] = u[t] - di * xi[t]
    return out


def norm(X):
    """Cubic norm N(X) = det (Moore determinant) by the component formula."""
    d, xs = oct_slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * odot(xs[i], xs[i])
    n += 2 * omul(omul(xs[0], xs[1]), xs[2])[0]
    return n


def cross(X, Y):
    """X x Y = (X+Y)# - X# - Y#."""
    return vsub(vsub(sharp(vadd(X, Y)), sharp(X)), sharp(Y))


def cup3(X, Y, Z):
    """cup3(X,Y,Z) = T(X x Y, Z); symmetric trilinear with cup3(X,X,X) = 6 N(X)."""
    return T(cross(X, Y), Z)


def cup3_polarized(A, B, C):
    """cup3 by full polarization of the cubic norm (secondary route)."""
    return (norm(vadd(vadd(A, B), C))
            - norm(vadd(A, B)) - norm(vadd(A, C)) - norm(vadd(B, C))
            + norm(A) + norm(B) + norm(C))


def U(X, Y):
    """Quadratic operator U_X Y = 2 X o (X o Y) - (X o X) o Y."""
    XY = jordan(X, Y)
    return vsub(vscale(2, jordan(X, XY)), jordan(jordan(X, X), Y))


def lefschetz_inverse(E, Z):
    """Inverse Lefschetz at E: L_E^{-1} Z = T(Z,E) E / (2 N(E)) - U_E Z / N(E)."""
    n = norm(E)
    check(n != 0, "lefschetz_inverse: E not invertible")
    c1 = div_exact(T(Z, E), 2 * n)
    c2 = div_exact(Fraction(1), n)
    UZ = U(E, Z)
    return [c1 * E[i] - c2 * UZ[i] for i in range(27)]


def star(X, Y):
    """star(X,Y) = L_ONE^{-1}(X x Y)."""
    return lefschetz_inverse(ONE, cross(X, Y))


# =====================================================================
# Glennie tensor
# =====================================================================

def triple_product(P, Q, R):
    """{P,Q,R} = 2((P o Q) o R + (R o Q) o P - (P o R) o Q)."""
    a = jordan(jordan(P, Q), R)
    b = jordan(jordan(R, Q), P)
    c = jordan(jordan(P, R), Q)
    return [2 * (x + y - z) for x, y, z in zip(a, b, c)]


def H8(X, Y, Z):
    """H8(X,Y,Z) = {U_X(U_Y Z), Z, X o Y} - U_X(U_Y(U_Z(X o Y)))."""
    XY = jordan(X, Y)
    return vsub(triple_product(U(X, U(Y, Z)), Z, XY), U(X, U(Y, U(Z, XY))))


def G8(A, B, C):
    """G8(A,B,C) = H8(A,B,C) - H8(B,A,C)."""
    return vsub(H8(A, B, C), H8(B, A, C))


def Q8(A, B, C):
    """Q8(A,B,C) = T(G8(A,B,C), C)/3."""
    return div_exact(T(G8(A, B, C), C), 3)


def hodge_gram(E, Xs):
    """Minus the Hodge-Riemann form on E-primitive parts, from the 2-jet of N at E."""
    v = cup3(E, E, E)
    check(v != 0, "hodge_gram: E not invertible")
    ts = [div_exact(3 * cup3(E, E, X), v) for X in Xs]
    n = len(Xs)
    G = []
    for i in range(n):
        row = []
        for j in range(n):
            row.append(Fraction(2, 3) * ts[i] * ts[j] - div_exact(6 * cup3(E, Xs[i], Xs[j]), v))
        G.append(row)
    return G


def glennie_bound(E, A, B, C):
    """Glennie bound: det Gamma2 * (det Gamma3)^2 / 2592 at E."""
    g2 = hodge_gram(E, [A, B])
    g3 = hodge_gram(E, [A, B, C])
    return div_exact(det_exact(g2) * det_exact(g3) ** 2, 2592)


# =====================================================================
# exact linear algebra: determinants (two routes), inertia (self-proving
# congruence route + independent Descartes route), charpoly (Newton
# identities + point cross-check), rational roots with multiplicity.
# =====================================================================

def det_lu(M):
    """Determinant by exact Fraction Gaussian elimination with row pivoting."""
    A = [[Fraction(x) for x in row] for row in M]
    n = len(A)
    det = Fraction(1)
    for c in range(n):
        p = -1
        for i in range(c, n):
            if A[i][c] != 0:
                p = i
                break
        if p < 0:
            return Fraction(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            det = -det
        piv = A[c][c]
        det *= piv
        for i in range(c + 1, n):
            f = div_exact(A[i][c], piv)
            if f:
                rowi = A[i]
                rowc = A[c]
                for j in range(c, n):
                    rowi[j] -= f * rowc[j]
    return det


def det_bareiss(M):
    """Determinant by fraction-free Bareiss elimination (independent operation order)."""
    A = [[Fraction(x) for x in row] for row in M]
    n = len(A)
    if n == 1:
        return A[0][0]
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if A[k][k] == 0:
            p = -1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    p = i
                    break
            if p < 0:
                return Fraction(0)
            A[k], A[p] = A[p], A[k]
            sign = -sign
        akk = A[k][k]
        rowk = A[k]
        for i in range(k + 1, n):
            rowi = A[i]
            aik = rowi[k]
            for j in range(k + 1, n):
                rowi[j] = div_exact(rowi[j] * akk - aik * rowk[j], prev)
        prev = akk
    return sign * A[n - 1][n - 1]


def det_cofactor(M):
    """Determinant by Laplace cofactor expansion (tertiary route, small n only)."""
    n = len(M)
    if n == 1:
        return Fraction(M[0][0])
    total = Fraction(0)
    for j in range(n):
        if M[0][j] == 0:
            continue
        minor = [[M[i][k] for k in range(n) if k != j] for i in range(1, n)]
        term = Fraction(M[0][j]) * det_cofactor(minor)
        total += term if j % 2 == 0 else -term
    return total


def det_exact(M):
    d1 = det_lu(M)
    d2 = det_bareiss(M)
    check(d1 == d2, "determinant routes disagree (LU %s vs Bareiss %s)" % (d1, d2))
    return d1


def inertia(A):
    """Exact (pos, neg, zero) inertia by congruent elimination.

    Each step is a basis change e_i <- e_i + g e_j (or a coordinate swap);
    the accumulated change-of-basis matrix C is verified at the end by
    checking C^T A C == D with D diagonal, so the sign count is proven by
    Sylvester's law rather than assumed.
    """
    n = len(A)
    M = [[Fraction(x) for x in row] for row in A]
    for i in range(n):
        for j in range(i + 1, n):
            check(M[i][j] == M[j][i], "inertia: matrix not symmetric")
    C = mat_eye(n)

    def swap(i, j):
        if i == j:
            return
        M[i], M[j] = M[j], M[i]
        for r in range(n):
            M[r][i], M[r][j] = M[r][j], M[r][i]
        for r in range(n):
            C[r][i], C[r][j] = C[r][j], C[r][i]

    def addmul(i, j, g):
        # congruence e_i <- e_i + g * e_j  (E = I + g E_{j,i})
        old_ii = M[i][i]
        old_ij = M[i][j]
        old_jj = M[j][j]
        rowj = M[j][:]
        for c in range(n):
            if c != i:
                v = M[i][c] + g * rowj[c]
                M[i][c] = v
                M[c][i] = v
        M[i][i] = old_ii + 2 * g * old_ij + g * g * old_jj
        for r in range(n):
            C[r][i] += g * C[r][j]

    pos = neg = zero = 0
    k = 0
    while k < n:
        if M[k][k] == 0:
            p = -1
            for i in range(k + 1, n):
                if M[i][i] != 0:
                    p = i
                    break
            if p >= 0:
                swap(k, p)
            else:
                found = None
                for i in range(k, n):
                    for j in range(i + 1, n):
                        if M[i][j] != 0:
                            found = (i, j)
                            break
                    if found is not None:
                        break
                if found is None:
                    zero += n - k
                    break
                i, j = found
                addmul(i, j, Fraction(1))
                swap(k, i)
        piv = M[k][k]
        check(piv != 0, "inertia: zero pivot after pivoting")
        if piv > 0:
            pos += 1
        else:
            neg += 1
        for i in range(k + 1, n):
            if M[i][k] != 0:
                addmul(i, k, -div_exact(M[i][k], piv))
        k += 1
    # prove the computation: C^T A C must equal the final diagonal M
    Af = [[Fraction(x) for x in row] for row in A]
    CtAC = mat_mul(mat_T(C), mat_mul(Af, C))
    for i in range(n):
        for j in range(n):
            check(CtAC[i][j] == M[i][j], "inertia: congruence proof failed at (%d,%d)" % (i, j))
            if i != j:
                check(M[i][j] == 0, "inertia: final matrix not diagonal at (%d,%d)" % (i, j))
    dpos = sum(1 for i in range(n) if M[i][i] > 0)
    dneg = sum(1 for i in range(n) if M[i][i] < 0)
    dzero = sum(1 for i in range(n) if M[i][i] == 0)
    check((dpos, dneg, dzero) == (pos, neg, zero), "inertia: sign count inconsistent with diagonal")
    return (pos, neg, zero)


def poly_eval_ascending(cs, x):
    acc = Fraction(0)
    for c in reversed(cs):
        acc = acc * x + c
    return acc


def charpoly(A):
    """det(xI - A) as ascending coefficients via Newton's identities on power
    sums tr(A^k); cross-checked against det(xI - A) at n+1 rational points."""
    n = len(A)
    Af = [[Fraction(x) for x in row] for row in A]
    p = [Fraction(0)] * (n + 1)
    Ak = mat_eye(n)
    for k in range(1, n + 1):
        Ak = mat_mul(Ak, Af)
        s = Fraction(0)
        for i in range(n):
            s += Ak[i][i]
        p[k] = s
    e = [Fraction(0)] * (n + 1)
    e[0] = Fraction(1)
    for k in range(1, n + 1):
        s = Fraction(0)
        for i in range(1, k + 1):
            term = e[k - i] * p[i]
            s += term if i % 2 == 1 else -term
        e[k] = div_exact(s, k)
    cs = [Fraction(0)] * (n + 1)
    for k in range(n + 1):
        cs[n - k] = e[k] if k % 2 == 0 else -e[k]
    for x in range(n + 1):
        xf = Fraction(x)
        M = [[(xf if i == j else Fraction(0)) - Af[i][j] for j in range(n)] for i in range(n)]
        check(poly_eval_ascending(cs, xf) == det_exact(M), "charpoly cross-check failed at x=%d" % x)
    return cs


def sign_variations(desc_seq):
    """Sign changes in a descending-coefficient sequence, zero coefficients ignored."""
    prev = 0
    var = 0
    for c in desc_seq:
        if c > 0:
            s = 1
        elif c < 0:
            s = -1
        else:
            continue
        if prev != 0 and s != prev:
            var += 1
        prev = s
    return var


def inertia_descartes(A):
    """Inertia via Descartes' rule of signs on the charpoly (exact because a
    symmetric matrix has only real roots); independent of the congruence route."""
    n = len(A)
    cs = charpoly(A)
    m = 0
    while len(cs) > 1 and cs[0] == 0:
        m += 1
        cs = cs[1:]
    pos = sign_variations(list(reversed(cs)))
    negcs = [c if i % 2 == 0 else -c for i, c in enumerate(cs)]
    neg = sign_variations(list(reversed(negcs)))
    check(pos + neg + m == n, "Descartes root count %d+%d+%d != %d" % (pos, neg, m, n))
    return (pos, neg, m)


def divisors_of(x):
    x = abs(int(x))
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


def lcm_int(a, b):
    return a * b // gcd(a, b)


def synthetic_div_ascending(cs, r):
    """Divide an ascending-coefficient polynomial by (x - r); fail-closed on remainder."""
    n = len(cs) - 1
    q = [Fraction(0)] * n
    acc = cs[n]
    q[n - 1] = acc
    for i in range(n - 1, 0, -1):
        acc = cs[i] + acc * r
        q[i - 1] = acc
    check(cs[0] + r * q[0] == 0, "synthetic division: nonzero remainder")
    return q


def find_rational_root(cs):
    """One rational root of an ascending-coefficient polynomial, or None (rational root theorem)."""
    l = 1
    for c in cs:
        if c != 0:
            l = lcm_int(l, c.denominator)
    ints = [int(c * l) for c in cs]
    a0 = ints[0]
    an = ints[-1]
    if a0 == 0:
        return Fraction(0)
    cands = set()
    for p in divisors_of(a0):
        for q in divisors_of(an):
            cands.add(Fraction(p, q))
            cands.add(Fraction(-p, q))
    for r in sorted(cands):
        if poly_eval_ascending(cs, r) == 0:
            return r
    return None


def rational_roots(cs):
    """All rational roots with multiplicity, plus the remaining factor (ascending coefficients)."""
    cs = [Fraction(c) for c in cs]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    roots = []
    while len(cs) > 1 and cs[0] == 0:
        roots.append(Fraction(0))
        cs = cs[1:]
    while len(cs) > 1:
        r = find_rational_root(cs)
        if r is None:
            break
        roots.append(r)
        cs = synthetic_div_ascending(cs, r)
        while len(cs) > 1 and cs[-1] == 0:
            cs.pop()
        while len(cs) > 1 and cs[0] == 0:
            roots.append(Fraction(0))
            cs = cs[1:]
    return roots, cs


# =====================================================================
# toolkit self-test: every identity the recomputation relies on, checked on
# deterministic pseudo-random inputs before any certificate is recomputed.
# =====================================================================

def toolkit_selftest():
    # octonions: Fano table vs independent Cayley-Dickson doubling
    for i in range(8):
        for j in range(8):
            check(omul(ounit(i), ounit(j)) == cd_mul(ounit(i), ounit(j)),
                  "Fano table != Cayley-Dickson at basis (%d,%d)" % (i, j))
    rng = LCG(0x5EED1234ABCDEF)
    for _ in range(24):
        x = [Fraction(rng.randint(-2, 2)) for _ in range(8)]
        y = [Fraction(rng.randint(-2, 2)) for _ in range(8)]
        check(onorm(omul(x, y)) == onorm(x) * onorm(y), "octonion norm not multiplicative")
        check(oconj(omul(x, y)) == omul(oconj(y), oconj(x)), "octonion conjugation not anti-automorphic")
        check(omul(omul(x, x), y) == omul(x, omul(x, y)), "left alternative law fails")
        check(omul(x, omul(y, y)) == omul(omul(x, y), y), "right alternative law fails")
        check(omul(x, y) == cd_mul(x, y), "Fano product != Cayley-Dickson product on random input")
    # J3(O) identities
    for _ in range(8):
        X = [Fraction(rng.randint(-2, 2)) for _ in range(27)]
        Y = [Fraction(rng.randint(-2, 2)) for _ in range(27)]
        Z = [Fraction(rng.randint(-2, 2)) for _ in range(27)]
        check(T(X, Y) == T_direct(X, Y), "trace form routes disagree")
        check(sharp(X) == sharp_cofactor(X), "adjugate routes disagree")
        check(T(sharp(X), X) == 3 * norm(X), "N(X) != T(X#,X)/3")
        check(cup3(X, X, X) == 6 * norm(X), "cup3(X,X,X) != 6 N(X)")
        c = cup3(X, Y, Z)
        check(c == cup3(Y, Z, X) and c == cup3(Z, X, Y) and c == cup3(X, Z, Y), "cup3 not symmetric")
        check(c == cup3_polarized(X, Y, Z), "cup3 polarization mismatch")
        check(cross(X, X) == vscale(2, sharp(X)), "X x X != 2 X#")
        check(cross(X, vadd(Y, Z)) == vadd(cross(X, Y), cross(X, Z)), "cross not bilinear")
        check(U(X, X) == jordan(X, jordan(X, X)), "U_X X != X^3")
        check(cross(ONE, lefschetz_inverse(ONE, Z)) == Z, "inverse Lefschetz property fails")
        Zc = cross(X, Y)
        shortcut = [HALF * tr(Zc) * ONE[i] - Zc[i] for i in range(27)]
        check(star(X, Y) == shortcut, "star shortcut mismatch")
        check(jordan(X, Y) == jordan(Y, X), "Jordan product not commutative")
    # determinants: three routes
    for n in (1, 2, 3, 4, 5, 6):
        for _ in range(3):
            M = [[Fraction(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
            check(det_lu(M) == det_bareiss(M), "det routes disagree at n=%d" % n)
            if n <= 4:
                check(det_lu(M) == det_cofactor(M), "det != cofactor expansion at n=%d" % n)
    # charpoly cross-checks and inertia route agreement on random matrices
    for n in (2, 3, 4, 5):
        for _ in range(2):
            M = [[Fraction(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
            charpoly(M)
            S = [[Fraction(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
            S = [[S[i][j] + S[j][i] for j in range(n)] for i in range(n)]
            check(inertia(S) == inertia_descartes(S), "inertia routes disagree at n=%d" % n)


# =====================================================================
# certificate recomputation groups (each returns {cert-name: exact value})
# =====================================================================

def strike3_triples():
    A = j3((0, 0, 0), ounit(0), ounit(0), ounit(1))
    B = j3((0, 0, 0), ounit(2), ounit(4), ounit(7))
    C = j3((1, 0, -1))
    A2 = j3((0, 0, 0), ounit(0), ounit(0), ounit(3))
    B2 = j3((0, 0, 0), ounit(1), ounit(2), vneg(ounit(1)))
    return (A, B, C), (A2, B2, C)


def dataset(triple):
    """V = [ONE, A, B, C, star(A,B), star(B,C), star(C,A)]; all 84 triples
    (i<=j<=k) of cup3(V[i],V[j],V[k]) in lexicographic order."""
    A, B, C = triple
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    trips = list(combinations_with_replacement(range(7), 3))
    check(len(trips) == 84, "dataset: expected 84 triples, got %d" % len(trips))
    cache = {}
    out = []
    for (i, j, k) in trips:
        key = (i, j)
        if key not in cache:
            cache[key] = cross(V[i], V[j])
        out.append(T(cache[key], V[k]))
    return out


def cert_group_t6():
    A, B, C = strike3_triples()[0]
    G = G8(A, B, C)
    return {
        "v1_t6.q8": Q8(A, B, C),
        "v1_t6.t_g8_c": T(G, C),
        "v1_t6.norm_g8_sq": T(G, G),
        "v1_t6.glennie_bound": glennie_bound(ONE, A, B, C),
    }


def cert_group_strike3():
    T1, T2 = strike3_triples()
    d1 = dataset(T1)
    d2 = dataset(T2)
    diffs = [(i, d1[i], d2[i]) for i in range(84) if d1[i] != d2[i]]
    hit = [(i, a, b) for (i, a, b) in diffs if a == Fraction(-12) and b == Fraction(-8)]
    check(len(hit) >= 1, "strike3: no (-12,-8) diff entry among %d diffs" % len(diffs))
    i22, a22, b22 = hit[0]
    # the 20 intersection numbers on [ONE, A, B, C] must agree between the triples
    V1 = [ONE, T1[0], T1[1], T1[2]]
    V2 = [ONE, T2[0], T2[1], T2[2]]
    for (i, j, k) in combinations_with_replacement(range(4), 3):
        check(cup3(V1[i], V1[j], V1[k]) == cup3(V2[i], V2[j], V2[k]),
              "strike3: intersection number (%d,%d,%d) differs" % (i, j, k))
    return {
        "v1_strike3.diff_count": len(diffs),
        "v1_strike3.entry22_index": i22,
        "v1_strike3.entry22_pair": [a22, b22],
    }


def p0_triple():
    A = j3((1, 0, -1))
    B = j3((0, 0, 0), ounit(0), ounit(0), ounit(1))
    C = j3((0, 0, 0), ounit(2), ounit(4), ounit(6))
    return A, B, C


def perturb_flat(X, j, t):
    v = list(X)
    v[j] = v[j] + Fraction(t)
    return v


def cert_group_stratum():
    A, B, C = p0_triple()
    q0 = Q8(A, B, C)
    G0 = G8(A, B, C)
    slopes = []
    for j in (6, 16, 26):
        slopes.append(Q8(A, B, perturb_flat(C, j, 1)) - q0)
    d0 = dataset((A, B, C))
    d1 = dataset((A, B, perturb_flat(C, 6, 1)))
    return {
        "v1_stratum.p0_q8": q0,
        "v1_stratum.p0_norm_g8_sq": T(G0, G0),
        "v1_stratum.slopes": slopes,
        "v1_stratum.c18_dir60": d1[18] - d0[18],
    }


def cert_group_polpos():
    J0 = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
    J = block_diag(J0, J0)
    w = J0
    S_A = mat_scale(HALF, block_diag(w, mat_scale(Fraction(-1), w)))
    S_B = mat_scale(HALF, block_diag(w, w))
    for S in (S_A, S_B):
        check(mat_T(S) == mat_scale(Fraction(-1), S), "polpos: S not alternating")
        check(mat_mul(mat_mul(mat_T(J), S), J) == S, "polpos: J^T S J != S")
    out = {}
    for name, S in (("v1_polpos.inertia_a", S_A), ("v1_polpos.inertia_b", S_B)):
        Q = mat_mul(mat_T(J), S)
        inert = inertia(Q)
        check(inert == inertia_descartes(Q), "polpos: inertia routes disagree for %s" % name)
        out[name] = list(inert)
    W2a = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    W2b = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    for name, M in (("v1_polpos.inertia_w2a", W2a), ("v1_polpos.inertia_w2b", W2b)):
        inert = inertia(M)
        check(inert == inertia_descartes(M), "polpos: inertia routes disagree for %s" % name)
        out[name] = list(inert)
    return out


def cert_group_purity():
    P3 = mat_scale(Fraction(1, 3), [
        [Fraction(5), Fraction(0), Fraction(4), Fraction(0)],
        [Fraction(0), Fraction(5), Fraction(0), Fraction(4)],
        [Fraction(4), Fraction(0), Fraction(5), Fraction(0)],
        [Fraction(0), Fraction(4), Fraction(0), Fraction(5)]])
    roots3, rem3 = rational_roots(charpoly(P3))
    check(len(roots3) == 4, "purity W3: expected 4 rational roots, got %d" % len(roots3))
    check(rem3 == [Fraction(1)], "purity W3: remainder %s != [1]" % (rem3,))
    P4 = mat_scale(Fraction(1, 5), [
        [Fraction(3), Fraction(0), Fraction(4), Fraction(0)],
        [Fraction(0), Fraction(3), Fraction(0), Fraction(4)],
        [Fraction(-4), Fraction(0), Fraction(3), Fraction(0)],
        [Fraction(0), Fraction(-4), Fraction(0), Fraction(3)]])
    roots4, rem4 = rational_roots(charpoly(P4))
    check(len(roots4) == 0, "purity W4: unexpected rational roots %s" % (roots4,))
    check(len(rem4) == 5, "purity W4: remainder degree %d != 4" % (len(rem4) - 1))
    return {
        "v1_purity.w3_eigenvalues": sorted(roots3),
        "v1_purity.w4_irreducible_factor": rem4,
    }


def coord_basis_27():
    out = []
    for i in range(27):
        v = [Fraction(0)] * 27
        v[i] = Fraction(1)
        out.append(v)
    return out


def hessian_at_one():
    """H[i][j] = cup3(ONE, b_i, b_j) over the 27 flat coordinate basis vectors."""
    B = coord_basis_27()
    crosses = [cross(ONE, b) for b in B]
    H = [[T(crosses[i], B[j]) for j in range(27)] for i in range(27)]
    # independent route on a fixed sample: full polarization of the cubic norm
    rng = LCG(0x4865737369416E4F)
    idxs = set()
    while len(idxs) < 24:
        idxs.add(rng.randint(0, 728))
    for idx in sorted(idxs):
        i, j = divmod(idx, 27)
        check(H[i][j] == cup3_polarized(ONE, B[i], B[j]),
              "hess(ONE): entry (%d,%d) disagrees with the polarization route" % (i, j))
    return H


def cert_group_violator():
    D1 = j3((1, 0, 0))
    D2 = j3((0, 1, 0))
    w = j3((0, 0, 0), None, None, ounit(0))

    def f(m):
        return [D1[i] + m * w[i] + m * m * D2[i] for i in range(27)]

    for m in range(7):
        fm = f(m)
        check(tr(fm) == Fraction(1 + m * m), "violator: tr(f(%d)) != 1+m^2" % m)
        check(norm(fm) == 0, "violator: N(f(%d)) != 0" % m)
        check(sharp(fm) == ZERO27, "violator: f(%d)# != 0" % m)
    H = hessian_at_one()
    inert = inertia(H)
    check(inert == inertia_descartes(H), "violator: hess(ONE) inertia routes disagree")
    return {
        "v2_violator.tr_f": [tr(f(m)) for m in range(4)],
        "v2_violator.c2_fm_at_m1": 12 * tr(f(1)),
        "v2_violator.hess_one_inertia": list(inert),
    }


def lattice_membership_helpers():
    def in_z8(v):
        return all(c.denominator == 1 for c in v)

    def even_sum(v):
        s = sum(v)
        return s.denominator == 1 and int(s) % 2 == 0

    def in_d8(v):
        return in_z8(v) and even_sum(v)

    def in_e8(v):
        if in_z8(v):
            return even_sum(v)
        if all(c.denominator == 2 for c in v):
            return even_sum(v)
        return False

    def in_d8star(v):
        return in_z8(v) or all(c.denominator == 2 for c in v)

    return in_z8, in_d8, in_e8, in_d8star


def cert_group_rrlock():
    E = [ounit(i) for i in range(8)]
    SVEC = [HALF] * 8
    D8_GENS = [vadd(E[0], E[1])] + [vadd(E[i], E[i + 1]) for i in range(1, 7)] + [vsub(E[0], E[1])]
    in_z8, in_d8, in_e8, in_d8star = lattice_membership_helpers()
    lattices = {
        "Z8": (E, in_z8),
        "D8": (D8_GENS, in_d8),
        "D8*": (E + [SVEC], in_d8star),
        "E8": (D8_GENS + [SVEC], in_e8),
    }
    for lname in sorted(lattices):
        gens, member = lattices[lname]
        for a in gens:
            for b in gens:
                check(member(omul(a, b)), "%s not closed under the octonion product" % lname)

    def gram_det(vecs):
        n = len(vecs)
        G = [[odot(vecs[i], vecs[j]) for j in range(n)] for i in range(n)]
        return det_exact(G)

    return {
        "v2_rrlock.gram_det_d8": gram_det(D8_GENS),
        "v2_rrlock.gram_det_d8star": gram_det(E[:7] + [SVEC]),
        "v2_rrlock.gram_det_e8": gram_det([SVEC] + D8_GENS[1:]),
    }


def cert_group_rankdict():
    E = [ounit(i) for i in range(8)]
    SVEC = [HALF] * 8
    slot_basis = E[:7] + [SVEC]
    basis27 = [j3((1, 0, 0)), j3((0, 1, 0)), j3((0, 0, 1))]
    for s in range(3):
        for g in slot_basis:
            slots = [None, None, None]
            slots[s] = g
            basis27.append(j3((0, 0, 0), slots[0], slots[1], slots[2]))
    check(len(basis27) == 27, "rankdict: basis27 has %d elements" % len(basis27))
    G = [[T_direct(basis27[i], basis27[j]) for j in range(27)] for i in range(27)]
    return {"v2_rankdict.trace_form_gram_det": det_exact(G)}


def cert_group_seidel():
    a = Fraction(7)
    edges = list(combinations(range(4), 2))

    def seidel(bits):
        S = [[Fraction(0)] * 4 for _ in range(4)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = Fraction(bits[k])
            S[j][i] = Fraction(bits[k])
        return S

    def switch(S, d):
        return [[Fraction(d[i]) * S[i][j] * Fraction(d[j]) for j in range(4)] for i in range(4)]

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

    def gram(S):
        return [[(Fraction(1) if i == j else Fraction(0)) + div_exact(S[i][j], a) for j in range(4)] for i in range(4)]

    classes_flip = {}
    classes_iso = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(bits)
        d = det_exact(gram(S))
        # switching invariance of the Gram determinant (spot check per matrix)
        check(det_exact(gram(switch(S, [1, -1, 1, -1]))) == d, "seidel: det Gram not switching invariant")
        classes_flip.setdefault(canon_flip(S), set()).add(d)
        classes_iso.setdefault(canon_iso(S), set()).add(d)
    check(all(len(s) == 1 for s in classes_flip.values()), "seidel: det not constant within a labeled class")
    check(all(len(s) == 1 for s in classes_iso.values()), "seidel: det not constant within an iso class")
    vals = sorted(set(d for s in classes_iso.values() for d in s))
    return {
        "v3_seidel.labeled_classes": len(classes_flip),
        "v3_seidel.iso_classes": len(classes_iso),
        "v3_seidel.det_gram_values": vals,
    }


def cert_group_disjointness():
    n = 7
    pairs = list(combinations(range(n), 2))
    m = len(pairs)
    pidx = {p: i for i, p in enumerate(pairs)}
    D = [[Fraction(1) if set(pairs[i]).isdisjoint(pairs[j]) else Fraction(0) for j in range(m)] for i in range(m)]
    p0 = pairs[0]
    basis = []
    for p in pairs[1:]:
        v = [Fraction(0)] * m
        v[pidx[p]] = Fraction(1)
        v[pidx[p0]] = Fraction(-1)
        basis.append(v)

    def apply_D(v):
        return [sum(D[i][j] * v[j] for j in range(m)) for i in range(m)]

    rb = [apply_D(v) for v in basis]
    Mrestr = [[rb[b][pidx[p]] for b in range(len(basis))] for p in pairs[1:]]
    roots, rem = rational_roots(charpoly(Mrestr))
    check(rem == [Fraction(1)], "disjointness: remaining factor %s != [1]" % (rem,))
    cnt = Counter(roots)
    check(sum(cnt.values()) == len(basis), "disjointness: multiplicities do not sum to %d" % len(basis))
    spec = sorted([[r, c] for r, c in cnt.items()])
    return {"v3_disjointness.spectrum_n7": spec}


def cert_group_xb1():
    D1 = j3((1, 0, 0))
    D2 = j3((0, 1, 0))
    D3 = j3((0, 0, 1))
    X1 = vadd(D1, D2)
    X2 = j3((1, 1, 0), None, None, ounit(0))
    s1 = sharp(X1)
    s2 = sharp(X2)
    check(s1 == sharp_cofactor(X1), "x_b1: adjugate routes disagree on X1")
    check(s2 == sharp_cofactor(X2), "x_b1: adjugate routes disagree on X2")
    check(s1 == D3, "x_b1: sharp(X1) != D3")
    check(s2 == ZERO27, "x_b1: sharp(X2) != 0")
    return {
        "x_b1.norm_x1": norm(X1),
        "x_b1.norm_x2": norm(X2),
        "x_b1.sharp_x1": s1,
        "x_b1.sharp_x2": s2,
    }


def cert_group_kappa():
    # Independent route: direct Riemann-Roch integrality with the trace covector
    # c2 = 12 tr, chi(D) = kappa*N(D)/6 + tr(D). The unit has N = 1, so
    # integrality on the sampled integral points forces 6 | kappa, and 6 | kappa
    # suffices because N and tr are integral on integral points. This derives the
    # admissible set from chi integrality, not from the verifier's defect scan.
    pts = [ONE, j3((1, 1, 0)), j3((0, 0, 1)), j3((2, -1, 3)), j3((1, 2, 3)),
           j3((-2, 5, 1)), j3((3, 3, 2)),
           j3((1, 0, -1), [Fraction(1)] + [Fraction(0)] * 7, None,
              [Fraction(0), Fraction(1)] + [Fraction(0)] * 6)]
    check(norm(ONE) == 1, "unit norm differs")
    check(all(norm(D).denominator == 1 and tr(D).denominator == 1 for D in pts),
          "sampled point not integral")
    admissible = [k for k in range(1, 25)
                  if all((Fraction(k) * norm(D) * Fraction(1, 6) + tr(D)).denominator == 1
                         for D in pts)]
    check(admissible == [6, 12, 18, 24], "admissible kappa set differs")
    return {"v2_rrlock.admissible_kappa": admissible}


CERT_GROUPS = [
    (("v2_rrlock.admissible_kappa",), cert_group_kappa),
    (("v1_t6.q8", "v1_t6.t_g8_c", "v1_t6.norm_g8_sq", "v1_t6.glennie_bound"), cert_group_t6),
    (("v1_strike3.diff_count", "v1_strike3.entry22_index", "v1_strike3.entry22_pair"), cert_group_strike3),
    (("v1_stratum.p0_q8", "v1_stratum.p0_norm_g8_sq", "v1_stratum.slopes", "v1_stratum.c18_dir60"), cert_group_stratum),
    (("v1_polpos.inertia_a", "v1_polpos.inertia_b", "v1_polpos.inertia_w2a", "v1_polpos.inertia_w2b"), cert_group_polpos),
    (("v1_purity.w3_eigenvalues", "v1_purity.w4_irreducible_factor"), cert_group_purity),
    (("v2_violator.tr_f", "v2_violator.c2_fm_at_m1", "v2_violator.hess_one_inertia"), cert_group_violator),
    (("v2_rrlock.gram_det_d8", "v2_rrlock.gram_det_d8star", "v2_rrlock.gram_det_e8"), cert_group_rrlock),
    (("v2_rankdict.trace_form_gram_det",), cert_group_rankdict),
    (("v3_seidel.labeled_classes", "v3_seidel.iso_classes", "v3_seidel.det_gram_values"), cert_group_seidel),
    (("v3_disjointness.spectrum_n7",), cert_group_disjointness),
    (("x_b1.norm_x1", "x_b1.norm_x2", "x_b1.sharp_x1", "x_b1.sharp_x2"), cert_group_xb1),
]

STABILIZER_REFERENCES = {
    "v2_stab.dims": [78, 52, 61, 52],
    "v2_stab.orbits": [26, 17, 26],
}

EXPECTED_ALL = sorted([name for names, _ in CERT_GROUPS for name in names]
                      + list(STABILIZER_REFERENCES))


# =====================================================================
# JSON loading, integrity checks, exact-value serialization and comparison
# =====================================================================

def _reject_float(s):
    raise ValueError("float literal %r in JSON" % s)


def _no_dup_object(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("duplicate key %r in JSON" % k)
        out[k] = v
    return out


def find_float_pattern(raw):
    """First digit.dot.digit occurrence in the raw text, or None."""
    n = len(raw)
    for i in range(n - 2):
        if raw[i].isdigit() and raw[i + 1] == "." and raw[i + 2].isdigit():
            return raw[max(0, i - 16):i + 17]
    return None


def validate_exact_value(v, path="value"):
    """Fail-closed validator: nested lists of [num, den] integer pairs only."""
    if type(v) is int:
        return
    if isinstance(v, list):
        if len(v) == 2 and all(type(x) is int for x in v):
            if v[1] == 0:
                raise ValueError("zero denominator at %s" % path)
            return
        for i, x in enumerate(v):
            validate_exact_value(x, "%s[%d]" % (path, i))
        return
    raise ValueError("non-exact node of type %s at %s" % (type(v).__name__, path))


def serialize_exact(v):
    """Exact value -> nested [num, den] integer pairs (the JSON convention)."""
    if isinstance(v, Fraction):
        return [v.numerator, v.denominator]
    if type(v) is int:
        return [v, 1]
    if isinstance(v, (list, tuple)):
        return [serialize_exact(x) for x in v]
    raise ValueError("non-exact value of type %s" % type(v).__name__)


def short_repr(v):
    s = repr(v)
    if len(s) > 160:
        s = s[:157] + "..."
    return s


def load_certificates(path):
    """Returns (certs_dict_or_None, problems_list)."""
    problems = []
    try:
        with open(path, "r", encoding="utf-8") as f:
            raw = f.read()
    except OSError as e:
        return None, ["cannot read certificate: %s" % e]
    pat = find_float_pattern(raw)
    if pat is not None:
        problems.append("float literal pattern (digit.dot.digit) in raw JSON text near %r" % pat)
    try:
        doc = json.loads(raw, parse_float=_reject_float, object_pairs_hook=_no_dup_object)
    except ValueError as e:
        problems.append("JSON parse error: %s" % e)
        return None, problems
    if not isinstance(doc, dict):
        problems.append("top-level JSON value is not an object")
        return None, problems
    if doc.get("scheme") != CERT_SCHEME:
        problems.append("scheme %r != %r" % (doc.get("scheme"), CERT_SCHEME))
    certs = doc.get("certificates")
    if not isinstance(certs, dict):
        problems.append("certificates is not an object")
        return None, problems
    for name, entry in sorted(certs.items()):
        if not isinstance(entry, dict) or set(entry) != {"value", "verified_by", "recomputed_at_emit"}:
            problems.append("certificate %r: invalid fields" % name)
            continue
        if entry["recomputed_at_emit"] is not True or not isinstance(entry["verified_by"], str):
            problems.append("certificate %r: invalid provenance" % name)
        try:
            validate_exact_value(entry["value"])
        except ValueError as e:
            problems.append("certificate %r: %s" % (name, e))
    if set(certs) != set(EXPECTED_ALL):
        problems.append("certificate keys differ from the expected set")
    return certs, problems


def parse_args(argv):
    path = CERT_FILE
    i = 0
    while i + 1 < len(argv):
        flag, value = argv[i:i + 2]
        if flag == "--certificate-file":
            path = value
        elif flag != "--jobs" or value not in ("1", "2"):
            break
        i += 2
    if i != len(argv):
        sys.stderr.write("usage: independent_checks.py [--jobs 1..2] [--certificate-file PATH]\n")
        raise SystemExit(2)
    return path


def run_verification(path):
    certs, problems = load_certificates(path)
    if problems:
        return ["FAIL json_integrity: " + msg for msg in problems], 1
    toolkit_selftest()
    computed = {}
    for names, fn in CERT_GROUPS:
        result = fn()
        check(set(result) == set(names), "group %s produced the wrong keys" % fn.__name__)
        computed.update(result)
    lines = []
    verified = referenced = failures = 0
    for name in EXPECTED_ALL:
        reference = name in STABILIZER_REFERENCES
        expected = STABILIZER_REFERENCES[name] if reference else computed[name]
        mine = serialize_exact(expected)
        theirs = certs[name]["value"]
        if mine != theirs:
            lines.append("FAIL %s: value mismatch: %s != %s" %
                         (name, short_repr(mine), short_repr(theirs)))
            failures += 1
        elif reference:
            lines.append("ok   %s (value reference)" % name)
            referenced += 1
        else:
            lines.append("ok   " + name)
            verified += 1
    lines.append("INDEPENDENT %s: %d/%d values independently derived; %d reference value checks"
                 % ("FAIL" if failures else "PASS", verified, len(EXPECTED_ALL), referenced))
    return lines, int(bool(failures))


def main(argv):
    path = parse_args(argv)
    lines, code = run_verification(path)
    for line in lines:
        print(line)
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
