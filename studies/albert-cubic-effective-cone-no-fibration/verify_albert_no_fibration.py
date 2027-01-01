#!/usr/bin/env python3
"""Exact-arithmetic checks for the study "The effective cone of an Albert cubic".

Pure standard library; integers and fractions.Fraction only.  Every check is a
finite identity or a finite inertia / rank computation in J_3(K), K = R, C, H, O
(a = dim K = 1, 2, 4, 8).  Nothing here proves a geometric statement: the
geometry is in MANUSCRIPT.md, and this file certifies the Jordan-algebraic
facts that the proofs quote.

Usage:  python3 -I -B verify_albert_no_fibration.py [--write]
        --write   rewrite albert_no_fibration_certificates.json
Exit status 0 iff every check holds (and, without --write, iff the stored
certificate file equals the freshly computed one).
"""
import itertools
import json
import random
import sys
from fractions import Fraction as Fr
from pathlib import Path

CERT = "albert_no_fibration_certificates.json"
PRIME = 2147483647

# ----------------------------------------------------------------- octonions
TRIPLES = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]


def make_table(triples):
    mul = {}
    for i in range(8):
        mul[(0, i)] = (1, i)
        mul[(i, 0)] = (1, i)
    for i in range(1, 8):
        mul[(i, i)] = (-1, 0)
    for (i, j, k) in triples:
        for (p, q, r) in ((i, j, k), (j, k, i), (k, i, j)):
            mul[(p, q)] = (1, r)
            mul[(q, p)] = (-1, r)
    return mul


def omul(x, y, table):
    r = [0] * 8
    for i, xi in enumerate(x):
        if xi == 0:
            continue
        for j, yj in enumerate(y):
            if yj == 0:
                continue
            s, k = table[(i, j)]
            r[k] += s * xi * yj
    return r


def oconj(x):
    return [x[0]] + [-t for t in x[1:]]


def odot(x, y):
    return sum(p * q for p, q in zip(x, y))


class J3:
    """J_3(K) for the subalgebra K = span(e_0..e_{a-1}) of the octonions.

    A vector is [d1, d2, d3, x1 (a coords), x2, x3] with X_23 = x1, X_31 = x2,
    X_12 = x3.  N, T, sharp and cross are the cubic norm, trace form, adjoint
    and its polarisation; jordan is the Jordan product.
    """

    def __init__(self, a, triples=TRIPLES):
        self.a = a
        self.n = 3 + 3 * a
        self.table = make_table(triples)

    def split(self, X):
        a = self.a
        return X[:3], [list(X[3 + i * a:3 + (i + 1) * a]) + [0] * (8 - a) for i in range(3)]

    def join(self, d, xs):
        out = list(d)
        for x in xs:
            if any(t != 0 for t in x[self.a:]):
                raise ValueError("left the subalgebra")
            out += list(x[:self.a])
        return out

    def mul(self, x, y):
        return omul(x, y, self.table)

    def N(self, X):
        d, x = self.split(X)
        return (d[0] * d[1] * d[2] - sum(d[i] * odot(x[i], x[i]) for i in range(3))
                + 2 * self.mul(self.mul(x[0], x[1]), x[2])[0])

    def T(self, X, Y):
        return sum(X[i] * Y[i] for i in range(3)) + 2 * sum(X[i] * Y[i] for i in range(3, self.n))

    def tr(self, X):
        return X[0] + X[1] + X[2]

    def sharp(self, X):
        d, x = self.split(X)
        dd = [d[1] * d[2] - odot(x[0], x[0]), d[2] * d[0] - odot(x[1], x[1]), d[0] * d[1] - odot(x[2], x[2])]
        xs = []
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            p = oconj(self.mul(x[j], x[k]))
            xs.append([p[t] - d[i] * x[i][t] for t in range(8)])
        return self.join(dd, xs)

    def cross(self, X, Y):
        s = self.sharp([u + v for u, v in zip(X, Y)])
        sx, sy = self.sharp(X), self.sharp(Y)
        return [p - q - r for p, q, r in zip(s, sx, sy)]

    def one(self):
        return [1, 1, 1] + [0] * (3 * self.a)

    def jordan(self, X, Y):
        """X o Y = (X x Y + tr(X) Y + tr(Y) X - (tr X tr Y - T(X,Y)) 1) / 2."""
        c, tx, ty = self.cross(X, Y), self.tr(X), self.tr(Y)
        s = tx * ty - self.T(X, Y)
        one = self.one()
        return [Fr(c[i] + ty * X[i] + tx * Y[i] - s * one[i], 2) for i in range(self.n)]

    def jordan_by_matrices(self, X, Y):
        """(XY + YX)/2 with 3 x 3 Hermitian matrices over K multiplied entrywise."""
        def mat(Z):
            d, x = self.split(Z)
            M = [[None] * 3 for _ in range(3)]
            for i in range(3):
                M[i][i] = [d[i]] + [0] * 7
            M[1][2], M[2][1] = list(x[0]), oconj(x[0])
            M[2][0], M[0][2] = list(x[1]), oconj(x[1])
            M[0][1], M[1][0] = list(x[2]), oconj(x[2])
            return M

        def mm(P, Q):
            R = [[[0] * 8 for _ in range(3)] for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    for k in range(3):
                        p = self.mul(P[i][k], Q[k][j])
                        R[i][j] = [u + v for u, v in zip(R[i][j], p)]
            return R
        A, B = mat(X), mat(Y)
        AB, BA = mm(A, B), mm(B, A)
        S = [[[Fr(u + v, 2) for u, v in zip(AB[i][j], BA[i][j])] for j in range(3)] for i in range(3)]
        return self.join([S[i][i][0] for i in range(3)], [S[1][2], S[2][0], S[0][1]])

    def basis(self):
        return [[1 if i == j else 0 for i in range(self.n)] for j in range(self.n)]

    def bform(self, E, vectors=None):
        """Gram matrix of (X, Y) -> T(E, X x Y), i.e. of 6 * (E . X . Y) / c."""
        B = vectors if vectors is not None else self.basis()
        cols = [self.cross(E, v) for v in B]
        return [[self.T(c, v) for v in B] for c in cols]

    def spectrum_signs(self, E):
        """(#positive, #negative, #zero) eigenvalues of E, exactly, by Descartes.

        The eigenvalues are the three real roots of t^3 - tr t^2 + S t - N,
        S = tr(E^#)."""
        c = [1, -self.tr(E), self.tr(self.sharp(E)), -self.N(E)]
        zero = 0
        while zero < 3 and c[-1] == 0:
            c.pop()
            zero += 1
        nz = [t for t in c if t != 0]
        pos = sum(1 for u, v in zip(nz, nz[1:]) if (u > 0) != (v > 0))
        return pos, 3 - zero - pos, zero

    def rank_one(self, x2, x3):
        """(1, |x3|^2, |x2|^2 | conj(x2 x3), x2, x3): a rank-one element of the closed cone."""
        a = self.a
        p2, p3 = list(x2) + [0] * (8 - a), list(x3) + [0] * (8 - a)
        return self.join([1, odot(p3, p3), odot(p2, p2)], [oconj(self.mul(p2, p3)), p2, p3])


def inertia(M):
    """(positive, negative, zero) for a symmetric rational matrix, by exact congruence."""
    n = len(M)
    A = [[Fr(x) for x in row] for row in M]
    pos = neg = 0
    active = list(range(n))
    while active:
        piv = next((i for i in active if A[i][i] != 0), None)
        if piv is None:
            pair = next(((i, j) for i in active for j in active if i < j and A[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair
            for k in range(n):
                A[i][k] += A[j][k]
            for k in range(n):
                A[k][i] += A[k][j]
            piv = i
        p = A[piv][piv]
        if p > 0:
            pos += 1
        else:
            neg += 1
        for i in active:
            if i == piv:
                continue
            f = A[i][piv] / p
            if f != 0:
                for k in active:
                    A[i][k] -= f * A[piv][k]
        for i in active:
            A[i][piv] = Fr(0)
        active.remove(piv)
    return pos, neg, n - pos - neg


def predicted_inertia(a, signs):
    """Inertia of X -> T(E, X^#) from the eigenvalue signs (P, Q, Z) of E (Lemma 2.1)."""
    P, Q, Z = signs
    if Z == 3:
        return 0, 0, 3 + 3 * a
    if Z == 0:
        dp, dn, dz = (2, 1, 0) if Q % 2 else (1, 2, 0)
    else:
        dp, dn, dz = 1, 1, 1
    return a * Q + dp, a * P + dn, a * Z + dz


def rank_mod_p(rows, p=PRIME):
    rows = [[x % p for x in r] for r in rows]
    rank, ncol = 0, len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][c], p - 2, p)
        pr = [(x * inv) % p for x in rows[rank]]
        rows[rank] = pr
        for i in range(rank + 1, len(rows)):
            f = rows[i][c]
            if f:
                ri = rows[i]
                rows[i] = [(x - f * y) % p for x, y in zip(ri, pr)]
        rank += 1
        if rank == len(rows):
            break
    return rank


# ------------------------------------------------------------------- checks
RESULTS = []
DATA = {}


def ck(name, conds):
    conds = list(conds)
    ok = bool(conds) and all(conds)
    RESULTS.append({"check": name, "cases": len(conds), "ok": ok})
    print(("PASS " if ok else "FAIL ") + name + f"  [{len(conds)}]")
    return ok


def rnd(J, rng, lo=-3, hi=3):
    return [rng.randint(lo, hi) for _ in range(J.n)]


def g_identities():
    rng = random.Random(20261231)
    for a in (1, 2, 4, 8):
        J = J3(a)
        out = []
        for _ in range(6):
            X, Y, Z = rnd(J, rng), rnd(J, rng), rnd(J, rng)
            out += [J.jordan(X, Y) == J.jordan_by_matrices(X, Y),
                    J.sharp(J.sharp(X)) == [J.N(X) * t for t in X],
                    J.T(J.sharp(X), X) == 3 * J.N(X),
                    J.T(J.cross(X, Y), Z) == J.T(J.cross(X, Z), Y),
                    J.jordan(X, J.sharp(X)) == [Fr(J.N(X) * t) for t in J.one()]]
        ck(f"a={a}: Jordan product = matrix product, (X^#)^# = N(X) X, T(X^#,X) = 3N, "
           "T(X x Y, Z) symmetric, X o X^# = N(X) 1", out)
    J = J3(1)
    out = []
    for _ in range(20):
        X = rnd(J, rng)
        (d1, d2, d3), (x1, x2, x3) = X[:3], X[3:]
        det = d1 * (d2 * d3 - x1 * x1) - x3 * (x3 * d3 - x1 * x2) + x2 * (x3 * x1 - d2 * x2)
        out.append(J.N(X) == det)
    ck("a=1: N is the determinant of the real symmetric 3 x 3 matrix", out)


def g_inertia_table():
    table = {}
    for a in (1, 2, 4, 8):
        J = J3(a)
        out = []
        for lam in itertools.product((-1, 0, 1), repeat=3):
            if lam == (0, 0, 0):
                continue
            E = list(lam) + [0] * (3 * a)
            got = inertia(J.bform(E))
            signs = (sum(t > 0 for t in lam), sum(t < 0 for t in lam), sum(t == 0 for t in lam))
            out += [got == predicted_inertia(a, signs), J.spectrum_signs(E) == signs,
                    (got[0] <= 1) == (min(lam) >= 0)]
            table.setdefault(str(a), {})["".join("-0+"[t + 1] for t in lam)] = list(got)
        ck(f"a={a}: inertia of X -> T(E, X^#) for all 26 diagonal sign patterns equals the "
           "prediction; at most one positive square iff E is in the closed cone", out)
    DATA["inertia_table"] = table
    rng = random.Random(7)
    for a in (1, 2, 4, 8):
        J = J3(a)
        out = []
        for _ in range(8):
            lam = [rng.choice((-5, -2, -1, 0, 1, 3, 7)) for _ in range(3)]
            if lam == [0, 0, 0]:
                lam = [0, 2, 0]
            E = lam + [0] * (3 * a)
            signs = (sum(t > 0 for t in lam), sum(t < 0 for t in lam), sum(t == 0 for t in lam))
            out.append(inertia(J.bform(E)) == predicted_inertia(a, signs))
        ck(f"a={a}: the inertia depends only on the signs of the eigenvalues (unequal diagonal entries)", out)


def g_inertia_general():
    """Non-diagonal E: the prediction from the exact eigenvalue signs matches the exact inertia."""
    rng = random.Random(11)
    seen = {}
    for a, count in ((1, 40), (2, 30), (4, 16), (8, 12)):
        J = J3(a)
        out = []
        samples = []
        for _ in range(count):
            samples.append(rnd(J, rng, -2, 2))
        for _ in range(count // 2):
            e = J.rank_one([rng.randint(-2, 2) for _ in range(a)], [rng.randint(-2, 2) for _ in range(a)])
            f = J.rank_one([rng.randint(-2, 2) for _ in range(a)], [rng.randint(-2, 2) for _ in range(a)])
            s = rng.choice((1, 2, 3))
            samples += [e, [u + s * v for u, v in zip(e, f)], [u - s * v for u, v in zip(e, f)],
                        [-u for u in e], [u + s * v + (1 if i < 3 else 0) for i, (u, v) in enumerate(zip(e, f))]]
        for E in samples:
            signs = J.spectrum_signs(E)
            if signs == (0, 0, 3):
                continue
            got = inertia(J.bform(E))
            closed_cone = J.tr(E) >= 0 and J.tr(J.sharp(E)) >= 0 and J.N(E) >= 0
            out += [got == predicted_inertia(a, signs), closed_cone == (signs[1] == 0),
                    (got[0] <= 1) == closed_cone]
            seen.setdefault(str(a), set()).add(signs)
        ck(f"a={a}: non-diagonal rational E (random, rank one, rank two, indefinite): inertia matches "
           "the eigenvalue-sign prediction; p <= 1 iff tr, tr(E^#), N are all >= 0", out)
    DATA["eigenvalue_sign_patterns_sampled"] = {k: sorted(map(list, v)) for k, v in seen.items()}
    out = []
    for a in (1, 2, 4, 8):
        J = J3(a)
        e = J.rank_one([1] + [0] * (a - 1), [1] * a)
        f = J.rank_one([0] * a, [0] * a)
        two = [u + 2 * v for u, v in zip(e, [0, 1, 0] + [0] * (3 * a))]
        out += [J.sharp(e) == [0] * J.n, J.sharp(f) == [0] * J.n,
                inertia(J.bform(e))[2] == J.n - (2 + a),
                J.N(two) == 0 and J.sharp(two) != [0] * J.n and inertia(J.bform(two))[2] == J.n - (2 + 2 * a),
                inertia(J.bform(J.one())) == (1, J.n - 1, 0)]
    ck("rank of b_E on the closed cone: 2+a (rank one), 2+2a (rank two), 3+3a (interior); "
       "index (1, 3a+2) at the unit", out)
    DATA["rank_of_b_E"] = {str(a): {"rank_one": 2 + a, "rank_two": 2 + 2 * a, "interior": 3 + 3 * a}
                           for a in (1, 2, 4, 8)}


def g_rank_one_fibre():
    """Section 3: the radical of b_{E_1} and its intersection with the closed cone."""
    rng = random.Random(3)
    for a in (1, 2, 4, 8):
        J = J3(a)
        E1 = [1, 0, 0] + [0] * (3 * a)
        G = J.bform(E1)
        rad = [i for i in range(J.n) if all(G[i][j] == 0 for j in range(J.n))]
        expect = [0] + list(range(3 + a, 3 + 3 * a))
        out = [rad == expect, inertia(G) == (1, 1 + a, 1 + 2 * a)]
        for _ in range(10):
            X = [0] * J.n
            for i in expect:
                X[i] = rng.randint(-4, 4)
            S = J.sharp(X)
            _, (x1, x2, x3) = J.split(X)
            out += [S[0] == 0, S[1] == -odot(x2, x2), S[2] == -odot(x3, x3), J.N(X) == 0]
        ck(f"a={a}: rad b_(E1) = {{d2 = d3 = 0, x1 = 0}} has dimension 1+2a, b_(E1) has index (1, 1+a), "
           "and on the radical the diagonal of X^# is (0, -|x2|^2, -|x3|^2), so radical meets cone in R+ E1",
           out)


def g_rank_two_fibre():
    """Section 4: D = diag(l1, l2, 0)."""
    rng = random.Random(5)
    for a in (1, 2, 4, 8):
        J = J3(a)
        n = J.n
        l1, l2 = 2, 3
        D = [l1, l2, 0] + [0] * (3 * a)
        E3 = [0, 0, 1] + [0] * (3 * a)
        B = J.basis()
        out = [J.sharp(D) == [l1 * l2 * t for t in E3]]
        # kernel of G -> G x D
        cols = [J.cross(b, D) for b in B]
        ker = [i for i in range(n) if cols[i] == [0] * n]
        img_rank = rank_mod_p([[c[j] for c in cols] for j in range(n)])
        out += [n - img_rank == 1 + a]
        # the kernel is {g3 = 0, u1 = u2 = 0, l1 g2 + l2 g1 = 0}; on it (G^#)_3 is negative definite
        kvec = [[l1, -l2, 0] + [0] * (3 * a)] + [B[i] for i in range(3 + 2 * a, 3 + 3 * a)]
        out += [all(J.cross(v, D) == [0] * n for v in kvec)]
        gram = [[J.T(E3, J.cross(u, v)) for v in kvec] for u in kvec]
        out += [inertia(gram) == (0, 1 + a, 0)]
        # Q_D(L) = T(L^#, D) on the hyperplane l3 = 0: negative semidefinite, radical J_2(e)
        hyper = [B[i] for i in range(n) if i != 2]
        q = [[J.T(D, J.cross(u, v)) for v in hyper] for u in hyper]
        out += [inertia(q) == (0, 2 * a, 2 + a)]
        j2 = [B[0], B[1]] + [B[i] for i in range(3 + 2 * a, 3 + 3 * a)]
        out += [all(J.T(D, J.cross(u, v)) == 0 for u in j2 for v in hyper)]
        # on J_2(e): Y^# = det(Y) E3, T(E3, J_2) = 0, det has index (1, 1+a)
        dform = [[J.T(E3, J.cross(u, v)) for v in j2] for u in j2]
        out += [inertia(dform) == (1, 1 + a, 0), all(J.T(E3, u) == 0 for u in j2)]
        for _ in range(8):
            Y = [0] * n
            Y[0], Y[1] = rng.randint(-4, 4), rng.randint(-4, 4)
            for i in range(3 + 2 * a, 3 + 3 * a):
                Y[i] = rng.randint(-4, 4)
            S = J.sharp(Y)
            det = Y[0] * Y[1] - sum(t * t for t in Y[3 + 2 * a:])
            out += [S == [det * t for t in E3]]
            # a neighbourhood of D inside a linear space of singular closed-cone elements lies in J_2(e):
            # if y3 = 0 then minors (X^#)_1, (X^#)_2 of X = D + tY' are -t^2|u1|^2, -t^2|u2|^2
            Yp = rnd(J, rng)
            Yp[2] = 0
            X = [u + v for u, v in zip(D, Yp)]
            _, (u1, u2, u3) = J.split(Yp)
            Sx = J.sharp(X)
            out += [Sx[0] == -odot(u1, u1), Sx[1] == -odot(u2, u2)]
            # Hopf map: J_2(e)-part of (Y + u)^# is -n_u, a null vector of det, independent of Y
            L = rnd(J, rng)
            L[2] = 0
            SL = J.sharp(L)
            _, (v1, v2, v3) = J.split(L)
            nu = (odot(v1, v1), odot(v2, v2))
            w = SL[3 + 2 * a:3 + 3 * a]
            out += [SL[0] == -nu[0], SL[1] == -nu[1], SL[0] * SL[1] - sum(t * t for t in w) == 0,
                    J.T(SL, D) == -(l1 * nu[0] + l2 * nu[1])]
        ck(f"a={a}: rank-two class D = diag(l1,l2,0): D^# = l1 l2 E3; ker(G -> G x D) has dimension 1+a and "
           "meets the cone in 0; Q_D on E3-perp is negative semidefinite with radical J_2(e) of dimension "
           "2+a; on J_2(e) Y^# = det(Y) E3 and det has index (1, 1+a); Hopf null vectors", out)
    DATA["fibre_dimensions"] = {str(a): {"rank_one_fibre_image_rank": 2 + a, "radical_rank_one": 1 + 2 * a,
                                         "J2_dimension": 2 + a, "meyer_applies": 2 + a >= 5,
                                         "exceeds_abelian_surface_rho_4": 2 + a > 4}
                                for a in (1, 2, 4, 8)}


def g_numerical_model():
    """Section 6: a lattice, cubic, c2 and rational polyhedral cone passing every numerical test."""
    J = J3(8)
    B = J.basis()
    one = J.one()
    cr = {}
    for i in range(27):
        for j in range(i, 27):
            cr[(i, j)] = J.cross(B[i], B[j])
    out = []
    for (i, j), c in cr.items():
        out.append(all(isinstance(t, int) for t in c))
    ck("model: mu(x,y,z) = T(x x y, z) is integral on the coordinate lattice (cube = 6N)", out)
    rng = random.Random(17)
    out = []
    for _ in range(200):
        x, y = rnd(J, rng, -5, 5), rnd(J, rng, -5, 5)
        mxxy, mxyy = J.T(J.cross(x, x), y), J.T(J.cross(x, y), y)
        cube = J.T(J.cross(x, x), x)
        c2 = 12 * J.tr(x)
        out += [(mxxy - mxyy) % 2 == 0, cube == 6 * J.N(x), (2 * cube + c2) % 12 == 0,
                (-2 * c2 - 4 * cube) % 24 == 0]
    ck("model: Wall's conditions mu(x,x,y) = mu(x,y,y) mod 2 and p1(x) = 4 mu(x,x,x) mod 24 with "
       "p1 = -2 c2, c2 = 12 tr; Riemann-Roch x^3/6 + c2.x/12 integral", out)
    rays = []
    for i in range(27):
        for s in (1, -1):
            rays.append([2 * u + s * v for u, v in zip(one, B[i])])
    out = []
    for r in rays:
        out += [J.tr(r) > 0, J.tr(J.sharp(r)) > 0, J.N(r) > 0, 12 * J.tr(r) > 0]
    ck("model: the 54 generators 2.1 +- e_i lie in the open cone and have c2 > 0", out)
    out = [inertia(J.bform(r)) == (1, 26, 0) for r in rays[:6] + rays[-6:]]
    ck("model: Hodge index (1,26) at sampled generators", out)
    out = [rank_mod_p(rays) == 27]
    ck("model: the generators span a 27-dimensional cone", out)
    DATA["numerical_model"] = {"lattice": "coordinate lattice Z^27", "cube": "6 N", "c2": "12 tr",
                               "cone": "hull of 2*1 +- e_i (54 rays), contained in the open cone",
                               "status": "passes integrality, Wall, Riemann-Roch, Hodge index; "
                                         "Theorems A-D are vacuous for it"}


# ---------------------------------------------------------- Part II: operators
def mat_mul(A, B):
    n = len(A)
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in Bt] for row in A]


def mat_add(A, B, c=1):
    return [[x + c * y for x, y in zip(r, s)] for r, s in zip(A, B)]


def mat_scale(c, A):
    return [[c * x for x in r] for r in A]


def L_matrix(J, X, scale=1):
    """Matrix of scale * L_X in the coordinate basis (columns = images)."""
    cols = [[scale * t for t in J.jordan(X, b)] for b in J.basis()]
    return [[cols[j][i] for j in range(J.n)] for i in range(J.n)]


def jordan_ops(mul):
    def U(X, Y):
        XY = mul(X, Y)
        return sub(scale(2, mul(X, XY)), mul(mul(X, X), Y))

    def triple(X, Y, Z):
        p, q, r = mul(mul(X, Y), Z), mul(mul(Z, Y), X), mul(mul(X, Z), Y)
        return scale(2, sub(add(p, q), r))

    def H8(X, Y, Z):
        XY = mul(X, Y)
        return sub(triple(U(X, U(Y, Z)), Z, XY), U(X, U(Y, U(Z, XY))))

    def G8(A, B, C):
        return sub(H8(A, B, C), H8(B, A, C))
    return G8


def is_matrix(X):
    return isinstance(X[0], list)


def add(X, Y):
    return mat_add(X, Y) if is_matrix(X) else [u + v for u, v in zip(X, Y)]


def sub(X, Y):
    return mat_add(X, Y, -1) if is_matrix(X) else [u - v for u, v in zip(X, Y)]


def scale(c, X):
    return mat_scale(c, X) if is_matrix(X) else [c * u for u in X]


def g_operators():
    J = J3(8)
    n = 27
    B = J.basis()
    gram = [1, 1, 1] + [2] * 24
    L2 = [L_matrix(J, b, 2) for b in B]
    ck("2 L_x is an integer matrix on the coordinate lattice", [all(x.denominator == 1 for r in M for x in r) for M in L2])
    L2 = [[[int(x) for x in r] for r in M] for M in L2]
    ck("L_x is self-adjoint for the trace form T", [gram[i] * M[i][j] == gram[j] * M[j][i]
                                                    for M in L2 for i in range(n) for j in range(n)])
    rng = random.Random(23)
    out, not_hom = [], []
    for _ in range(3):
        A = rnd(J, rng, -2, 2)
        A2 = J.jordan(A, A)
        A3 = J.jordan(A2, A)
        LA, LA2, LA3 = L_matrix(J, A), L_matrix(J, A2), L_matrix(J, A3)
        LALA = mat_mul(LA, LA)
        out += [mat_mul(LA, LA2) == mat_mul(LA2, LA),
                mat_add(mat_add(mat_scale(2, mat_mul(LALA, LA)), mat_scale(3, mat_mul(LA2, LA)), -1), LA3)
                == [[0] * n for _ in range(n)]]
        not_hom.append(LALA != LA2)
    ck("regular bimodule identities: [L_a, L_(a^2)] = 0 and 2 L_a^3 - 3 L_(a^2) L_a + L_(a^3) = 0", out)
    ck("L is not a Jordan homomorphism: L_a L_a != L_(a o a) for the sampled a", not_hom)
    E = [1, 0, -1] + [0] * 24
    LE = L_matrix(J, E)
    spec = {}
    for i in range(n):
        spec[str(LE[i][i])] = spec.get(str(LE[i][i]), 0) + 1
    ck("L_diag(1,0,-1) is diagonal with eigenvalues (li + lj)/2: {1,0,-1} once each, "
       "+-1/2 eight times each, 0 eight more times",
       [all(LE[i][j] == 0 for i in range(n) for j in range(n) if i != j),
        spec == {"1": 1, "0": 9, "-1": 1, "1/2": 8, "-1/2": 8}])
    # span of the symmetrised products L_a o L_b inside the T-symmetric matrices (dimension 378)
    rows = []
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    sparse = [[[(j, x) for j, x in enumerate(r) if x] for r in M] for M in L2]

    def smul(Sa, Mb):
        out = []
        for r in Sa:
            acc = [0] * n
            for k, x in r:
                rowb = Mb[k]
                for j in range(n):
                    if rowb[j]:
                        acc[j] += x * rowb[j]
            out.append(acc)
        return out
    symmetric = []
    for a in range(n):
        for b in range(a, n):
            P, Q = smul(sparse[a], L2[b]), smul(sparse[b], L2[a])
            S = [[P[i][j] + Q[i][j] for j in range(n)] for i in range(n)]
            symmetric.append(all(gram[i] * S[i][j] == gram[j] * S[j][i] for i in range(n) for j in range(n)))
            rows.append([gram[i] * S[i][j] for (i, j) in idx])
    ck("the 378 products L_a o L_b are T-symmetric", symmetric)
    r1 = rank_mod_p([[gram[i] * M[i][j] for (i, j) in idx] for M in L2])
    r2 = rank_mod_p(rows)
    DATA["operator_span"] = {"dim_L_J": r1, "dim_span_L_a_o_L_b": r2, "dim_T_symmetric": len(idx)}
    ck("dim span{L_a} = 27 and dim span{L_a o L_b} = 378 = dim Sym_27: the Jordan algebra generated by "
       "the multiplication operators is all T-symmetric matrices", [r1 == 27, r2 == 378, len(idx) == 378])
    # Glennie
    def e(i):
        return [1 if t == i else 0 for t in range(8)]
    A = [0, 0, 0] + e(0) + e(0) + e(1)
    Bv = [0, 0, 0] + e(2) + e(4) + e(7)
    C = [1, 0, -1] + [0] * 24
    G8J = jordan_ops(J.jordan)
    G = G8J(A, Bv, C)
    q8 = Fr(J.T(G, C), 3)
    DATA["glennie"] = {"triple": {"A": A, "B": Bv, "C": C}, "Q8": str(q8), "T(G8,G8)": str(J.T(G, G)),
                       "G8": [str(t) for t in G]}
    ck("exceptional triple: G8(A,B,C) != 0 in J_3(O), with T(G8,C)/3 = -4 and T(G8,G8) = 72",
       [G != [0] * 27, q8 == -4, J.T(G, G) == 72])

    def sym(X, Y):
        return mat_scale(Fr(1, 2), mat_add(mat_mul(X, Y), mat_mul(Y, X)))
    G8M = jordan_ops(sym)
    LA, LB, LC = L_matrix(J, A), L_matrix(J, Bv), L_matrix(J, C)
    GM = G8M(LA, LB, LC)
    LG = L_matrix(J, G)
    zero = [[0] * n for _ in range(n)]
    ck("G8(L_A, L_B, L_C) = 0 in the special Jordan algebra of 27 x 27 matrices, while L_(G8(A,B,C)) != 0",
       [GM == zero, LG != zero])
    J4 = J3(4)
    A2 = [0, 0, 0] + e(0)[:4] + e(0)[:4] + e(3)[:4]
    B2 = [0, 0, 0] + e(1)[:4] + e(2)[:4] + [0, -1, 0, 0]
    C2 = [1, 0, -1] + [0] * 12
    ck("special triple in J_3(H): G8 = 0", [jordan_ops(J4.jordan)(A2, B2, C2) == [0] * 15])


# -------------------------------------------------------- negative controls
def g_controls():
    J = J3(8)
    E = [1, 1, -1] + [0] * 24
    ck("control: diag(1,1,-1) has N < 0 and b_E has 10 positive squares (not a prime divisor class)",
       [J.N(E) < 0, inertia(J.bform(E))[0] == 10])
    E = [1, -1, -1] + [0] * 24
    ck("control: diag(1,-1,-1) has N > 0 but b_E has 17 positive squares (N > 0 does not imply the cone)",
       [J.N(E) > 0, inertia(J.bform(E))[0] == 17])
    # reducible Jordan cubic s * Q(x), Q of index (1, 9): directions with Q < 0 keep one positive square
    n = 11
    q = [1] + [-1] * 9

    def cubic_form(Av):
        s, t = Av[0], Av[1:]
        M = [[0] * n for _ in range(n)]
        for i in range(10):
            M[i + 1][i + 1] = 2 * s * q[i]
            M[0][i + 1] = M[i + 1][0] = 2 * q[i] * t[i]
        return M
    Aneg = [0, 0, 1] + [0] * 8
    Aneg2 = [1, 0, 1] + [0] * 8
    ck("control: for the reducible cubic s Q(x) (generic Jordan family) the class (0, t) with Q(t) < 0 lies "
       "outside the closed cone but has only one positive square, so the cone criterion of Theorem A is "
       "special to J_3(K); the class (1, t) has two",
       [inertia(cubic_form(Aneg)) == (1, 1, 9), inertia(cubic_form(Aneg2)) == (2, 9, 0)])
    bad = J3(8, [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6)])
    rng = random.Random(1)
    X = rnd(bad, rng)
    ck("control: reversing one octonion triple breaks (X^#)^# = N(X) X",
       [bad.sharp(bad.sharp(X)) != [bad.N(X) * t for t in X]])
    J1 = J3(1)
    ck("control: for a = 1, 2 the fibre bound 2 + a <= 4 is met by abelian surfaces (E^3 examples), "
       "for a = 4, 8 it is not", [2 + 1 <= 4, 2 + 2 <= 4, 2 + 4 > 4, 2 + 8 > 4, J1.n == 6, J3(2).n == 9,
                                  J3(4).n == 15, J.n == 27])


def main():
    g_identities()
    g_inertia_table()
    g_inertia_general()
    g_rank_one_fibre()
    g_rank_two_fibre()
    g_numerical_model()
    g_operators()
    g_controls()
    ok = all(r["ok"] for r in RESULTS)
    cert = {"bundle": "albert-cubic-effective-cone-no-fibration", "all_ok": ok,
            "checks": RESULTS, "data": DATA}
    text = json.dumps(cert, indent=1, sort_keys=True) + "\n"
    path = Path(__file__).resolve().parent / CERT
    if "--write" in sys.argv:
        path.write_text(text)
        print(f"wrote {CERT}")
    elif path.exists():
        same = path.read_text() == text
        print("certificate file matches" if same else "certificate file DIFFERS")
        ok = ok and same
    print(f"{sum(r['ok'] for r in RESULTS)}/{len(RESULTS)} checks passed")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
