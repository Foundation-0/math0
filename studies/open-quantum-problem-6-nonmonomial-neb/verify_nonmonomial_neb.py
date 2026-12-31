#!/usr/bin/env python3
"""Exact, zero-float verifier: a nice error basis in dimension 30 that is not monomial.

G = (F_2^2 : C_3) x (F_5^2 : C_3), |G| = 900 = 30^2, and
U_((u,i),(v,j)) = (W_u S^i) (x) (W_v M^j) (x) (X^i Z^j)  in U(2) (x) U(5) (x) U(3).

All arithmetic is in Z[x]/(x^60 - 1) with an explicit power-of-ten-free denominator D (entries are
numerator / D), and equality is decided modulo the cyclotomic polynomial Phi_60.  No floats, no
`assert`; every failed requirement raises RuntimeError, so `python3 -O` checks the same things.

Independent of the Lean development: the entries are rebuilt here from closed formulas.
"""
import hashlib
import json
from fractions import Fraction
from itertools import product

N = 60
# Phi_60 = x^16 + x^14 - x^10 - x^8 - x^6 + x^2 + 1
PHI = {16: 1, 14: 1, 10: -1, 8: -1, 6: -1, 2: 1, 0: 1}
DEG = 16


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def rejects(fn, msg):
    """fn must raise RuntimeError (used for the adversarial tests)."""
    try:
        fn()
    except RuntimeError:
        return True
    raise RuntimeError("ADVERSARIAL TEST NOT REJECTED: " + msg)


# ---------------------------------------------------------------- Q(zeta_60)
def reduce_poly(c):
    c = list(c) + [0] * max(0, DEG - len(c))
    for k in range(len(c) - 1, DEG - 1, -1):
        a = c[k]
        if a:
            for e, b in PHI.items():
                c[k - DEG + e] -= a * b
    return tuple(c[:DEG])


POW = []
for _k in range(N):
    _v = [0] * (_k + 1)
    _v[_k] = 1
    POW.append(reduce_poly(_v))
ZERO = (0,) * DEG
ONE = POW[0]


def zeta(k):
    return POW[k % N]


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def mul(a, b):
    r = [0] * (2 * DEG - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return reduce_poly(r)


def conj(a):
    r = ZERO
    for k, x in enumerate(a):
        if x:
            r = add(r, scale(x, POW[-k % N]))
    return r


def integer(n):
    return scale(n, ONE)


# ---------------------------------------------------------------- matrices as (sparse rows, denominator)
class Mat:
    """Exact square matrix num/den; num is a list of {column: element}, zero entries omitted."""

    __slots__ = ("n", "rows", "den")

    def __init__(self, n, rows, den):
        self.n, self.rows, self.den = n, rows, den

    @staticmethod
    def dense(entries, den=1):
        return Mat(len(entries), [{j: e for j, e in enumerate(r) if e != ZERO} for r in entries], den)

    @staticmethod
    def identity(n):
        return Mat(n, [{i: ONE} for i in range(n)], 1)


CACHE = {}


def cmul(a, b):
    k = (a, b)
    r = CACHE.get(k)
    if r is None:
        r = CACHE[k] = mul(a, b)
    return r


def mmul(A, B):
    rows = []
    for r in A.rows:
        out = {}
        for j, a in r.items():
            for k, b in B.rows[j].items():
                p = cmul(a, b)
                out[k] = add(out[k], p) if k in out else p
        rows.append({k: v for k, v in out.items() if v != ZERO})
    return Mat(A.n, rows, A.den * B.den)


def dagger(A):
    rows = [{} for _ in range(A.n)]
    for i, r in enumerate(A.rows):
        for j, a in r.items():
            rows[j][i] = conj(a)
    return Mat(A.n, rows, A.den)


def kron(A, B):
    rows = []
    for ra in A.rows:
        for rb in B.rows:
            rows.append({ja * B.n + jb: cmul(a, b) for ja, a in ra.items() for jb, b in rb.items()})
    return Mat(A.n * B.n, rows, A.den * B.den)


def smul(c, A):
    return Mat(A.n, [{j: cmul(c, a) for j, a in r.items()} for r in A.rows], A.den)


def equal(A, B):
    """A == B exactly (cross-multiplied denominators; Phi_60-reduced entries are canonical)."""
    if A.n != B.n:
        return False
    for ra, rb in zip(A.rows, B.rows):
        if ra.keys() != rb.keys():
            return False
        for j in ra:
            if scale(B.den, ra[j]) != scale(A.den, rb[j]):
                return False
    return True


def trace(A):
    t = ZERO
    for i, r in enumerate(A.rows):
        if i in r:
            t = add(t, r[i])
    return tuple(Fraction(x, A.den) for x in t)


def frac(n):
    return tuple(Fraction(n if k == 0 else 0) for k in range(DEG))


# ---------------------------------------------------------------- the two semidirect products
ROT = {2: (((1, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0))),
       5: (((1, 0), (0, 1)), ((4, 2), (2, 0)), ((0, 3), (3, 4)))}


def act(p, j, v):
    m = ROT[p][j]
    return ((m[0][0] * v[0] + m[0][1] * v[1]) % p, (m[1][0] * v[0] + m[1][1] * v[1]) % p)


def smulgrp(p, g, h):
    (u, i), (v, j) = g, h
    w = act(p, i, v)
    return (((u[0] + w[0]) % p, (u[1] + w[1]) % p), (i + j) % 3)


E2 = [((a, b), j) for a in range(2) for b in range(2) for j in range(3)]
E5 = [((a, b), j) for a in range(5) for b in range(5) for j in range(3)]
G = [(g, h) for g in E2 for h in E5]
IDX = {g: n for n, g in enumerate(G)}
ID = (((0, 0), 0), ((0, 0), 0))


def gmul(g, h):
    return (smulgrp(2, g[0], h[0]), smulgrp(5, g[1], h[1]))


GENS = [(((1, 0), 0), ((0, 0), 0)), (((0, 0), 1), ((0, 0), 0)),
        (((0, 0), 0), ((1, 0), 0)), (((0, 0), 0), ((0, 0), 1))]


# ---------------------------------------------------------------- the matrices
def weyl(p, u, step):
    """X^a Z^b : |y> -> zeta^(step*b*y) |y+a|."""
    return Mat.dense([[zeta(step * u[1] * y) if (x - y - u[0]) % p == 0 else ZERO for y in range(p)]
                      for x in range(p)])


I_ = zeta(15)
SQRT5 = add(ONE, scale(2, add(zeta(12), zeta(48))))
S1 = Mat.dense([[add(integer(-1), scale(-1, I_)), add(integer(-1), scale(-1, I_))],
                [add(integer(1), scale(-1, I_)), add(integer(-1), I_)]], 2)
M1 = Mat.dense([[mul(SQRT5, zeta(12 * (2 * x * y + y * y))) for y in range(5)] for x in range(5)], 5)
CL2 = [Mat.identity(2), S1, dagger(S1)]
CL5 = [Mat.identity(5), M1, dagger(M1)]
REP2 = {g: mmul(weyl(2, g[0], 30), CL2[g[1]]) for g in E2}
REP5 = {g: mmul(weyl(5, g[0], 12), CL5[g[1]]) for g in E5}
REP3 = {(i, j): weyl(3, (i, j), 20) for i in range(3) for j in range(3)}


def build_basis():
    return {g: kron(kron(REP2[g[0]], REP5[g[1]]), REP3[(g[0][1], g[1][1])]) for g in G}


# ---------------------------------------------------------------- generic exact checks
def check_group(elems, op, gens, one):
    """Closure, unit, inverses, and associativity by Light's test on a generating set.

    Returns the multiplication table on indices (tab[a][b] = index of elems[a] * elems[b])."""
    idx = {g: n for n, g in enumerate(elems)}
    require(len(idx) == len(elems), "duplicate group elements")
    tab = []
    for a in elems:
        row = [idx.get(op(a, b), -1) for b in elems]
        require(min(row) >= 0, "closure")
        tab.append(row)
    e, size = idx[one], range(len(elems))
    require(tab[e] == list(size) and all(tab[a][e] == a for a in size), "unit law")
    for a in size:
        require(len(set(tab[a])) == len(elems), "left cancellation")
        require(tab[tab[a].index(e)][a] == e, "inverses")
    reach, fr = {e}, [e]
    while fr:
        nf = []
        for x in fr:
            for s in gens:
                y = tab[x][idx[s]]
                if y not in reach:
                    reach.add(y)
                    nf.append(y)
        fr = nf
    require(len(reach) == len(elems), "generating set")
    for s in gens:                                      # (x s) y = x (s y) for all x, y
        rs = tab[idx[s]]
        for x in size:
            rx = tab[x]
            require(tab[rx[idx[s]]] == [rx[k] for k in rs], "associativity")
    return tab


def phase_between(P, Q):
    """The unique w with P = w Q (Q unitary), found from one entry, or None."""
    for i, r in enumerate(Q.rows):
        for j, b in r.items():
            a = P.rows[i].get(j, ZERO)
            # w = a * b^-1 * den ratio; search among 60th roots of unity, the only phases occurring
            for k in range(N):
                if scale(Q.den, a) == scale(P.den, cmul(zeta(k), b)):
                    return k if equal(P, smul(zeta(k), Q)) else None
            return None
    return None


def check_projective(elems, op, rep, left=None):
    """rep[g] rep[h] = zeta^k rep[g h]; returns the table of exponents k."""
    om = {}
    for g in (elems if left is None else left):
        for h in elems:
            k = phase_between(mmul(rep[g], rep[h]), rep[op(g, h)])
            require(k is not None, "projective multiplication")
            require(cmul(zeta(k), conj(zeta(k))) == ONE, "|omega| = 1")
            om[g, h] = k
    return om


def check_unitary(elems, rep):
    for g in elems:
        A, B = rep[g], dagger(rep[g])
        one = Mat.identity(A.n)
        require(equal(mmul(B, A), one) and equal(mmul(A, B), one), "unitarity")


# ---------------------------------------------------------------- monomiality decision for small examples
def subgroups_of_order(elems, op, one, d):
    """All subgroups of order d, by breadth-first adjunction of elements (small groups only)."""
    def gen(base, x):
        S = set(base) | {x}
        fr = list(S)
        while fr:
            nf = []
            for a in fr:
                for b in list(S):
                    for c in (op(a, b), op(b, a)):
                        if c not in S:
                            S.add(c)
                            nf.append(c)
                            if len(S) > d:
                                return None
            fr = nf
        return frozenset(S)
    seen, layer, found = {frozenset([one])}, [frozenset([one])], set()
    while layer:
        nxt = []
        for H in layer:
            if len(H) == d:
                found.add(H)
                continue
            for x in elems:
                if x not in H:
                    K = gen(H, x)
                    if K is not None and d % len(K) == 0 and K not in seen:
                        seen.add(K)
                        nxt.append(K)
        layer = nxt
    return found


def solve_character(H, op, om, one):
    """Search chi : H -> mu_60 with chi(a) chi(b) = omega(a,b) chi(ab), propagating from generators.

    Used only for the positive controls: a returned chi is verified on all of H x H, and nothing is
    concluded from an unsuccessful search."""
    H = sorted(H)
    gens, span = [], {one}
    for x in H:
        if x not in span:
            gens.append(x)
            fr = [one]
            span = {one}
            while fr:
                y = fr.pop()
                for s in gens:
                    z = op(y, s)
                    if z not in span:
                        span.add(z)
                        fr.append(z)
    for vals in product(range(N), repeat=len(gens)):
        chi, fr, ok = {one: 0}, [one], True
        while fr and ok:
            y = fr.pop()
            for s, v in zip(gens, vals):
                z = op(y, s)
                w = (chi[y] + v - om[y, s]) % N
                if z not in chi:
                    chi[z] = w
                    fr.append(z)
                elif chi[z] != w:
                    ok = False
                    break
        if ok and all((chi[a] + chi[b] - om[a, b] - chi[op(a, b)]) % N == 0 for a in H for b in H):
            return chi
    return None


def is_monomial_matrix(A):
    cols = [j for r in A.rows for j in r]
    return all(len(r) == 1 for r in A.rows) and sorted(cols) == list(range(A.n))


def monomialize(elems, op, rep, om, H, chi, one):
    """Build W with orthogonal equal-norm columns such that W^dagger rep W is monomial (exact)."""
    n = rep[one].n
    den = max(rep[h].den for h in H)
    for start in range(n):
        e = [ZERO] * n
        for h in H:
            f = den // rep[h].den
            for i, r in enumerate(rep[h].rows):
                if start in r:
                    e[i] = add(e[i], scale(f, cmul(zeta(-chi[h]), r[start])))
        if any(x != ZERO for x in e):
            break
    else:
        raise RuntimeError("no common eigenvector")
    reps, covered = [], set()
    for g in elems:
        if g not in covered:
            reps.append(g)
            covered |= {op(g, h) for h in H}
    dg = max(rep[g].den for g in reps)
    cols = []
    for g in reps:
        f = dg // rep[g].den
        v = []
        for r in rep[g].rows:
            t = ZERO
            for j, a in r.items():
                t = add(t, cmul(a, e[j]))
            v.append(scale(f, t))
        cols.append(v)
    W = Mat.dense([[cols[k][i] for k in range(n)] for i in range(n)])
    Wd = dagger(W)
    gram = mmul(Wd, W)
    c = gram.rows[0].get(0, ZERO)
    require(c != ZERO and equal(gram, smul(c, Mat.identity(n))), "W is a scaled unitary")
    for g in elems:
        require(is_monomial_matrix(mmul(mmul(Wd, rep[g]), W)), "conjugated matrix is monomial")


def decide_monomial(elems, op, rep, one):
    """Exact decision used for the control examples; returns (#subgroups of order d, monomial?)."""
    om = check_projective(elems, op, rep)
    subs = subgroups_of_order(elems, op, one, rep[one].n)
    for H in sorted(subs, key=sorted):
        chi = solve_character(H, op, om, one)
        if chi is not None:
            monomialize(elems, op, rep, om, H, chi, one)
            return len(subs), True
    return len(subs), False


# ---------------------------------------------------------------- the obstruction for G
def order_of(g, tab, e):
    n, x = 1, g
    while x != e:
        x, n = tab[x][g], n + 1
    return n


def obstruction(tab):
    """Exhaustive: G has no subgroup of order 30.

    By Cauchy a subgroup H of order 30 contains a, b, c of orders 2, 5, 3.  For every such triple a
    conjugate by c yields a subgroup of H of order 4 or 25, neither of which divides 30."""
    e = IDX[ID]
    by = {}
    for g in range(len(G)):
        by.setdefault(order_of(g, tab, e), []).append(g)
    hist = {k: len(v) for k, v in sorted(by.items())}
    cert = {"<a, a^c> has order 4": 0, "<b, b^c> has order 25": 0}
    for c in by[3]:
        ci = tab[c].index(e)
        for a in by[2]:
            ac = tab[tab[c][a]][ci]
            for b in by[5]:
                if ac != a:
                    four = {e, a, ac, tab[a][ac]}
                    require(len(four) == 4 and all(tab[x][y] in four for x in four for y in four),
                            "Klein four witness")
                    cert["<a, a^c> has order 4"] += 1
                else:
                    bc = tab[tab[c][b]][ci]
                    bp, bcp = [e], [e]
                    for _ in range(4):
                        bp.append(tab[bp[-1]][b])
                        bcp.append(tab[bcp[-1]][bc])
                    span = {tab[x][y] for x in bp for y in bcp}
                    require(len(span) == 25 and tab[b][bc] == tab[bc][b], "C5 x C5 witness")
                    cert["<b, b^c> has order 25"] += 1
    return hist, cert


def closure_scan(tab):
    """Second, certificate-free route: every closure <a,b,c> (orders 2,5,3) exceeds 30 elements."""
    e = IDX[ID]
    orders = {}
    for g in range(len(G)):
        orders.setdefault(order_of(g, tab, e), []).append(g)
    count = 0
    for a in orders[2]:
        for b in orders[5]:
            for c in orders[3]:
                S, fr = {e}, [e]
                while fr and len(S) <= 30:
                    nf = []
                    for x in fr:
                        rx = tab[x]
                        for s in (a, b, c):
                            y = rx[s]
                            if y not in S:
                                S.add(y)
                                nf.append(y)
                    fr = nf
                require(len(S) > 30, "closure larger than 30")
                count += 1
    return count


def main():
    out = {"problem": "Open Quantum Problem 6", "dimension": 30, "group": "(F2^2:C3)x(F5^2:C3)",
           "group_order": len(G)}
    # sanity of the coefficient field
    require(reduce_poly([0] * 60 + [1]) == ONE, "zeta^60 = 1")
    require(all(zeta(60 // q) != ONE for q in (2, 3, 5)), "zeta has order exactly 60")
    require(mul(SQRT5, SQRT5) == integer(5), "sqrt5^2 = 5")
    require(mul(I_, I_) == integer(-1), "i^2 = -1")

    # (a) group axioms
    require(len(G) == 900 == 30 ** 2, "|G| = d^2")
    T = check_group(G, gmul, GENS, ID)

    # (b) entries
    U = build_basis()
    canon = [[sorted((j, [str(Fraction(x, U[g].den)) for x in e]) for j, e in r.items())
              for r in U[g].rows] for g in G]
    out["matrices_sha256"] = hashlib.sha256(
        json.dumps(canon, separators=(",", ":")).encode()).hexdigest()
    out["entries_checked"] = 900 * 900

    # (c) unitarity of all 900 matrices; U_1 = I
    check_unitary(G, U)
    require(equal(U[ID], Mat.identity(30)), "U_1 = I")

    # (e) projective multiplication: all pairs in each tensor factor, hence (mixed-product rule) all
    #     810000 pairs; and independently generator x G directly on the 30 x 30 matrices.
    om2 = check_projective(E2, lambda g, h: smulgrp(2, g, h), REP2)
    om5 = check_projective(E5, lambda g, h: smulgrp(5, g, h), REP5)
    V3 = sorted(REP3)
    add3 = lambda g, h: ((g[0] + h[0]) % 3, (g[1] + h[1]) % 3)
    om3 = check_projective(V3, add3, REP3)

    def omega(g, h):
        return (om2[g[0], h[0]] + om5[g[1], h[1]]
                + om3[(g[0][1], g[1][1]), (h[0][1], h[1][1])]) % N

    direct = check_projective(G, gmul, U, left=GENS)
    require(all(direct[s, h] == omega(s, h) for s in GENS for h in G), "factor and direct cocycles")
    W = [[omega(g, h) for h in G] for g in G]
    for s in GENS:                                      # cocycle identity, all g, h
        rs, ws = T[IDX[s]], W[IDX[s]]
        for g in range(900):
            w, wsg, wg, tg = ws[g], W[rs[g]], W[g], T[g]
            require(all((w + x - y - ws[z]) % N == 0 for x, y, z in zip(wsg, wg, tg)),
                    "2-cocycle identity")
    out["cocycle_sha256"] = hashlib.sha256(
        b"".join(bytes(r) for r in W)).hexdigest()

    # (d) Hilbert-Schmidt orthogonality for all 810000 pairs through exact factor traces,
    #     and independently tr U_g = 30 delta_{g,1} directly on the 30 x 30 matrices.
    def traces(rep):
        dag = {g: dagger(A) for g, A in rep.items()}
        return {(g, h): trace(mmul(dag[g], rep[h])) for g in rep for h in rep}

    t2, t5, t3 = traces(REP2), traces(REP5), traces(REP3)
    zero = frac(0)
    nz2 = {k for k, t in t2.items() if t != zero}
    nz5 = {k for k, t in t5.items() if t != zero}
    nz3 = {k for k, t in t3.items() if t != zero}
    pairs = 0
    for g in G:
        kg = (g[0][1], g[1][1])
        for h in G:
            nonzero = ((g[0], h[0]) in nz2 and (g[1], h[1]) in nz5
                       and (kg, (h[0][1], h[1][1])) in nz3)
            require(nonzero == (g == h), "tr(U_g^* U_h) = 0 exactly for g != h")
            pairs += 1
        require((t2[g[0], g[0]], t5[g[1], g[1]], t3[kg, kg]) == (frac(2), frac(5), frac(3)),
                "tr(U_g^* U_g) = 2*5*3")
    for g in G:
        require(trace(U[g]) == (frac(30) if g == ID else zero), "tr U_g")
    out["orthogonality_pairs"] = pairs

    # (f) no subgroup of order 30
    hist, cert = obstruction(T)
    out["element_orders"] = {str(k): v for k, v in hist.items()}
    out["obstruction_certificates"] = cert
    out["closures_scanned"] = closure_scan(T)
    out["subgroups_of_order_30"] = 0
    out["is_monomial_basis"] = False
    out["is_shift_and_multiply_basis"] = False

    # (g) positive controls: the same machinery recognizes monomial nice error bases
    controls = {}
    for p, step in ((2, 30), (3, 20), (5, 12)):
        el = [(a, b) for a in range(p) for b in range(p)]
        rep = {u: weyl(p, u, step) for u in el}
        check_unitary(el, rep)
        ns, mono = decide_monomial(el, lambda g, h, p=p: ((g[0] + h[0]) % p, (g[1] + h[1]) % p),
                                   rep, (0, 0))
        require(mono, "Weyl-Heisenberg basis is monomial")
        controls["weyl_heisenberg_%d" % p] = {"subgroups_of_order_d": ns, "monomial": mono}

    # A_4 x C_3 (d = 6): the non-monomial 2-dimensional factor alone does not suffice
    el6 = [(g, k) for g in E2 for k in range(3)]
    rep6 = {(g, k): kron(REP2[g], REP3[(g[1], k)]) for g, k in el6}
    ns, mono = decide_monomial(
        el6, lambda x, y: (smulgrp(2, x[0], y[0]), (x[1] + y[1]) % 3), rep6, (((0, 0), 0), 0))
    require(mono, "A4 x C3 basis (d=6) is monomial")
    controls["A4xC3_dim6"] = {"subgroups_of_order_d": ns, "monomial": mono}

    # A_4 x A_4 with the twisted cocycle (d = 12): the natural smaller candidate is monomial, because
    # the diagonal A_4 has order 12 and trivial restricted cocycle.
    op12 = lambda x, y: (smulgrp(2, x[0], y[0]), smulgrp(2, x[1], y[1]))
    el12 = [(g, h) for g in E2 for h in E2]
    rep12 = {(g, h): kron(kron(REP2[g], REP2[h]), REP3[(g[1], h[1])]) for g, h in el12}
    check_unitary(el12, rep12)
    require(all((trace(rep12[x]) == zero) != (x == (((0, 0), 0), ((0, 0), 0))) for x in el12),
            "d = 12 traces")
    one12 = (((0, 0), 0), ((0, 0), 0))
    diag = [(g, g) for g in E2]
    om12 = check_projective(diag, op12, rep12)
    chi = solve_character(diag, op12, om12, one12)
    require(chi is not None, "d = 12: trivial cocycle on the diagonal A4")
    monomialize(el12, op12, rep12, om12, diag, chi, one12)
    controls["A4xA4_dim12"] = {"diagonal_A4_order": len(diag), "monomial": True}
    out["positive_controls"] = controls

    # negative controls: tampering must be rejected
    tam = 0

    def bad_entry():
        A = REP5[((1, 2), 1)]
        rows = [dict(r) for r in A.rows]
        rows[0][0] = scale(-1, rows[0][0])
        check_unitary([0], {0: Mat(5, rows, A.den)})
    tam += rejects(bad_entry, "flipped matrix entry")

    def bad_phase():
        rep = dict(REP2)
        rep[((1, 0), 1)] = REP2[((0, 1), 1)]
        check_projective(E2, lambda g, h: smulgrp(2, g, h), rep)
    tam += rejects(bad_phase, "swapped matrices")

    def bad_table():
        def op(g, h):
            r = smulgrp(2, g, h)
            return ((r[0][1], r[0][0]), r[1]) if g == ((1, 0), 1) else r
        check_group(E2, op, [((1, 0), 0), ((0, 0), 1)], ((0, 0), 0))
    tam += rejects(bad_table, "tampered group table")

    def bad_cocycle():
        w = dict(om2)
        w[((0, 1), 0), ((1, 0), 0)] = (w[((0, 1), 0), ((1, 0), 0)] + 1) % N
        for s in E2:
            for g in E2:
                for h in E2:
                    sg, gh = smulgrp(2, s, g), smulgrp(2, g, h)
                    require((w[s, g] + w[sg, h] - w[g, h] - w[s, gh]) % N == 0, "cocycle identity")
    tam += rejects(bad_cocycle, "tampered cocycle")

    def bad_monomial():
        require(is_monomial_matrix(U[(((0, 0), 1), ((0, 0), 1))]), "a Clifford tensor is not monomial")
    tam += rejects(bad_monomial, "non-monomial matrix accepted")
    out["tampering_rejected"] = int(tam)
    out["verdict"] = "PASS"
    text = json.dumps(out, sort_keys=True, indent=1)
    print(text)
    print("SHA256", hashlib.sha256(text.encode()).hexdigest())


if __name__ == "__main__":
    main()
