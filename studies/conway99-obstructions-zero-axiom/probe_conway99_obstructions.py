#!/usr/bin/env python3
"""Exact obstruction engine for Conway's 99-graph problem, srg(99, 14, 1, 2).

Pure int / fractions.Fraction arithmetic. No floats, no assert statements.
Every check goes through check(), which raises SystemExit on failure, so the
output is identical under -O and under -W error.

Sections
  A. Bose-Mesner algebra <I, A, J>, eigenprojections, Krein, absolute bound.
  B. Laplacian pseudoinverse, effective resistance, Foster, Kirchhoff index.
  C. Spectral moments and closed-form subgraph counts (triangles, C4, C5).
  D. Subconstituent Delta(v): exact spectrum, triangle split, H1/H2/K laws.
  E. Test beds: srg(9,4,1,2) (3x3 rook) and srg(243,22,1,2) (Berlekamp-
     van Lint-Seidel, ternary Golay coset graph); every Delta(v) law that is
     proved for the whole lambda=1, mu=2 family is checked there by brute force.
  F. Automorphism screens: primes p, and element orders 4, 6, 9, via exact
     rational character decomposition (Ramanujan sums) plus the
     84-bijection fixed-subgraph law f0 = 1 + 2 e^2.
"""
import hashlib
import sys
from fractions import Fraction as Fr

CHECKS = [0]
LOG = []


def check(cond, label):
    if not cond:
        sys.stdout.write("FAIL: " + label + "\n")
        raise SystemExit(1)
    CHECKS[0] += 1


def out(s):
    LOG.append(s)
    sys.stdout.write(s + "\n")


N, K, LAM, MU = 99, 14, 1, 2
R_EIG, S_EIG = 3, -4

# ---------------------------------------------------------------- A
# Element x I + y A + z J of the Bose-Mesner algebra as a triple.


def bm_mul(p, q):
    a1, b1, c1 = p
    a2, b2, c2 = q
    # A^2 = (K - MU) I + (LAM - MU) A + MU J ; AJ = JA = K J ; J^2 = N J
    i = a1 * a2 + b1 * b2 * (K - MU)
    a = a1 * b2 + b1 * a2 + b1 * b2 * (LAM - MU)
    j = (a1 * c2 + c1 * a2 + b1 * b2 * MU + b1 * c2 * K + c1 * b2 * K
         + c1 * c2 * N)
    return (i, a, j)


def bm_add(*ps):
    return tuple(sum(p[t] for p in ps) for t in range(3))


def bm_scale(s, p):
    return tuple(s * x for x in p)


def bm_tr(p):
    return p[0] * N + p[1] * 0 + p[2] * N


I_ = (Fr(1), Fr(0), Fr(0))
A_ = (Fr(0), Fr(1), Fr(0))
J_ = (Fr(0), Fr(0), Fr(1))

out("== A. Bose-Mesner algebra of srg(99,14,1,2) ==")
check(K * (K - LAM - 1) == (N - K - 1) * MU, "k(k-l-1)=(n-k-1)mu")
check(R_EIG * R_EIG + R_EIG - 12 == 0 and S_EIG * S_EIG + S_EIG - 12 == 0,
      "eigenvalues are roots of x^2 + x - 12")
# A^2 + A - 12 I = 2 J
lhs = bm_add(bm_mul(A_, A_), A_, bm_scale(-12, I_))
check(lhs == bm_scale(2, J_), "A^2 + A - 12 I = 2 J")
out("A^2 + A - 12I = 2J : ok")
E0 = bm_scale(Fr(1, N), J_)
E3 = bm_add(bm_scale(Fr(1, 7), bm_add(A_, bm_scale(4, I_))),
            bm_scale(Fr(-18, 693), J_))
Em4 = bm_add(bm_scale(Fr(1, 7), bm_add(bm_scale(3, I_), bm_scale(-1, A_))),
             bm_scale(Fr(11, 693), J_))
check(bm_scale(77, E3) == (44, 11, -2), "77 E_3 = 44 I + 11 A - 2 J")
check(bm_scale(693, Em4) == (297, -99, 11), "693 E_-4 = 297 I - 99 A + 11 J")
check(bm_scale(63, Em4) == (27, -9, 1), "63 E_-4 = 27 I - 9 A + J")
out("77 E_3   = 44 I + 11 A - 2 J")
out("63 E_-4  = 27 I -  9 A +   J   (693 E_-4 = 297 I - 99 A + 11 J)")
out("NOTE: the guessed form 77 E_-4 = 33 I - 11 A - 2 J is FALSE: "
    "77 E_-4 = 33 I - 11 A + (11/9) J")
check(bm_scale(77, Em4) == (33, -11, Fr(11, 9)), "77 E_-4 has J coeff 11/9")
for nm, E in (("E0", E0), ("E3", E3), ("E-4", Em4)):
    check(bm_mul(E, E) == E, nm + " idempotent")
check(bm_mul(E3, Em4) == (0, 0, 0) and bm_mul(E0, E3) == (0, 0, 0)
      and bm_mul(E0, Em4) == (0, 0, 0), "orthogonal idempotents")
check(bm_add(E0, E3, Em4) == I_, "E0 + E3 + E-4 = I")
check(bm_mul(A_, E3) == bm_scale(3, E3), "A E3 = 3 E3")
check(bm_mul(A_, Em4) == bm_scale(-4, Em4), "A E-4 = -4 E-4")
check(bm_add(bm_scale(14, E0), bm_scale(3, E3), bm_scale(-4, Em4)) == A_,
      "spectral decomposition of A")
mult3, mult4 = bm_tr(E3), bm_tr(Em4)
check(mult3 == 54 and mult4 == 44, "multiplicities 54, 44")
out("multiplicities: 14^1 3^%s (-4)^%s" % (mult3, mult4))

# Hadamard (entrywise) product in the basis I, A, B = J - I - A.


def to_iab(p):
    x, y, z = p
    return (x + z, y + z, z)


def from_iab(q):
    u, v, w = q
    return (u - w, v - w, w)


def had(p, q):
    a = to_iab(p)
    b = to_iab(q)
    return from_iab(tuple(a[t] * b[t] for t in range(3)))


idem = [E0, E3, Em4]
names = ["0", "3", "-4"]
krein_min = None
for i in range(3):
    for j in range(3):
        h = had(idem[i], idem[j])
        # h = (1/n) sum_k q_ij^k E_k ; coefficient via E_k h = c E_k
        for k in range(3):
            prod = bm_mul(idem[k], h)
            ek = idem[k]
            c = None
            for t in range(3):
                if ek[t] != 0:
                    c = Fr(prod[t], ek[t])
                    break
            check(bm_scale(c, ek) == prod, "Krein eigen-coefficient")
            q = c * N
            check(q >= 0, "Krein q_%s%s^%s >= 0" % (names[i], names[j],
                                                    names[k]))
            if krein_min is None or (i and j and k and q < krein_min[0]):
                krein_min = (q, names[i], names[j], names[k])
qs = {}
for i in (1, 2):
    for j in (1, 2):
        for k in (1, 2):
            h = had(idem[i], idem[j])
            prod = bm_mul(idem[k], h)
            ek = idem[k]
            qs[(i, j, k)] = Fr(prod[0], ek[0]) * N if ek[0] else None
out("Krein parameters q_ij^k (i,j,k in {3,-4}): " + ", ".join(
    "q_%s,%s^%s=%s" % (names[i], names[j], names[k], qs[(i, j, k)])
    for (i, j, k) in sorted(qs)))
check(all(v > 0 for v in qs.values()), "all nontrivial Krein parameters > 0")
out("Krein conditions: all strictly positive, no vanishing-Krein equation")
check(N <= mult3 * (mult3 + 3) // 2 and N <= mult4 * (mult4 + 3) // 2,
      "absolute bound")
out("absolute bound: 99 <= 1539 and 99 <= 1034 : ok")

# ---------------------------------------------------------------- B
out("== B. Laplacian pseudoinverse and effective resistance ==")
L_ = bm_add(bm_scale(K, I_), bm_scale(-1, A_))
Lp = bm_add(bm_scale(Fr(1, 11), E3), bm_scale(Fr(1, 18), Em4))
check(bm_scale(19602, Lp) == (1485, 99, -29), "19602 L+ = 1485I+99A-29J")
check(bm_mul(L_, Lp) == bm_add(I_, bm_scale(-1, E0)), "L L+ = I - J/99")
check(bm_mul(Lp, J_) == (0, 0, 0), "L+ J = 0")
diag = Lp[0] + Lp[2]
off_adj = Lp[1] + Lp[2]
off_non = Lp[2]
R_adj = 2 * diag - 2 * off_adj
R_non = 2 * diag - 2 * off_non
check(R_adj == Fr(14, 99) and R_non == Fr(5, 33), "R_adj, R_nonadj")
edges = N * K // 2
nonedges = N * (N - 1) // 2 - edges
check(edges * R_adj == N - 1, "Foster: 693 R_adj = 98")
kf = edges * R_adj + nonedges * R_non
check(kf == 728 and kf == N * (Fr(mult3, 11) + Fr(mult4, 18)),
      "Kirchhoff index 728 two ways")
out("19602 L+ = 1485 I + 99 A - 29 J")
out("R_adj = %s, R_nonadj = %s, Foster 693*R_adj = %s, Kf = %s"
    % (R_adj, R_non, edges * R_adj, kf))
# spanning trees: tau = (1/n) prod nonzero Laplacian eigenvalues
tau_num = 11 ** 54 * 18 ** 44
check(tau_num % N == 0, "tau integral")
tau = tau_num // N
out("spanning trees tau = 11^53 * 18^44 / 9 = 2^44 3^86 11^53 ; "
    "digits=%d" % len(str(tau)))
check(tau == 11 ** 53 * 2 ** 44 * 3 ** 86, "tau factorization")

# ---------------------------------------------------------------- C
out("== C. Spectral moments and subgraph counts ==")


def trpow(m):
    return K ** m + mult3 * R_EIG ** m + mult4 * S_EIG ** m


tr = [int(trpow(m)) for m in range(7)]
check(all(trpow(m) == tr[m] for m in range(7)), "integral moments")
check(tr[0] == 99 and tr[1] == 0 and tr[2] == 1386, "tr A^0..2")
out("tr A^m, m=0..6: " + str(tr))
tri = tr[3] // 6
check(tr[3] == 6 * 231 and tri == 231 == N * K * LAM // 6, "231 triangles")
c4 = (tr[4] - 2 * edges - 4 * N * (K * (K - 1) // 2)) // 8
check(8 * c4 == tr[4] - 2 * edges - 4 * N * (K * (K - 1) // 2), "C4 integral")
check(c4 == 2079 and 2 * c4 == nonedges * (MU * (MU - 1) // 2),
      "C4 = 2079 = nonedges*binom(2,2)/2")
t_v = K * LAM // 2
c5_10 = tr[5] - 30 * tri - 10 * N * t_v * (K - 2)
check(c5_10 % 10 == 0, "C5 integral")
c5 = c5_10 // 10
check(c5 == 41580, "C5 = 41580")
out("triangles=231  C4=2079  C5=%d  K4=0 (lambda=1 forbids K4)" % c5)

# ---------------------------------------------------------------- D
out("== D. Second subconstituent Delta(v) (84 vertices) ==")
m7 = K // 2
nd = N - 1 - K
check(nd == 84 == K * (K - 1) // 2 - m7, "|Delta| = 84 = C(14,2) - 7")
# NN^T = J - B + (k-3) I on Gamma(v) ; eigen 24^1, 10^(m-1), 12^m
nnT = {"1": m7 * 2 + (K - 3) - 1, "+": K - 3 - 1, "-": K - 3 + 1}
check(nnT == {"1": 24, "+": 10, "-": 12}, "spectrum NN^T")
# Delta spectrum: (k-2)^1, (-2)^(m-1), 0^m, 3^a, (-4)^b
a_ = b_ = None
for a in range(0, nd):
    b = nd - 1 - (m7 - 1) - m7 - a
    if b >= 0 and (K - 2) - 2 * (m7 - 1) + 3 * a - 4 * b == 0:
        a_, b_ = a, b
check((a_, b_) == (40, 30) and a_ == mult3 - K and b_ == mult4 - K,
      "Delta multiplicities 40 = f-k, 30 = g-k")
dspec = [(12, 1), (3, 40), (0, 7), (-2, 6), (-4, 30)]
dtr = [sum(c * e ** t for e, c in dspec) for t in range(5)]
check(dtr[1] == 0 and dtr[2] == nd * (K - 2), "Delta tr C, tr C^2")
check(dtr[3] == 6 * 140, "Delta triangles 140")
out("Spec Delta(v) = 12^1 3^40 0^7 (-2)^6 (-4)^30 ; tr C^m = " + str(dtr))
# triangle split of the 231 triangles relative to v
t_vGG = m7
t_GGD = 0
t_GDD = K * ((K - 2) // 2)
t_DDD = tri - t_vGG - t_GGD - t_GDD
check((t_vGG, t_GDD, t_DDD) == (7, 84, 140), "triangle split 7+0+84+140")
e_DD = nd * (K - 2) // 2
h1_edges = nd * 2 // 2
h2_edges = nd * (K - 4) // 2
check(e_DD == 504 and h1_edges == 84 == t_GDD and h2_edges == 420
      and h2_edges == 3 * t_DDD, "504 = 84 H1 + 420 H2, H2 = 140 edge-disjoint triangles")
# 2-path count from u inside Delta
paths = (K - 2) * (K - 3)
adjH2 = K - 4
share_non = 2 * (K - 3) - 2
disj_non = (nd - 1) - 2 * (K - 3) - adjH2
check(paths == 132 and adjH2 * 1 + share_non * 1 + disj_non * 2 == paths,
      "2-path identity 10*1 + 20*1 + 51*2 = 132")
# label law: neighbours of u={a,b} carrying label c
label_law = {"own": 1, "mate": 1, "other": 2}
check(2 * label_law["own"] + 2 * label_law["mate"]
      + (K - 4) * label_law["other"] == 2 * (K - 2), "label law sums to 24")
out("triangles: 7 (v,G,G) + 0 (G,G,D) + 84 (G,D,D) + 140 (D,D,D) = 231")
out("Delta edges 504 = 84 H1 (share a label; 2-regular, triangle-free)"
    " + 420 H2 (disjoint labels; 140 edge-disjoint triangles, 5K2 links)")
out("label law for u={a,b}: #nbrs with label a=1, b=1, a'=1, b'=1, "
    "each other label=2")
out("mate-crossing factor K: 7 perfect matchings pi_i between label-a and "
    "label-a' vertices (12 each), 84 edges, 2-regular multigraph")

# ---------------------------------------------------------------- E
out("== E. Brute-force test beds for the lambda=1, mu=2 family ==")


def srg_params(n, adj):
    deg = {len(adj[x]) for x in range(n)}
    lam = set()
    mu = set()
    for x in range(n):
        for y in range(x + 1, n):
            c = len(adj[x] & adj[y])
            (lam if y in adj[x] else mu).add(c)
    return deg, lam, mu


def rook3():
    vs = [(i, j) for i in range(3) for j in range(3)]
    adj = [set() for _ in vs]
    for x, p in enumerate(vs):
        for y, q in enumerate(vs):
            if x != y and (p[0] == q[0] or p[1] == q[1]):
                adj[x].add(y)
    return 9, adj


def polymul3(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] = (r[i + j] + x * y) % 3
    return r


def nullspace3(rows, ncols):
    m = [r[:] for r in rows]
    piv = []
    rr = 0
    for c in range(ncols):
        p = None
        for i in range(rr, len(m)):
            if m[i][c] % 3:
                p = i
                break
        if p is None:
            continue
        m[rr], m[p] = m[p], m[rr]
        inv = 1 if m[rr][c] == 1 else 2
        m[rr] = [(x * inv) % 3 for x in m[rr]]
        for i in range(len(m)):
            if i != rr and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % 3 for x, y in zip(m[i], m[rr])]
        piv.append(c)
        rr += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fcol in free:
        v = [0] * ncols
        v[fcol] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-m[i][fcol]) % 3
        basis.append(v)
    return basis


def golay_coset_graph():
    g = [2, 0, 1, 2, 1, 1]  # 2 + x^2 + 2x^3 + x^4 + x^5 (low degree first)
    # check g | x^11 - 1 over GF(3) by long division
    rem = [2] + [0] * 10 + [1]
    for d in range(len(rem) - 1, len(g) - 2, -1):
        c = rem[d]
        if c:
            for t in range(len(g)):
                rem[d - (len(g) - 1) + t] = (rem[d - (len(g) - 1) + t]
                                             - c * g[t]) % 3
    check(all(x == 0 for x in rem), "g(x) divides x^11 - 1 over GF(3)")
    G = []
    for s in range(6):
        row = [0] * 11
        for t, c in enumerate(g):
            row[s + t] = c
        G.append(row)
    H = nullspace3(G, 11)
    check(len(H) == 5, "dual has dimension 5")
    cols = [tuple(H[r][c] for r in range(5)) for c in range(11)]
    gens = set()
    for col in cols:
        gens.add(col)
        gens.add(tuple((-x) % 3 for x in col))
    check(len(gens) == 22 and (0,) * 5 not in gens, "22 distinct generators")

    def enc(v):
        return sum(x * 3 ** i for i, x in enumerate(v))

    vecs = [tuple((n // 3 ** i) % 3 for i in range(5)) for n in range(243)]
    adj = [set() for _ in range(243)]
    for x, v in enumerate(vecs):
        for gvec in gens:
            adj[x].add(enc(tuple((a + b) % 3 for a, b in zip(v, gvec))))
    return 243, adj


def delta_laws(n, adj, v, kk):
    """Brute-force every Delta(v) law; returns statistics."""
    G = sorted(adj[v])
    Gs = set(G)
    D = [u for u in range(n) if u != v and u not in Gs]
    check(len(D) == 1 + kk * kk // 2 - 1 - kk, "|Delta| = k^2/2 - k")
    mate = {}
    for a in G:
        nb = adj[a] & Gs
        check(len(nb) == 1, "Gamma(v) is a perfect matching")
        mate[a] = next(iter(nb))
    lab = {}
    for u in D:
        l2 = adj[u] & Gs
        check(len(l2) == 2, "u in Delta has 2 labels")
        a, b = sorted(l2)
        check(mate[a] != b, "labels non-adjacent")
        lab[u] = (a, b)
    check(len(set(lab.values())) == len(D), "label map injective")
    check(len(D) == kk * (kk - 1) // 2 - kk // 2, "label map onto non-edges")
    Ds = set(D)
    h1 = {}
    h2 = {}
    for u in D:
        nbD = adj[u] & Ds
        check(len(nbD) == kk - 2, "Delta is (k-2)-regular")
        s1 = {w for w in nbD if set(lab[w]) & set(lab[u])}
        s2 = nbD - s1
        check(len(s1) == 2 and len(s2) == kk - 4, "H1 deg 2, H2 deg k-4")
        a, b = lab[u]
        check(len({w for w in s1 if a in lab[w]}) == 1
              and len({w for w in s1 if b in lab[w]}) == 1, "one H1 per label")
        cnt = {c: 0 for c in G}
        for w in nbD:
            for c in lab[w]:
                cnt[c] += 1
        for c in G:
            want = 1 if c in (a, b, mate[a], mate[b]) else 2
            check(cnt[c] == want, "label law")
        h1[u] = s1
        h2[u] = s2
    # H1 triangle-free, H2 edges lie in triangles inside H2, H2 links = matchings
    for u in D:
        for w in h1[u]:
            check(not (h1[u] & h1[w]), "H1 triangle-free")
            check(len(adj[u] & adj[w]) == 1, "lambda")
            z = next(iter(adj[u] & adj[w]))
            check(z in Gs, "H1 edge's triangle apex is its shared label")
        for w in h2[u]:
            z = next(iter(adj[u] & adj[w]))
            check(z in h2[u] and z in h2[w], "H2 triangle inside H2")
    # H1 cycle lengths
    seen = set()
    cyc = []
    for u in D:
        if u in seen:
            continue
        L = 0
        prev, cur = None, u
        while True:
            seen.add(cur)
            L += 1
            nxt = [w for w in h1[cur] if w != prev]
            if prev is None:
                nxt = nxt[:1]
            prev, cur = cur, nxt[0]
            if cur == u:
                break
        cyc.append(L)
    # short H1 edges and K-digons
    short = 0
    for u in D:
        for w in h1[u]:
            shared = set(lab[u]) & set(lab[w])
            x = (set(lab[u]) - shared).pop()
            y = (set(lab[w]) - shared).pop()
            if mate[x] == y:
                short += 1
    short //= 2
    dig = 0
    for u in D:
        a, b = lab[u]
        tgt = tuple(sorted((mate[a], mate[b])))
        w = [x for x in D if lab[x] == tgt][0]
        if w in adj[u]:
            dig += 1
    return sorted(cyc), short, dig // 2, D, adj, Ds


def minpoly_and_traces(D, adj, Ds, eigs):
    idx = {u: i for i, u in enumerate(D)}
    nb = [[idx[w] for w in adj[u] & Ds] for u in D]
    nD = len(D)

    def mulC(vec):
        return [sum(vec[j] for j in nb[i]) for i in range(nD)]

    ok = True
    trs = [0] * 5
    for s in range(nD):
        e = [0] * nD
        e[s] = 1
        w = e
        for t in range(5):
            trs[t] += w[s]
            w = mulC(w)
        w = e
        for th in eigs:
            cw = mulC(w)
            w = [x - th * y for x, y in zip(cw, w)]
        if any(w):
            ok = False
    return ok, trs


def mults_from_traces(eigs, trs):
    # solve Vandermonde exactly
    n = len(eigs)
    M = [[Fr(e) ** t for e in eigs] + [Fr(trs[t])] for t in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [Fr(x, M[c][c]) for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[r][n] for r in range(n)]


n9, adj9 = rook3()
check(srg_params(n9, adj9) == ({4}, {1}, {2}), "rook 3x3 is srg(9,4,1,2)")
stats9 = [delta_laws(n9, adj9, v, 4)[:3] for v in range(n9)]
check(all(s == ([4], 4, 0) for s in stats9), "rook: H1 = C4, all 4 short")
out("srg(9,4,1,2): all Delta laws hold at all 9 vertices; H1 = C4")

n243, adj243 = golay_coset_graph()
check(srg_params(n243, adj243) == ({22}, {1}, {2}),
      "Golay coset graph is srg(243,22,1,2)")
out("srg(243,22,1,2) (ternary Golay coset graph) built and verified")
cyc_types = {}
for v in range(n243):
    cyc, short, dig, D, adjx, Ds = delta_laws(n243, adj243, v, 22)
    key = (tuple(cyc), short, dig)
    cyc_types[key] = cyc_types.get(key, 0) + 1
    if v == 0:
        ok, trs = minpoly_and_traces(D, adjx, Ds, [20, 4, 0, -2, -5])
        check(ok, "Delta(v) of 243-graph: C(C-20)(C-4)(C+2)(C+5) = 0")
        ms = mults_from_traces([20, 4, 0, -2, -5], trs)
        check(ms == [1, 110, 11, 10, 88], "Delta spectrum 20,4^110,0^11,"
              "(-2)^10,(-5)^88 (family formula)")
for key in sorted(cyc_types):
    cy = key[0]
    hist = {}
    for c in cy:
        hist[c] = hist.get(c, 0) + 1
    out("  243-graph H1 cycle lengths %s ; short H1 edges=%d ; K-digons=%d "
        "; at %d vertices" % (dict(sorted(hist.items())), key[1], key[2],
                              cyc_types[key]))
out("family laws (Gamma=mK2, label bijection, H1 2-regular triangle-free,"
    " H2 triangle decomposition, label law, Delta spectrum) verified at all"
    " 243 vertices")

# ---------------------------------------------------------------- F
out("== F. Automorphism screens ==")


def chi3(f0, f1):
    num = f1 + 4 * f0 - 18
    return num // 7 if num % 7 == 0 else None


def chim4(f0, f1):
    num = 3 * f0 - f1 + 11
    return num // 7 if num % 7 == 0 else None


check(chi3(99, 0) == 54 and chim4(99, 0) == 44, "identity characters")


def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]


def mobius(m):
    r, x, p = 1, m, 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            r = -r
        p += 1
    return -r if x > 1 else r


def ramanujan(q, t):
    from math import gcd
    g = gcd(q, t)
    return sum(mobius(q // d) * d for d in divisors(g))


def cyclic_ok(m, X):
    """X: gcd-class g (divisor of m) -> character value. True iff every
    multiplicity (1/m) sum_g X(g) c_{m/g}(t) is a non-negative integer."""
    for t in range(m):
        s = sum(X[g] * ramanujan(m // g, t) for g in divisors(m))
        if s % m != 0 or s < 0:
            return False
    return True


def fix_law_odd(p):
    """84-bijection: odd-order g fixing x fixes 1 + 2e^2 points where e =
    number of g-fixed edges of Gamma(x)=7K2, e = 7 mod p, and Fix(g) is
    srg(1+2e^2,2e,1,2) (or K1, K3)."""
    allowed = {0}
    for e in range(8):
        if (7 - e) % p:
            continue
        kk = 2 * e
        nn = 1 + 2 * e * e
        if e <= 1 or e == 7:
            allowed.add(nn)
            continue
        disc = 4 * kk - 7
        r = 0
        while r * r < disc:
            r += 1
        if r * r != disc:
            continue
        # multiplicity integrality
        num = (nn - 1) * r - (2 * kk + (nn - 1) * (LAM - MU))
        if num % (2 * r) == 0 and num >= 0:
            allowed.add(nn)
    return allowed


def fix_law_inv():
    """involution fixing x: e1 edges fixed pointwise, e2 edges flipped,
    e3 pairs of swapped edges; f0 = 1 + 2 e1^2 + 2 e3, f1 >= 2 e2."""
    res = {}
    for e1 in range(8):
        for e3 in range(4):
            e2 = 7 - e1 - 2 * e3
            if e2 < 0:
                continue
            f0 = 1 + 2 * e1 * e1 + 2 * e3
            res[f0] = min(res.get(f0, 99), 2 * e2)
    return res


def prime_survivors(p):
    surv = []
    if p == 2:
        law = fix_law_inv()
    else:
        law = fix_law_odd(p)
    for f0 in range(99):
        if (N - f0) % p:
            continue
        if p == 2:
            if f0 not in law:
                continue
        elif f0 not in law:
            continue
        for f1 in range(0, 100 - f0):
            if f1 % p:
                continue
            if p == 2 and f1 < law[f0]:
                continue
            c3, c4 = chi3(f0, f1), chim4(f0, f1)
            if c3 is None or c4 is None:
                continue
            if not cyclic_ok(p, {1: c3, p: 54}):
                continue
            if not cyclic_ok(p, {1: c4, p: 44}):
                continue
            if not cyclic_ok(p, {1: f0, p: 99}):
                continue
            surv.append((f0, f1))
    return surv


def char_only_survivors(p):
    s = []
    for f0 in range(99):
        for f1 in range(0, 100 - f0):
            if f1 % p:
                continue
            c3, c4 = chi3(f0, f1), chim4(f0, f1)
            if c3 is None or c4 is None:
                continue
            if (cyclic_ok(p, {1: c3, p: 54}) and cyclic_ok(p, {1: c4, p: 44})
                    and cyclic_ok(p, {1: f0, p: 99})):
                s.append((f0, f1))
    return s


primes = [p for p in range(2, 100) if all(p % q for q in range(2, p))]
PS = {}
for p in primes:
    PS[p] = prime_survivors(p)
    co = char_only_survivors(p)
    if p <= 11 or PS[p]:
        out("p=%d: character-only survivors %d ; + 84-bijection fix law: %s"
            % (p, len(co), PS[p] if len(PS[p]) <= 12 else
               "%d pairs" % len(PS[p])))
check(all(not PS[p] for p in primes if p >= 13), "no prime p >= 13")
check(PS[11] == [(0, 11)] and PS[7] == [(1, 0), (1, 49)]
      and PS[5] == [(9, 10), (9, 45), (9, 80)], "exact p=5,7,11 tables")
check(PS[3] and PS[2] and PS[5] and PS[7] and PS[11],
      "p in {2,3,5,7,11} survive this screen")
out("p >= 13: excluded (f0 = 99 mod p forces a fixed point, then the "
    "fix law forces e = 7, g = 1)")
out("p = 5, 7, 11: SURVIVE this screen (literature needs further "
    "arguments); fix law gives f0=9 (p=5, Fix = srg(9,4,1,2)), f0=1 (p=7)")


def composite_screen(m, sub):
    """sub: dict prime-power-quotient class -> list of allowed (f0,f1) for
    the proper powers. Enumerate (f0,f1) of g of order m."""
    res = []
    for combo in sub:
        X3 = {m: 54}
        X4 = {m: 44}
        XP = {m: 99}
        for g_, (f0g, f1g) in combo.items():
            X3[g_] = chi3(f0g, f1g)
            X4[g_] = chim4(f0g, f1g)
            XP[g_] = f0g
        lim = min(f0g for (f0g, _) in combo.values())
        for f0 in range(lim + 1):
            for f1 in range(0, 100 - f0):
                c3, c4 = chi3(f0, f1), chim4(f0, f1)
                if c3 is None or c4 is None:
                    continue
                X3[1], X4[1], XP[1] = c3, c4, f0
                if (cyclic_ok(m, X3) and cyclic_ok(m, X4)
                        and cyclic_ok(m, XP)):
                    res.append((f0, f1, tuple(sorted(combo.items()))))
    return res


S4 = composite_screen(4, [{2: s} for s in PS[2]])
S9 = composite_screen(9, [{3: s} for s in PS[3]])
S6 = composite_screen(6, [{2: s3, 3: s2} for s3 in PS[3] for s2 in PS[2]])
for m, S in ((4, S4), (6, S6), (9, S9)):
    f0s = sorted({x[0] for x in S})
    out("order %d: %d surviving (f0,f1,powers) configurations; f0 in %s"
        % (m, len(S), f0s))
check(S4 and S6 and S9, "orders 4, 6, 9 not excluded by this screen")
out("orders 4, 6, 9: NOT excluded by exact character + fix-law screen")
o9 = sorted({x[0] for x in S9})
check(o9 == [0], "order 9 elements are fixed-point-free")

digest = hashlib.sha256("\n".join(LOG).encode()).hexdigest()
out("checks passed: %d" % CHECKS[0])
sys.stdout.write("log-sha256: " + digest + "\n")
