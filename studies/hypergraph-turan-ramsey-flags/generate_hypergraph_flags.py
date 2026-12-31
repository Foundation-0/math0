#!/usr/bin/env python3
"""Numerical search and rounding of flag-algebra certificates (CPU only).

Run with a Python that has numpy, scipy and cvxpy:  CUDA_VISIBLE_DEVICES="" python3 -I -B generate_hypergraph_flags.py [ids...]

This script is NOT trusted: it only proposes rational Gram matrices.  The
standalone checker verify_hypergraph_flags.py recomputes everything.  For
convenience the combinatorial indexing (models, flags, products) is taken
from the checker module so that block/flag orderings agree.
"""
import hashlib
import importlib.util
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
import numpy as np
import scipy.sparse as sps
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("vhf", os.path.join(HERE, "verify_hypergraph_flags.py"))
V = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(V)

CERT_DIR = os.path.join(HERE, "certificates")


def colex(edges):
    return [list(e) for e in sorted((tuple(sorted(e)) for e in edges), key=lambda s: tuple(reversed(s)))]


def G(v, edges):
    return {"vertices": v, "edges": colex(edges)}


# ---------------------------------------------------------------------------
# Problem specifications
# ---------------------------------------------------------------------------

K3 = (3, [(0, 1), (0, 2), (1, 2)])
K4G = (4, [(a, b) for a, b in itertools.combinations(range(4), 2)])
EMPTY3 = (3, [])
EMPTY4 = (4, [])
C5G = (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])
EDGE2 = (2, [(0, 1)])
EDGE3 = (3, [(0, 1, 2)])
K4_3 = (4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)])
K4M = (4, [(0, 1, 2), (0, 1, 3), (0, 2, 3)])
C5_3 = (5, [(0, 1, 2), (1, 2, 3), (2, 3, 4), (0, 3, 4), (0, 1, 4)])
C5M = (5, [(0, 1, 2), (1, 2, 3), (2, 3, 4), (0, 3, 4)])
F5 = (5, [(0, 1, 2), (0, 1, 3), (2, 3, 4)])
F32 = (5, [(0, 1, 2), (0, 3, 4), (1, 3, 4), (2, 3, 4)])

# 2-(6,3,2) design: {inf,i,i+1} and {i,i+1,i+3} on Z_5 + {inf=5}
H6 = sorted([tuple(sorted((5, i, (i + 1) % 5))) for i in range(5)] +
            [tuple(sorted((i, (i + 1) % 5, (i + 3) % 5))) for i in range(5)])

F = Fraction


def pattern(parts, weights, edges, recursive=(), description=""):
    return {"parts": parts, "weights": [F(w) for w in weights],
            "pattern_edges": sorted(tuple(sorted(e)) for e in edges),
            "recursive_parts": sorted(recursive), "description": description}


def best_rational_weight(target, maxden):
    return F(target).limit_denominator(maxden)


# C5 construction: A (weight x) with edges AAB, recursion inside B.
_x_c5 = F((3 - math.sqrt(3)) / 2).limit_denominator(10 ** 6)

SPECS = {}


def spec(**kw):
    SPECS[kw["id"]] = kw


spec(id="G01_mantel_n4", title="Mantel: edge density of triangle-free graphs <= 1/2",
     r=2, forbidden=[K3], n=4, sense="max", objective=[(EDGE2, 1)], sharp=F(1, 2),
     construction=pattern(2, [F(1, 2)] * 2, [(0, 1)], description="balanced complete bipartite graph (blow-up of K2)"),
     novelty="N0", notes='Mantel 1907. Sharp classical control.')
spec(id="G02_turan_K4_n5", title="Turan: edge density of K4-free graphs <= 2/3",
     r=2, forbidden=[K4G], n=5, sense="max", objective=[(EDGE2, 1)], sharp=F(2, 3),
     construction=pattern(3, [F(1, 3)] * 3, [(0, 1), (0, 2), (1, 2)], description="balanced complete tripartite graph (blow-up of K3)"),
     novelty="N0", notes='Turan 1941. Sharp classical control.')
spec(id="G03_goodman_n3", title="Goodman: monochromatic triangle density of 2-colourings >= 1/4",
     r=2, forbidden=[], n=3, sense="min", objective=[(K3, 1), (EMPTY3, 1)], sharp=F(1, 4),
     construction=pattern(2, [F(1, 2)] * 2, [(0, 0), (1, 1)], description="two equal red cliques joined by blue (graph = 2 disjoint cliques)"),
     novelty="N0", notes='Goodman 1959 (c(K3)=1/4). Red = edge, blue = non-edge. Sharp; every 3-vertex model is tight.')
spec(id="G04_C5_in_triangle_free_n5", title="Max density of C5 in triangle-free graphs = 24/625",
     r=2, forbidden=[K3], n=5, sense="max", objective=[(C5G, 1)], sharp=F(24, 625),
     construction=pattern(5, [F(1, 5)] * 5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], description="balanced blow-up of C5"),
     novelty="N0", notes='Grzesik 2012 and Hatami-Hladky-Kral-Norine-Razborov 2013 (5-vertex flag proofs). In triangle-free hosts every 5-vertex C5 is induced.')
spec(id="H01_F5_n6", title="Generalized triangle F5={123,124,345}: pi(F5) = 2/9",
     r=3, forbidden=[F5], n=6, sense="max", objective=[(EDGE3, 1)], sharp=F(2, 9),
     construction=pattern(3, [F(1, 3)] * 3, [(0, 1, 2)], description="balanced complete 3-partite 3-graph"),
     novelty="N0", notes='Theorem of Frankl-Furedi 1983 (Bollobas 1974 for the cancellative family). Sharp; no earlier n=6 flag-algebra certificate was located.')
spec(id="H02_K4_n5", title="Turan K4^(3): exact n=5 flag bound",
     r=3, forbidden=[K4_3], n=5, sense="max", objective=[(EDGE3, 1)], sharp=None,
     construction=pattern(3, [F(1, 3)] * 3, [(0, 1, 2), (0, 0, 1), (1, 1, 2), (0, 2, 2)], description="Turan's construction: parts V0,V1,V2; triples meeting all parts or two vertices in V_i and one in V_{i+1}"),
     novelty="N0", notes="Weak n=5 control for Turan's 5/9 conjecture.")
spec(id="H03_K4_n6", title="Turan K4^(3): exact n=6 flag bound",
     r=3, forbidden=[K4_3], n=6, sense="max", objective=[(EDGE3, 1)], sharp=None,
     construction=pattern(3, [F(1, 3)] * 3, [(0, 1, 2), (0, 0, 1), (1, 1, 2), (0, 2, 2)], description="Turan's construction"),
     novelty="N0", notes='Reproduces Razborov 2010 (0.561666, n=6, floating point). Exact versions exist (Baber-Talbot 2011; Falgas-Ravry-Vaughan 2013). Jeong-Park-Im-Lee-Yang 2026 prove <0.557789 (n=7, Lean).')
spec(id="H04_K4minus_n5", title="K4^(3)-: exact n=5 flag bound",
     r=3, forbidden=[K4M], n=5, sense="max", objective=[(EDGE3, 1)], sharp=None,
     construction=pattern(6, [F(1, 6)] * 6, H6, recursive=range(6), description="Frankl-Furedi iterated blow-up of the 2-(6,3,2) design (10 edges on 6 vertices)"),
     novelty="N0", notes='Weak n=5 control (about 1/3, the de Caen level).')
spec(id="H05_K4minus_n6", title="K4^(3)-: exact n=6 flag bound",
     r=3, forbidden=[K4M], n=6, sense="max", objective=[(EDGE3, 1)], sharp=None,
     construction=pattern(6, [F(1, 6)] * 6, H6, recursive=range(6), description="Frankl-Furedi iterated blow-up of the 2-(6,3,2) design"),
     novelty="N0", notes='Reproduces Razborov 2010 (0.2978, n=6, floating point). Stronger exact bounds: Baber-Talbot 0.2871 (n=7), Falgas-Ravry-Vaughan 0.286889. Lidicky-Volec 2026 report 0.286504 at n=8 and describe interval verification.')
spec(id="H06_C5tight_n6", title="Tight 5-cycle C5^(3): exact n=6 flag bound",
     r=3, forbidden=[C5_3], n=6, sense="max", objective=[(EDGE3, 1)], sharp=None,
     construction=pattern(2, [_x_c5, 1 - _x_c5], [(0, 0, 1)], recursive=[1], description="Mubayi-Rodl type: parts A,B; all AAB triples; iterate inside B; rational |A| close to (3-sqrt3)/2"),
     novelty="N0", notes='Recovers the Razborov 2010 value at four decimal places. Slightly weaker than Falgas-Ravry-Vaughan (0.468287). The reported plain n=6 SDP value is 0.46828664. pi(C5)=2sqrt3-3 is now proved exactly (Graham 2026; Dvorak-Lidicky-Pfender-Volec 2026). Lower side: rational weight near (3-sqrt3)/2.')
spec(id="H07_C5minus_n6", title="Tight 5-cycle minus an edge C5^(3)-: exact n=6 flag bound",
     r=3, forbidden=[C5M], n=6, sense="max", objective=[(EDGE3, 1)], sharp=None,
     construction=pattern(3, [F(1, 3)] * 3, [(0, 1, 2)], recursive=range(3), description="iterated blow-up of a single edge"),
     novelty="N0", notes='pi(C5-)=1/4 was proved by Lidicky-Mattes-Pfender 2024 and Bodnar-Leon-Liu-Pikhurko 2024 with larger flags. Plain n=6 is not sharp.')
spec(id="H08_K4minus_F32_n6", title="K4^- and F_{3,2} free 3-graphs, upper bound at order six",
     r=3, forbidden=[K4M, F32], n=6, sense="max", objective=[(EDGE3, 1)], sharp=F(5, 18),
     construction=pattern(6, [F(1, 6)] * 6, H6, description="balanced blow-up of the 2-(6,3,2) design"),
     novelty="N0", notes='Falgas-Ravry-Vaughan 2013 prove pi(K4-,F32)=5/18 in the literature. This order-six certificate proves only the upper bound 1481481497/5000000000.')
def _thomason_core():
    """Thomason 1997 core M4 x K4 x G18, G18 = (K3 x K3) o K2 (x = XOR product,
    o = composition, copy of K2 at every vertex), as in Even-Zohar--Linial."""
    def K(n):
        return [[int(i != j) for j in range(n)] for i in range(n)]
    M4 = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]

    def xor(A, B):
        nb = len(B)
        return [[A[i // nb][j // nb] ^ B[i % nb][j % nb] for j in range(len(A) * nb)] for i in range(len(A) * nb)]

    def comp(Gm, H):
        nh = len(H)
        return [[int(Gm[i // nh][j // nh] or (i // nh == j // nh and H[i % nh][j % nh])) for j in range(len(Gm) * nh)]
                for i in range(len(Gm) * nh)]
    G18 = comp(xor(K(3), K(3)), K(2))
    core = xor(xor(K(4), M4), G18)
    edges = [(i, j) for i in range(len(core)) for j in range(i + 1, len(core)) if core[i][j]]
    return len(core), edges


_TN, _TE = _thomason_core()
THOMASON = pattern(_TN, [F(1, _TN)] * _TN, _TE,
                   description="Thomason 1997 core M4 (x) K4 (x) G18, G18=(K3 (x) K3) o K2, XOR products, balanced blow-up with independent (blue) parts; red = edge")

spec(id="I01_induced_K4minus_n6", title="Inducibility of K4^(3)- (exactly 3 edges on 4 vertices) in 3-graphs: exact n=6 upper bound",
     r=3, forbidden=[], n=6, sense="max", objective=[(K4M, 1)], sharp=None,
     construction=pattern(3, [F(1, 3)] * 3, [(0, 1, 2), (0, 0, 1), (1, 1, 2), (0, 2, 2)], description="Turan's construction (induced K4^- density 16/27)"),
     novelty="N0", notes="Matches the Falgas-Ravry-Vaughan 2012 bound pi_{K4-}(empty) < 0.651912. The authors suggest a value near 0.65; the lower bound 16/27 comes from Turan's construction.")
spec(id="I02_induced_K4minus_in_K4free_n6", title="Max induced K4^(3)- density in K4^(3)-free 3-graphs = 16/27",
     r=3, forbidden=[K4_3], n=6, sense="max", objective=[(K4M, 1)], sharp=F(16, 27),
     construction=pattern(3, [F(1, 3)] * 3, [(0, 1, 2), (0, 0, 1), (1, 1, 2), (0, 2, 2)], description="Turan's construction"),
     novelty="N0", notes='Falgas-Ravry-Vaughan 2012 theorem pi_{K4-}(K4) = 16/27. Sharp at n=6.')

spec(id="G05_ramsey_K4_n6", title="Ramsey multiplicity of K4: exact n=6 lower bound",
     r=2, forbidden=[], n=6, sense="min", objective=[(K4G, 1), (EMPTY4, 1)], sharp=None,
     construction=THOMASON, novelty="N0", notes='Lower bound weaker than Niess (>0.0287, exact) and Grzesik-Lee-Lidicky-Volec (1/33.77, 9-vertex flags). Upper side: Thomason 1997 core, 3769/124416; Parczyk-Pokutta-Spiegel-Szabo give <0.030145 and report a stronger McKay construction in their end note. Red = edge, blue = non-edge.')
spec(id="G06_ramsey_K4_n7", title="Ramsey multiplicity of K4: exact n=7 lower bound",
     r=2, forbidden=[], n=7, sense="min", objective=[(K4G, 1), (EMPTY4, 1)], sharp=None,
     construction=THOMASON, novelty="N0", notes='Exceeds Sperfeld (1/35) and Niess (0.028767) but is below Vaughan/Flagmatic (0.0294343) and Grzesik-Lee-Lidicky-Volec (1/33.77 ~ 0.0296, 9-vertex flags). Upper side: Thomason 1997 core, 3769/124416.')


# ---------------------------------------------------------------------------
# Skeleton, SDP, rounding
# ---------------------------------------------------------------------------

def construction_json(c, claimed):
    return {"kind": "weighted-pattern-blowup", "parts": c["parts"],
            "weights": [V.rat_str(w) for w in c["weights"]],
            "pattern_edges": [list(e) for e in c["pattern_edges"]],
            "recursive_parts": list(c["recursive_parts"]),
            "claimed_density": V.rat_str(claimed), "description": c["description"]}


def skeleton(s, blocks_override=None):
    r, n = s["r"], s["n"]
    th = V.Theory(r, [(v, tuple(tuple(sorted(e)) for e in es)) for v, es in s["forbidden"]])
    blocks = []
    ks = s.get("ks") or list(range(n % 2, n - 1, 2))
    for k in ks:
        m = (n + k) // 2
        for tau in sorted(th.models(k)):
            if not th.admissible(k, tau):
                continue
            table = V.flag_table(th, k, tau, m)
            flags = sorted(set(c for c in table.values() if c is not None))
            sp_m = V.space(r, m)
            blocks.append({"type": G(k, V.space(r, k).edges(tau)), "flag_vertices": m,
                           "flags": [colex(sp_m.edges(f)) for f in flags],
                           "Q": {"denominator": 1, "upper": [[0] * (len(flags) - i) for i in range(len(flags))]}})
    c = s["construction"]
    cons = construction_json(c, 0) if c else None
    cert = {"schema": V.SCHEMA, "id": s["id"], "title": s["title"], "uniformity": r,
            "forbidden": [G(v, es) for v, es in s["forbidden"]], "n": n, "sense": s["sense"],
            "objective": [{"graph": G(v, es), "weight": V.rat_str(F(w))} for (v, es), w in s["objective"]],
            "bound": "0", "blocks": blocks, "claims": {}, "construction": cons,
            "novelty": s["novelty"], "notes": s["notes"]}
    return cert


def solve_sdp(prob, sense, verbose=False):
    nm = len(prob["models"])
    objv = np.array([float(x) for x in prob["objv"]])
    Qs = []
    expr = 0
    mats = []
    for b in prob["blocks"]:
        s = b["size"]
        Q = cp.Variable((s, s), PSD=True)
        rows, cols, vals = [], [], []
        for g, cnt in enumerate(b["products"]):
            for (i, j), c in cnt.items():
                rows.append(g)
                cols.append(i * s + j)
                vals.append(c / b["N"])
        M = sps.csr_matrix((vals, (rows, cols)), shape=(nm, s * s))
        mats.append(M)
        expr = expr + M @ cp.reshape(Q, (s * s,), order="C")
        Qs.append(Q)
    t = cp.Variable()
    if sense == "max":
        pr = cp.Problem(cp.Minimize(t), [objv + expr <= t])
    else:
        pr = cp.Problem(cp.Maximize(t), [objv - expr >= t])
    t0 = time.time()
    pr.solve(solver=cp.CLARABEL, verbose=verbose, max_iter=400,
             tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
    print("   SDP status %s value %.10f (%.1fs)" % (pr.status, pr.value, time.time() - t0), flush=True)
    Qv = [0.5 * (Q.value + Q.value.T) for Q in Qs]
    sos = sum(M @ q.reshape(-1) for M, q in zip(mats, Qv))
    return pr.value, Qv, objv, sos


def int_gram(Qfrac):
    """Rational matrix -> (denominator, integer upper rows) in lowest terms."""
    den = 1
    for row in Qfrac:
        for x in row:
            den = den * x.denominator // math.gcd(den, x.denominator)
    mat = [[int(x * den) for x in row] for row in Qfrac]
    g = den
    for row in mat:
        for x in row:
            g = math.gcd(g, x)
    den //= g
    mat = [[x // g for x in row] for row in mat]
    s = len(mat)
    return {"denominator": den, "upper": [mat[i][i:] for i in range(s)]}


def round_plain(Qv, D=10 ** 10, eps=1e-9):
    out = []
    for q in Qv:
        s = q.shape[0]
        w, U = np.linalg.eigh(q)
        w = np.clip(w, 0, None)
        qp = (U * w) @ U.T + eps * np.eye(s)
        qi = np.rint(qp * D).astype(np.int64)
        qi = (qi + qi.T) // 2 if False else np.triu(qi) + np.triu(qi, 1).T
        mn = np.linalg.eigvalsh(qi.astype(float) / D).min()
        if mn <= 0:
            raise RuntimeError("rounded block not PD (%g)" % mn)
        out.append([[F(int(qi[i, j]), D) for j in range(s)] for i in range(s)])
    return out


def exact_values(prob, Qfrac):
    """Exact objective+-sos for each model given rational Gram matrices."""
    vals = []
    for gi in range(len(prob["models"])):
        sos = F(0)
        for Q, b in zip(Qfrac, prob["blocks"]):
            acc = F(0)
            for (i, j), c in b["products"][gi].items():
                acc += Q[i][j] * c
            sos += acc / b["N"]
        vals.append(prob["objv"][gi] + sos if prob["sense"] == "max" else prob["objv"][gi] - sos)
    return vals


def outward(x, sense, digits=10):
    scale = 10 ** digits
    if sense == "max":
        return F(-((-x.numerator * scale) // x.denominator), scale)
    return F((x.numerator * scale) // x.denominator, scale)


# --------------------------- sharp rounding --------------------------------

def rref_nullspace(rows, ncols):
    """Rational nullspace basis (as integer vectors) of the given row vectors."""
    A = [list(r) for r in rows]
    piv = []
    rk = 0
    for c in range(ncols):
        p = None
        for i in range(rk, len(A)):
            if A[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        pv = A[rk][c]
        A[rk] = [x / pv for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[rk])]
        piv.append(c)
        rk += 1
        if rk == len(A):
            break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fcol in free:
        v = [F(0)] * ncols
        v[fcol] = F(1)
        for i, pc in enumerate(piv):
            v[pc] = -A[i][fcol]
        den = 1
        for x in v:
            den = den * x.denominator // math.gcd(den, x.denominator)
        v = [int(x * den) for x in v]
        g = 0
        for x in v:
            g = math.gcd(g, x)
        basis.append([x // g for x in v])
    return basis, rk


def kernel_vectors(r, k, tau, m, flag_masks, c):
    P = c["parts"]
    w = c["weights"]
    allowed = set(c["pattern_edges"])
    sp_k, sp_m = V.space(r, k), V.space(r, m)
    idx = {f: i for i, f in enumerate(flag_masks)}
    vecs = []
    for psi in itertools.product(range(P), repeat=k):
        wt = F(1)
        for p in psi:
            wt *= w[p]
        if wt == 0:
            continue
        raw = 0
        for i, s in enumerate(sp_k.subsets):
            if tuple(sorted(psi[a] for a in s)) in allowed:
                raw |= 1 << i
        if raw != tau:
            continue
        v = [F(0)] * len(flag_masks)
        for phi in itertools.product(range(P), repeat=m - k):
            wp = F(1)
            for p in phi:
                wp *= w[p]
            full = psi + phi
            rm = 0
            for i, s in enumerate(sp_m.subsets):
                if tuple(sorted(full[a] for a in s)) in allowed:
                    rm |= 1 << i
            cf = V.canon_fixed(sp_m, rm, k)
            v[idx[cf]] += wp
        vecs.append(v)
    return vecs


def round_sharp(prob, cert, s, Qv, slack_num, D=10 ** 6, tol=1e-6):
    target = s["sharp"]
    c = s["construction"]
    Ps = []
    for blk, b in zip(cert["blocks"], prob["blocks"]):
        k, m = b["k"], b["m"]
        sp_m = V.space(prob["r"], m)
        fm = [sp_m.mask_of([tuple(e) for e in f]) for f in blk["flags"]]
        vecs = kernel_vectors(prob["r"], k, b["tau"], m, fm, c)
        basis, rk = rref_nullspace(vecs, b["size"]) if vecs else ([[int(i == j) for j in range(b["size"])] for i in range(b["size"])], 0)
        Ps.append(np.array(basis, dtype=object).T if basis else np.zeros((b["size"], 0), dtype=object))
    # numerical R0 by least squares
    R0 = []
    for P, q in zip(Ps, Qv):
        if P.shape[1] == 0:
            R0.append(np.zeros((0, 0)))
            continue
        Pf = P.astype(float)
        Pp = np.linalg.pinv(Pf)
        R0.append(Pp @ q @ Pp.T)
    tight = [g for g in range(len(prob["models"])) if slack_num[g] < tol]
    print("   sharp: kernel dims", [b["size"] - P.shape[1] for P, b in zip(Ps, prob["blocks"])],
          "tight", len(tight), "R0 min eig", [round(float(np.linalg.eigvalsh(R).min()), 8) if R.size else None for R in R0], flush=True)
    # unknown layout
    layout = []
    for bi, P in enumerate(Ps):
        d = P.shape[1]
        for i in range(d):
            for j in range(i, d):
                layout.append((bi, i, j))
    pos = {t: u for u, t in enumerate(layout)}
    # constraint rows: sum <R_b, P^T C P / N> = target - obj  (max) or obj - target (min)
    Arows, bvec = [], []
    for g in tight:
        row = {}
        for bi, (P, b) in enumerate(zip(Ps, prob["blocks"])):
            d = P.shape[1]
            if d == 0:
                continue
            Cm = [[0] * b["size"] for _ in range(b["size"])]
            for (i, j), cc in b["products"][g].items():
                Cm[i][j] += cc
            Pl = [[int(x) for x in rr] for rr in P]
            # M = P^T C P
            CP = [[sum(Cm[i][t] * Pl[t][j] for t in range(b["size"]) if Cm[i][t]) for j in range(d)] for i in range(b["size"])]
            M = [[sum(Pl[t][i] * CP[t][j] for t in range(b["size"])) for j in range(d)] for i in range(d)]
            for i in range(d):
                for j in range(i, d):
                    val = M[i][j] if i == j else M[i][j] + M[j][i]
                    if val:
                        row[pos[(bi, i, j)]] = F(val, b["N"])
        Arows.append(row)
        rhs = target - prob["objv"][g] if prob["sense"] == "max" else prob["objv"][g] - target
        bvec.append(rhs)
    r0 = []
    for bi, i, j in layout:
        r0.append(F(int(round(R0[bi][i, j] * D)), D))
    # independent rows (exact)
    def dot(row, vec):
        return sum(v * vec[u] for u, v in row.items())
    basis_rows, piv_rows = [], []
    red = []
    for ri, row in enumerate(Arows):
        rr = dict(row)
        bb = bvec[ri]
        for (pc, prow, pb) in red:
            if pc in rr and rr[pc] != 0:
                f = rr[pc] / prow[pc]
                for u, v in prow.items():
                    rr[u] = rr.get(u, F(0)) - f * v
                bb -= f * pb
                rr = {u: v for u, v in rr.items() if v != 0}
        if not rr:
            if bb != 0:
                raise RuntimeError("inconsistent tight system")
            continue
        pc = min(rr)
        red.append((pc, rr, bb))
        piv_rows.append(ri)
    AI = [Arows[i] for i in piv_rows]
    bI = [bvec[i] for i in piv_rows]
    nI = len(AI)
    G_ = [[sum(v * AI[b_].get(u, 0) for u, v in AI[a_].items()) for b_ in range(nI)] for a_ in range(nI)]
    res = [bI[a_] - dot(AI[a_], r0) for a_ in range(nI)]
    # solve G y = res exactly
    Mx = [G_[i] + [res[i]] for i in range(nI)]
    for c_ in range(nI):
        p = next(i for i in range(c_, nI) if Mx[i][c_] != 0)
        Mx[c_], Mx[p] = Mx[p], Mx[c_]
        pv = Mx[c_][c_]
        Mx[c_] = [x / pv for x in Mx[c_]]
        for i in range(nI):
            if i != c_ and Mx[i][c_] != 0:
                f = Mx[i][c_]
                Mx[i] = [a - f * b for a, b in zip(Mx[i], Mx[c_])]
    y = [Mx[i][nI] for i in range(nI)]
    r = list(r0)
    for a_ in range(nI):
        for u, v in AI[a_].items():
            r[u] += v * y[a_]
    Qfrac = []
    for bi, (P, b) in enumerate(zip(Ps, prob["blocks"])):
        d = P.shape[1]
        R = [[F(0)] * d for _ in range(d)]
        for (bj, i, j), u in pos.items():
            if bj == bi:
                R[i][j] = r[u]
                R[j][i] = r[u]
        if d:
            mn = np.linalg.eigvalsh(np.array([[float(x) for x in row] for row in R])).min()
            if mn <= 0:
                raise RuntimeError("snapped R not PD in block %d (%g)" % (bi, mn))
        Pl = [[int(x) for x in rr] for rr in P]
        sz = b["size"]
        PR = [[sum(Pl[i][t] * R[t][j] for t in range(d)) for j in range(d)] for i in range(sz)]
        Q = [[sum(PR[i][t] * Pl[j][t] for t in range(d)) for j in range(sz)] for i in range(sz)]
        Qfrac.append(Q)
    return Qfrac


# ---------------------------------------------------------------------------

def finalize(cert, s, prob, Qfrac, bound):
    for blk, Q in zip(cert["blocks"], Qfrac):
        blk["Q"] = int_gram(Q)
    cert["bound"] = V.rat_str(bound)
    c = s["construction"]
    cons = V.construction_density(prob["r"], c["parts"], c["weights"], set(c["pattern_edges"]),
                                  set(c["recursive_parts"]), prob["objective"], None)
    cert["construction"] = construction_json(c, cons)
    cert["claims"] = {"models": 0, "labelled_models": 0, "tight_models": 0, "min_slack": "0",
                      "psd_ranks": [], "slack_digest": ""}
    res = V.compute_cert(cert)
    cert["claims"] = {"models": len(res["prob"]["models"]), "labelled_models": res["labelled"],
                      "tight_models": res["tight"], "min_slack": V.rat_str(res["min_slack"]),
                      "psd_ranks": res["ranks"], "slack_digest": res["digest"]}
    V.verify_cert(cert)
    return res


def drop_zero_blocks(cert, prob, Qfrac):
    keep = [i for i, Q in enumerate(Qfrac) if any(x != 0 for row in Q for x in row)]
    cert["blocks"] = [cert["blocks"][i] for i in keep]
    prob["blocks"] = [prob["blocks"][i] for i in keep]
    return [Qfrac[i] for i in keep]


def run(sid, verbose=False):
    s = SPECS[sid]
    t0 = time.time()
    cert = skeleton(s)
    prob = V.build_problem(cert)
    print("== %s: %d models, blocks %s" % (sid, len(prob["models"]), [b["size"] for b in prob["blocks"]]), flush=True)
    val, Qv, objv, sos = solve_sdp(prob, s["sense"], verbose)
    sign = 1 if s["sense"] == "max" else -1
    slack_num = (val - (objv + sos)) if s["sense"] == "max" else ((objv - sos) - val)
    Qfrac = None
    if s.get("sharp") is not None and abs(val - float(s["sharp"])) < 1e-6:
        try:
            Qfrac = round_sharp(prob, cert, s, Qv, slack_num)
            bound = s["sharp"]
            vals = exact_values(prob, Qfrac)
            worst = max(vals) if s["sense"] == "max" else min(vals)
            if (s["sense"] == "max" and worst > bound) or (s["sense"] == "min" and worst < bound):
                print("   sharp rounding violated: worst %s" % float(worst), flush=True)
                Qfrac = None
        except (RuntimeError, StopIteration) as exc:
            print("   sharp rounding failed:", exc, flush=True)
            Qfrac = None
    if Qfrac is None:
        Qfrac = round_plain(Qv)
        vals = exact_values(prob, Qfrac)
        worst = max(vals) if s["sense"] == "max" else min(vals)
        bound = outward(worst, s["sense"])
    Qfrac = drop_zero_blocks(cert, prob, Qfrac)
    res = finalize(cert, s, prob, Qfrac, bound)
    os.makedirs(CERT_DIR, exist_ok=True)
    path = os.path.join(CERT_DIR, sid + ".json")
    with open(path, "w") as fh:
        json.dump(cert, fh, separators=(",", ":"), sort_keys=True)
        fh.write("\n")
    print("   bound %s (%.10f) construction %.10f tight %d minslack %s size %dKB (%.1fs)" % (
        cert["bound"], float(bound), float(res["construction"]), res["tight"],
        V.rat_str(res["min_slack"])[:40], os.path.getsize(path) // 1024, time.time() - t0), flush=True)


if __name__ == "__main__":
    ids = sys.argv[1:] or [k for k in SPECS if SPECS[k]["construction"] is not None]
    for sid in ids:
        run(sid)
