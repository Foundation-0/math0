#!/usr/bin/env python3
"""Exact-Q probe (arXiv:2610.06887): TN/TP tropical vs classical charpoly
Newton polygons, breakpoint sets B(A), signed-cancellation separation, Karp
LP dual certificates (incl. a 4-node ring instance with lambda=3/2),
Puiseux correction at a 2-way tie, strict scope classification.

Key exact findings encoded as checks:
  * on the constructed rank-1 monomial TP families (W_ij = r_i + c_j by
    construction) tropical permanent == classical dominant degree for every
    e_k, even though ALL cycle covers tie. Total positivity alone is NOT
    checked to force rank-1 valuations.
  * general TN (zeros allowed) FAILS the naive equality: exact LW3 witness
    det = 2 t^6 vs trop-perm 11, tied covers cancel 48 - 24 - 24 = 0.
Exact int/Fraction only. Zero floats, zero bare asserts. Stdlib only."""
import itertools
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent

CHECKS = []


def check(name, ok, detail=""):
    CHECKS.append({"name": name, "passed": bool(ok), "detail": detail})
    return bool(ok)


# ---------- exact polynomials over Q[t], dense coefficient lists ----------
def padd(a, b):
    n = max(len(a), len(b))
    return [ (a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0))
             for i in range(n) ]


def pmul(a, b):
    if not a or not b:
        return []
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return trim(out)


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def mono(c, w):
    return trim([F(0)] * w + [F(c)])


def pdeg(p):
    return len(p) - 1 if p else None


def peval(p, t):
    acc = F(0)
    for c in reversed(p):
        acc = acc * t + c
    return acc


def comb(n, k):
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def taylor_shift(p, a):
    # coefficients of p(a + s) in s; all >= 0  =>  p(t) >= 0 for t >= a
    q = [F(0)] * len(p)
    for i, c in enumerate(p):
        if c:
            for j in range(i + 1):
                q[j] += c * comb(i, j) * a ** (i - j)
    return trim(q)


def matmul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [ [ padd_all([pmul(A[i][t], B[t][j]) for t in range(k)])
             for j in range(m) ] for i in range(n) ]


def padd_all(ps):
    acc = []
    for p in ps:
        acc = padd(acc, p)
    return trim(acc)


def perm_sign(perm):
    inv = sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm))
              if perm[i] > perm[j])
    return -1 if inv % 2 else 1


def det_poly(M):
    k = len(M)
    if k == 0:
        return [F(1)]
    acc = []
    for perm in itertools.permutations(range(k)):
        term = [F(perm_sign(perm))]
        for i, j in enumerate(perm):
            term = pmul(term, M[i][j])
            if not term:
                break
        acc = padd(acc, term)
    return trim(acc)


def subsets(idx, k):
    return list(itertools.combinations(idx, k))


def all_minors(A):
    n = len(A)
    out = []
    for k in range(1, n + 1):
        for I in subsets(range(n), k):
            for J in subsets(range(n), k):
                M = [ [A[i][j] for j in J] for i in I ]
                out.append((I, J, det_poly(M)))
    return out


def tn_certificate(minors):
    # TN on [2, inf): every minor coeff-nonneg or Taylor-shift-at-2 nonneg.
    # TP additionally: every minor strictly positive (nonzero, > 0 at t = 2).
    coeff_ok, shift_ok, strict = True, True, True
    for I, J, p in minors:
        if not p:
            strict = False
            continue
        if any(c < 0 for c in p):
            coeff_ok = False
            if any(c < 0 for c in taylor_shift(p, F(2))):
                shift_ok = False
        if peval(p, F(2)) <= 0:
            strict = False
    kind = "coeff_nonneg" if coeff_ok else (
        "taylor_shift_at_2" if shift_ok else "FAILED")
    tn_ok = coeff_ok or shift_ok
    return kind, tn_ok, strict and tn_ok


# ---------- tropical (max-plus) side ----------
def valuation_matrix(A):
    return [ [pdeg(p) if p else None for p in row] for row in A ]


def trop_principal_perm(W, S):
    # max-plus permanent of W[S]; (weight, #max covers, #valid covers)
    best, cnt, total = None, 0, 0
    for perm in itertools.permutations(S):
        ws = [W[i][j] for i, j in zip(S, perm)]
        if any(w is None for w in ws):
            continue
        total += 1
        tot = sum(ws)
        if best is None or tot > best:
            best, cnt = tot, 1
        elif tot == best:
            cnt += 1
    return best, cnt, total


def trop_charpoly(W):
    n = len(W)
    vals, ties, totals = [0], [1], [1]
    for k in range(1, n + 1):
        best, cnt, tot = None, 0, 0
        for S in subsets(range(n), k):
            b, c, t = trop_principal_perm(W, S)
            tot += t
            if b is None:
                continue
            if best is None or b > best:
                best, cnt = b, c
            elif b == best:
                cnt += c
        vals.append(best)
        ties.append(cnt)
        totals.append(tot)
    return vals, ties, totals


def classical_charpoly(minors, n):
    es = [[F(1)]]
    for k in range(1, n + 1):
        acc = []
        for I, J, p in minors:
            if len(I) == k and I == J:
                acc = padd(acc, p)
        es.append(trim(acc))
    return es


def upper_hull_slopes(degrees):
    # points (k, d_k), skip None; upper concave hull; slopes with multiplicity
    pts = [(k, d) for k, d in enumerate(degrees) if d is not None]
    hull = []
    for p in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (x2 - x1) * (p[1] - y1) >= (y2 - y1) * (p[0] - x1):
                hull.pop()
            else:
                break
        hull.append(p)
    slopes = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        slopes.extend([F(y2 - y1, x2 - x1)] * (x2 - x1))
    return slopes, hull


# ---------- Karp max-cycle-mean + Bellman-Ford LP dual ----------
def elementary_cycles(W):
    n = len(W)
    cycles = []
    for s in range(n):
        stack = [(s, [s], 0)]
        while stack:
            v, path, wsum = stack.pop()
            for u in range(s, n):
                w = W[v][u]
                if w is None:
                    continue
                if u == s:
                    cycles.append((tuple(path), wsum + w))
                elif u not in path:
                    stack.append((u, path + [u], wsum + w))
    return cycles  # loops included; each elementary cycle once (min start)


def max_cycle_mean(W, S, cycles):
    best, arg = None, None
    Sset = set(S)
    for cyc, wsum in cycles:
        if all(v in Sset for v in cyc):
            m = F(wsum, len(cyc))
            if best is None or m > best:
                best, arg = m, cyc
    return best, arg


def karp_dual_certificate(W, S, lam):
    # min-plus orientation: u_i - u_j <= w_ij - lam  (on -W, lam_min=-lam)
    # c_ij = -w_ij + lam; constraint u_i <= u_j + c_ij: relax u[i] from u[j].
    S = list(S)
    u = {i: F(0) for i in S}
    edges = [ (i, j, -W[i][j] + lam) for i in S for j in S
              if W[i][j] is not None ]
    for _ in range(len(S) - 1):
        changed = False
        for i, j, w in edges:
            if u[i] > u[j] + w:
                u[i] = u[j] + w
                changed = True
        if not changed:
            break
    feasible = all(u[i] - u[j] <= w for i, j, w in edges)
    tight = [ (i, j) for i, j, w in edges if u[i] - u[j] == w ]
    return u, feasible, tight, edges


def find_zero_slack_cycle(cycles, S, tight, lam):
    tset, Sset = set(tight), set(S)
    for cyc, wsum in cycles:
        if not all(v in Sset for v in cyc):
            continue
        if F(wsum, len(cyc)) != lam:
            continue
        edges = list(zip(cyc, cyc[1:] + cyc[:1]))
        if all(e in tset for e in edges):
            return cyc
    return None


def frac_str(x):
    return f"{x.numerator}/{x.denominator}"


def poly_json(p):
    return [frac_str(c) for c in p]


# ---------- matrix families ----------
def bidiag_L(sub):
    n = len(sub) + 1
    A = [ [mono(1, 0) if i == j else [] for j in range(n)] for i in range(n) ]
    for i, (c, w) in enumerate(sub):
        A[i + 1][i] = mono(c, w)
    return A


def bidiag_U(sup):
    n = len(sup) + 1
    A = [ [mono(1, 0) if i == j else [] for j in range(n)] for i in range(n) ]
    for j, (c, w) in enumerate(sup):
        A[j][j + 1] = mono(c, w)
    return A


def diag_M(ds):
    n = len(ds)
    return [ [mono(c, w) if i == j else [] for j, (c, w) in enumerate(ds)]
             for i in range(n) ]


def const_lw(n, seed):
    # full Loewner-Whitney constant TP matrix: product of ALL elementary
    # bidiagonals with positive parameters (each factor TP => product TP).
    L = [ [mono(1, 0) if i == j else [] for j in range(n)] for i in range(n) ]
    U = [ [mono(1, 0) if i == j else [] for j in range(n)] for i in range(n) ]
    k = 0
    for j in range(n - 1):
        for i in range(n - 1, j, -1):
            E = [ [mono(1, 0) if a == b else [] for b in range(n)]
                  for a in range(n) ]
            E[i][i - 1] = mono(1 + (seed + k) % 3, 0)
            L = matmul(E, L)
            k += 1
    for i in range(n - 1):
        for j in range(n - 1, i, -1):
            E = [ [mono(1, 0) if a == b else [] for b in range(n)]
                  for a in range(n) ]
            E[j - 1][j] = mono(1 + (seed + k) % 3, 0)
            U = matmul(U, E)
            k += 1
    D = diag_M([(1 + (seed + i) % 2, 0) for i in range(n)])
    return matmul(matmul(L, D), U)


def rank1_lift(a, r, c):
    # monomial TP family A_ij = a_ij t^(r_i + c_j), a a constant TP matrix
    n = len(a)
    return [ [mono(a[i][j][0], r[i] + c[j]) for j in range(n)]
             for i in range(n) ]


def build_families():
    fams = {}
    fams["TP_rank1_LW3"] = (rank1_lift(const_lw(3, 1), (0, 1, 3), (3, 1, 0)),
                            True, True, True)
    fams["TP_rank1_LW4"] = (rank1_lift(const_lw(4, 2), (0, 1, 2, 4),
                                       (4, 2, 1, 0)), True, True, True)
    fams["TP_rank1_LW5"] = (rank1_lift(const_lw(5, 3), (0, 1, 2, 3, 5),
                                       (5, 3, 2, 1, 0)), True, True, True)
    J = [ [[] for _ in range(4)] for _ in range(4) ]
    for i, (c, w) in enumerate([(4, 3), (5, 3), (6, 3), (7, 3)]):
        J[i][i] = mono(c, w)
    for i in range(3):
        J[i][i + 1] = J[i + 1][i] = mono(1, 2)
    fams["Jacobi4_TN"] = (J, False, True, False)
    xs, ws = [1, 2, 3], [1, 2, 4]
    fams["Vandermonde3_TP"] = (
        [ [mono(xs[i] ** j, j * ws[i]) for j in range(3)] for i in range(3) ],
        True, True, False)
    x, y = [1, 2, 3], [1, 2, 4]
    C = [ [mono(F(1, x[i] + y[j]), 0) for j in range(3)] for i in range(3) ]
    fams["Cauchy3_TP"] = (matmul(matmul(diag_M([(1, 1), (1, 2), (1, 4)]), C),
                                 diag_M([(1, 1), (1, 3), (1, 5)])),
                          True, True, True)
    # TN (not TP) bidiagonal LW product: naive equality FAILS at e_3.
    L = bidiag_L([(2, 1), (3, 2)])
    D = diag_M([(1, 1), (2, 3), (1, 2)])
    U = bidiag_U([(1, 1), (2, 2)])
    fams["LW3_bidiag_TN_counterexample"] = (matmul(matmul(L, D), U),
                                            False, False, False)
    # asymmetric 2x2 TN family forcing NON-TRIVIAL Karp potentials
    fams["TN_asym2"] = ([ [mono(1, 3), mono(1, 8)],
                          [mono(1, 0), mono(1, 7)] ], False, True, False)
    return fams


def analyze_family(name, A, expect_tp, expect_equality, rank1_expected=False):
    n = len(A)
    W = valuation_matrix(A)
    minors = all_minors(A)
    kind, tn_ok, tp_ok = tn_certificate(minors)
    check(f"{name}:TN_on_[2,inf)", tn_ok, f"certificate={kind} TP={tp_ok}")
    if expect_tp:
        check(f"{name}:TP_strict", tp_ok, kind)
    cycles = elementary_cycles(W)
    es = classical_charpoly(minors, n)
    cdeg = [pdeg(p) for p in es]
    tval, ties, totals = trop_charpoly(W)
    eq = all(cdeg[k] == tval[k] and es[k] and es[k][-1] > 0
             for k in range(1, n + 1))
    check(f"{name}:deg(e_k)==trop_e_k,leading>0", eq == expect_equality,
          f"classical_deg={cdeg} tropical_deg={tval} tie_counts={ties} "
          f"valid_covers={totals} equality={eq}")
    if expect_equality:
        if any(ties[k] >= 2 for k in range(1, n + 1)):
            check(f"{name}:equality_holds_even_at_ties", eq,
                  f"tie_counts={ties}")
    else:
        # exact cancellation witness at the top tropical degree of e_n
        k = n
        lead_sum = F(0)
        terms = []
        for S in subsets(range(n), k):
            for perm in itertools.permutations(S):
                ws = [W[i][j] for i, j in zip(S, perm)]
                if any(w is None for w in ws) or sum(ws) != tval[k]:
                    continue
                coeff = F(perm_sign(perm))
                for i, j in zip(S, perm):
                    coeff *= A[i][j][-1]
                lead_sum += coeff
                terms.append(frac_str(coeff))
        check(f"{name}:naive_equality_fails_witnessed",
              cdeg[k] < tval[k] and lead_sum == 0,
              f"deg(e_{k})={cdeg[k]} < trop={tval[k]}; tied leading coeffs "
              f"{terms} sum to {lead_sum}")
    cslopes, _ = upper_hull_slopes(cdeg)
    tslopes, _ = upper_hull_slopes(tval)
    check(f"{name}:hull_slopes_classical==tropical",
          (cslopes == tslopes) == expect_equality,
          f"classical={cslopes} tropical={tslopes}")
    if rank1_expected:
        rank1 = all(W[i][j] == W[i][0] + W[0][j] - W[0][0]
                    for i in range(n) for j in range(n))
        check(f"{name}:W_rank1_r_i+c_j", rank1,
              "tested on this constructed rank-one family only (built as r_i + c_j); the forcing implication from global TP is a prose argument, not checked here")
    spectrum, certs = [], []
    for mu in sorted(set(tslopes), reverse=True):
        mult = tslopes.count(mu)
        witness_S, crit = None, None
        for k in range(n, 0, -1):
            for S in subsets(range(n), k):
                m, cyc = max_cycle_mean(W, S, cycles)
                if m == mu:
                    witness_S, crit = S, cyc
                    break
            if witness_S is not None:
                break
        found = witness_S is not None
        check(f"{name}:slope_{mu}_is_principal_cycle_mean", found,
              f"mult={mult} S={witness_S} critical_cycle={crit}")
        if found:
            u, feas, tight, edges = karp_dual_certificate(W, witness_S, mu)
            zc = find_zero_slack_cycle(cycles, witness_S, tight, mu)
            x = {i: -v for i, v in u.items()}
            feas_max = all(x[i] - x[j] >= W[i][j] - mu
                           for i in witness_S for j in witness_S
                           if W[i][j] is not None)
            check(f"{name}:Karp_dual_slope_{mu}",
                  feas and zc is not None and feas_max,
                  f"edges={len(edges)} potentials={ {i: frac_str(v) for i, v in u.items()} } "
                  f"zero_slack_cycle={zc}")
            certs.append({"slope": frac_str(mu), "multiplicity": mult,
                          "subset": list(witness_S),
                          "potentials_min_plus": {str(i): frac_str(v)
                                                  for i, v in u.items()},
                          "zero_slack_cycle": list(zc) if zc else None})
        spectrum.append({"slope": frac_str(mu), "multiplicity": mult})
    mcm, _ = max_cycle_mean(W, range(n), cycles)
    check(f"{name}:tropical_Perron==max_cycle_mean", mcm == max(tslopes),
          f"lambda_max={mcm}")
    return {"n": n, "tn_certificate": kind, "tp": tp_ok,
            "e_k_coeffs": [poly_json(p) for p in es],
            "classical_degrees": cdeg, "tropical_degrees": tval,
            "tie_cover_counts": ties,
            "classical_hull_slopes": [frac_str(s) for s in cslopes],
            "B_of_A": [frac_str(s) for s in sorted(set(tslopes), reverse=True)],
            "tropical_spectrum": spectrum, "karp_certificates": certs,
            "max_cycle_mean": frac_str(mcm),
            "naive_equality_holds": eq}


def signed_separation():
    # monomial TP matrix, rank-1 W; sign flip kills the leading tie in e_1
    a = [ [F(1), F(1, 2), F(1, 4)],
          [F(1, 2), F(1), F(3, 4)],
          [F(1, 4), F(3, 4), F(1)] ]
    r, c = (0, 1, 2), (3, 2, 0)
    Apos = [ [mono(a[i][j], r[i] + c[j]) for j in range(3)] for i in range(3) ]
    Asig = [ [list(p) for p in row] for row in Apos ]
    Asig[1][1] = mono(-1, 3)
    Wp, Ws = valuation_matrix(Apos), valuation_matrix(Asig)
    check("signed:W_identical", Wp == Ws, f"W={Wp}")
    kind, tn_ok, tp_ok = tn_certificate(all_minors(Apos))
    check("signed:positive_witness_TP", tn_ok and tp_ok, kind)
    ep = classical_charpoly(all_minors(Apos), 3)
    es = classical_charpoly(all_minors(Asig), 3)
    tp_val, tp_ties, _ = trop_charpoly(Wp)
    ts_val, _, _ = trop_charpoly(Ws)
    check("signed:tropical_polygons_identical", tp_val == ts_val,
          f"trop_deg={tp_val}")
    d1p, d1s = pdeg(ep[1]), pdeg(es[1])
    c1, c2 = Apos[0][0][3], Asig[1][1][3]
    slopes, _ = upper_hull_slopes(tp_val)
    check("signed:exact_leading_cancellation_at_breakpoint",
          c1 == 1 and c2 == -1 and c1 + c2 == 0 and ep[1][3] == 2
          and d1p == 3 and d1s == 2 and d1s < tp_val[1] and F(3) in slopes,
          f"c1+c2=1+(-1)=0 at b=3 in B(A); deg e_1: pos={d1p} signed={d1s} "
          f"trop={tp_val[1]}; e_1_pos={poly_json(ep[1])} "
          f"e_1_signed={poly_json(es[1])}")
    return {"A_positive": [[poly_json(p) for p in row] for row in Apos],
            "A_signed": [[poly_json(p) for p in row] for row in Asig],
            "W": Wp,
            "B_of_A": [frac_str(s) for s in sorted(set(slopes), reverse=True)],
            "e1_positive": poly_json(ep[1]), "e1_signed": poly_json(es[1]),
            "cancellation": "1 + (-1) = 0 at t-exponent 3 (b in B(A))",
            "classical_deg_e1": d1s, "tropical_deg_e1": tp_val[1],
            "e_k_signed": [poly_json(p) for p in es]}


def puiseux_two_way_tie():
    # 2x2 tie block: e_1 = 2 t^4 (two loop covers tie at b = 4 in B(A));
    # eigenvalues t^4 +/- t^(5/2): genuine half-integer Puiseux correction.
    P = [ [mono(1, 4), mono(1, 2)], [mono(1, 3), mono(1, 4)] ]
    kind, tn_ok, tp_ok = tn_certificate(all_minors(P))
    check("puiseux:block_TP_on_[2,inf)", tn_ok and tp_ok, kind)
    es = classical_charpoly(all_minors(P), 2)
    tval, ties, _ = trop_charpoly(valuation_matrix(P))
    slopes, _ = upper_hull_slopes(tval)
    check("puiseux:two_way_tie_at_b=4", ties[1] == 2 and F(4) in slopes
          and slopes.count(F(4)) == 2,
          f"e_1={poly_json(es[1])} tie_covers={ties[1]} B={slopes}")
    # substitute t = z^2: P(z^2) = [[z^8, z^4], [z^6, z^8]]
    Pz = [ [mono(1, 8), mono(1, 4)], [mono(1, 6), mono(1, 8)] ]
    ez = classical_charpoly(all_minors(Pz), 2)
    ok = True
    for sgn in (1, -1):
        lam = padd(mono(1, 8), mono(sgn, 5))  # z^8 +/- z^5
        val = padd(padd(pmul(lam, lam), pmul(mono(-2, 8), lam)), ez[2])
        ok = ok and not trim(val)
    check("puiseux:exact_eigen_split_z^8+/-z^5", ok,
          "correction exponent 5/2 in t (gap 3/2, half-integer); verified "
          "by exact substitution in z with t = z^2")
    return {"block": [[poly_json(p) for p in row] for row in P],
            "B_of_A": ["4/1"], "tie_multiplicity": ties[1],
            "eigenvalues": "t^4 +/- t^(5/2)",
            "puiseux_correction_exponent": "5/2", "leading_gap": "3/2"}


def ring_instance():
    # standalone 4-node ring instance: min-plus lambda = 3/2,
    # eigenvector v = (0,-1,-1/2,1/2), 2v+2=(2,0,1,3).
    Wm = { (0, 2): 2, (2, 0): 1, (1, 2): 1, (2, 1): 2,
           (3, 0): 2, (0, 3): 1, (1, 3): 3, (3, 1): 4 }
    lam = F(3, 2)
    v = {0: F(0), 1: F(-1), 2: F(-1, 2), 3: F(1, 2)}
    feas = all(v[i] - v[j] <= w - lam for (i, j), w in Wm.items())
    eigen = all(min(w + v[j] for (i, j), w in Wm.items() if i == node)
                == lam + v[node] for node in range(4))
    # enumerate all elementary cycles, check weak duality + critical cycle
    adj = {}
    for (i, j), w in Wm.items():
        adj.setdefault(i, []).append((j, w))
    cycles = []
    for s in range(4):
        stack = [(s, [s], 0)]
        while stack:
            cur, path, wsum = stack.pop()
            for u, w in adj.get(cur, []):
                if u == s:
                    cycles.append((tuple(path), wsum + w))
                elif u > s and u not in path:
                    stack.append((u, path + [u], wsum + w))
    weak = all(F(wsum, len(cyc)) >= lam for cyc, wsum in cycles)
    crit = [cyc for cyc, wsum in cycles if F(wsum, len(cyc)) == lam]
    tight = [ (i, j) for (i, j), w in Wm.items() if v[i] - v[j] == w - lam ]
    zc = [cyc for cyc in crit
          if all(e in set(tight) for e in zip(cyc, cyc[1:] + cyc[:1]))]
    check("karp:four_node_ring_lambda_3/2", feas and eigen and weak
          and len(crit) >= 1 and len(zc) >= 1,
          f"cycles={len(cycles)} critical={crit} zero_slack={zc} "
          f"2v+2={[2 * v[i] + 2 for i in range(4)]}")
    return {"lambda": "3/2", "eigenvector_v": {str(i): frac_str(v[i])
                                              for i in v},
            "two_v_plus_two": [frac_str(2 * v[i] + 2) for i in range(4)],
            "critical_cycles": [list(c) for c in crit],
            "zero_slack_cycles": [list(c) for c in zc],
            "n_cycles_checked": len(cycles)}


LAW5 = [
    {"pair": "tropical_spectral_radius <-> Karp_BellmanFord_dual",
     "classification": "EXACT_ISOMORPHISM",
     "content": "max-plus lambda_max = max cycle mean; the certificate "
                "u_i - u_j <= w_ij - lambda is exactly the Bellman-Ford dual "
                "verified here with exact Fraction potentials and zero-slack "
                "critical cycles for every tropical eigenvalue slope of every "
                "family, plus a standalone 4-node ring instance "
                "(lambda = 3/2, 2v+2 = (2,0,1,3)).",
     "scope": "valuation/tropical layer only; says nothing about classical "
              "coefficients or signs"},
    {"pair": "TN_spectral_equality <-> finite_field_Faulhaber_bend_11_vs_12",
     "classification": "STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION",
     "content": "both are Legendre-Fenchel Newton-polygon breakpoint "
                "phenomena on a valuation tie locus Sigma_trop; the shared "
                "operator is the hull-slope map on (k, deg e_k). On the three "
                "constructed rank-one families the degree equality is exact "
                "and tie-robust: they are built with W_ij = r_i + c_j, so all "
                "cycle covers tie, and the TP coefficient matrix forbids "
                "cancellation. Whether TP alone forces rank-one valuations is "
                "a prose argument, not a checked result here.",
     "obstruction": "the finite-field 11-vs-12 bend is DRIVEN by F_p residue "
                    "cancellation on Sigma_trop (phase erasure at the "
                    "residue level), whereas TP positivity cone R_{>0} forbids "
                    "leading cancellation. Equality vs strict inequality are "
                    "opposite outcomes of the same tie geometry, separated "
                    "by the sign/residue datum. Moreover the naive TN claim "
                    "(permanent of valuation matrix == dominant degree for "
                    "ALL TN matrices) is FALSIFIED here: LW3_bidiag_TN has "
                    "det = 2 t^6 while trop-perm = 11, tied covers cancelling "
                    "48 - 24 - 24 = 0; zeros in the support break the rank-1 "
                    "valuation structure."},
    {"pair": "claim: finite_field_cancellation_jump == TN_spectral_equality "
             "as one operator",
     "classification": "REJECTED_VOCAB_SMUGGLING",
     "content": "identifying the cancellation-driven p-adic bend with the "
                "cancellation-free TP equality erases exactly the datum "
                "(R_{>0} cone vs F_p residues) that decides whether the "
                "tropical polygon is attained; the signed witness here "
                "shows the equality fails the moment signs are allowed, and "
                "the TN counterexample shows it fails even with positivity "
                "once zeros break rank-1 valuations.",
     "obstruction": "positivity cone R_{>0} blocking cancellation vs "
                    "ultrametric residue cancellation in F_p"},
]


def main():
    results = {}
    for name, (A, expect_tp, expect_eq, r1) in build_families().items():
        results[name] = analyze_family(name, A, expect_tp, expect_eq, r1)
    signed = signed_separation()
    puiseux = puiseux_two_way_tie()
    ring = ring_instance()
    passed = all(c["passed"] for c in CHECKS)
    cert = {
        "probe": "tropical_TN_breakpoints_exact_Q",
        "paper_title": "Spectral Equality for Tropical Totally Nonnegative "
                       "Matrices: Dominant Cancellation and Newton Polygons",
        "arithmetic": "exact int/Fraction; 0 floats; 0 bare asserts",
        "convention": "A_ij = c_ij t^w_ij, c_ij > 0; degrees at t -> infinity; "
                      "B(A) = upper-hull slopes of (k, deg e_k) with "
                      "multiplicity; Karp certificate in min-plus orientation "
                      "u_i - u_j <= w_ij - lambda",
        "families": results,
        "test1_signed_separation": signed,
        "test2_puiseux_two_way_tie": puiseux,
        "test2_karp_ring_instance": ring,
        "test3_law5_audit": LAW5,
        "checks": CHECKS,
        "all_checks_passed": passed,
    }
    with open(HERE / "TROPICAL_TN_BREAKPOINTS_CERT.json", "w") as f:
        f.write(json.dumps(cert, sort_keys=True, indent=1) + "\n")
    n_fail = sum(1 for c in CHECKS if not c["passed"])
    print(f"checks={len(CHECKS)} failed={n_fail} "
          f"all_checks_passed={str(passed).lower()}")
    for c in CHECKS:
        if not c["passed"]:
            print("FAIL:", c["name"], c["detail"])
    sys.exit(0 if passed else 1)


if __name__ == "__main__":
    main()
