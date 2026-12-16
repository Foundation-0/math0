#!/usr/bin/env python3
"""Exact Z/Q oracle for the disjoint-transposition 2-SAT dichotomy and the
centered-adjacency spectral BEC obstruction.

Every proof path uses only int and fractions.Fraction.  The single binary64
excursion is the precision-trap demonstration, which is explicitly labelled
and never feeds an exact verdict.  No bare asserts: every failed check raises
RuntimeError with a precise message.

Modes:
  (default)      run the full battery, write certificate.json next to this file
  --emit-input   write dt_bec_input.txt (the C11 verifier's only data source)
  --out PATH     write the certificate to PATH instead of certificate.json
  --quiet        suppress the human summary on stdout
"""

import json
import struct
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
MASK64 = (1 << 64) - 1


def fail(msg):
    raise RuntimeError(msg)


def require(cond, msg):
    if not cond:
        fail(msg)


# ---------------------------------------------------------------------------
# deterministic LCG (shared bit-for-bit with the C11 verifier)
# ---------------------------------------------------------------------------

class LCG:
    def __init__(self, seed):
        self.s = seed & MASK64

    def next(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & MASK64
        return self.s


# ---------------------------------------------------------------------------
# 2-SAT: implication graph, iterative Tarjan SCC, certificates
# ---------------------------------------------------------------------------

def lit_node(l):
    if l > 0:
        return 2 * (l - 1)
    return 2 * (-l - 1) + 1


def clause_edges(clauses):
    adj = {}
    for (a, b) in clauses:
        adj.setdefault(lit_node(-a), []).append(lit_node(b))
        adj.setdefault(lit_node(-b), []).append(lit_node(a))
    return adj


def tarjan_scc(nnodes, adj):
    index = [-1] * nnodes
    low = [0] * nnodes
    onstack = [False] * nnodes
    comp = [-1] * nnodes
    stack = []
    counter = [0]
    ncomp = [0]

    for root in range(nnodes):
        if index[root] != -1:
            continue
        work = [(root, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                index[v] = low[v] = counter[0]
                counter[0] += 1
                stack.append(v)
                onstack[v] = True
            recurse = False
            children = adj.get(v, [])
            i = pi
            while i < len(children):
                w = children[i]
                if index[w] == -1:
                    work[-1] = (v, i + 1)
                    work.append((w, 0))
                    recurse = True
                    break
                if onstack[w] and index[w] < low[v]:
                    low[v] = index[w]
                i += 1
            if recurse:
                continue
            if low[v] == index[v]:
                while True:
                    w = stack.pop()
                    onstack[w] = False
                    comp[w] = ncomp[0]
                    if w == v:
                        break
                ncomp[0] += 1
            work.pop()
            if work:
                pv = work[-1][0]
                if low[v] < low[pv]:
                    low[pv] = low[v]
    return comp, ncomp[0]


def bfs_path(nnodes, adj, src, dst):
    parent = [-1] * nnodes
    parent[src] = src
    queue = [src]
    head = 0
    while head < len(queue):
        v = queue[head]
        head += 1
        if v == dst:
            break
        for w in adj.get(v, []):
            if parent[w] == -1:
                parent[w] = v
                queue.append(w)
    if parent[dst] == -1:
        return None
    path = [dst]
    while path[-1] != src:
        path.append(parent[path[-1]])
    path.reverse()
    return path


def solve_2sat(nvars, clauses):
    nn = 2 * nvars
    adj = clause_edges(clauses)
    comp, _ = tarjan_scc(nn, adj)
    for v in range(nvars):
        if comp[2 * v] == comp[2 * v + 1]:
            p1 = bfs_path(nn, adj, 2 * v, 2 * v + 1)
            p2 = bfs_path(nn, adj, 2 * v + 1, 2 * v)
            if p1 is None or p2 is None:
                fail("SCC contradiction without implication paths")
            return {"sat": False, "var": v, "path_pos": p1, "path_neg": p2}
    assign = [comp[2 * v] < comp[2 * v + 1] for v in range(nvars)]
    return {"sat": True, "assign": assign}


def eval_lit(assign, l):
    v = abs(l) - 1
    val = assign[v]
    return val if l > 0 else not val


def eval_clause(assign, cl):
    return eval_lit(assign, cl[0]) or eval_lit(assign, cl[1])


def verify_sat_cert(nvars, clauses, assign):
    if len(assign) != nvars:
        return False
    return all(eval_clause(assign, cl) for cl in clauses)


def verify_unsat_cert(nvars, clauses, var, path_pos, path_neg):
    adj = clause_edges(clauses)
    edges = set()
    for s, ts in adj.items():
        for t in ts:
            edges.add((s, t))

    def ok_path(path, src, dst):
        if len(path) < 2 or path[0] != src or path[-1] != dst:
            return False
        return all((path[i], path[i + 1]) in edges for i in range(len(path) - 1))

    pos, neg = 2 * var, 2 * var + 1
    return ok_path(path_pos, pos, neg) and ok_path(path_neg, neg, pos)


def brute_sat(nvars, clauses):
    for mask in range(1 << nvars):
        assign = [bool(mask & (1 << v)) for v in range(nvars)]
        if all(eval_clause(assign, cl) for cl in clauses):
            return True
    return False


# ---------------------------------------------------------------------------
# instance construction
# ---------------------------------------------------------------------------

def cycle_collision_clauses(k):
    """C_{2k} + two matchings: block i covers vertices {2i, 2i+1}; choice 0 is
    the matching edge (2i, 2i+1), choice 1 is (2i-1 mod 2k, 2i).  Any two
    choices whose edges share a vertex give one binary clause."""
    m = 2 * k
    opts = []
    for i in range(k):
        opts.append(((2 * i) % m, (2 * i + 1) % m))
        opts.append(((2 * i - 1) % m, (2 * i) % m))
    clauses = []
    for i in range(k):
        for j in range(i + 1, k):
            for ci in (0, 1):
                for cj in (0, 1):
                    e1 = set(opts[2 * i + ci])
                    e2 = set(opts[2 * j + cj])
                    if e1 & e2:
                        l1 = (i + 1) if ci == 0 else -(i + 1)
                        l2 = (j + 1) if cj == 0 else -(j + 1)
                        clauses.append((l1, l2))
    return clauses


def build_twosat_instances():
    inst = []
    inst.append({"id": 0, "nvars": 2, "clauses": cycle_collision_clauses(2)})
    # anchored odd implication cycle: x0 = x1 = x2 = ¬x0 (C6 parity shadow)
    inst.append({"id": 1, "nvars": 3, "clauses": [
        (-1, 2), (1, -2), (-2, 3), (2, -3), (-1, -3), (1, 3)]})
    # forced-transposition chain on 4 blocks (C8 collision gadget + anchor)
    c8 = cycle_collision_clauses(4)
    inst.append({"id": 2, "nvars": 4, "clauses": c8 + [(1, 1), (-4, -4)]})
    inst.append({"id": 3, "nvars": 4, "clauses": c8 + [(1, 1), (4, 4)]})
    rng = LCG(20261213)
    for t in range(26):
        nvars = 2 + (t % 11)
        ncl = 2 + (t * 3) % (3 * nvars)
        cls = []
        for _ in range(ncl):
            a = rng.next() % nvars + 1
            b = rng.next() % nvars + 1
            la = a if rng.next() % 2 == 0 else -a
            lb = b if rng.next() % 2 == 0 else -b
            cls.append((la, lb))
        inst.append({"id": 4 + t, "nvars": nvars, "clauses": cls})
    return inst


def check_twosat(inst):
    results = []
    counterexamples = 0
    for it in inst:
        nv, cls = it["nvars"], it["clauses"]
        if nv > 12:
            fail("2-SAT sweep limited to n <= 12")
        sol = solve_2sat(nv, cls)
        bs = brute_sat(nv, cls)
        match = sol["sat"] == bs
        if not match:
            counterexamples += 1
        if sol["sat"]:
            cert_ok = verify_sat_cert(nv, cls, sol["assign"])
        else:
            cert_ok = verify_unsat_cert(nv, cls, sol["var"],
                                        sol["path_pos"], sol["path_neg"])
        if not cert_ok:
            fail("certificate verification failed on instance %d" % it["id"])
        results.append({"brute_sat": bs, "cert_ok": cert_ok, "id": it["id"],
                        "match": match, "nclauses": len(cls), "nvars": nv,
                        "solver_sat": sol["sat"]})
    return {"cases": results, "counterexamples": counterexamples,
            "pass": sum(1 for r in results if r["match"] and r["cert_ok"]),
            "total": len(results)}


# ---------------------------------------------------------------------------
# Hall deletion threshold
# ---------------------------------------------------------------------------

def hall_deficit(nL, nR, keep):
    worst = 0
    worst_mask = -1
    for mask in range(1, 1 << nL):
        nbr = 0
        cnt = 0
        for u in range(nL):
            if mask & (1 << u):
                cnt += 1
                for r in keep[u]:
                    nbr |= 1 << r
        deficit = cnt - bin(nbr).count("1")
        if deficit > worst:
            worst = deficit
            worst_mask = mask
    return worst, worst_mask


def hall_conditions(q, d, nL, nR, adj, dele):
    left_ok = all(len(adj[u]) >= q for u in range(nL))
    right_deg = [0] * nR
    for u in range(nL):
        for r in adj[u]:
            right_deg[r] += 1
    right_ok = all(x <= d for x in right_deg)
    budget_ok = all(len(dele[u]) <= d for u in range(nL))
    subset_ok = all(set(dele[u]) <= set(adj[u]) for u in range(nL))
    nodup_ok = all(len(set(adj[u])) == len(adj[u]) for u in range(nL))
    return left_ok and right_ok and budget_ok and subset_ok and nodup_ok


def apply_deletion(adj, dele):
    return [[r for r in adj[u] if r not in set(dele[u])] for u in range(len(adj))]


def gen_pattern(adj, d, rng):
    dele = []
    for u in range(len(adj)):
        deg = len(adj[u])
        k = rng.next() % (d + 1)
        chosen = []
        while len(chosen) < k:
            idx = rng.next() % deg
            if idx not in chosen:
                chosen.append(idx)
        dele.append([adj[u][i] for i in chosen])
    return dele


def all_patterns(adj, d):
    from itertools import combinations
    per = []
    for u in range(len(adj)):
        opts = []
        for k in range(d + 1):
            for comb in combinations(range(len(adj[u])), k):
                opts.append([adj[u][i] for i in comb])
        per.append(opts)
    out = []
    for i0 in per[0]:
        if len(per) == 1:
            out.append([i0])
        else:
            for i1 in per[1]:
                if len(per) == 2:
                    out.append([i0, i1])
                else:
                    for i2 in per[2]:
                        out.append([i0, i1, i2])
    return out


def build_hall_cases():
    cases = []
    # campaigns at q = 2d: K_{d,2d}, left degree 2d, right degree d
    cid = 0
    for (q, d, mode, pnum) in [(2, 1, 2, 0), (4, 2, 2, 0),
                               (6, 3, 1, 4096), (8, 4, 1, 4096)]:
        nL, nR = d, 2 * d
        adj = [list(range(nR)) for _ in range(nL)]
        cases.append({"id": cid, "q": q, "d": d, "nL": nL, "nR": nR,
                      "expect_hall": 1, "mode": mode, "pnum": pnum,
                      "seed": 9000 + cid, "adj": adj, "dele": None})
        cid += 1
    # sharp boundary witnesses at q = 2d - 1
    for d in (1, 2, 3, 4):
        q = 2 * d - 1
        nL = d
        nT = d - 1
        nR = nT + d * d
        adj = []
        dele = []
        priv = nT
        for u in range(nL):
            row = list(range(nT)) + list(range(priv, priv + d))
            priv += d
            adj.append(row)
            dele.append(list(range(nT + u * d, nT + (u + 1) * d)))
        cases.append({"id": cid, "q": q, "d": d, "nL": nL, "nR": nR,
                      "expect_hall": 0, "mode": 0, "pnum": 1, "seed": 0,
                      "adj": adj, "dele": dele})
        cid += 1
    return cases


def check_hall_case(c):
    q, d, nL, nR = c["q"], c["d"], c["nL"], c["nR"]
    adj = c["adj"]
    if c["mode"] == 0:
        patterns = [c["dele"]]
    elif c["mode"] == 2:
        patterns = all_patterns(adj, d)
    else:
        rng = LCG(c["seed"])
        patterns = [gen_pattern(adj, d, rng) for _ in range(c["pnum"])]
    worst = 0
    worst_mask = -1
    cond_ok = True
    for dele in patterns:
        if not hall_conditions(q, d, nL, nR, adj, dele):
            cond_ok = False
        keep = apply_deletion(adj, dele)
        deficit, mask = hall_deficit(nL, nR, keep)
        if deficit > worst:
            worst = deficit
            worst_mask = mask
    hall_ok = worst == 0
    passed = cond_ok and (hall_ok == bool(c["expect_hall"]))
    return {"budget_ok": cond_ok, "d": d, "deficit": worst,
            "expect_hall": bool(c["expect_hall"]), "hall_ok": hall_ok,
            "id": c["id"], "nL": nL, "nR": nR, "patterns": len(patterns),
            "q": q, "violating_mask": worst_mask}, passed


def check_hall(cases):
    results = []
    npass = 0
    for c in cases:
        r, ok = check_hall_case(c)
        results.append(r)
        npass += 1 if ok else 0
    return {"cases": results, "pass": npass, "total": len(results)}


# ---------------------------------------------------------------------------
# irreducible 3-way relations
# ---------------------------------------------------------------------------

def majority3(a, b, c):
    return tuple((a[i] + b[i] + c[i]) >= 2 for i in range(3))


def threeway_checks(rel):
    relset = set(rel)
    proj_ok = True
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        seen = {(t[i], t[j]) for t in rel}
        if len(seen) != 4:
            proj_ok = False
    # every unit literal is falsified by some tuple, so no equivalent 2-CNF
    # can contain a unit clause: the binary-clause sweep below is complete
    units_excluded = True
    for l in (1, -1, 2, -2, 3, -3):
        v = abs(l) - 1
        want = l > 0
        if all(t[v] == want for t in rel):
            units_excluded = False
    maj_violation = False
    for a in rel:
        for b in rel:
            for c in rel:
                if majority3(a, b, c) not in relset:
                    maj_violation = True
    # exhaustive sweep over all 2^12 binary-clause subsets on 3 variables.
    # unit clauses are w.l.o.g. excluded: every binary projection is full.
    lits = [1, -1, 2, -2, 3, -3]
    clauses = []
    for i in range(6):
        for j in range(i + 1, 6):
            if lits[i] != -lits[j]:
                clauses.append((lits[i], lits[j]))
    require(len(clauses) == 12, "expected 12 binary clauses on 3 vars")
    no_2cnf = True
    for mask in range(1 << 12):
        sub = [clauses[k] for k in range(12) if mask & (1 << k)]
        sols = set()
        for amask in range(8):
            assign = [bool(amask & (1 << v)) for v in range(3)]
            if all(eval_clause(assign, cl) for cl in sub):
                sols.add(tuple(assign))
        if sols == relset:
            no_2cnf = False
            break
    return proj_ok, maj_violation, no_2cnf, units_excluded


def build_threeway():
    return [
        {"id": 0, "rel": [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]},
        {"id": 1, "rel": [(1, 0, 0), (0, 1, 0), (0, 0, 1)]},
        {"id": 2, "rel": [(0, 0, 1), (0, 1, 0), (0, 1, 1),
                          (1, 0, 0), (1, 0, 1), (1, 1, 0)]},
    ]


def check_threeway(cases):
    results = []
    npass = 0
    for c in cases:
        rel = [tuple(bool(x) for x in t) for t in c["rel"]]
        proj, maj, no2, units = threeway_checks(rel)
        ok = maj and no2 and units
        results.append({"id": c["id"], "maj_violation": maj, "no_2cnf": no2,
                        "ntuples": len(rel), "proj_complete": proj,
                        "units_excluded": units})
        npass += 1 if ok else 0
    return {"cases": results, "pass": npass, "total": len(results)}


# ---------------------------------------------------------------------------
# integer matrices: centered adjacency, trace, discrepancy, spectra
# ---------------------------------------------------------------------------

def mat_mul_vec(mat, v):
    n = len(mat)
    return [sum(mat[i][j] * v[j] for j in range(n)) for i in range(n)]


def centered(mat, n, b):
    return [[n * mat[i][j] - b for j in range(n)] for i in range(n)]


def bareiss_det(rows):
    n = len(rows)
    if n == 0:
        return 1
    a = [list(r) for r in rows]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                if num % prev != 0:
                    fail("Bareiss division not exact")
                a[i][j] = num // prev
            a[i][k] = 0
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def popcount(x):
    return bin(x).count("1")


def disc_pair_list(n, mode, explicit):
    if mode == 0:
        masks = list(range(1 << n))
    else:
        seen = []
        seenset = set()

        def add(m):
            if m not in seenset:
                seenset.add(m)
                seen.append(m)

        for m in range(1 << n):
            if popcount(m) <= 2:
                add(m)
        for i in range(n):
            for j in range(i, n):
                m = 0
                for k in range(i, j + 1):
                    m |= 1 << k
                add(m)
                add(((1 << n) - 1) ^ m)
        masks = seen
    return [(s, t) for s in masks for t in masks]


def matrix_checks(mc):
    n, b, mat = mc["n"], mc["b"], mc["mat"]
    sym = all(mat[i][j] == mat[j][i] for i in range(n) for j in range(n))
    zdiag = all(mat[i][i] == 0 for i in range(n))
    binary = all(mat[i][j] in (0, 1) for i in range(n) for j in range(n))
    rows = [sum(row) for row in mat]
    regular = all(r == b for r in rows)
    M = centered(mat, n, b)
    rowsum_zero = all(sum(row) == 0 for row in M)
    tr = sum(M[i][j] * M[j][i] for i in range(n) for j in range(n))
    tr_expected = n * n * b * (n - b)
    # eigen certificates
    eigen_ok = True
    for (v, lam) in mc["eigen"]:
        Mv = mat_mul_vec(M, v)
        if any(Mv[i] != n * lam * v[i] for i in range(n)):
            eigen_ok = False
    # spectral certificate
    spec = {"lambda_max_sq": -1, "method": "none", "ok": True}
    if mc["spectral"]["method"] == "basis":
        vecs = mc["spectral"]["vecs"]
        lams = mc["spectral"]["lams"]
        ok = len(vecs) == n
        det = bareiss_det(vecs)
        if det == 0:
            ok = False
        for (v, lam) in zip(vecs, lams):
            Mv = mat_mul_vec(M, v)
            if any(Mv[i] != n * lam * v[i] for i in range(n)):
                ok = False
        spec = {"lambda_max_sq": max(l * l for l in lams),
                "method": "basis", "ok": ok, "basis_det": det}
    elif mc["spectral"]["method"] == "minpoly2":
        # M^2 w + n*c1*M w = n^2*c0*w on the (n-1)-dimensional space 1-perp;
        # eigenvalues of C there are roots of x^2 + c1*x - c0 (c1 > 0, c0 > 0).
        # With x_lo < x_hi < 0, p(x_lo) > 0 and p(x_hi) < 0, the dominant root
        # r_min lies in (x_lo, x_hi), so lambda_max(C)^2 = c0 - c1*r_min lies
        # strictly between c0 - c1*x_hi and c0 - c1*x_lo.
        sp = mc["spectral"]
        ws, c1, c0 = sp["vecs"], sp["c1"], sp["c0"]
        x_lo, x_hi = sp["x_lo"], sp["x_hi"]
        ok = len(ws) == n - 1 and c1 > 0 and c0 > 0 and x_lo < x_hi < 0
        M2 = [[sum(M[i][k] * M[k][j] for k in range(n))
               for j in range(n)] for i in range(n)]
        for w in ws:
            if len(w) != n or sum(w) != 0:
                ok = False
            M2w = mat_mul_vec(M2, w)
            Mw = mat_mul_vec(M, w)
            if any(M2w[i] + n * c1 * Mw[i] != n * n * c0 * w[i]
                   for i in range(n)):
                ok = False
        coords = [[w[i] for i in range(1, n)] for w in ws]
        det = bareiss_det(coords)
        if det == 0:
            ok = False
        p_lo = x_lo * x_lo + c1 * x_lo - c0
        p_hi = x_hi * x_hi + c1 * x_hi - c0
        if not (p_lo > 0 and p_hi < 0):
            ok = False
        spec = {"basis_det": det, "lambda_max_sq_lower": c0 - c1 * x_hi,
                "lambda_max_sq_upper": c0 - c1 * x_lo, "method": "minpoly2",
                "ok": ok, "sign_hi": p_hi, "sign_lo": p_lo}
    # discrepancy sweep: D^2 <= lam_sq * |S|(n-|S|) * |T|(n-|T|), where
    # lam_sq is the certified spectral norm squared when available, else the
    # Frobenius upper bound tr(C^2) = b(n-b).
    if spec["ok"] and spec["method"] == "basis":
        lam_sq = spec["lambda_max_sq"]
        rhs_mode = "spectral"
    elif spec["ok"] and spec["method"] == "minpoly2":
        lam_sq = spec["lambda_max_sq_upper"]
        rhs_mode = "spectral_upper"
    else:
        lam_sq = b * (n - b)
        rhs_mode = "frobenius"
    pairs = disc_pair_list(n, mc["pair_mode"], mc.get("pairs", []))
    rowsum_by_t = {}
    max_lhs = 0
    max_rhs = 0
    max_rhs_frob = 0
    equalities = 0
    disc_ok = lam_sq <= b * (n - b)
    for (s, t) in pairs:
        if t not in rowsum_by_t:
            rowsum_by_t[t] = [sum(mat[i][j] for j in range(n) if t & (1 << j))
                              for i in range(n)]
        rs = rowsum_by_t[t]
        e = sum(rs[i] for i in range(n) if s & (1 << i))
        sc, tc = popcount(s), popcount(t)
        lhs = (n * e - b * sc * tc) ** 2
        rhs = lam_sq * sc * (n - sc) * tc * (n - tc)
        rhs_frob = b * (n - b) * sc * (n - sc) * tc * (n - tc)
        if lhs > rhs or rhs > rhs_frob:
            disc_ok = False
        if lhs == rhs and lhs > 0:
            equalities += 1
        max_lhs = max(max_lhs, lhs)
        max_rhs = max(max_rhs, rhs)
        max_rhs_frob = max(max_rhs_frob, rhs_frob)
    # two-hit codegrees
    cg_min = n
    cg_max = 0
    zero_pairs = 0
    for i in range(n):
        for j in range(i + 1, n):
            cg = sum(mat[i][k] * mat[j][k] for k in range(n))
            cg_min = min(cg_min, cg)
            cg_max = max(cg_max, cg)
            if cg == 0:
                zero_pairs += 1
    a = mc["a"]
    bec = {"a": a, "boundary_ok": (a + 1) * (b + 1) <= n + 1,
           "n_plus_1": n + 1, "product": (a + 1) * (b + 1)}
    criterion = {"holds": lam_sq <= (b - 1) * (b - 1),
                 "tau_sq": (b - 1) * (b - 1)}
    res = {"b": b, "bec": bec, "criterion": criterion,
           "disc_checks": len(pairs), "disc_equalities": equalities,
           "disc_lam_sq": lam_sq, "disc_max_lhs": max_lhs,
           "disc_max_rhs": max_rhs, "disc_max_rhs_frob": max_rhs_frob,
           "disc_ok": disc_ok, "disc_rhs_mode": rhs_mode,
           "eigen_count": len(mc["eigen"]),
           "eigen_ok": eigen_ok, "id": mc["id"], "n": n,
           "regular": regular and binary, "rowsum_zero": rowsum_zero,
           "spectral": spec, "symmetric": sym, "trace_actual": tr,
           "trace_expected": tr_expected, "trace_ok": tr == tr_expected,
           "two_hit_max": cg_max, "two_hit_min": cg_min,
           "two_hit_zero_pairs": zero_pairs, "zero_diag": zdiag}
    ok = (sym and zdiag and binary and regular and rowsum_zero
          and tr == tr_expected and eigen_ok and disc_ok and spec["ok"]
          and bec["boundary_ok"])
    return res, ok


def build_matrices():
    ms = []

    def circ(n, dists):
        return [[1 if (i - j) % n in dists or (j - i) % n in dists else 0
                 for j in range(n)] for i in range(n)]

    def cliques(n, k):
        return [[1 if i != j and i // k == j // k else 0
                 for j in range(n)] for i in range(n)]

    # Paley(13): quadratic residues mod 13, SRG(13,6,2,3); on 1-perp the
    # centered adjacency satisfies C^2 + C - 3I = 0, so 5 < lambda_max^2 < 6.
    paley = circ(13, {1, 3, 4, 9, 10, 12})
    ms.append({"id": 0, "n": 13, "b": 6, "a": 1, "mat": paley,
               "eigen": [([1] * 13, 0)],
               "spectral": {"method": "minpoly2", "c1": 1, "c0": 3,
                            "x_lo": -3, "x_hi": -2,
                            "vecs": [[1 if i == k else (-1 if i == 0 else 0)
                                      for i in range(13)] for k in range(1, 13)]},
               "pair_mode": 2, "pairs": []})
    ms.append({"id": 1, "n": 12, "b": 3, "a": 2, "mat": circ(12, {1, 6}),
               "eigen": [([1] * 12, 0),
                         ([1 if i % 2 == 0 else -1 for i in range(12)], -1)],
               "spectral": {"method": "none"}, "pair_mode": 2, "pairs": []})
    ms.append({"id": 2, "n": 8, "b": 3, "a": 1, "mat": circ(8, {1, 4}),
               "eigen": [([1] * 8, 0),
                         ([1 if i % 2 == 0 else -1 for i in range(8)], -1)],
               "spectral": {"method": "none"}, "pair_mode": 0, "pairs": []})
    lift8 = cliques(8, 4)
    vb = [[1] * 8,
          [1, 1, 1, 1, -1, -1, -1, -1],
          [1, -1, 0, 0, 0, 0, 0, 0],
          [0, 1, -1, 0, 0, 0, 0, 0],
          [0, 0, 1, -1, 0, 0, 0, 0],
          [0, 0, 0, 0, 1, -1, 0, 0],
          [0, 0, 0, 0, 0, 1, -1, 0],
          [0, 0, 0, 0, 0, 0, 1, -1]]
    lb = [0, 3, -1, -1, -1, -1, -1, -1]
    ms.append({"id": 3, "n": 8, "b": 3, "a": 1, "mat": lift8,
               "eigen": list(zip(vb, lb)),
               "spectral": {"method": "basis", "vecs": vb, "lams": lb},
               "pair_mode": 0, "pairs": []})
    lift12 = cliques(12, 4)
    vc = [[1] * 12,
          [1, 1, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0],
          [1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1, -1]]
    lc = [0, 3, 3]
    for blk in range(3):
        for k in range(3):
            v = [0] * 12
            v[4 * blk + k] = 1
            v[4 * blk + k + 1] = -1
            vc.append(v)
            lc.append(-1)
    ms.append({"id": 4, "n": 12, "b": 3, "a": 2, "mat": lift12,
               "eigen": list(zip(vc, lc)),
               "spectral": {"method": "basis", "vecs": vc, "lams": lc},
               "pair_mode": 2, "pairs": []})
    ms.append({"id": 5, "n": 11, "b": 4, "a": 1, "mat": circ(11, {1, 2}),
               "eigen": [([1] * 11, 0)],
               "spectral": {"method": "none"}, "pair_mode": 2, "pairs": []})
    return ms


def check_matrices(mats):
    results = []
    npass = 0
    for mc in mats:
        r, ok = matrix_checks(mc)
        results.append(r)
        npass += 1 if ok else 0
    return {"cases": results, "pass": npass, "total": len(results)}


# ---------------------------------------------------------------------------
# binary64 precision trap (the only floating-point excursion)
# ---------------------------------------------------------------------------

def float_bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def build_trap(mats):
    mc = mats[0]
    n, b, mat = mc["n"], mc["b"], mc["mat"]
    M = centered(mat, n, b)
    M2 = [[sum(M[i][k] * M[k][j] for k in range(n)) for j in range(n)]
          for i in range(n)]
    cands = []
    for mask in range(1, 1 << n):
        if popcount(mask) <= 3:
            cands.append([1 if mask & (1 << i) else 0 for i in range(n)])
    for v in cands:
        num = sum(v[i] * M2[i][j] * v[j] for i in range(n) for j in range(n))
        den = n * n * sum(x * x for x in v)
        r = Fraction(num, den)
        fr = float(r)
        thr = Fraction(fr)
        if thr < r:
            exact_gt = num * thr.denominator > thr.numerator * den
            float_le = fr <= float(thr)
            if not (exact_gt and float_le):
                fail("trap construction did not misclassify")
            return {"v": v, "n": n, "b": b, "ray_num": r.numerator,
                    "ray_den": r.denominator, "thr_num": thr.numerator,
                    "thr_den": thr.denominator, "float_bits": float_bits(fr),
                    "exact_gt": exact_gt, "float_le": float_le,
                    "misclassified": True}
    fail("no round-down Rayleigh candidate found")


def check_trap(trap, mats):
    mc = next(m for m in mats if m["n"] == trap["n"] and m["b"] == trap["b"])
    n, b, mat = mc["n"], mc["b"], mc["mat"]
    M = centered(mat, n, b)
    M2 = [[sum(M[i][k] * M[k][j] for k in range(n)) for j in range(n)]
          for i in range(n)]
    v = trap["v"]
    num = sum(v[i] * M2[i][j] * v[j] for i in range(n) for j in range(n))
    den = n * n * sum(x * x for x in v)
    r = Fraction(num, den)
    if r.numerator != trap["ray_num"] or r.denominator != trap["ray_den"]:
        fail("trap Rayleigh quotient mismatch")
    thr = Fraction(trap["thr_num"], trap["thr_den"])
    fr = float(r)
    if Fraction(fr) != thr:
        fail("trap threshold is not the binary64 rounding of the quotient")
    exact_gt = num * thr.denominator > thr.numerator * den
    float_le = fr <= float(thr)
    mis = exact_gt and float_le
    if not mis:
        fail("trap no longer misclassifies")
    return {"exact_gt": exact_gt, "float_bits": float_bits(fr),
            "float_le": float_le, "misclassified": mis,
            "ray_den": r.denominator, "ray_num": r.numerator,
            "thr_den": thr.denominator, "thr_num": thr.numerator}


# ---------------------------------------------------------------------------
# mutant battery
# ---------------------------------------------------------------------------

def build_mutants(inst, hall, mats):
    muts = []
    mid = 0

    def add(kind, payload):
        nonlocal mid
        muts.append({"id": mid, "kind": kind, "payload": payload})
        mid += 1

    sat_insts = [it for it in inst if solve_2sat(it["nvars"], it["clauses"])["sat"]]
    unsat_insts = [it for it in inst
                   if not solve_2sat(it["nvars"], it["clauses"])["sat"]]
    # kind 0: forged SAT assignments (10)
    for t in range(10):
        forged = None
        for k in range(len(sat_insts)):
            it = sat_insts[(t + k) % len(sat_insts)]
            sol = solve_2sat(it["nvars"], it["clauses"])
            for p in range(it["nvars"]):
                pos = (t + p) % it["nvars"]
                bad = list(sol["assign"])
                bad[pos] = not bad[pos]
                if not verify_sat_cert(it["nvars"], it["clauses"], bad):
                    forged = (it, bad)
                    break
            if forged is not None:
                break
        if forged is None:
            fail("no falsifiable SAT assignment found for forgery")
        it, bad = forged
        pay = [it["nvars"], len(it["clauses"])]
        for cl in it["clauses"]:
            pay += [cl[0], cl[1]]
        pay += [1 if x else 0 for x in bad]
        add(0, pay)
    # kind 1: forged UNSAT path pairs (10); mutate exactly one of the two
    # verified implication paths so rejection cannot be vacuous
    for t in range(10):
        it = unsat_insts[t % len(unsat_insts)]
        sol = solve_2sat(it["nvars"], it["clauses"])
        p1 = list(sol["path_pos"])
        p2 = list(sol["path_neg"])
        require(verify_unsat_cert(it["nvars"], it["clauses"], sol["var"],
                                  p1, p2),
                "unmutated UNSAT certificate did not verify")
        target = p1 if t % 2 == 0 else p2
        nn = 2 * it["nvars"]
        if (t // 2) % 2 == 0:
            target[-1] = target[0]
        else:
            mid = len(target) // 2
            target[mid] = (target[mid] + 1) % nn
            if verify_unsat_cert(it["nvars"], it["clauses"], sol["var"],
                                 p1, p2):
                target[-1] = (target[-1] + 1) % nn
        require(not verify_unsat_cert(it["nvars"], it["clauses"], sol["var"],
                                      p1, p2),
                "mutated UNSAT certificate still verified")
        pay = [it["nvars"], len(it["clauses"])]
        for cl in it["clauses"]:
            pay += [cl[0], cl[1]]
        pay += [sol["var"], len(p1)] + p1 + [len(p2)] + p2
        add(1, pay)
    # kind 2: fake Hall claims on sharp witnesses (10)
    sharp = [c for c in hall if c["expect_hall"] == 0]
    for t in range(10):
        c = sharp[t % len(sharp)]
        pay = [c["q"], c["d"], c["nL"], c["nR"]]
        for u in range(c["nL"]):
            pay += [len(c["adj"][u])] + c["adj"][u]
        for u in range(c["nL"]):
            pay += [len(c["dele"][u])] + c["dele"][u]
        add(2, pay)
    # kind 3: non-regular adjacency claiming centered orthogonality (10)
    for t in range(10):
        mc = mats[t % len(mats)]
        mat = [row[:] for row in mc["mat"]]
        i, j = t % mc["n"], (t + 1) % mc["n"]
        if i == j:
            j = (j + 1) % mc["n"]
        mat[i][j] = 1 - mat[i][j]
        pay = [mc["n"], mc["b"]]
        for row in mat:
            pay += row
        add(3, pay)
    # kind 4: sign-flipped / off-by-one discrepancy claims (10), aimed at
    # exact equality cases of the integer discrepancy bound on the lift host
    eq_pairs = [(15, 15), (240, 240), (15, 240), (240, 15), (0, 0),
                (255, 255), (15, 0), (0, 15), (255, 15), (15, 255)]
    for t in range(10):
        mc = mats[3]
        n, b = mc["n"], mc["b"]
        s, tt = eq_pairs[t]
        e = sum(mc["mat"][i][j] for i in range(n) for j in range(n)
                if s & (1 << i) and tt & (1 << j))
        sc, tc = popcount(s), popcount(tt)
        lam_sq = b * b
        lhs = (n * e - b * sc * tc) ** 2
        rhs = lam_sq * sc * (n - sc) * tc * (n - tc)
        if lhs != rhs:
            fail("discrepancy mutant pair is not an equality case")
        delta = -1 if t % 2 == 0 else -2 * rhs - 1
        pay = [n, b]
        for row in mc["mat"]:
            pay += row
        pay += [s, tt, delta, lam_sq]
        add(4, pay)
    # kind 5: off-by-one BEC boundary claims (10)
    boundaries = [(2, 3, 10), (1, 3, 6), (2, 2, 7), (3, 3, 14),
                  (1, 5, 10), (2, 5, 16), (4, 3, 18), (1, 1, 2),
                  (3, 5, 22), (2, 4, 13)]
    for (a, b, n) in boundaries:
        if (a + 1) * (b + 1) <= n + 1:
            fail("boundary mutant actually inside the bound")
        add(5, [a, b, n])
    # kind 6: forged eigenpairs (10)
    for t in range(10):
        mc = mats[3]
        v, lam = mc["eigen"][t % len(mc["eigen"])]
        vv = list(v)
        if t % 2 == 0:
            lam2 = lam + 1
        else:
            lam2 = lam
            vv[t % mc["n"]] += 1
        pay = [mc["n"], mc["b"]]
        for row in mc["mat"]:
            pay += row
        pay += vv + [lam2]
        add(6, pay)
    # kind 7: forged trace values (10)
    for t in range(10):
        mc = mats[t % len(mats)]
        n, b = mc["n"], mc["b"]
        pay = [n, b]
        for row in mc["mat"]:
            pay += row
        pay += [n * n * b * (n - b) + (t + 1)]
        add(7, pay)
    # kind 8: forged 2-SAT verdicts (10)
    for t in range(10):
        it = unsat_insts[t % len(unsat_insts)]
        pay = [it["nvars"], len(it["clauses"]), 1]
        for cl in it["clauses"]:
            pay += [cl[0], cl[1]]
        add(8, pay)
    return muts


def kill_mutant(m):
    """Return True iff the forged claim is correctly rejected."""
    kind, pay = m["kind"], m["payload"]
    pos = 0

    def take():
        nonlocal pos
        v = pay[pos]
        pos += 1
        return v

    def take_matrix():
        n, b = take(), take()
        mat = [[take() for _ in range(n)] for _ in range(n)]
        return n, b, mat

    def take_clauses():
        nv, nc = take(), take()
        cls = [(take(), take()) for _ in range(nc)]
        return nv, cls

    if kind == 0:
        nv, cls = take_clauses()
        assign = [bool(take()) for _ in range(nv)]
        return not verify_sat_cert(nv, cls, assign)
    if kind == 1:
        nv, cls = take_clauses()
        var = take()
        l1 = take()
        p1 = [take() for _ in range(l1)]
        l2 = take()
        p2 = [take() for _ in range(l2)]
        require(pos == len(pay), "trailing payload in mutant kind 1")
        return not verify_unsat_cert(nv, cls, var, p1, p2)
    if kind == 2:
        q, d, nL, nR = take(), take(), take(), take()
        adj = []
        for _ in range(nL):
            k = take()
            adj.append([take() for _ in range(k)])
        dele = []
        for _ in range(nL):
            k = take()
            dele.append([take() for _ in range(k)])
        require(pos == len(pay), "trailing payload in mutant kind 2")
        if not hall_conditions(q, d, nL, nR, adj, dele):
            return False
        keep = apply_deletion(adj, dele)
        deficit, _ = hall_deficit(nL, nR, keep)
        return deficit > 0
    if kind == 3:
        n, b, mat = take_matrix()
        rows = [sum(row) for row in mat]
        if any(r != b for r in rows):
            return True
        M = centered(mat, n, b)
        return any(sum(row) != 0 for row in M)
    if kind == 4:
        n, b, mat = take_matrix()
        s, t, delta, lam_sq = take(), take(), take(), take()
        if lam_sq < 0 or lam_sq > b * (n - b):
            return True
        e = sum(mat[i][j] for i in range(n) for j in range(n)
                if s & (1 << i) and t & (1 << j))
        sc, tc = popcount(s), popcount(t)
        lhs = (n * e - b * sc * tc) ** 2
        rhs = lam_sq * sc * (n - sc) * tc * (n - tc)
        return lhs > rhs + delta
    if kind == 5:
        a, b, n = take(), take(), take()
        return (a + 1) * (b + 1) > n + 1
    if kind == 6:
        n, b, mat = take_matrix()
        v = [take() for _ in range(n)]
        lam = take()
        M = centered(mat, n, b)
        Mv = mat_mul_vec(M, v)
        return any(Mv[i] != n * lam * v[i] for i in range(n))
    if kind == 7:
        n, b, mat = take_matrix()
        claimed = take()
        M = centered(mat, n, b)
        tr = sum(M[i][j] * M[j][i] for i in range(n) for j in range(n))
        return tr != claimed
    if kind == 8:
        nv, nc = take(), take()
        claimed = bool(take())
        cls = [(take(), take()) for _ in range(nc)]
        return brute_sat(nv, cls) != claimed
    fail("unknown mutant kind %d" % kind)


def check_mutants(muts):
    results = []
    killed = 0
    for m in muts:
        k = kill_mutant(m)
        if not k:
            fail("mutant %d (kind %d) survived" % (m["id"], m["kind"]))
        results.append({"id": m["id"], "kind": m["kind"], "killed": k})
        killed += 1 if k else 0
    return {"killed": killed, "results": results, "total": len(results)}


# ---------------------------------------------------------------------------
# input bundle emission (the C verifier's only data source)
# ---------------------------------------------------------------------------

def emit_input(path, inst, hall, tw, mats, trap, muts):
    lines = ["DTBEC 1"]
    lines.append("TWOSAT %d" % len(inst))
    for it in inst:
        lines.append("I %d %d %d" % (it["id"], it["nvars"], len(it["clauses"])))
        for cl in it["clauses"]:
            lines.append("%d %d" % cl)
    lines.append("HALL %d" % len(hall))
    for c in hall:
        lines.append("H %d %d %d %d %d %d %d %d %d" % (
            c["id"], c["q"], c["d"], c["nL"], c["nR"], c["expect_hall"],
            c["mode"], c["pnum"], c["seed"]))
        for row in c["adj"]:
            lines.append(" ".join(str(x) for x in [len(row)] + row))
        if c["mode"] == 0:
            for row in c["dele"]:
                lines.append(" ".join(str(x) for x in [len(row)] + row))
    lines.append("THREEWAY %d" % len(tw))
    for c in tw:
        lines.append("W %d %d" % (c["id"], len(c["rel"])))
        for t in c["rel"]:
            lines.append("%d %d %d" % t)
    lines.append("MATRIX %d" % len(mats))
    for mc in mats:
        lines.append("M %d %d %d %d" % (mc["id"], mc["n"], mc["b"], mc["a"]))
        for row in mc["mat"]:
            lines.append(" ".join(str(x) for x in row))
        lines.append("E %d" % len(mc["eigen"]))
        for (v, lam) in mc["eigen"]:
            lines.append(" ".join(str(x) for x in v + [lam]))
        sp = mc["spectral"]
        if sp["method"] == "none":
            lines.append("S 0 0 0")
        elif sp["method"] == "basis":
            lines.append("S 1 %d 0" % len(sp["vecs"]))
            for (v, lam) in zip(sp["vecs"], sp["lams"]):
                lines.append(" ".join(str(x) for x in v + [lam]))
        else:
            lines.append("S 3 %d %d %d %d %d" % (
                len(sp["vecs"]), sp["c1"], sp["c0"], sp["x_lo"], sp["x_hi"]))
            for v in sp["vecs"]:
                lines.append(" ".join(str(x) for x in v))
        lines.append("P %d" % mc["pair_mode"])
    lines.append("TRAP %d %d" % (trap["n"], trap["b"]))
    lines.append(" ".join(str(x) for x in trap["v"]))
    lines.append("%d %d" % (trap["thr_num"], trap["thr_den"]))
    lines.append("MUTANTS %d" % len(muts))
    for m in muts:
        lines.append("U %d %d %d" % (m["id"], m["kind"], len(m["payload"])))
        lines.append(" ".join(str(x) for x in m["payload"]))
    lines.append("END")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def run_all():
    inst = build_twosat_instances()
    hall = build_hall_cases()
    tw = build_threeway()
    mats = build_matrices()
    trap = build_trap(mats)
    muts = build_mutants(inst, hall, mats)
    if len(muts) < 64:
        fail("mutant battery below 64")
    ts = check_twosat(inst)
    if ts["counterexamples"] != 0:
        fail("2-SAT reduction counterexample found at n <= 12")
    hs = check_hall(hall)
    tws = check_threeway(tw)
    ms = check_matrices(mats)
    tr = check_trap(trap, mats)
    mu = check_mutants(muts)
    all_pass = (ts["pass"] == ts["total"] and hs["pass"] == hs["total"]
                and tws["pass"] == tws["total"] and ms["pass"] == ms["total"]
                and mu["killed"] == mu["total"] and tr["misclassified"])
    if not all_pass:
        fail("battery incomplete: a check did not pass")
    cert = {"hall": hs, "matrix": ms, "mutants": mu, "threeway": tws,
            "trap": tr, "twosat": ts,
            "summary": {"all_pass": all_pass,
                        "hall_pass": hs["pass"], "hall_total": hs["total"],
                        "matrix_pass": ms["pass"], "matrix_total": ms["total"],
                        "mutants_killed": mu["killed"],
                        "mutants_total": mu["total"],
                        "threeway_pass": tws["pass"],
                        "threeway_total": tws["total"],
                        "twosat_counterexamples": ts["counterexamples"],
                        "twosat_pass": ts["pass"], "twosat_total": ts["total"]}}
    return cert, (inst, hall, tw, mats, trap, muts)


def main():
    args = sys.argv[1:]
    quiet = "--quiet" in args
    out = STUDY / "certificate.json"
    if "--out" in args:
        out = Path(args[args.index("--out") + 1])
    cert, data = run_all()
    text = json.dumps(cert, sort_keys=True, separators=(",", ":"))
    out.write_text(text + "\n", encoding="utf-8")
    if "--emit-input" in args:
        emit_input(STUDY / "dt_bec_input.txt", *data)
    if not quiet:
        s = cert["summary"]
        print("twosat %d/%d (counterexamples %d) | hall %d/%d | threeway %d/%d"
              % (s["twosat_pass"], s["twosat_total"],
                 s["twosat_counterexamples"], s["hall_pass"], s["hall_total"],
                 s["threeway_pass"], s["threeway_total"]))
        print("matrix %d/%d | mutants %d/%d killed | trap misclassified=%s"
              % (s["matrix_pass"], s["matrix_total"],
                 s["mutants_killed"], s["mutants_total"],
                 cert["trap"]["misclassified"]))
        print("certificate: %s" % out)


if __name__ == "__main__":
    main()
