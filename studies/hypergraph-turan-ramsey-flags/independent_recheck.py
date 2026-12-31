#!/usr/bin/env python3
"""Independent second-method recheck (pure stdlib; shares NO code with the
checker).  Methods deliberately differ from verify_hypergraph_flags.py:

  A. Model completeness, every certificate:
     * labelled admissible r-graphs on [n] are counted by backtracking over
       the r-subsets in lexicographic order with incremental copy pruning;
     * one-vertex extensions are canonicalised within degree classes.
       A separate full-permutation automorphism check runs when n <= 6
       and there are at most 200 models.
     * the sum of orbit sizes must equal the labelled count.
  B. Slack and PSD checks through 400 models by default, or use --full:
     * flags are identified by explicit isomorphism tests against the listed
       flags (no canonical forms), products p(F_i,F_j;G) by brute force over
       ordered root tuples and ordered disjoint extension tuples;
     * PSD by exact LDL^T in REVERSED index order (a symmetric permutation);
     * objective densities by explicit isomorphism tests.

Only int/Fraction arithmetic.  Writes deterministic JSON to stdout.
"""

import hashlib
import itertools
import json
import os
import sys
from fractions import Fraction
from math import comb, factorial

HERE = os.path.dirname(os.path.abspath(__file__))
SLACK_MODEL_LIMIT = 400
if "--full" in sys.argv:
    SLACK_MODEL_LIMIT = 10 ** 6


class Fail(Exception):
    pass


def chk(c, m):
    if not c:
        raise Fail(m)


def lex_subsets(n, r):
    return list(itertools.combinations(range(n), r))


def edgeset_perm(edges, perm):
    return frozenset(tuple(sorted(perm[v] for v in e)) for e in edges)


def full_canon(n, edges):
    """Lexicographically least sorted edge tuple over all n! relabellings."""
    best = None
    for perm in itertools.permutations(range(n)):
        t = tuple(sorted(tuple(sorted(perm[v] for v in e)) for e in edges))
        if best is None or t < best:
            best = t
    return best


def deg_canon(n, edges):
    """(canonical edge tuple, |Aut|): minimum over all relabellings that list
    vertices by increasing degree.  Every automorphism preserves degrees, so
    the number of minimising relabellings is |Aut|."""
    deg = [0] * n
    for e in edges:
        for v in e:
            deg[v] += 1
    cells = [[v for v in range(n) if deg[v] == d] for d in sorted(set(deg))]
    best, cnt = None, 0
    for choice in itertools.product(*[itertools.permutations(c) for c in cells]):
        order = [v for part in choice for v in part]
        perm = [0] * n
        for i, v in enumerate(order):
            perm[v] = i
        t = tuple(sorted(tuple(sorted(perm[v] for v in e)) for e in edges))
        if best is None or t < best:
            best, cnt = t, 1
        elif t == best:
            cnt += 1
    return best, cnt


def aut_count(n, edges):
    es = frozenset(edges)
    return sum(1 for perm in itertools.permutations(range(n)) if edgeset_perm(es, perm) == es)


def copies_of(forbidden, n, r):
    out = set()
    for v, fe in forbidden:
        if v > n:
            continue
        for inj in itertools.permutations(range(n), v):
            out.add(frozenset(tuple(sorted(inj[x] for x in e)) for e in fe))
    return [frozenset(c) for c in out]


def count_labelled(n, r, forbidden):
    subs = lex_subsets(n, r)
    pos = {s: i for i, s in enumerate(subs)}
    cps = copies_of(forbidden, n, r)
    by_top = [[] for _ in subs]
    for c in cps:
        idx = [pos[e] for e in c]
        top = max(idx)
        by_top[top].append(sum(1 << i for i in idx))
    E = len(subs)

    def rec(i, mask):
        if i == E:
            return 1
        tot = rec(i + 1, mask)
        m2 = mask | (1 << i)
        if all((m2 & c) != c for c in by_top[i]):
            tot += rec(i + 1, m2)
        return tot
    return rec(0, 0)


def admissible(edges, cps):
    es = frozenset(edges)
    return all(not c <= es for c in cps)


def regenerate_models(n, r, forbidden):
    """Degree-class canonical forms of extensions."""
    classes = {(): None}
    for k in range(1, n + 1):
        cps = copies_of(forbidden, k, r)
        new = {}
        links = list(itertools.combinations(range(k - 1), r - 1))
        for rep in classes:
            for bits in range(1 << len(links)):
                es = list(rep) + [tuple(sorted(links[i] + (k - 1,))) for i in range(len(links)) if (bits >> i) & 1]
                if not admissible(es, cps):
                    continue
                new.setdefault(deg_canon(k, es)[0], None)
        classes = new
    return sorted(classes)


def iso_fixed(m, k, e1, e2):
    """Is there a bijection fixing 0..k-1 mapping edge set e1 onto e2?"""
    if len(e1) != len(e2):
        return False
    t = frozenset(e2)
    for perm in itertools.permutations(range(k, m)):
        p = list(range(k)) + list(perm)
        if edgeset_perm(e1, p) == t:
            return True
    return False


def ldl_reversed(mat):
    s = len(mat)
    order = list(reversed(range(s)))
    a = [[Fraction(mat[order[i]][order[j]]) for j in range(s)] for i in range(s)]
    rank = 0
    for p in range(s):
        d = a[p][p]
        if d < 0:
            return False, rank
        if d == 0:
            if any(a[p][j] != 0 for j in range(p + 1, s)):
                return False, rank
            continue
        rank += 1
        for i in range(p + 1, s):
            if a[p][i] == 0:
                continue
            l = a[p][i] * Fraction(d.denominator, d.numerator)
            for j in range(p + 1, s):
                a[i][j] -= l * a[p][j]
    return True, rank


def parse_rat(s):
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s))


def recheck(cert):
    r, n = cert["uniformity"], cert["n"]
    forbidden = [(g["vertices"], [tuple(e) for e in g["edges"]]) for g in cert["forbidden"]]
    out = {"id": cert["id"]}
    lab = count_labelled(n, r, forbidden)
    models = regenerate_models(n, r, forbidden)
    auts = [deg_canon(n, list(m))[1] for m in models]
    if n <= 6 and len(models) <= 200:
        chk(auts == [aut_count(n, m) for m in models], "degree-cell |Aut| differs from full |Aut|")
    orbit = sum(factorial(n) // a for a in auts)
    chk(orbit == lab, "orbit sum %d != labelled count %d" % (orbit, lab))
    chk(len(models) == cert["claims"]["models"], "model count differs from certificate claim")
    chk(lab == cert["claims"]["labelled_models"], "labelled count differs from certificate claim")
    out["models"] = len(models)
    out["labelled"] = lab
    if len(models) > SLACK_MODEL_LIMIT:
        out["psd_recheck"] = "skipped"
        out["slack_recheck"] = "skipped (more than %d models)" % SLACK_MODEL_LIMIT
        return out
    bound = parse_rat(cert["bound"])
    # objective
    objs = [(t["graph"]["vertices"], [tuple(e) for e in t["graph"]["edges"]], parse_rat(t["weight"]))
            for t in cert["objective"]]
    objc = [(h, full_canon(h, es), w) for h, es, w in objs]
    blocks = []
    for b in cert["blocks"]:
        k = b["type"]["vertices"]
        tau = frozenset(tuple(e) for e in b["type"]["edges"])
        m = b["flag_vertices"]
        flags = [frozenset(tuple(e) for e in f) for f in b["flags"]]
        q = b["Q"]
        s = len(flags)
        mat = [[0] * s for _ in range(s)]
        for i, row in enumerate(q["upper"]):
            for t, x in enumerate(row):
                mat[i][i + t] = x
                mat[i + t][i] = x
        ok, rank = ldl_reversed(mat)
        chk(ok, "block not PSD (reversed LDL)")
        blocks.append((k, tau, m, flags, mat, q["denominator"]))
    slacks = []
    for es in models:
        eset = frozenset(es)
        val = Fraction(0)
        for h, cf, w in objc:
            c = 0
            for S in itertools.combinations(range(n), h):
                loc = {v: i for i, v in enumerate(S)}
                sub = [tuple(loc[x] for x in e) for e in es if all(x in loc for x in e)]
                if full_canon(h, sub) == cf:
                    c += 1
            val += w * Fraction(c, comb(n, h))
        sos = Fraction(0)
        for k, tau, m, flags, mat, den in blocks:
            acc = 0
            tot = 0
            memo = {}
            for theta in itertools.permutations(range(n), k):
                loc = {v: i for i, v in enumerate(theta)}
                sub = frozenset(tuple(sorted(loc[x] for x in e)) for e in es if all(x in loc for x in e))
                rest = [v for v in range(n) if v not in theta]
                if sub != tau:
                    # still counts toward the normaliser
                    tot += 0
                    continue

                def ident(ext):
                    L = list(theta) + list(ext)
                    lc = {v: i for i, v in enumerate(L)}
                    fe = frozenset(tuple(sorted(lc[x] for x in e)) for e in es if all(x in lc for x in e))
                    if fe in memo:
                        return memo[fe]
                    got = None
                    for fi, f in enumerate(flags):
                        if iso_fixed(m, k, fe, f):
                            got = fi
                            break
                    memo[fe] = got
                    return got
                for A in itertools.permutations(rest, m - k):
                    ia = ident(A)
                    if ia is None:
                        continue
                    rest2 = [v for v in rest if v not in A]
                    for B in itertools.permutations(rest2, m - k):
                        ib = ident(B)
                        if ib is None:
                            continue
                        acc += mat[ia][ib]
            # normaliser over ordered tuples: (n)_k * (n-k)_(m-k) * (n-m)_(m-k)
            norm = factorial(n) // factorial(n - k)
            norm *= factorial(n - k) // factorial(n - m)
            norm *= factorial(n - m) // factorial(n - 2 * m + k)
            sos += Fraction(acc, den * norm)
        if cert["sense"] == "max":
            slacks.append(bound - val - sos)
        else:
            slacks.append(val - sos - bound)
    chk(min(slacks) >= 0, "negative slack found")
    chk(min(slacks) == parse_rat(cert["claims"]["min_slack"]), "min slack differs from claim")
    chk(sum(1 for x in slacks if x == 0) == cert["claims"]["tight_models"], "tight count differs")
    out["psd_recheck"] = "PASS"
    out["slack_recheck"] = "PASS"
    out["min_slack"] = cert["claims"]["min_slack"]
    out["tight_models"] = cert["claims"]["tight_models"]
    return out


def main():
    cdir = os.path.join(HERE, "certificates")
    res = []
    ok = True
    for nm in sorted(os.listdir(cdir)):
        if not nm.endswith(".json"):
            continue
        with open(os.path.join(cdir, nm), "rb") as fh:
            raw = fh.read()
        cert = json.loads(raw.decode("utf-8"))
        try:
            e = recheck(cert)
            e["status"] = "PASS"
        except Fail as exc:
            ok = False
            e = {"id": cert.get("id"), "status": "FAIL", "error": str(exc)}
        e["sha256"] = hashlib.sha256(raw).hexdigest()
        res.append(e)
    rep = {"recheck": "independent_recheck.py", "all_pass": ok, "results": res}
    sys.stdout.write(json.dumps(rep, indent=1, sort_keys=True) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
