#!/usr/bin/env python3
"""independent_recheck.py -- independent re-derivation of the d<=8 classification (zero shared code
with verify_jung_lew_3657.py; different formulation, prime, enumeration and certificates).

  * Rigid cases: the PRIMAL bar-and-joint rigidity matrix R_d(p) of an explicit integer framework
    has rank dN - C(d+1,2) modulo q = 2^31 - 1 (q prime by trial division), hence over Q
    (minor argument), hence K is d-rigid.  Only tuples without a rigid predecessor need this.
  * Flexible cases: re-proved by a DIFFERENT route than the verifier's overlap bound:
      - pair route: deleting every vertex outside parts i, j drops d by one per vertex
        (G subset of cone(G - v) and Whiteley coning), so K_{n_i,n_j} would be (d+n_i+n_j-N)-rigid,
        contradicting the Bolker-Roth theorem;
      - triple route (K_{10,6,4}, d = 8): a reducible quadric l1*l2 in the Gale space Q^11 kills all
        66 same-part products, so they are dependent (checked exactly with Fractions as well).
  * The closed formula of Theorem B is re-implemented and compared on every window tuple.
  * Bolker-Roth sanity: "rigid => Maxwell count" on all pairs a,b <= C(d+2,2)+2, d = 2..8, and exact
    primal-rank certificates for the isostatic boundary graphs K_{d+1, C(d+2,2)-d-1}, d = 2..6.
  * Scope guard (Lemma Q): for d = 2..12 every Maxwell-tight 3/4-part tuple that passes all pairwise
    conditions and splits into two groups of <= m-1 vertices is listed and its reducible quadric is
    checked exactly; such tuples exist for every d = 8..12, so the d <= 8 closed formula (one
    exception) does NOT extend verbatim to d >= 9.
Stdlib only, integers/Fractions only, no bare asserts.
"""
import sys
from fractions import Fraction
from math import comb, isqrt

Q = 2147483647
problems = []
tally = {"ok": 0}


def require(flag, what):
    if flag:
        tally["ok"] += 1
    else:
        problems.append(what)
        print("PROBLEM:", what)


def prime_by_trial(n):
    if n < 2:
        return False
    f = 2
    while f <= isqrt(n):
        if n % f == 0:
            return False
        f += 1 if f == 2 else 2
    return True


def xorshift(state):
    s = state & 0xFFFFFFFF or 2463534242
    while True:
        s ^= (s << 13) & 0xFFFFFFFF
        s ^= s >> 17
        s ^= (s << 5) & 0xFFFFFFFF
        yield s


def ascending_partitions(n, lo):
    """partitions of n into parts >= lo, as ascending tuples."""
    if n == 0:
        return [()]
    res = []
    for first in range(lo, n + 1):
        for tail in ascending_partitions(n - first, first):
            res.append((first,) + tail)
    return res


def k_part_ascending(n, k, lo):
    """partitions of n into exactly k parts >= lo, as ascending tuples."""
    if k == 1:
        return [(n,)] if n >= lo else []
    res = []
    for first in range(lo, n // k + 1):
        for tail in k_part_ascending(n - first, k - 1, first):
            res.append((first,) + tail)
    return res


def canon(parts):
    return tuple(sorted(p for p in parts if p > 0))


def primal_rank_mod_q(parts, d, seed):
    verts = []
    for idx, size in enumerate(parts):
        verts.extend([idx] * size)
    n = len(verts)
    gen = xorshift(seed)
    coords = [[next(gen) % 997 - 498 for _ in range(d)] for _ in range(n)]
    matrix = []
    for a in range(n):
        for b in range(a + 1, n):
            if verts[a] == verts[b]:
                continue
            row = [0] * (d * n)
            for c in range(d):
                diff = (coords[a][c] - coords[b][c]) % Q
                row[a * d + c] = diff
                row[b * d + c] = (Q - diff) % Q
            matrix.append(row)
    # column-pivot elimination, dict of pivot rows keyed by pivot column
    pivots = {}
    for row in matrix:
        r = row
        while True:
            lead = next((i for i, v in enumerate(r) if v), None)
            if lead is None:
                break
            if lead in pivots:
                prow = pivots[lead]
                f = r[lead]
                r = [(x - f * y) % Q for x, y in zip(r, prow)]
                if r[lead]:
                    return -1
            else:
                inv = pow(r[lead], Q - 2, Q)
                pivots[lead] = [(x * inv) % Q for x in r]
                break
    return len(pivots)


def rigid_target(n, d):
    return d * n - comb(d + 1, 2) if n >= d + 1 else comb(n, 2)


def bolker_roth_rigid(a, b, d):
    return min(a, b) >= d + 1 and a + b >= comb(d + 2, 2)


def edge_deficit_ok(parts, d):
    n = sum(parts)
    edges = comb(n, 2) - sum(comb(p, 2) for p in parts)
    return edges >= d * n - comb(d + 1, 2)


# --------------------------------------------------------------- independent closed formula
def theorem_b(d, parts):
    rest = [p for p in parts if p > 1]
    ones = len(parts) - len(rest)
    dd = d
    while dd > 1 and ones > 0:
        ones -= 1
        dd -= 1
    if dd == 1:
        k = len(rest) + ones
        return k >= 2 or sum(rest) + ones <= 1
    n = sum(rest)
    if n == 0:
        return True
    if n <= dd + 1:
        return False
    if not edge_deficit_ok(rest, dd):
        return False
    for x in range(len(rest)):
        for y in range(x + 1, len(rest)):
            r = n - rest[x] - rest[y]
            if dd - r >= 1 and not bolker_roth_rigid(rest[x], rest[y], dd - r):
                return False
    if dd == 8 and sorted(rest) == [4, 6, 10]:
        return False
    return True


# --------------------------------------------------------------- independent certification
proved = {}


def proved_status(d, parts):
    """status from hand-proved rules, or from the certified window table `proved`."""
    parts = canon(parts)
    n = sum(parts)
    if d == 1:
        return len(parts) >= 2 or n <= 1
    if n <= d + 1:
        return max(parts, default=1) == 1
    if parts and parts[0] == 1:
        return proved_status(d - 1, parts[1:])
    if not edge_deficit_ok(parts, d):
        return False
    upper = comb(d + 2, 2) if d >= 3 else 7
    if n >= upper:
        return True
    return proved[(d, parts)]


def reducible_quadric(sizes, group1, m, seed):
    """Reducible-quadric obstruction (Lemma Q).  Gale space Q^m; the parts listed in group1 have
    <= m-1 vectors in total, so they lie in a hyperplane ker(l1); the other parts likewise lie in
    ker(l2).  The symmetric bilinear form q(u,v) = l1(u)l2(v) + l1(v)l2(u) of the quadric l1*l2
    vanishes on every same-part pair.  Returns (q nonzero on the diagonal, #annihilated pairs)."""
    gen = xorshift(seed)
    vecs = [[[Fraction(next(gen) % 41 - 20) for _ in range(m)] for _ in range(s)] for s in sizes]

    def annihilator(span):
        # one nonzero x with span . x = 0 (span has <= m-1 vectors in Q^m)
        rows = [r[:] for r in span]
        piv = []
        rk = 0
        for c in range(m):
            p = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
            if p is None:
                continue
            rows[rk], rows[p] = rows[p], rows[rk]
            pv = rows[rk][c]
            rows[rk] = [v / pv for v in rows[rk]]
            for i in range(len(rows)):
                if i != rk and rows[i][c] != 0:
                    f = rows[i][c]
                    rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
            piv.append(c)
            rk += 1
        free = [c for c in range(m) if c not in piv]
        if not free:
            return None
        x = [Fraction(0)] * m
        x[free[0]] = Fraction(1)
        for i, c in enumerate(piv):
            x[c] = -rows[i][free[0]]
        return x

    g1 = [v for i, part in enumerate(vecs) if i in group1 for v in part]
    g2 = [v for i, part in enumerate(vecs) if i not in group1 for v in part]
    if len(g1) > m - 1 or len(g2) > m - 1:
        return False, 0
    l1 = annihilator(g1)
    l2 = annihilator(g2)
    if l1 is None or l2 is None:
        return False, 0

    def form(u, v):
        lu1 = sum(a * b for a, b in zip(l1, u))
        lv1 = sum(a * b for a, b in zip(l1, v))
        lu2 = sum(a * b for a, b in zip(l2, u))
        lv2 = sum(a * b for a, b in zip(l2, v))
        return lu1 * lv2 + lv1 * lu2

    count = 0
    for part in vecs:
        for i in range(len(part)):
            for j in range(i + 1, len(part)):
                if form(part[i], part[j]) != 0:
                    return False, count
                count += 1
    # positive control: the functional q on Sym^2(Q^m) is nonzero (char 0: q != 0 iff q(w,w) != 0
    # for some w); test random w and the standard basis vectors
    probes = [[Fraction(next(gen) % 41 - 20) for _ in range(m)] for _ in range(3)]
    probes += [[Fraction(int(a == b)) for a in range(m)] for b in range(m)]
    nonzero_q = any(form(w, w) != 0 for w in probes)
    return nonzero_q, count


def isostatic_split_tuples(d, kmax=4):
    """Tuples (parts >= 2, k = 3..kmax) with sum C(n_i,2) = C(m+1,2), m = N-d-1 (Maxwell-tight),
    satisfying every pairwise coning/Bolker-Roth condition, whose parts split into two groups of
    <= m-1 vertices each.  Searched for d+2 <= N <= C(d+2,2)+3.  Returns [(parts, group1)]."""
    out = []
    for n in range(d + 2, comb(d + 2, 2) + 4):
        m = n - d - 1
        for asc in [t for k in range(3, kmax + 1) for t in k_part_ascending(n, k, 2)]:
            if sum(comb(p, 2) for p in asc) != comb(m + 1, 2):
                continue
            pair_fail = False
            for x in range(len(asc)):
                for y in range(x + 1, len(asc)):
                    dd = d - (n - asc[x] - asc[y])
                    if dd >= 1 and not bolker_roth_rigid(asc[x], asc[y], dd):
                        pair_fail = True
            if pair_fail:
                continue
            for mask in range(1, 1 << len(asc)):
                if mask >> (len(asc) - 1) & 1:
                    continue
                s1 = sum(asc[i] for i in range(len(asc)) if mask >> i & 1)
                if s1 <= m - 1 and n - s1 <= m - 1:
                    out.append((asc, tuple(i for i in range(len(asc)) if mask >> i & 1)))
                    break
    return out


def main():
    dmax = 8
    if "--dmax" in sys.argv:
        dmax = int(sys.argv[sys.argv.index("--dmax") + 1])
    print("independent_recheck: primal-rank + coning/Bolker-Roth route, dmax =", dmax)
    require(prime_by_trial(Q), "q prime")
    if problems:
        print("RECHECK: FAIL")
        raise SystemExit(1)
    ok, cnt = reducible_quadric((10, 6, 4), (0,), 11, 99)
    require(ok and cnt == 66 and cnt == comb(12, 2), "reducible quadric for K_{10,6,4}")
    print("  reducible quadric l1*l2 annihilates", cnt, "same-part products of K_{10,6,4} (m=11),"
          " q(w,w) != 0:", ok)
    # 66 products in Sym^2(Q^11) (dim 66) inside the hyperplane ker(q): rank <= 65 < 66
    require(comb(11 + 1, 2) == 45 + 15 + 6 == 66, "K_{10,6,4} is Maxwell-tight in R^8")
    # ---- Bolker-Roth (Jung-Lew Thm 1.3) sanity: (a) rigid => Maxwell count (necessary condition)
    br_bad = 0
    br_n = 0
    for d in range(2, 9):
        top = comb(d + 2, 2) + 2
        for a in range(2, top + 1):
            for b in range(a, top + 1):
                br_n += 1
                if bolker_roth_rigid(a, b, d) and not edge_deficit_ok((a, b), d):
                    br_bad += 1
    require(br_bad == 0, "Bolker-Roth rigid but Maxwell count fails (%d cases)" % br_bad)
    # (b) sharp-boundary rigid certificates: K_{d+1, C(d+2,2)-d-1} is isostatic and has full
    #     primal rank mod q at an explicit integer point, d = 2..6
    for d in range(2, 7):
        a = d + 1
        b = comb(d + 2, 2) - a
        iso = a * b == rigid_target(a + b, d)
        good = any(primal_rank_mod_q((a, b), d, 31337 * d + s) == rigid_target(a + b, d) for s in range(1, 4))
        require(iso and good, "Bolker-Roth boundary witness d=%d K_{%d,%d}" % (d, a, b))
    print("  Bolker-Roth: rigid=>Maxwell on", br_n, "pairs; isostatic boundary K_{d+1,C(d+2,2)-d-1}"
          " rigid by primal rank, d=2..6")
    # ---- scope guard: Maxwell-tight split tuples passing ALL pairwise conditions are flexible
    #      (Lemma Q); they show the d<=8 closed formula needs new exceptions for every d=9..12
    guard_expected = {8: [(4, 6, 10)], 9: [(5, 6, 12)], 10: [(5, 7, 15)], 11: [(7, 7, 13)],
                      12: [(2, 6, 6, 15), (6, 8, 21)]}
    for d in range(2, 13):
        found = isostatic_split_tuples(d)
        tuples = [t for t, _ in found]
        require(tuples == guard_expected.get(d, []), "isostatic split list d=%d %s" % (d, tuples))
        for t, g1 in found:
            n = sum(t)
            require(n < comb(d + 2, 2), "Lemma Q tuple above the window contradicts R4: d=%d %s" % (d, t))
            okq, cq = reducible_quadric(t, g1, n - d - 1, 7 * d + n)
            require(okq and cq == comb(n - d, 2), "Lemma Q exact check d=%d %s" % (d, t))
            # the closed formula (pair conditions + Maxwell + the single d=8 exception) says rigid
            require(theorem_b(d, t) == (d != 8), "closed formula verdict d=%d %s" % (d, t))
        if found:
            print("  Lemma Q d=%d: Maxwell-tight, all pair conditions pass, yet flexible: %s" % (d, tuples))
    print("  => the d<=8 closed formula is NOT valid verbatim for d=9..12 (scope guard)")
    expected = {2: (2, 0), 3: (9, 0), 4: (78, 3), 5: (503, 12), 6: (2744, 36), 7: (14386, 87), 8: (74255, 191)}
    total_wit = 0
    for d in range(2, dmax + 1):
        upper = comb(d + 2, 2) if d >= 3 else 7
        window = []
        for n in range(d + 2, upper):
            for asc in ascending_partitions(n, 2):
                if edge_deficit_ok(asc, d):
                    window.append(canon(asc))
        window.sort(key=lambda t: (sum(t), len(t)))
        flex = wit = 0
        for parts in window:
            claim = theorem_b(d, parts)
            n = sum(parts)
            if not claim:
                # independent flexibility proof
                route = None
                for x in range(len(parts)):
                    for y in range(x + 1, len(parts)):
                        dd = d - (n - parts[x] - parts[y])
                        if dd >= 1 and not bolker_roth_rigid(parts[x], parts[y], dd):
                            route = "pair"
                if route is None and d == 8 and parts == (4, 6, 10):
                    route = "reducible" if ok else None
                require(route is not None, "no independent flexibility proof d=%d %s" % (d, parts))
                proved[(d, parts)] = False
                flex += 1
                continue
            preds = set()
            for i in range(len(parts)):
                lst = list(parts)
                lst[i] -= 1
                preds.add(canon(lst))
                for j in range(i + 1, len(parts)):
                    merged = [parts[l] for l in range(len(parts)) if l != i and l != j] + [parts[i] + parts[j]]
                    preds.add(canon(merged))
            if any(proved_status(d, pr) for pr in preds):
                proved[(d, parts)] = True
                continue
            target = rigid_target(n, d)
            good = False
            for s in range(1, 4):
                if primal_rank_mod_q(parts, d, 1000003 * d + 7777 * n + s) == target:
                    good = True
                    break
            require(good, "primal witness failed d=%d %s" % (d, parts))
            proved[(d, parts)] = True
            wit += 1
        total_wit += wit
        require(expected[d] == (len(window), flex), "counts d=%d %s" % (d, (len(window), flex)))
        print("  d=%d window=%d flexible=%d primal-witnesses=%d" % (d, len(window), flex, wit))
    # sanity: large-N rule, explicit Raymond bipartition for d=3..6 slightly above the window
    for d in range(3, 7):
        upper = comb(d + 2, 2)
        for n in range(upper, upper + 3):
            for asc in ascending_partitions(n, 2):
                if not edge_deficit_ok(asc, d):
                    continue
                parts = sorted(asc, reverse=True)
                found = False
                for mask in range(1, 1 << (len(parts) - 1)):
                    a = sum(parts[i] for i in range(len(parts)) if mask >> i & 1)
                    if bolker_roth_rigid(a, n - a, d):
                        found = True
                        break
                require(found, "Raymond bipartition missing d=%d %s" % (d, parts))
    print("  Raymond merged bipartitions found for all no-singleton Maxwell tuples, d=3..6, N=C(d+2,2)..+2")
    print("total primal witnesses:", total_wit, "checks:", tally["ok"], "problems:", len(problems))
    if problems:
        print("RECHECK: FAIL")
        raise SystemExit(1)
    print("RECHECK: PASS")


if __name__ == "__main__":
    main()
