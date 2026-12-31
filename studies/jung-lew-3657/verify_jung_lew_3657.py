#!/usr/bin/env python3
"""verify_jung_lew_3657.py -- exact, float-free verification of the d<=8 classification of
generically d-rigid complete multipartite graphs K_{n_1,...,n_k} (solved-conjectures #3657).

Stdlib only.  Integer / Fraction arithmetic only.  No bare asserts: every check goes through
check(), and any failure ends with exit status 1.

Usage:  python3 verify_jung_lew_3657.py [--dmax D]      (default D = 8)

What is machine-checked here (the hand proofs are in REPORT.md):
  [G] The Gale/stress identity  rank R_d(p) = dN - C(d+1,2) - c + rank Gale(p), checked exactly
      over Q (Fractions) on sample frameworks.
  [W] For every d in 2..D, every tuple in the finite window W_d is decided by exactly one of:
        PRED : a predecessor (one vertex deleted, or two parts merged) is already proved rigid
               (0-extension / adding edges preserve rigidity);
        FLEX : an elementary overlap certificate (Lemma O) shows the generic same-part Gale
               products are linearly dependent;
        WIT  : an explicit integer Gale witness whose condition matrix has full row rank mod the
               prime p = 2^61-1, so it has full row rank over Q (Lemma G).
      No window tuple is left undecided.
  [F] The decided status agrees with the closed formula of Theorem B on every window tuple and
      on all tuples (singletons included) with N <= C(d+2,2)+2 (d <= 6) or the window (d = 7, 8).
  [B] Bolker-Roth consistency on all bipartite window tuples.
  [D] A SHA-256 digest of the canonical classification table matches the recorded value.
  [S] Scope guard: for d = 9..12 there are Maxwell-tight tuples passing every pairwise condition
      (so the d<=8 closed formula says "rigid") that a 3-part Lemma O certificate proves flexible:
      the triples (12,6,5), (15,7,5), (13,7,7), (21,8,6) and the four-part tuple (15,6,6,2),
      whose certificate is the sub-triple (15,6,6).
      Theorem B is therefore claimed ONLY for 2 <= d <= 8.
"""
import sys
import hashlib
import itertools
from fractions import Fraction
from math import comb

PRIME = (1 << 61) - 1
FAILS = []
NCHECK = [0]


def check(cond, msg):
    NCHECK[0] += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


# ---------------------------------------------------------------- arithmetic helpers
def is_prime_mr(n):
    """Deterministic Miller-Rabin, valid for n < 3.3e24 with these bases."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for q in small:
        if n % q == 0:
            return n == q
    dd, s = n - 1, 0
    while dd % 2 == 0:
        dd //= 2
        s += 1
    for a in small:
        x = pow(a, dd, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rank_mod(rows, p):
    rows = [[x % p for x in r] for r in rows]
    rows = [r for r in rows if any(r)]
    if not rows:
        return 0
    nc = len(rows[0])
    rk = 0
    for col in range(nc):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][col]:
                piv = i
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        pr = [(x * inv) % p for x in rows[rk]]
        rows[rk] = pr
        for i in range(rk + 1, len(rows)):
            f = rows[i][col]
            if f:
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], pr)]
        rk += 1
        if rk == len(rows):
            break
    return rk


def rank_q(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    if not rows:
        return 0
    nc = len(rows[0])
    rk = 0
    for col in range(nc):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][col]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                f = rows[i][col] / pv
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def nullspace_q(mat, ncols):
    """Basis of {x : mat x = 0} over Q."""
    rows = [[Fraction(x) for x in r] for r in mat]
    pivcols = []
    rk = 0
    for col in range(ncols):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][col]
        rows[rk] = [x / pv for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        pivcols.append(col)
        rk += 1
    free = [c for c in range(ncols) if c not in pivcols]
    basis = []
    for fc in free:
        v = [Fraction(0)] * ncols
        v[fc] = Fraction(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -rows[i][fc]
        basis.append(v)
    return basis


def lcg(seed):
    x = seed % (1 << 64)
    while True:
        x = (6364136223846793005 * x + 1442695040888963407) % (1 << 64)
        yield x >> 33


# ---------------------------------------------------------------- graphs and matrices
def labels(ns):
    lab = []
    for i, n in enumerate(ns):
        lab += [i] * n
    return lab


def rigidity_rows(ns, pts):
    lab = labels(ns)
    N = len(lab)
    d = len(pts[0])
    rows = []
    for u in range(N):
        for v in range(u + 1, N):
            if lab[u] != lab[v]:
                r = [0] * (d * N)
                for c in range(d):
                    x = pts[u][c] - pts[v][c]
                    r[d * u + c] = x
                    r[d * v + c] = -x
                rows.append(r)
    return rows


def sym_row(x, y, m):
    out = []
    for a in range(m):
        for b in range(a, m):
            out.append(x[a] * y[a] if a == b else x[a] * y[b] + x[b] * y[a])
    return out


def gale_rows(ns, K):
    """K: list (per vertex, in label order) of Gale vectors; rows k_u (.) k_v for same-part u<v."""
    lab = labels(ns)
    m = len(K[0])
    rows = []
    for u in range(len(lab)):
        for v in range(u + 1, len(lab)):
            if lab[u] == lab[v]:
                rows.append(sym_row(K[u], K[v], m))
    return rows


# ---------------------------------------------------------------- [G] Gale identity over Q
def gale_identity_case(ns, d, seed):
    N = sum(ns)
    g = lcg(seed)
    pts = [[next(g) % 23 - 11 for _ in range(d)] for _ in range(N)]
    rR = rank_q(rigidity_rows(ns, pts))
    # affine dependencies: x with sum x_u = 0 and sum x_u p_u = 0
    A = [[1] * N] + [[pts[u][c] for u in range(N)] for c in range(d)]
    if rank_q(A) != d + 1:
        return None
    basis = nullspace_q(A, N)
    m = len(basis)
    K = [[basis[j][u] for j in range(m)] for u in range(N)]
    c = sum(comb(n, 2) for n in ns)
    rG = rank_q(gale_rows(ns, K)) if c else 0
    return rR, d * N - comb(d + 1, 2) - c + rG, m


# ---------------------------------------------------------------- certificates (Lemma O)
def ub_overlap(sz, m):
    """Upper bound on dim sum_i Sym^2(L_i), L_i generic of dim min(n_i, m) in Q^m (Lemma O)."""
    best = None
    perms = sorted(set(itertools.permutations(sz))) if len(sz) <= 5 else [tuple(sorted(sz, reverse=True))]
    for order in perms:
        tot = 0
        prev = []
        for ni in order:
            a = min(ni, m)
            tot += comb(a + 1, 2)
            g = 0
            for j in prev:
                g = max(g, comb(max(0, a + min(j, m) - m) + 1, 2))
            for j, l in itertools.combinations(prev, 2):
                z1 = max(0, a + min(j, m) - m)
                z2 = max(0, a + min(l, m) - m)
                t = max(0, a + min(j, m) + min(l, m) - 2 * m)
                g = max(g, comb(z1 + 1, 2) + comb(z2 + 1, 2) - comb(t + 1, 2))
            tot -= g
            prev.append(ni)
        best = tot if best is None else min(best, tot)
    return min(best, comb(m + 1, 2))


def overlap_cert(ns, m, tmax=3):
    subs = set()
    for t in range(2, min(len(ns), tmax) + 1):
        for T in itertools.combinations(ns, t):
            subs.add(T)
    for T in sorted(subs):
        if sum(comb(n, 2) for n in T) > ub_overlap(T, m):
            return T
    return None


# ---------------------------------------------------------------- partitions / statuses
def partitions(n, maxpart, minpart):
    if n == 0:
        yield ()
        return
    for f in range(min(n, maxpart), minpart - 1, -1):
        for rest in partitions(n - f, f, minpart):
            yield (f,) + rest


def maxwell_ok(ns, d):
    return sum(comb(x, 2) for x in ns) <= comb(sum(ns) - d, 2)


def window_hi(d):
    """Window W_d is d+2 <= N < window_hi(d) (no singleton parts, Maxwell holds)."""
    return comb(d + 2, 2) if d >= 3 else 7


WIN = {}


def status(d, ns):
    """Rigidity of K_ns in R^d via the hand-proved rules R0-R4, else the window table."""
    ns = tuple(sorted(ns, reverse=True))
    N = sum(ns)
    if d == 1:
        return len(ns) >= 2 or N <= 1                       # R0': 1-rigid = connected
    if N <= d + 1:
        return all(x == 1 for x in ns)                      # R0: small graphs rigid iff complete
    if ns[-1] == 1:
        return status(d - 1, ns[:-1])                       # R1: coning (Whiteley)
    if not maxwell_ok(ns, d):
        return False                                        # R2: Maxwell count
    if N >= window_hi(d):
        return True                                         # R4: Raymond merging + Bolker-Roth
    return WIN[(d, ns)]


def predecessors(ns):
    out = set()
    for i in range(len(ns)):
        x = list(ns)
        x[i] -= 1
        out.add(tuple(sorted([y for y in x if y], reverse=True)))
    for i, j in itertools.combinations(range(len(ns)), 2):
        x = [ns[l] for l in range(len(ns)) if l not in (i, j)] + [ns[i] + ns[j]]
        out.add(tuple(sorted(x, reverse=True)))
    return sorted(out)


def gale_witness(ns, d, seed):
    m = sum(ns) - d - 1
    g = lcg(seed)
    K = [[next(g) % 1000 + 1 for _ in range(m)] for _ in range(sum(ns))]
    rows = gale_rows(ns, K)
    return rank_mod(rows, PRIME) == len(rows)


# ---------------------------------------------------------------- Theorem B closed formula
EXCEPTIONS = {(8, (10, 6, 4))}


def formula(d, ns):
    t = sorted(ns, reverse=True)
    cd = d
    while cd >= 2 and 1 in t:
        t.remove(1)
        cd -= 1
    if cd == 1:
        return len(t) >= 2 or sum(t) <= 1
    N = sum(t)
    if N <= cd + 1:
        return N == 0
    if not maxwell_ok(t, cd):
        return False
    for i, j in itertools.combinations(range(len(t)), 2):
        dij = cd + t[i] + t[j] - N
        if dij >= 1 and t[i] + t[j] < comb(dij + 2, 2):
            return False
    return (cd, tuple(t)) not in EXCEPTIONS


def bolker_roth(a, b, d):
    return a >= d + 1 and b >= d + 1 and a + b >= comb(d + 2, 2)


# ---------------------------------------------------------------- main
EXPECTED = {
    2: (2, 0, 1), 3: (9, 0, 1), 4: (78, 3, 2), 5: (503, 12, 5),
    6: (2744, 36, 11), 7: (14386, 87, 20), 8: (74255, 191, 36),
}
EXPECTED_DIGESTS = {8: "29d85b318fe870486abf336b8829177c7d3967f50f12c9dea004d4602fd83703", 6: "19faea5adc28f8301370f1dceab09e191b402b43fd30aacd830b0e6b1321addd"}


def main():
    dmax = 8
    if "--dmax" in sys.argv:
        dmax = int(sys.argv[sys.argv.index("--dmax") + 1])
    print("verify_jung_lew_3657: exact classification check, dmax =", dmax)
    check(is_prime_mr(PRIME), "2^61-1 prime")

    # [G] Gale identity, exact over Q
    for ns, d, seed in [((2, 2, 2), 3, 1), ((3, 3), 2, 2), ((4, 4), 3, 3), ((3, 3, 1), 3, 4),
                        ((5, 2, 2), 3, 5), ((4, 3, 2), 4, 6), ((3, 3, 3), 5, 7), ((2, 2, 2, 2), 4, 8)]:
        res = gale_identity_case(ns, d, seed)
        check(res is not None and res[0] == res[1],
              "Gale identity %s d=%d -> %s" % (ns, d, res))
        print("  [G] K%s d=%d: rank R=%d, Gale-predicted=%d, m=%d" % (ns, d, res[0], res[1], res[2]))

    table = []
    for d in range(2, dmax + 1):
        nwin = npred = nflex = nwit = 0
        flex, wits, tsz = [], [], {}
        for N in range(d + 2, window_hi(d)):
            m = N - d - 1
            for ns in sorted(partitions(N, N, 2), key=len):
                if not maxwell_ok(ns, d):
                    continue
                nwin += 1
                if any(status(d, x) for x in predecessors(ns)):
                    WIN[(d, ns)] = True
                    npred += 1
                    continue
                T = overlap_cert(ns, m)
                if T is not None:
                    WIN[(d, ns)] = False
                    nflex += 1
                    flex.append(ns)
                    tsz[len(T)] = tsz.get(len(T), 0) + 1
                    continue
                ok = False
                for s in range(3):
                    if gale_witness(ns, d, 7919 * d + 104729 * N + s):
                        ok = True
                        wits.append((ns, s))
                        break
                check(ok, "window tuple undecided d=%d %s" % (d, ns))
                WIN[(d, ns)] = True
                nwit += 1
        # [F] formula agreement on the window
        bad = [ns for (dd, ns) in WIN if dd == d and WIN[(dd, ns)] != formula(dd, ns)]
        check(not bad, "formula mismatch d=%d %s" % (d, bad[:5]))
        # [B] Bolker-Roth on bipartite window tuples
        badbr = [ns for (dd, ns) in WIN if dd == d and len(ns) == 2 and WIN[(dd, ns)] != bolker_roth(ns[0], ns[1], d)]
        check(not badbr, "Bolker-Roth mismatch d=%d %s" % (d, badbr[:5]))
        # [F] formula agreement with full rule-based status, singletons included
        Ntop = window_hi(d) + 2 if d <= 6 else window_hi(d) - 1
        nfull = 0
        for N in range(1, Ntop + 1):
            for ns in partitions(N, N, 1):
                nfull += 1
                if status(d, ns) != formula(d, ns):
                    check(False, "status/formula mismatch d=%d %s" % (d, ns))
        nontriv = [ns for ns in flex if len(ns) >= 3]
        print("  [W] d=%d window=%d pred-rigid=%d flexible=%d witnesses=%d certT=%s full-check=%d"
              % (d, nwin, npred, nflex, nwit, sorted(tsz.items()), nfull))
        print("      k>=3 flexible window tuples:", nontriv)
        print("      witness tuples:", [w[0] for w in wits])
        if d in EXPECTED:
            check(EXPECTED[d] == (nwin, nflex, nwit), "expected counts d=%d %s" % (d, (nwin, nflex, nwit)))
        table.append((d, nwin, npred, tuple(flex), tuple(wits)))

    # [B] Bolker-Roth on all bipartite K_{a,b}, a,b>=2, up to two past the window (rules R2/R4 + window)
    for d in range(2, dmax + 1):
        for N in range(4, window_hi(d) + 3):
            for a in range(2, N - 1):
                b = N - a
                if b >= 2 and a >= b:
                    check(status(d, (a, b)) == bolker_roth(a, b, d), "Bolker-Roth d=%d (%d,%d)" % (d, a, b))
    # named examples (the d = 3 cases need the d = 3 window table, so guard them)
    if dmax >= 3:
        check(status(3, (2, 2, 2)) is True, "K222 rigid in R^3")
        check(status(3, (4, 4)) is False, "K44 flexible in R^3")
    check(status(2, (2, 2, 2)) is True, "K222 rigid in R^2")
    if dmax >= 6:
        check(status(6, (8, 6, 2)) is False and status(6, (7, 7, 2)) is False, "d=6 tripartite flexible pair")
    if dmax >= 8:
        check(status(8, (10, 6, 4)) is False, "K_{10,6,4} flexible in R^8")
        check(overlap_cert((10, 6, 4), 11, 3) == (10, 6, 4), "K_{10,6,4} needs the 3-part certificate")
        check(overlap_cert((10, 6, 4), 11, 2) is None, "no 2-part certificate for K_{10,6,4}")
    # scope guard (always run): beyond d = 8 the closed formula of Theorem B is NOT valid verbatim.
    # Each tuple below is Maxwell-tight and passes every pairwise condition (formula -> rigid), yet a
    # 3-part Lemma O certificate proves it flexible.  For the four-part tuple (15,6,6,2) the
    # certificate is the sub-triple (15,6,6).
    for dd, t, cert in [(9, (12, 6, 5), (12, 6, 5)), (10, (15, 7, 5), (15, 7, 5)),
                        (11, (13, 7, 7), (13, 7, 7)), (12, (21, 8, 6), (21, 8, 6)),
                        (12, (15, 6, 6, 2), (15, 6, 6))]:
        mm = sum(t) - dd - 1
        check(sum(comb(x, 2) for x in t) == comb(mm + 1, 2) and formula(dd, t) is True
              and overlap_cert(t, mm, 2) is None and overlap_cert(t, mm, 3) == cert,
              "scope guard d=%d %s" % (dd, t))
        print("  [S] d=%d K%s: Maxwell-tight, formula says rigid, Lemma O (3 parts) proves flexible" % (dd, t))

    digest = hashlib.sha256(repr(table).encode()).hexdigest()
    print("classification-table sha256:", digest)
    if dmax in EXPECTED_DIGESTS:
        check(digest == EXPECTED_DIGESTS[dmax], "table digest")
    print("checks:", NCHECK[0], "failures:", len(FAILS))
    if FAILS:
        print("RESULT: FAIL")
        raise SystemExit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
