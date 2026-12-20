#!/usr/bin/env python3
"""check_007_cliff.py: clean-room checks of the cliff theorem (Theorem 1),
the left-neighbour theorem (Theorem 2) and the finite Claim 3.

Exact integer arithmetic only. Standard library only. Deterministic.
Every check failure prints a line starting "FAIL" and exits 1.
The last line is "PASS ..." and the exit code is 0 only if all checks pass.

Conventions. A code is C = <c> in (Z/n)^k with c of order n, k = R + 1.
|x| is the centred absolute value of a residue. distance(C) is the minimum
over nonzero g in C of max_i |g_i|. mu(n, R) is the largest distance.

Two distance engines that share no code are used:
  engine A: walk the multiples j*c, j = 1..n//2, and take the sup norm;
            search over canonical generators (coordinates in [0, n//2],
            sorted), which is valid because per-coordinate negation and
            coordinate permutation are isometries of the centred norm.
  engine B: list the elements of C as a set and look for a nonzero integer
            vector of sup norm < T in the box whose residue is in the set;
            search over every generator in (Z/n)^k with no reduction.
"""
import sys
from itertools import combinations_with_replacement, product
from math import gcd


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def say(msg):
    print(msg)


# ---------------------------------------------------------------- engine A
def cabs(r, n):
    r %= n
    return r if 2 * r <= n else n - r


def csigned(r, n):
    r %= n
    return r if 2 * r <= n else r - n


def a_dist_at_least(c, n, T):
    """True iff every nonzero multiple j*c has some |coordinate| >= T."""
    if T <= 0:
        return True
    hi = n - T
    for j in range(1, n // 2 + 1):
        for ci in c:
            r = (j * ci) % n
            if T <= r <= hi:
                break
        else:
            return False
    return True


def a_distance(c, n):
    best = n
    for j in range(1, n // 2 + 1):
        mx = 0
        for ci in c:
            v = cabs(j * ci, n)
            if v > mx:
                mx = v
        if mx < best:
            best = mx
    return best


def a_canon(n, k, lastmin=0):
    h = n // 2
    for last in range(max(lastmin, 0), h + 1):
        for rest in combinations_with_replacement(range(last + 1), k - 1):
            c = rest + (last,)
            g = n
            for x in c:
                g = gcd(g, x)
            if g == 1:
                yield c


def a_exists(n, k, T):
    """Engine A: is there a code with distance >= T? Returns a witness or None."""
    for c in a_canon(n, k, lastmin=T):
        if a_dist_at_least(c, n, T):
            return c
    return None


def a_mu(n, k):
    best = 0
    wit = None
    for c in a_canon(n, k):
        if c[-1] <= best:
            continue
        if a_dist_at_least(c, n, best + 1):
            best = a_distance(c, n)
            wit = c
    return best, wit


def a_mu_full(n, k):
    """Engine A distance but no symmetry reduction (all generators)."""
    best = 0
    for c in product(range(n), repeat=k):
        g = n
        for x in c:
            g = gcd(g, x)
        if g != 1:
            continue
        d = a_distance(c, n)
        if d > best:
            best = d
    return best


# ---------------------------------------------------------------- engine B
def b_elements(c, n):
    out = set()
    cur = tuple(0 for _ in c)
    for _ in range(n):
        out.add(cur)
        cur = tuple((cur[i] + c[i]) % n for i in range(len(c)))
    return out


def b_has_distance(c, n, T, box_cache):
    S = b_elements(c, n)
    if len(S) != n:
        return None  # not of order n
    for v in box_cache[(n, T, len(c))]:
        if v in S:
            return False
    return True


def b_box(n, T, k):
    out = []
    for v in product(range(-(T - 1), T), repeat=k):
        if any(v):
            out.append(tuple(x % n for x in v))
    return out


def b_exists(n, k, T):
    cache = {(n, T, k): b_box(n, T, k)}
    for c in product(range(n), repeat=k):
        r = b_has_distance(c, n, T, cache)
        if r:
            return c
    return None


# ------------------------------------------------- Step 5 exact inequality
def step5_parts(R, m):
    t = m ** R
    n = m * t + 1
    X = m ** (R + 1)
    if t % m != 0:
        fail("t not divisible by m R=%d m=%d" % (R, m))
    Lt = (m - 1) * (t ** R - (m - 1) * n ** (R - 1))
    Rt = (t - t // m) * (t - 1) ** (R - 1)
    DX = m * X ** (R - 1) - (m - 1) * (X + 1) ** (R - 1) - (X - m) ** (R - 1)
    return t, n, X, Lt, Rt, DX


def check_step5():
    cnt = 0
    for R in range(1, 11):
        for m in range(2, 61):
            t, n, X, Lt, Rt, DX = step5_parts(R, m)
            if Rt != (m - 1) * (X - m) ** (R - 1):
                fail("identity (t-t/m)(t-1)^(R-1) = (m-1)(X-m)^(R-1) R=%d m=%d" % (R, m))
            if t ** R != m * X ** (R - 1):
                fail("identity t^R = m X^(R-1) R=%d m=%d" % (R, m))
            if Lt - Rt != (m - 1) * DX:
                fail("D_t = (m-1) D_X R=%d m=%d" % (R, m))
            if R == 1:
                if Lt != Rt or DX != 0:
                    fail("R=1 equality m=%d" % m)
            else:
                if not (Lt > Rt):
                    fail("Step5 t-form not strict R=%d m=%d" % (R, m))
                if not (DX > 0):
                    fail("Step5 X-form not strict R=%d m=%d" % (R, m))
                # integer sufficient condition for s < ln(m/(m-1))/(m+1)
                # via ln(m/(m-1)) >= 1/m:  (R-1)(m+1) < m^R
                if not ((R - 1) * (m + 1) < m ** R):
                    fail("range condition R=%d m=%d" % (R, m))
                if not (t ** R - (m - 1) * n ** (R - 1) > 0):
                    fail("needed count not positive R=%d m=%d" % (R, m))
            cnt += 1
    say("step5: %d (R,m) pairs, R=1..10, m=2..60: identities hold, strict for R>=2, equality for R=1" % cnt)


# ---------------------------------------------- slicing bound on packings
def max_disjoint_squares_at_least(n, t, target):
    """Is there a set of `target` pairwise disjoint t x t half-open squares in
    the torus (Z/n)^2? First square fixed at the origin (translation)."""
    def disjoint(p, q):
        for a, b in zip(p, q):
            r = (a - b) % n
            if t <= r <= n - t:
                return True
        return False
    pos = [(x, y) for x in range(n) for y in range(n)]
    first = (0, 0)
    cand0 = [p for p in pos if p != first and disjoint(p, first)]

    def rec(chosen, cand, need):
        if need == 0:
            return True
        for idx, p in enumerate(cand):
            rest = [q for q in cand[idx + 1:] if disjoint(p, q)]
            if len(rest) + 1 < need:
                continue
            if rec(chosen + [p], rest, need - 1):
                return True
        return False
    return rec([first], cand0, target - 1)


def check_slicing():
    for (n, t, m) in [(9, 4, 2), (17, 8, 2), (33, 16, 2)]:
        bound = (n * (n // t)) // t
        if n // t != m or bound != m * m:
            fail("N_1 or N_2 bound mismatch n=%d t=%d" % (n, t))
        if max_disjoint_squares_at_least(n, t, bound + 1):
            fail("slicing bound violated n=%d t=%d bound=%d" % (n, t, bound))
        if not max_disjoint_squares_at_least(n, t, bound):
            fail("expected packing of size bound n=%d t=%d" % (n, t))
        say("slicing d=2: n=%d t=%d no %d disjoint squares (bound %d)" % (n, t, bound + 1, bound))


# ---------------------------------------- class structure, pair counting
def classes_rank(c_tail, n, t):
    """c = (1, a_1..a_R). Classes of B = [0,n) x [0,t)^R modulo K, labelled by
    (y_i - a_i x) mod n. Returns dict label -> list of points."""
    R = len(c_tail)
    cls = {}
    for x in range(n):
        for ys in product(range(t), repeat=R):
            lab = tuple((ys[i] - c_tail[i] * x) % n for i in range(R))
            cls.setdefault(lab, []).append((x,) + ys)
    return cls


def brute_pairs(cls, n, t):
    tot = 0
    for pts in cls.values():
        cnt = {}
        for p in pts:
            cnt[p[0]] = cnt.get(p[0], 0) + 1
        for x, v in cnt.items():
            tot += v * cnt.get((x + t) % n, 0)
    return tot


def formula_pairs(c_tail, n, t):
    prod_ = n
    for a in c_tail:
        e = abs(csigned(t * a, n))
        if e > t - 1:
            return 0
        prod_ *= (t - e)
    return prod_


def check_rank1_lemmas():
    lines = []
    for m in range(2, 9):
        t = m
        n = m * m + 1
        codes = set()
        ngen = 0
        for c in product(range(n), repeat=2):
            if gcd(gcd(c[0], c[1]), n) != 1:
                continue
            if not a_dist_at_least(c, n, t):
                continue
            ngen += 1
            if gcd(c[0], n) != 1 or gcd(c[1], n) != 1:
                fail("rank1 m=%d c=%s has a non-unit coordinate" % (m, c))
            elems = [((j * c[0]) % n, (j * c[1]) % n) for j in range(n)]
            for coord in range(2):
                f = [0] * n
                for g in elems:
                    f[g[coord]] += 1
                if any(v != 1 for v in f):
                    fail("rank1 f != 1 m=%d c=%s" % (m, c))
                for z in range(n):
                    w = sum(f[(z + i) % n] for i in range(t))
                    if w != t:
                        fail("rank1 window m=%d c=%s z=%d" % (m, c, z))
            a = (c[1] * pow(c[0], -1, n)) % n
            cls = classes_rank((a,), n, t)
            if len(cls) != n:
                fail("rank1 class count m=%d c=%s" % (m, c))
            for pts in cls.values():
                if len(pts) != m:
                    fail("rank1 class not full m=%d c=%s" % (m, c))
                xs = sorted(p[0] for p in pts)
                gaps = sorted([xs[i + 1] - xs[i] for i in range(m - 1)] + [xs[0] + n - xs[-1]])
                if gaps != [t] * (m - 1) + [t + 1]:
                    fail("rank1 gap pattern m=%d c=%s gaps=%s" % (m, c, gaps))
            eta = csigned(t * a, n)
            bp = brute_pairs(cls, n, t)
            if bp != n * (t - abs(eta)):
                fail("rank1 pair count m=%d c=%s" % (m, c))
            if bp < (m - 1) * n:
                fail("rank1 pair lower bound m=%d" % m)
            if m * abs(eta) < t or abs(eta) != 1:
                fail("rank1 eta m=%d c=%s eta=%d" % (m, c, eta))
            codes.add(frozenset(elems))
        if ngen == 0:
            fail("rank1 m=%d no code of distance m (expected (1,m))" % m)
        lines.append("m=%d n=%d gens=%d codes=%d" % (m, n, ngen, len(codes)))
        if len(codes) != 2:
            fail("rank1 m=%d expected exactly the two codes <(1,m)>,<(1,-m)>, got %d" % (m, len(codes)))
    say("rank1 lemmas (n=m^2+1, every code of distance >= m): " + "; ".join(lines))


def check_rank2_step34():
    for m in (2, 3):
        t = m * m
        n = m ** 3 + 1
        needed = (m - 1) * n * (t * t - (m - 1) * n)
        if needed <= 0:
            fail("needed count m=%d" % m)
        nall = 0
        nunit = 0
        nbig = 0
        nsmall = 0
        maxbig = 0
        for a in range(n):
            for b in range(n):
                cls = classes_rank((a, b), n, t)
                bp = brute_pairs(cls, n, t)
                fp = formula_pairs((a, b), n, t)
                if bp != fp:
                    fail("rank2 pair formula m=%d a=%d b=%d brute=%d formula=%d" % (m, a, b, bp, fp))
                nall += 1
                if gcd(a, n) != 1 or gcd(b, n) != 1:
                    continue
                nunit += 1
                e1 = csigned(t * a, n)
                e2 = csigned(t * b, n)
                if e1 == 0 or e2 == 0:
                    fail("rank2 eta zero for unit pair m=%d" % m)
                # m*(t c) = -c
                if (m * t) % n != n - 1:
                    fail("m t != -1 mod n")
                if m * abs(e1) >= t or m * abs(e2) >= t:
                    nbig += 1
                    if fp > maxbig:
                        maxbig = fp
                    if not (fp < needed):
                        fail("rank2 count not below needed m=%d a=%d b=%d" % (m, a, b))
                else:
                    nsmall += 1
                    if a_dist_at_least((1, a, b), n, t):
                        fail("rank2 small-eta code reaches t m=%d a=%d b=%d" % (m, a, b))
        say("rank2 n=%d t=%d: pair formula = brute count for all %d (a,b); unit pairs %d: "
            "%d with some |eta|>=t/m (max count %d < needed %d), %d with all |eta|<t/m (all distance < t)"
            % (n, t, nall, nunit, nbig, maxbig, needed, nsmall))


# ----------------------------------------------------------- Theorem 1
def check_theorem1():
    cases = [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (4, 2), (3, 3)]
    out = []
    for (R, m) in cases:
        t = m ** R
        n = m ** (R + 1) + 1
        mu, wit = a_mu(n, R + 1)
        if not (mu < t):
            fail("Theorem 1 R=%d m=%d mu=%d t=%d" % (R, m, mu, t))
        if a_exists(n, R + 1, t) is not None:
            fail("Theorem 1 witness found R=%d m=%d" % (R, m))
        out.append("(R=%d,m=%d) n=%d mu=%d<%d" % (R, m, n, mu, t))
    # existence-only searches (canonical generators with largest coordinate >= t)
    for (R, m) in [(2, 6), (5, 2)]:
        t = m ** R
        n = m ** (R + 1) + 1
        if a_exists(n, R + 1, t) is not None:
            fail("Theorem 1 witness found R=%d m=%d" % (R, m))
        out.append("(R=%d,m=%d) n=%d no code reaches %d" % (R, m, n, t))
    # engine B at the smallest case
    if b_exists(9, 3, 4) is not None:
        fail("engine B: code of distance 4 at n=9 rank 2")
    if b_exists(9, 3, 3) is None:
        fail("engine B: no code of distance 3 at n=9 rank 2 (engine A says mu=3?)")
    say("theorem1 exhaustive (engine A): " + "; ".join(out))
    say("theorem1 engine B: n=9 rank 2 has distance 3 but not 4")


# ----------------------------------------------------------- Theorem 2
def check_theorem2():
    for m in range(2, 1001):
        n = m ** 3 - 1
        if not ((m * m - 1) ** 3 <= n * n < (m * m) ** 3):
            fail("volume floor m=%d" % m)
        if n * n - (m * m - 1) ** 3 != 3 * m ** 4 - 2 * m ** 3 - 3 * m ** 2 + 2:
            fail("volume difference identity m=%d" % m)
    gl = []
    for m in range(2, 13):
        n = m ** 3 - 1
        c = (1, m, m * m)
        lo, hi = m * m - 1, m ** 3 - m * m
        for j in range(1, n):
            d2, d1, d0 = j // (m * m), (j // m) % m, j % m
            rots = [d2 * m * m + d1 * m + d0, d1 * m * m + d0 * m + d2, d0 * m * m + d2 * m + d1]
            prods = [(j * ci) % n for ci in c]
            if sorted(rots) != sorted(prods) or rots[0] != prods[0] or rots[1] != prods[1] or rots[2] != prods[2]:
                fail("digit rotation m=%d j=%d" % (m, j))
            if not any(lo <= r <= hi for r in rots):
                fail("no rotation in range m=%d j=%d" % (m, j))
        d = a_distance(c, n)
        if d != m * m - 1:
            fail("generator distance m=%d d=%d" % (m, d))
        gl.append(d)
    ex = []
    for m in range(2, 6):
        n = m ** 3 - 1
        mu, wit = a_mu(n, 3)
        if mu != m * m - 1:
            fail("Theorem 2 exhaustive m=%d mu=%d" % (m, mu))
        ex.append("mu(%d,2)=%d" % (n, mu))
    if b_exists(7, 3, 3) is None or b_exists(7, 3, 4) is not None:
        fail("engine B Theorem 2 m=2")
    say("theorem2: volume floor ok m=2..1000; generator (1,m,m^2) distance m^2-1 for m=2..12: %s" % gl)
    say("theorem2 exhaustive: " + ", ".join(ex) + "; engine B agrees at n=7")


# ------------------------------------------------------------- Claim 3
def check_claim3(mu_cache):
    rows = []
    for m in range(2, 6):
        row = []
        for q in range(2, m * m + 1):
            n = m * q
            if n not in mu_cache:
                mu_cache[n] = a_mu(n, 3)[0]
            got = mu_cache[n] >= q
            pred = (q <= (m - 1) * m) or (q == m * m)
            if got != pred:
                fail("Claim 3 m=%d q=%d mu(%d,2)=%d pred=%s" % (m, q, n, mu_cache[n], pred))
            row.append("%d:%d" % (q, mu_cache[n]))
        rows.append("m=%d [q:mu(mq,2)] " % m + " ".join(row))
    # engine B on the small instances
    for (m, q) in [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3)]:
        n = m * q
        got = b_exists(n, 3, q) is not None
        pred = (q <= (m - 1) * m) or (q == m * m)
        if got != pred:
            fail("Claim 3 engine B m=%d q=%d" % (m, q))
    for r in rows:
        say("claim3 " + r)
    say("claim3 engine B agrees for (m,q) in (2,2),(2,3),(2,4),(3,2),(3,3)")


# ------------------------------------------ cross-check of the reduction
def check_reduction(mu_cache):
    for n in range(2, 11):
        full = a_mu_full(n, 3)
        red = a_mu(n, 3)[0]
        if full != red:
            fail("symmetry reduction rank2 n=%d full=%d red=%d" % (n, full, red))
        if n in mu_cache and mu_cache[n] != red:
            fail("cache mismatch n=%d" % n)
    for n in range(2, 30):
        if a_mu_full(n, 2) != a_mu(n, 2)[0]:
            fail("symmetry reduction rank1 n=%d" % n)
    say("reduction: canonical search = full search for rank 2 n=2..10 and rank 1 n=2..29")


# ------------------------------------------------------------- controls
def controls():
    rejected = []
    # C1: strict Step 5 inequality at R=1 must fail (it is an equality).
    ok = True
    for m in range(2, 61):
        t, n, X, Lt, Rt, DX = step5_parts(1, m)
        if not (Lt > Rt):
            ok = False
    if ok:
        fail("control C1 accepted")
    rejected.append("C1 strict Step5 at R=1")
    # C2: Theorem 1 extended to R=1 (mu(m^2+1,1) < m) must fail at m=2..6.
    for m in range(2, 7):
        if a_exists(m * m + 1, 2, m) is None:
            fail("control C2 accepted at m=%d" % m)
    rejected.append("C2 cliff at R=1")
    # C3: mu(7,2) >= 4 must fail (both engines).
    if a_exists(7, 3, 4) is not None or b_exists(7, 3, 4) is not None:
        fail("control C3 accepted")
    rejected.append("C3 mu(7,2)>=4")
    # C4: shifted pair formula n*prod(t-|eta|+1) must disagree with brute count at n=9.
    n, t = 9, 4
    agree = True
    for a in range(n):
        for b in range(n):
            cls = classes_rank((a, b), n, t)
            bp = brute_pairs(cls, n, t)
            wrong = n
            for x in (a, b):
                wrong *= (t - abs(csigned(t * x, n)) + 1)
            if bp != wrong:
                agree = False
    if agree:
        fail("control C4 accepted")
    rejected.append("C4 shifted pair formula")
    # C5: Claim 3 with q = (m-1)m + 1 positive must fail for m = 3 (n = 21).
    if a_exists(21, 3, 7) is not None:
        fail("control C5 accepted")
    rejected.append("C5 mu(21,2)>=7")
    # C6: perturbed generator (1, m, m^2+1) mod m^3-1 must miss m^2-1 for m=3..6.
    for m in range(3, 7):
        n = m ** 3 - 1
        if a_dist_at_least((1, m, m * m + 1), n, m * m - 1):
            fail("control C6 accepted at m=%d" % m)
    rejected.append("C6 perturbed generator")
    say("controls rejected as required: " + ", ".join(rejected))
    return len(rejected)


def main():
    mu_cache = {}
    check_step5()
    check_slicing()
    check_rank1_lemmas()
    check_rank2_step34()
    check_theorem1()
    check_theorem2()
    check_claim3(mu_cache)
    check_reduction(mu_cache)
    nc = controls()
    print("PASS check_007_cliff: all checks passed, %d controls rejected" % nc)
    sys.exit(0)


if __name__ == "__main__":
    main()
