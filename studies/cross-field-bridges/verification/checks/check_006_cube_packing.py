#!/usr/bin/env python3
"""Independent clean-room check 006: cube packing / kernel lattices mod n.

Claims C1..C7 (see AUDIT_LOG_006.md).  Standard library only, exact integer
arithmetic only, no floats in any decision.  Prints PASS and exits 0 only if
every check passes.

Definitions: A is an R x k matrix over Z/n (k = R+1 unless stated),
L(A) = {a in Z^k : A a = 0 mod n}, lam(A) = least sup norm of a nonzero
vector of L(A), mu(n,R) = max over A of lam(A).

Reduction used for large n (validated first against reduction-free search):
mu(n,R) = max over c in (Z/n)^k of min over 0<j<n of the largest centred
coordinate of j*c.  By symmetry (sign changes and permutations of the
coordinates of c do not change the inner value) only centred absolute values
in non-decreasing order are scanned.
"""
import sys
import random
from itertools import combinations_with_replacement, product
from math import gcd


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def check(cond, msg):
    if not cond:
        fail(msg)


def expect_reject(name, claim_holds):
    """Control: the claim evaluated here is FALSE; it must be rejected."""
    if claim_holds:
        fail("control accepted a false claim: " + name)
    print("control rejected as required: " + name)


def cent(x, n):
    r = x % n
    return r if 2 * r <= n else n - r


def iroot(a, k):
    """largest t with t**k <= a (exact integers)."""
    t = 1
    while (t + 1) ** k <= a:
        t += 1
    return t


def prime_factors(n):
    ps = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


# ---------------------------------------------------------------- lam of A
def _scan3(cols, n, B):
    (u1, v1), (u2, v2), (u3, v3) = cols
    best = None
    for a1 in range(0, B + 1):
        s1u = a1 * u1
        s1v = a1 * v1
        for a2 in range(-B, B + 1):
            su = s1u + a2 * u2
            sv = s1v + a2 * v2
            for a3 in range(-B, B + 1):
                if (su + a3 * u3) % n == 0 and (sv + a3 * v3) % n == 0:
                    if a1 == 0 and (a2 < 0 or (a2 == 0 and a3 <= 0)):
                        continue
                    nm = max(a1, abs(a2), abs(a3))
                    if best is None or nm < best:
                        best = nm
    return best


def _scanp(cols, n, B, k, R):
    best = None
    for a in product(range(-B, B + 1), repeat=k):
        if not any(a):
            continue
        ok = True
        for r in range(R):
            s = 0
            for i in range(k):
                s += a[i] * cols[i][r]
            if s % n:
                ok = False
                break
        if ok:
            nm = max(abs(x) for x in a)
            if best is None or nm < best:
                best = nm
    return best


def lam_generic(cols, n):
    """exact lam by scanning doubling boxes (no theory used)."""
    k = len(cols)
    R = len(cols[0])
    B = 1
    while True:
        Bc = min(B, n)
        if k == 3 and R == 2:
            best = _scan3(cols, n, Bc)
        else:
            best = _scanp(cols, n, Bc, k, R)
        if best is not None and best <= Bc:
            return best
        if Bc >= n:
            fail("lam_generic found no kernel vector (impossible)")
        B *= 2


# ----------------------------------------------------- reduction machinery
def min_over_j(c, n):
    mn = n
    for j in range(1, n):
        f = 0
        for x in c:
            r = cent(j * x, n)
            if r > f:
                f = r
        if f < mn:
            mn = f
    return mn


def exists(n, k, thr, pc=True):
    """first centred-sorted c with min_j f(jc) > thr, or None (full scan)."""
    h = n // 2
    ps = prime_factors(n)
    for c in combinations_with_replacement(range(h + 1), k):
        if pc:
            ok = True
            for p in ps:
                for x in c:
                    if x % p:
                        break
                else:
                    ok = False
                    break
            if not ok:
                continue
        mn = n
        for j in range(1, h + 1):
            f = 0
            for x in c:
                r = (j * x) % n
                if r + r > n:
                    r = n - r
                if r > f:
                    f = r
            if f <= thr:
                break
            if f < mn:
                mn = f
        else:
            return (c, mn)
    return None


def mu_exact(n, k, seed=None, pc=True):
    """mu(n, k-1) by descent from the volume bound (the bound itself is
    re-checked by a full scan: exists(ub) must be None)."""
    R = k - 1
    ub = iroot(n ** R, k)
    if exists(n, k, ub, pc) is not None:
        fail("volume bound violated at n=%d R=%d" % (n, R))
    if seed is not None and min_over_j(seed, n) == ub:
        return ub
    t = ub
    while t >= 1:
        if exists(n, k, t - 1, pc) is not None:
            return t
        t -= 1
    fail("mu_exact found nothing at n=%d R=%d" % (n, R))


def unit_witness(n, k, target):
    h = n // 2
    for c in combinations_with_replacement(range(h + 1), k):
        if not any(gcd(x, n) == 1 for x in c):
            continue
        ok = True
        for j in range(1, h + 1):
            f = 0
            for x in c:
                r = cent(j * x, n)
                if r > f:
                    f = r
            if f < target:
                ok = False
                break
        if ok:
            return c
    return None


def matrix_from_witness(c, n):
    k = len(c)
    iu = None
    for i in range(k):
        if gcd(c[i], n) == 1:
            iu = i
            break
    w = pow(c[iu], -1, n)
    others = [i for i in range(k) if i != iu]
    R = k - 1
    cols = [None] * k
    for r, i in enumerate(others):
        e = [0] * R
        e[r] = 1
        cols[i] = tuple(e)
    cols[iu] = tuple((-c[i] * w) % n for i in others)
    # c must be in the kernel
    for r in range(R):
        s = 0
        for i in range(k):
            s += c[i] * cols[i][r]
        check(s % n == 0, "witness not in kernel")
    return cols


# --------------------------------------------------- reduction-free search
def half_vecs(k, M):
    out = []
    for a in product(range(-M, M + 1), repeat=k):
        first = 0
        for x in a:
            if x != 0:
                first = x
                break
        if first <= 0:
            continue
        out.append((max(abs(x) for x in a), a))
    out.sort()
    return out


def sign_classes(n, R):
    allc = list(product(range(n), repeat=R))
    cls = set()
    for c in allc:
        neg = tuple((-x) % n for x in c)
        cls.add(min(c, neg))
    return sorted(cls), allc


def brute_maxlam_generic(n, R, L, M, sym=True):
    """max over R x L matrices of lam, scanning half-space vectors by norm."""
    V = half_vecs(L, M)
    cls, allc = sign_classes(n, R)
    it = combinations_with_replacement(cls, L) if sym else product(allc, repeat=L)
    best = 0
    for cols in it:
        for nm, a in V:
            hit = True
            for r in range(R):
                s = 0
                for i in range(L):
                    s += a[i] * cols[i][r]
                if s % n:
                    hit = False
                    break
            if hit:
                if nm > best:
                    best = nm
                break
        else:
            fail("brute: lam exceeds scan cap n=%d R=%d L=%d" % (n, R, L))
    return best


def exists_free_generic(n, R, L, q):
    """is there an R x L matrix with lam >= q?  (scans norms < q only)"""
    V = [(nm, a) for nm, a in half_vecs(L, q - 1) if nm <= q - 1]
    cls, allc = sign_classes(n, R)
    for cols in combinations_with_replacement(cls, L):
        for nm, a in V:
            hit = True
            for r in range(R):
                s = 0
                for i in range(L):
                    s += a[i] * cols[i][r]
                if s % n:
                    hit = False
                    break
            if hit:
                break
        else:
            return True
    return False


def fast_maxlam_R2L3(n, M, triples):
    rng = range(-M, M + 1)
    best = 0
    for c1, c2, c3 in triples:
        d_all = {}
        d_nz = {}
        for a3 in rng:
            key = ((a3 * c3[0]) % n, (a3 * c3[1]) % n)
            aa = abs(a3)
            if key not in d_all or aa < d_all[key]:
                d_all[key] = aa
            if a3 != 0 and (key not in d_nz or aa < d_nz[key]):
                d_nz[key] = aa
        lam = None
        for a1 in range(0, M + 1):
            for a2 in rng:
                if a1 == 0 and a2 < 0:
                    continue
                key = ((-(a1 * c1[0] + a2 * c2[0])) % n,
                       (-(a1 * c1[1] + a2 * c2[1])) % n)
                dd = d_nz if (a1 == 0 and a2 == 0) else d_all
                a3 = dd.get(key)
                if a3 is None:
                    continue
                nm = max(a1, abs(a2), a3)
                if lam is None or nm < lam:
                    lam = nm
        if lam is None or lam > M:
            fail("fast brute: lam above scan cap n=%d" % n)
        if lam > best:
            best = lam
    return best


def brute_R2(n, sym=True):
    cls, allc = sign_classes(n, 2)
    if n <= 8:
        M = n
    else:
        M = iroot(n * n, 3)
    if sym:
        it = combinations_with_replacement(cls, 3)
    else:
        it = product(allc, repeat=3)
    return fast_maxlam_R2L3(n, M, it)


def mu_uncentred_R2(n):
    """CONTROL ONLY: reduction with raw residues instead of centred ones."""
    best = 0
    for c in product(range(n), repeat=3):
        mn = n
        for j in range(1, n):
            f = max((j * x) % n for x in c)
            if f < mn:
                mn = f
        if mn > best:
            best = mn
    return best


# --------------------------------------------- kernels and subgroups (C5)
def kernel_sets(n, R, k):
    els = list(product(range(n), repeat=k))
    zs = {}
    for r in els:
        zs[r] = frozenset(e for e in els
                          if sum(x * y for x, y in zip(r, e)) % n == 0)
    ks = set()
    for rows in combinations_with_replacement(els, R):
        s = zs[rows[0]]
        for r in rows[1:]:
            s = s & zs[r]
        ks.add(s)
    return ks


def all_subgroups(n, k):
    els = list(product(range(n), repeat=k))
    zero = (0,) * k
    start = frozenset([zero])
    seen = {start}
    stack = [start]
    while stack:
        H = stack.pop()
        done = set(H)
        for g in els:
            if g in done:
                continue
            mult = []
            x = zero
            while True:
                mult.append(x)
                x = tuple((a + b) % n for a, b in zip(x, g))
                if x == zero:
                    break
            K = frozenset(tuple((a + b) % n for a, b in zip(h, m))
                          for h in H for m in mult)
            for h in H:
                done.add(tuple((a + b) % n for a, b in zip(h, g)))
            if K not in seen:
                seen.add(K)
                stack.append(K)
    return seen


def criterion(K, n, strong=True):
    ps = prime_factors(n)
    vals = []
    for p in ps:
        vals.append(any(any(x % p for x in e) for e in K))
    return all(vals) if strong else any(vals)


# ------------------------------------------------------------------ tiling
def tile_cells(n, t, pts):
    cnt = [0] * (n ** 3)
    for (k1, k2, k3) in pts:
        for dx in range(t):
            x = (k1 + dx) % n
            for dy in range(t):
                y = (k2 + dy) % n
                base = (x * n + y) * n
                for dz in range(t):
                    cnt[base + (k3 + dz) % n] += 1
    for v in cnt:
        if v != 1:
            return False
    return True


def tile_rows(n, t, pts):
    if t > n:
        return False
    grid = bytearray(n ** 3)
    for (k1, k2, k3) in pts:
        for dx in range(t):
            x = (k1 + dx) % n
            for dy in range(t):
                y = (k2 + dy) % n
                base = (x * n + y) * n
                segs = [(k3, min(t, n - k3))]
                if k3 + t > n:
                    segs.append((0, k3 + t - n))
                for s, ln in segs:
                    if any(grid[base + s:base + s + ln]):
                        return False
                    grid[base + s:base + s + ln] = b"\x01" * ln
    return all(grid)


def kernel_points_generic(cols, n):
    (u1, v1), (u2, v2), (u3, v3) = cols
    pts = []
    for a1 in range(n):
        for a2 in range(n):
            for a3 in range(n):
                if (a1 * u1 + a2 * u2 + a3 * u3) % n == 0 and \
                   (a1 * v1 + a2 * v2 + a3 * v3) % n == 0:
                    pts.append((a1, a2, a3))
    return pts


# ====================================================================== main
C1 = [1, 1, 2, 2, 2, 3, 4, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6,
      6, 6, 6, 6, 7, 8, 9, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10,
      11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13,
      13, 14, 15, 16]
check(len(C1) == 63, "claim list C1 has wrong length")
CLAIM = {n: C1[n - 2] for n in range(2, 65)}


def main():
    # ---------------- reduction validation (C5) --------------------------
    print("== C5 validation: kernels versus subgroup criterion ==")
    for (R, k, nmax) in ((1, 2, 12), (2, 3, 8), (3, 4, 3)):
        for n in range(2, nmax + 1):
            ks = kernel_sets(n, R, k)
            subs = all_subgroups(n, k)
            good = set(K for K in subs if criterion(K, n, True))
            check(good == ks, "criterion mismatch R=%d k=%d n=%d" % (R, k, n))
            for K in ks:
                check(len(K) >= n, "kernel smaller than n")
        print("criterion == kernel set: R=%d k=%d n=2..%d" % (R, k, nmax))
    # control: weakened criterion (nonzero at SOME prime) is not the kernel set
    ks6 = kernel_sets(6, 2, 3)
    weak = set(K for K in all_subgroups(6, 3) if criterion(K, 6, False))
    expect_reject("weak prime criterion at n=6 equals kernel set", weak == ks6)

    print("== C5 validation: reduction versus reduction-free search ==")
    # symmetry justification test: unsymmetrised == symmetrised (R=2)
    for n in range(2, 7):
        a = brute_R2(n, sym=False)
        b = brute_R2(n, sym=True)
        check(a == b, "symmetry changes mu at n=%d" % n)
    print("full n^6 search == symmetric search for n=2..6 (R=2)")
    # lam invariance under column permutation, sign change, row operation
    rnd = random.Random(20261219)
    for n in (7, 8, 9, 10):
        for _ in range(60):
            cols = [(rnd.randrange(n), rnd.randrange(n)) for _ in range(3)]
            l0 = lam_generic(cols, n)
            perm = cols[:]
            rnd.shuffle(perm)
            check(lam_generic(perm, n) == l0, "perm changes lam")
            sg = [rnd.choice((1, -1)) for _ in range(3)]
            sgc = [((s * u) % n, (s * v) % n) for s, (u, v) in zip(sg, cols)]
            check(lam_generic(sgc, n) == l0, "sign changes lam")
            t = rnd.randrange(n)
            rop = [(u, (v + t * u) % n) for (u, v) in cols]
            check(lam_generic(rop, n) == l0, "row op changes lam")
    print("lam invariant under column perm / sign / row op (sampled)")
    # R=2 brute for n=2..14
    mu = {}
    for n in range(2, 15):
        b = brute_R2(n, True)
        r = mu_exact(n, 3)
        check(b == r, "reduction != brute R=2 n=%d (%d vs %d)" % (n, r, b))
        mu[n] = r
    print("reduction == reduction-free search: R=2 n=2..14")
    for n in range(2, 41):
        b = brute_maxlam_generic(n, 1, 2, min(n, iroot(n, 2)))
        r = mu_exact(n, 2)
        check(b == r, "reduction != brute R=1 n=%d" % n)
    print("reduction == reduction-free search: R=1 n=2..40")
    for n in (2, 3):
        b = brute_maxlam_generic(n, 3, 4, min(n, iroot(n ** 3, 4)))
        r = mu_exact(n, 4)
        check(b == r, "reduction != brute R=3 n=%d" % n)
    b = brute_maxlam_generic(2, 4, 5, 1)
    check(b == mu_exact(2, 5), "reduction != brute R=4 n=2")
    print("reduction == reduction-free search: R=3 n=2,3 ; R=4 n=2")
    # prime condition is redundant for the min-over-j formula
    for n in range(2, 31):
        check(mu_exact(n, 3, pc=False) == mu_exact(n, 3, pc=True),
              "prime condition not redundant at n=%d" % n)
    print("dropping the prime condition leaves mu unchanged: R=2 n=2..30")
    # control: uncentred reduction disagrees somewhere in 2..12
    bad = [n for n in range(2, 13) if mu_uncentred_R2(n) != mu[n]]
    expect_reject("uncentred reduction agrees with brute for n=2..12", not bad)

    # ------------------------------ C1, C3, C4 ---------------------------
    print("== C1: mu(n) n=2..64 ==")
    for n in range(2, 65):
        if n not in mu:
            mu[n] = mu_exact(n, 3)
        check(mu[n] == CLAIM[n],
              "C1 value differs at n=%d: claim %d computed %d" % (n, CLAIM[n], mu[n]))
    print("C1 values match for n=2..64")
    wrong = dict(CLAIM)
    wrong[20] += 1
    expect_reject("C1 with n=20 perturbed", all(mu[n] == wrong[n] for n in mu if n <= 64))

    print("== C1 lower bounds by explicit matrices (reduction-free lam) ==")
    nunit = []
    for n in list(range(2, 65)) + [65, 125, 126]:
        if n not in mu:
            continue
        w = unit_witness(n, 3, mu[n])
        if w is None:
            nunit.append(n)
            continue
        cols = matrix_from_witness(w, n)
        check(lam_generic(cols, n) == mu[n], "explicit matrix lam differs n=%d" % n)
    print("explicit A with lam == mu found by direct scan for n=2..64 except n in %s"
          % (nunit,))

    print("== sampled upper bound: random A, n=15..40 ==")
    rnd = random.Random(6006)
    for n in range(15, 41):
        for _ in range(60):
            cols = [(rnd.randrange(n), rnd.randrange(n)) for _ in range(3)]
            check(lam_generic(cols, n) <= mu[n], "random A beats mu at n=%d" % n)
    print("no random A exceeded mu (sampled)")

    print("== C3 ==")
    drops = [n for n in range(2, 64) if mu[n] > mu[n + 1]]
    check(drops == [8, 27], "C3 drops differ: %s" % (drops,))
    mu[65] = mu_exact(65, 3)
    mu[125] = mu_exact(125, 3)
    mu[126] = mu_exact(126, 3)
    check(mu[65] == 14, "mu(65)=%d" % mu[65])
    check(mu[125] == 25, "mu(125)=%d" % mu[125])
    check(mu[126] == 23, "mu(126)=%d" % mu[126])
    print("C3: drops in 2..63 at %s ; mu(65)=%d mu(125)=%d mu(126)=%d"
          % (drops, mu[65], mu[125], mu[126]))
    expect_reject("C3 claim mu(126)=25", mu[126] == 25)

    print("== C4 ==")
    eq = [n for n in range(2, 65) if mu[n] == iroot(n * n, 3)]
    check(all(mu[n] <= iroot(n * n, 3) for n in range(2, 65)), "mu above floor(n^(2/3))")
    check(eq == [2, 4, 5, 7, 8, 10, 11, 14, 18, 26, 27, 30, 31, 63, 64],
          "C4 equality set differs: %s" % (eq,))
    gap2 = [n for n in range(2, 65) if iroot(n * n, 3) - mu[n] >= 2]
    check(gap2 == [23, 24, 37, 42, 47, 53, 54, 55, 56, 59, 60, 61],
          "C4 gap set differs: %s" % (gap2,))
    print("C4 equality set %s" % (eq,))
    print("C4 gap>=2 set %s" % (gap2,))
    expect_reject("C4 with n=63 removed from equality set",
                  eq == [2, 4, 5, 7, 8, 10, 11, 14, 18, 26, 27, 30, 31, 64])

    # ----------------------------------- C2 ------------------------------
    print("== C2 ==")
    for m in range(2, 8):
        n = m ** 3
        cols = [(1, 0), (0, 1), (m, m * m)]
        if m <= 6:
            check(lam_generic(cols, n) == m * m, "C2 lam(m=%d)" % m)
        seed = (n - m, n - m * m, 1)
        check(min_over_j(seed, n) == m * m, "C2 kernel distance m=%d" % m)
        check(mu_exact(n, 3, seed=seed) == m * m, "C2 mu(m^3) m=%d" % m)
    print("C2: lam=m^2 by direct scan m=2..6, kernel distance m=2..7, mu(m^3)=m^2 m=2..7")
    for m in range(2, 7):
        n = m ** 3
        pts = [((-m * j) % n, (-m * m * j) % n, j % n) for j in range(n)]
        check(len(set(pts)) == n, "kernel points not distinct")
        for (a1, a2, a3) in pts:
            check((a1 + m * a3) % n == 0 and (a2 + m * m * a3) % n == 0, "pt not in kernel")
        check(tile_rows(n, m * m, pts), "tiling fails (rows) m=%d" % m)
        if m <= 4:
            check(tile_cells(n, m * m, pts), "tiling fails (cells) m=%d" % m)
        if m <= 3:
            gen = kernel_points_generic([(1, 0), (0, 1), (m, m * m)], n)
            check(sorted(gen) == sorted(pts), "kernel enumeration differs m=%d" % m)
    print("C2 tiling exact: cell counters m=2,3,4; row-slice marking m=2..6; kernel enumeration m=2,3")
    # controls
    expect_reject("tiling with side m^2+1 (m=2)",
                  tile_rows(8, 5, [((-2 * j) % 8, (-4 * j) % 8, j) for j in range(8)]))
    bad_cols = [(1, 0), (0, 1), (3, 10)]
    expect_reject("perturbed third column (3,10) has lam 9",
                  lam_generic(bad_cols, 27) == 9)
    gp = kernel_points_generic(bad_cols, 27)
    expect_reject("perturbed third column tiles with side 9",
                  tile_rows(27, 9, gp))

    # ----------------------------------- C6 ------------------------------
    print("== C6 ==")
    cases = []
    for m in range(2, 9):
        cases.append((1, m))
    for m in range(2, 11):
        cases.append((2, m))
    for m in range(2, 6):
        cases.append((3, m))
    for m in (2, 3):
        cases.append((4, m))
    cases.append((5, 2))
    for (R, m) in cases:
        n = m ** (R + 1)
        c = tuple((-(m ** i)) % n for i in range(1, R + 1)) + (1,)
        d = min_over_j(c, n)
        check(d == m ** R, "C6 distance R=%d m=%d is %d" % (R, m, d))
        # proof steps for every j
        for j in range(1, n):
            v = 0
            while j % (m ** (v + 1)) == 0:
                v += 1
            u = j // (m ** v)
            check(v <= R, "v>R")
            check(u % m != 0, "m divides u")
            idx = R - v
            coord = (c[idx - 1] * j) % n if idx >= 1 else j % n
            check(coord % n == (m ** R * u) % n or coord % n == (-(m ** R) * u) % n,
                  "coordinate identity fails")
            check(cent(coord, n) >= m ** R, "centred size below m^R")
    print("C6 distance == m^R and every proof step holds, cases (R,m): "
          "R=1 m=2..8; R=2 m=2..10; R=3 m=2..5; R=4 m=2,3; R=5 m=2")
    # direct lam of the explicit matrix [I | (m,...,m^R)^T]
    for (R, m) in [(1, mm) for mm in range(2, 9)] + [(2, mm) for mm in range(2, 7)] + [(3, 2)]:
        n = m ** (R + 1)
        cols = []
        for i in range(R):
            e = [0] * R
            e[i] = 1
            cols.append(tuple(e))
        cols.append(tuple(m ** (i + 1) for i in range(R)))
        check(lam_generic(cols, n) == m ** R, "C6 direct lam R=%d m=%d" % (R, m))
    print("C6 direct lam of explicit matrix == m^R: R=1 m=2..8; R=2 m=2..6; R=3 m=2")
    # exact mu at n = m^(R+1): lower bound via the generator, upper via full scan
    for (R, m) in [(1, mm) for mm in range(2, 9)] + [(2, mm) for mm in range(2, 8)] + [(3, 2), (3, 3), (4, 2), (5, 2)]:
        n = m ** (R + 1)
        k = R + 1
        c = tuple((-(m ** i)) % n for i in range(1, R + 1)) + (1,)
        check(mu_exact(n, k, seed=c) == m ** R, "C6 mu R=%d m=%d" % (R, m))
    print("C6 mu(m^(R+1),R) == m^R by full scan: R=1 m=2..8; R=2 m=2..7; R=3 m=2,3; R=4 m=2; R=5 m=2")
    # n below m^(R+1): mu < m^R
    for (R, m) in [(1, mm) for mm in range(2, 9)] + [(2, mm) for mm in range(2, 6)] + [(3, 2), (3, 3), (4, 2)]:
        for n in range(max(2, m ** R), m ** (R + 1)):
            check(exists(n, R + 1, m ** R - 1) is None,
                  "mu(n,R) >= m^R at n=%d R=%d" % (n, R))
    print("C6 mu(n,R) < m^R for m^R <= n < m^(R+1): R=1 m=2..8; R=2 m=2..5; R=3 m=2,3; R=4 m=2")
    # volume bound table check: mu^(k) <= n^R for everything computed
    for n in mu:
        check(mu[n] ** 3 <= n * n, "volume bound broken at n=%d" % n)
    # D_q claim (computed by reduction-free search)
    for (R, m) in [(1, mm) for mm in range(2, 8)] + [(2, 2)]:
        q = m ** R
        for n in range(q, m ** (R + 1) + 1):
            check(exists_free_generic(n, R, R, q), "no free seq of length R: n=%d" % n)
            f1 = exists_free_generic(n, R, R + 1, q)
            check(f1 == (n == m ** (R + 1)), "length R+1 freeness wrong R=%d m=%d n=%d" % (R, m, n))
            if R == 1 or n in (5, 6, 7, 8):
                check(not exists_free_generic(n, R, R + 2, q),
                      "free sequence of length R+2 at R=%d m=%d n=%d" % (R, m, n))
    print("D_q: free of length R always; of length R+1 iff n=m^(R+1); none of length R+2 "
          "(brute, R=1 m=2..7 all n in [m,m^2]; R=2 m=2 n=4..8, L=4 for n=5..8)")
    # controls
    expect_reject("C6 wrong generator (-3,-10,1) has distance 9",
                  min_over_j(((-3) % 27, (-10) % 27, 1), 27) == 9)
    expect_reject("C6 claimed distance m^R+1 for R=2 m=3",
                  min_over_j((24, 18, 1), 27) == 10)
    expect_reject("D_q: free sequence of length R+1 at n<m^(R+1) (R=1 m=3 n=8)",
                  exists_free_generic(8, 1, 2, 3))

    # ----------------------------------- C7 ------------------------------
    print("== C7 ==")
    c7 = [(9, 2, 3), (28, 2, 8), (65, 2, 14), (126, 2, 23), (217, 2, 32),
          (17, 3, 7), (82, 3, 25), (33, 4, 11)]
    for (n, R, val) in c7:
        got = mu_exact(n, R + 1)
        check(got == val, "C7 mu(%d,%d) is %d not %d" % (n, R, got, val))
        base = round_root(n - 1, R + 1)
        check(base ** (R + 1) == n - 1, "n-1 not a power")
        check(got < base ** R, "C7 no drop at n=%d R=%d" % (n, R))
    print("C7 values and drops verified: " +
          ", ".join("mu(%d,%d)=%d" % t for t in c7))
    for m in range(2, 8):
        got = mu_exact(m * m + 1, 2)
        check(got == m, "C7 rank one mu(%d,1)=%d" % (m * m + 1, got))
    print("C7 rank one: mu(m^2+1,1)=m for m=2..7")
    expect_reject("C7 claim of a drop in rank one at m=2 (mu(5,1)<2)",
                  mu_exact(5, 2) < 2)
    expect_reject("C7 wrong value mu(28,2)=9", mu_exact(28, 3) == 9)

    print("PASS check_006: C1-C7 all verified (see log for scope)")


def round_root(a, k):
    return iroot(a, k)


main()
sys.exit(0)
