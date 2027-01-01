"""Claim 1 (lattices). Two independent exact methods.

Method X (columns): for each n, t decide whether there are columns c1,c2,c3 in (Z/n)^2
with NO nonzero a in [-(t-1),t-1]^3 with sum a_i c_i = 0 mod n.  Uses GL2(Z/n) symmetry on c1
(c1 ~ (d,0), d | n); cross-checked against the symmetry-free search for small n.

Method K (kernel codes): ker(A) mod n is a subgroup C of (Z/n)^k with quotient embeddable in
(Z/n)^R, i.e. quotient rank <= R.  For k-R = 1 this is equivalent to: C contains a cyclic
subgroup <c> with c nonzero mod every prime p | n (rank of quotient mod p = k - dim image of C
in (Z/p)^k).  Shrinking C only raises the min norm, so mu(n,R,k) = max over such c of
lam(<c>), where lam(<c>) = min over j in Z/n of cw(j*c) with cw(0)=n (min nonzero lift norm)
and cw(v) = max_i min(v_i, n - v_i).
"""
import sys
from math import gcd
from itertools import product


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def primes_of(n):
    ps, p, m = [], 2, n
    while p * p <= m:
        if m % p == 0:
            ps.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        ps.append(m)
    return ps


def mu_kernel(n, k):
    """max over c in (Z/n)^k nonzero mod each prime of lam(<c>)  (valid for k-R=1)."""
    ps = primes_of(n)
    best = 0
    for c in product(range(n), repeat=k):
        if any(all(x % p == 0 for x in c) for p in ps):
            continue
        lam = n
        for j in range(1, n):
            w = 0
            for x in c:
                r = (j * x) % n
                r = min(r, n - r)
                if r > w:
                    w = r
            if w < lam:
                lam = w
        if lam > best:
            best = lam
    return best


def exists_cols(n, t, use_sym):
    """exists columns c1,c2,c3 in (Z/n)^2 with no nonzero a in box(t-1) killing them."""
    T = t - 1
    vecs = [(x, y) for x in range(n) for y in range(n)]
    divs = [d for d in range(1, n + 1) if n % d == 0]
    c1s = [(d % n, 0) for d in divs] if use_sym else vecs
    rng = range(-T, T + 1)
    for c1 in c1s:
        for c2 in vecs:
            S = {}
            ok = True
            for a1 in rng:
                for a2 in rng:
                    s = ((a1 * c1[0] + a2 * c2[0]) % n, (a1 * c1[1] + a2 * c2[1]) % n)
                    if s == (0, 0) and (a1, a2) != (0, 0):
                        ok = False
                        break
                    S[s] = 1
                if not ok:
                    break
            if not ok:
                continue
            for c3 in vecs:
                good = True
                for a3 in range(1, T + 1):
                    if ((a3 * c3[0]) % n, (a3 * c3[1]) % n) in S:
                        good = False
                        break
                if good:
                    return True
    return False


def mu_cols(n, use_sym):
    t = 1
    while exists_cols(n, t + 1, use_sym):
        t += 1
    return t


def lam_direct(cols, n, bound):
    """smallest sup norm of nonzero a in Z^k, A a = 0 mod n, searching norms 1..bound."""
    k = len(cols)
    R = len(cols[0])
    for t in range(1, bound + 1):
        for a in product(range(-t, t + 1), repeat=k):
            if max(abs(x) for x in a) != t:
                continue
            if all(sum(a[i] * cols[i][r] for i in range(k)) % n == 0 for r in range(R)):
                return t
    return bound + 1


def iroot_floor(N, k):
    m = 0
    while (m + 1) ** k <= N:
        m += 1
    return m


EXPECT = [1, 1, 2, 2, 2, 3, 4, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6]


def check_a(expect, n_lo, n_hi):
    res = {}
    for n in range(n_lo, n_hi + 1):
        mx = mu_cols(n, True)
        mk = mu_kernel(n, 3)
        if mx != mk:
            return False, "methods disagree n=%d cols=%d kernel=%d" % (n, mx, mk), res
        res[n] = mx
    got = [res[n] for n in range(n_lo, n_hi + 1)]
    exp = expect[n_lo - 2:n_hi - 1]
    if got != exp:
        return False, "mismatch got %s expected %s" % (got, exp), res
    return True, "", res


def main():
    # --- cross-check: symmetric vs symmetry-free column search, n=2..6 (all full) ---
    for n in range(2, 7):
        a = mu_cols(n, True)
        b = mu_cols(n, False)
        if a != b:
            fail("symmetry reduction changes result n=%d: %d vs %d" % (n, a, b))
    print("symmetry-free column search agrees with GL2-reduced search for n=2..6")

    # --- (a) ---
    ok, msg, res = check_a(EXPECT, 2, 20)
    if not ok:
        fail("(a) " + msg)
    print("(a) mu(n,2,3) n=2..20 =", [res[n] for n in range(2, 21)], "(19 of 19 run, both methods)")
    if not (res[8] == 4 and res[9] == 3 and res[8] > res[9]):
        fail("(a) mu(8)>mu(9) fails")

    # must-fail controls for (a)
    bad1 = list(EXPECT)
    bad1[8 - 2] = 3  # claim mu(8)=3
    if check_a(bad1, 2, 20)[0]:
        fail("control1 not rejected")
    bad2 = list(EXPECT)
    bad2[9 - 2] = 4  # claim mu(9)=4
    if check_a(bad2, 2, 20)[0]:
        fail("control2 not rejected")
    print("(a) controls (mu(8)=3, mu(9)=4) rejected")

    # --- (b) ---
    w = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 4)]
    lw = lam_direct(w, 8, 8)
    if lw != 4:
        fail("(b) witness lam=%d, expected 4" % lw)
    print("(b) witness columns over Z/8: lam = 4 (direct enumeration)")
    wbad = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 3)]
    if lam_direct(wbad, 8, 8) >= 4:
        fail("control witness (1,2,3) should have lam<4")
    print("(b) control witness (1,2,3) has lam <", 4, "-> rejected as a >=4 witness")
    m = {n: mu_kernel(n, 4) for n in (7, 8, 9)}
    print("(b) mu(n,3,4) for n=7,8,9 =", m, "(all 7^4,8^4,9^4 generators run)")
    if not (m[8] >= 4 and m[7] < 4 and m[9] < 4):
        fail("(b) claim fails: %s" % m)
    # control: wrong claim 'Z/9 has lam>=4' must be rejected by the same machinery
    if m[9] >= 4:
        fail("control (b) 9 not rejected")
    # control 2: witness test on Z/9 with the same columns reduced: lam<4
    if lam_direct(w, 9, 9) >= 4:
        fail("same columns over Z/9 should have lam<4")
    print("(b) controls: 'Z/9 admits lam>=4' and same columns over Z/9 rejected (lam =",
          lam_direct(w, 9, 9), ")")
    # column-method cross-check of mu(n,3,4)? sample: random columns never beat kernel max
    import random
    rng = random.Random(20261219)
    for _ in range(300):
        n = rng.choice((7, 8, 9))
        cols = [tuple(rng.randrange(n) for _ in range(3)) for _ in range(4)]
        if lam_direct(cols, n, 8) > m[n]:
            fail("random columns exceed kernel max: %s n=%d" % (cols, n))
    print("(b) 300 random column sets (seed 20261219) never exceed kernel-method max")

    # --- (c) Minkowski ---
    cases = [(n, 2, 3, res[n]) for n in range(2, 21)] + [(n, 3, 4, m[n]) for n in (7, 8, 9)]
    strict = []
    for n, R, k, v in cases:
        bound = iroot_floor(n ** R, k)
        if v > bound:
            fail("(c) Minkowski violated n=%d R=%d k=%d mu=%d bound=%d" % (n, R, k, v, bound))
        if v < bound:
            strict.append((n, R, k, v, bound))
    print("(c) Minkowski holds on all %d computed cases; strict (mu<bound) at (n,R,k,mu,bound):" % len(cases))
    print("   ", strict)
    # control: tighter bound floor-1 must be violated somewhere
    viol = [1 for n, R, k, v in cases if v > iroot_floor(n ** R, k) - 1]
    if not viol:
        fail("control (c) bound-1 not violated")
    # control 2: wrong exponent bound floor((n^R)^(1/(k+1))) must be violated somewhere
    viol2 = [1 for n, R, k, v in cases if v > iroot_floor(n ** R, k + 1)]
    if not viol2:
        fail("control (c) wrong exponent not violated")
    print("(c) controls (bound-1, wrong exponent) rejected")
    print("PASS check_001_lattice")


main()
