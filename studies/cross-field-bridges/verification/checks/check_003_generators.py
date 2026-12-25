"""Claim 3 (generators). Exact integer arithmetic; random parts use random.Random(seed)."""
import sys
import random
from itertools import product


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def ev(P, x, mod):
    """Horner; P = coefficient list, lowest degree first."""
    r = 0
    for c in reversed(P):
        r = (r * x + c) % mod
    return r


def mkF(P, c, mod):
    def F(x):
        return (x + c * (1 + x + x * x + 2 * ev(P, x, mod))) % mod
    return F


def walk_return(F, x0, cap):
    """least j>=1 with F^j(x0)=x0 (purely periodic) else None; also visited set."""
    seen = {x0}
    x = F(x0)
    j = 1
    while x != x0:
        if j > cap:
            return None, seen
        seen.add(x)
        x = F(x)
        j += 1
    return j, seen


def cycle_len(F, x0, cap):
    """eventual cycle length from x0 (Brent-free: dict of first-visit times)."""
    first = {}
    x = x0
    j = 0
    while x not in first:
        first[x] = j
        x = F(x)
        j += 1
        if j > cap:
            return None
    return j - first[x]


def claim_a_on(P, k, x0, c=4):
    mod = 1 << k
    F = mkF(P, c, mod)
    per, seen = walk_return(F, x0 % mod, mod)
    if per != (1 << (k - 2)):
        return "period %s != %d (P=%s k=%d x0=%d c=%d)" % (per, 1 << (k - 2), P, k, x0, c)
    if seen != {y for y in range(mod) if y % 4 == x0 % 4}:
        return "visited set wrong"
    return None


def claim_c_on(P, k, x0, c=2):
    mod = 1 << k
    F = mkF(P, c, mod)
    L = cycle_len(F, x0 % mod, mod + 2)
    if L is None or not (L < (1 << (k - 1))):
        return "least period %s not < %d (P=%s k=%d x0=%d c=%d)" % (L, 1 << (k - 1), P, k, x0, c)
    return None


def poly_family():
    fam = [[0], [1], [-1], [3], [0, 1], [0, -1], [5, -7, 3], [0, 0, 1], [1, 1, 1, 1],
           [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [-123456789, 987654321, -5, 77, -1000003],
           [10 ** 20 + 1, -(10 ** 18), 3, 0, 0, -9, 8, 7, 6, 5, 4, 3, 2, 1]]
    return fam


def main():
    fam = poly_family()
    # ---------- (a) ----------
    cnt = 0
    # exhaustive: all P of degree<=3 with coeffs mod 2^(k-3) (8P mod 2^k depends only on that), all seeds
    for k in range(3, 7):
        mod = 1 << k
        cm = 1 << (k - 3)
        for P in product(range(cm), repeat=4):
            for x0 in range(mod):
                r = claim_a_on(list(P), k, x0)
                cnt += 1
                if r:
                    fail("(a) " + r)
    print("(a) exhaustive: k=3..6, all P deg<=3 (coeffs mod 2^(k-3)), all 2^k seeds: %d (P,k,seed) cases" % cnt)
    cnt2 = 0
    for k in range(3, 11):
        for P in fam:
            for x0 in range(1 << k):
                r = claim_a_on(P, k, x0)
                cnt2 += 1
                if r:
                    fail("(a) " + r)
    print("(a) family of %d P (high degree, negative, huge coeffs): k=3..10 all seeds: %d cases" % (len(fam), cnt2))
    rng = random.Random(3003)
    cnt3 = 0
    for k in range(11, 17):
        for P in fam:
            for _ in range(6):
                x0 = rng.randrange(-10 ** 6, 10 ** 6)
                r = claim_a_on(P, k, x0)
                cnt3 += 1
                if r:
                    fail("(a) " + r)
    print("(a) family, k=11..16, 6 random seeds each (seed 3003): %d cases" % cnt3)
    rng = random.Random(777)
    cnt4 = 0
    for _ in range(4000):
        deg = rng.randrange(0, 13)
        P = [rng.randrange(-10 ** 9, 10 ** 9) for _ in range(deg + 1)]
        k = rng.randrange(3, 14)
        x0 = rng.randrange(-10 ** 9, 10 ** 9)
        r = claim_a_on(P, k, x0)
        cnt4 += 1
        if r:
            fail("(a) random counterexample: " + r)
    print("(a) random counterexample search (seed 777): %d random (P,k,x0), none found [sampled]" % cnt4)
    # controls (a)
    if claim_a_on([0], 8, 1, c=2) is None:
        fail("control (a) c=2 not rejected")
    if claim_a_on([0], 8, 1, c=8) is None:
        fail("control (a) c=8 not rejected")
    # B replaced by x+x^2 (always even): period fails
    def claim_a_even():
        k = 8
        mod = 1 << k
        F = lambda x: (x + 4 * (x + x * x)) % mod
        per, _ = walk_return(F, 1, mod)
        return per == (1 << (k - 2))
    if claim_a_even():
        fail("control (a) even-B not rejected")
    print("(a) controls (4->2, 4->8, B->x+x^2) rejected")

    # ---------- (b) ----------
    cb = 0
    for P in list(product(range(4), repeat=4)) + [tuple(p) for p in fam]:
        P = list(P)
        for x0 in range(-8, 24):
            vals = set()
            for y in range(-16, 17):
                x = x0 + 4 * y
                yp = y + 1 * 0 + (1 + x + x * x + 2 * ev(P, x, 1 << 20))  # (F(x)-x)/4 + y with c=4
                vals.add((yp - 5 * y) % 8)
                cb += 1
            if len(vals) != 1:
                fail("(b) not of form 5y+c mod 8: %s" % vals)
            cc = next(iter(vals))
            if cc % 2 == 0:
                fail("(b) c even")
    print("(b) exhaustive P deg<=3 coeffs mod 4 + family, x0 in -8..23, y in -16..16: %d checks" % cb)
    # control: with 2 instead of 4 the induced map isn't 5y+c
    # (x=x0+2y): y' = y + B(x)+2P ; B(x0+2y) = ... 2y*(1+2x0)+4y^2 : coefficient of y is odd-ish not 4 -> not 5y mod 8
    bad = 0
    for x0 in range(8):
        vals = set()
        for y in range(16):
            x = x0 + 2 * y
            vals.add((y + 1 + x + x * x - 5 * y) % 8)
        if len(vals) != 1:
            bad += 1
    if bad == 0:
        fail("control (b) c=2 version not rejected")
    print("(b) control (2 in place of 4, map not 5y+c) rejected")

    # ---------- (c) ----------
    cc = 0
    for k in range(4, 11):
        for P in fam:
            for x0 in range(1 << k):
                r = claim_c_on(P, k, x0)
                cc += 1
                if r:
                    fail("(c) " + r)
    print("(c) family, k=4..10, all seeds: %d cases" % cc)
    rng = random.Random(4004)
    cc2 = 0
    for k in range(11, 16):
        for P in fam:
            for _ in range(5):
                x0 = rng.randrange(-10 ** 6, 10 ** 6)
                r = claim_c_on(P, k, x0)
                cc2 += 1
                if r:
                    fail("(c) " + r)
    print("(c) family, k=11..15, 5 random seeds each (seed 4004): %d cases" % cc2)
    # exhaustive small P for k=4..6
    cc3 = 0
    for k in range(4, 7):
        mod = 1 << k
        for P in product(range(1 << (k - 2)), repeat=3):
            for x0 in range(mod):
                r = claim_c_on(list(P), k, x0)
                cc3 += 1
                if r:
                    fail("(c) " + r)
    print("(c) exhaustive k=4..6, P deg<=2 coeffs mod 2^(k-2), all seeds: %d cases" % cc3)
    rng = random.Random(4005)
    for _ in range(2000):
        P = [rng.randrange(-10 ** 9, 10 ** 9) for _ in range(rng.randrange(1, 12))]
        k = rng.randrange(4, 14)
        r = claim_c_on(P, k, rng.randrange(-10 ** 9, 10 ** 9))
        if r:
            fail("(c) random: " + r)
    print("(c) 2000 random (P,k,x0), seed 4005 [sampled]: none violate")
    # controls (c)
    if claim_c_on([0], 8, 1, c=1) is None and claim_c_on([0], 8, 1, c=1) is None:
        pass
    # x -> x+1 has full period 2^k
    mod = 256
    if cycle_len(lambda x: (x + 1) % mod, 0, mod + 2) < (1 << 7):
        fail("control setup")
    # B replaced by 1: x+2+4P, P=0 : period 2^(k-1)
    L = cycle_len(lambda x: (x + 2) % mod, 0, mod + 2)
    if L < (1 << 7):
        fail("control (c) B->1 not full period")
    print("(c) controls: x->x+1 (period 256) and B->1 (x->x+2, period %d=2^(k-1)) violate the claimed bound -> rejected" % L)

    # ---------- (d) ----------
    def check_d(p, k, a0, c, mult=None):
        if mult is None:
            mult = p
        mod = p ** k
        img = [(x + mult * (a0 + c * (x - pow(x, p, mod)))) % mod for x in range(mod)]
        seen = [False] * mod
        for s in range(mod):
            if seen[s]:
                continue
            x = s
            L = 0
            while not seen[x]:
                seen[x] = True
                x = img[x]
                L += 1
            if x != s:
                return "not purely periodic p=%d k=%d a0=%d c=%d seed=%d" % (p, k, a0, c, s)
            if L != p ** (k - 1):
                return "cycle len %d != %d p=%d k=%d a0=%d c=%d seed=%d" % (L, p ** (k - 1), p, k, a0, c, s)
        return None

    cd = 0
    # exhaustive over all (a0,c) units mod p^(k-1) (map depends on them only mod p^(k-1))
    for p, kmax in ((3, 4), (5, 3), (7, 3), (11, 2)):
        for k in range(2, kmax + 1):
            M = p ** (k - 1)
            for a0 in range(1, M + 1):
                if a0 % p == 0:
                    continue
                for c in range(1, M + 1):
                    if c % p == 0:
                        continue
                    r = check_d(p, k, a0, c)
                    cd += 1
                    if r:
                        fail("(d) " + r)
    print("(d) exhaustive p=3 k<=4, p=5,7 k<=3, p=11 k=2: all unit (a0,c) mod p^(k-1), ALL seeds: %d (p,k,a0,c) maps" % cd)
    rng = random.Random(5005)
    for p in (3, 5, 7, 11):
        for k in (3, 4):
            if p ** k > 15000:
                continue
            for _ in range(3 if p ** k > 5000 else 10):
                a0 = rng.randrange(-10 ** 6, 10 ** 6)
                c = rng.randrange(-10 ** 6, 10 ** 6)
                if a0 % p == 0 or c % p == 0:
                    continue
                r = check_d(p, k, a0, c)
                if r:
                    fail("(d) " + r)
    # p=11,k=4 : 14641 residues allowed too
    for _ in range(3):
        a0, c = rng.randrange(1, 10 ** 6), rng.randrange(1, 10 ** 6)
        if a0 % 11 and c % 11:
            r = check_d(11, 4, a0, c)
            if r:
                fail("(d) " + r)
    print("(d) random large (a0,c), p in {3,5,7,11}, k=3,4 incl. 11^4 (seed 5005), all seeds each")
    # controls (d)
    if check_d(3, 3, 3, 1) is None:
        fail("control (d) a0 divisible by p not rejected")
    if check_d(5, 3, 1, 1, mult=25) is None:
        fail("control (d) prefactor p^2 not rejected")
    if check_d(5, 3, 1, 5) is not None:
        fail("unexpected: c divisible by p breaks period")
    print("(d) controls (p | a0; prefactor p^2) rejected.  Note: p | c (a0 unit) does NOT break the period (hypothesis on c is not needed in tested case)")
    print("PASS check_003_generators")


main()
