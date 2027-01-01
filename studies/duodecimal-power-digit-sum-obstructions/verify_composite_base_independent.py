"""Independent exact oracle for the composite-base digit-sum theorems.

Zero shared code with the primary verifiers: every algorithm here is an
independent re-implementation (own digit sums, own root tests, own sieves,
own interval arithmetic, own multiset generators). Exact stdlib int and
Fraction only: no floats anywhere in exact claims. No bare asserts: every
check raises ArithmeticError with context. Deterministic output.

Sections:
  1  direct brute-force counterexample hunt (all bases, k<=13, n<=250000)
  2  deep-k scan (base 12) + targeted digit-pattern search (all bases)
  3  multiset censuses (base 12, s=2..6, all k<=13; cross-base k=2)
  4  digit-sum-two classification support
  5  torus certificates re-derived (small sums, higher sums, covers, local)
  6  analytic brackets in independent outward-rounded interval arithmetic
  7  duodecimal square census (span <= 121 and leading blocks)
  8  carry, length-set, CRT-shift and Witt identities
"""
from fractions import Fraction
from math import gcd, isqrt

BASES = (6, 10, 12, 15, 18, 20, 24, 30, 36, 48)
CENSUS_BASES = (6, 10, 12, 14, 15, 18, 20, 24, 30, 36, 48)


def check(cond, *detail):
    if not cond:
        raise ArithmeticError(detail)


# ---------------------------------------------------------------- helpers
def digit_sum(b, n, cap=None):
    """Exact base-b digit sum; early exit once cap is reached."""
    s = 0
    while n:
        n, d = divmod(n, b)
        s += d
        if cap is not None and s >= cap:
            return s
    return s


def val(n, p):
    check(n > 0 and p > 1, ("valuation domain", n, p))
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def factor(b):
    f = {}
    r = b
    p = 2
    while p * p <= r:
        while r % p == 0:
            f[p] = f.get(p, 0) + 1
            r //= p
        p += 1 if p == 2 else 2
    if r > 1:
        f[r] = f.get(r, 0) + 1
    check(_prod(p ** e for p, e in f.items()) == b, ('factor', b))
    return f


def _prod(it):
    r = 1
    for x in it:
        r *= x
    return r


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i::i] = [False] * len(sieve[i * i::i])
    return [i for i in range(n + 1) if sieve[i]]


def ord_mod(a, p):
    """Multiplicative order of a modulo prime p (a coprime to p)."""
    check(gcd(a, p) == 1, ('ord', a, p))
    x = a % p
    e = 1
    while x != 1:
        x = x * a % p
        e += 1
        check(e <= p, ('ord loop', a, p))
    return e


def kth_root_floor(n, k):
    """Floor of the exact k-th root of n >= 0, by binary search."""
    check(n >= 0 and k >= 1, ('root args', n, k))
    if n == 0:
        return 0
    if k == 2:
        return isqrt(n)
    lo, hi = 1, 1
    while hi ** k <= n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def is_kth_power(n, k):
    r = kth_root_floor(n, k)
    return r ** k == n


def multisets(lo, hi, size):
    """Yield all nondecreasing tuples of given size with entries in [lo, hi]."""
    if size == 0:
        yield ()
        return
    for first in range(lo, hi + 1):
        for rest in multisets(first, hi, size - 1):
            yield (first,) + rest


def strip_base(n, b):
    while n % b == 0:
        n //= b
    return n


# ------------------------------------------------- claim data (being tested)
# Report table: divisors d of k for which s_b(n^k) = s is impossible,
# subject only to the three exception families.
KILL = {
    6: {3: (2, 5, 7), 4: (4,)},
    10: {3: 'all', 4: (3,)},
    12: {3: (3, 4, 5, 7), 4: (3, 4, 5, 7)},
    15: {3: (2, 3, 5), 4: (3,)},
    18: {3: (2, 5, 7), 4: (5, 7)},
    20: {3: (2, 3, 5, 7), 4: (3, 4, 5, 7)},
    24: {3: (3, 4, 5, 7, 11), 4: (5, 7, 11)},
    30: {3: (2, 3, 7), 4: (4, 7)},
    36: {3: (2, 3, 5, 7), 4: (3, 4, 5, 7)},
    48: {3: (2, 3, 5, 7), 4: (3, 5)},
}
S2_TRIPLES = {(15, 2, 4), (15, 4, 2), (18, 2, 6), (24, 2, 5), (48, 2, 7)}
EXC_FAMILIES = {(24, 3, 12), (48, 2, 12), (48, 4, 24)}  # (b, k, primitive root)

# mod-(b-1) kills: (base, sum) -> divisors q
MOD = {
    (6, 3): (2,), (6, 4): (4,), (10, 4): (3,), (12, 3): (5,),
    (12, 4): (5,), (15, 3): (2, 3), (15, 4): (3,), (18, 3): (2,),
    (20, 3): (2, 3), (20, 4): (3,), (24, 3): (11,), (24, 4): (11,),
    (30, 3): (2, 7), (30, 4): (4, 7), (36, 3): (2, 3), (36, 4): (3, 4),
}

# torus rows: (base, applicable sums, q, period, witness primes)
ROWS = (
    (6, (3,), 5, 20, (11, 101, 241, 311, 6781)),
    (6, (3,), 7, 126, (29, 43, 127, 197, 379)),
    (12, (3,), 3, 6, (7, 13, 19, 157)),
    (12, (4,), 3, 18, (7, 13, 19, 37, 157, 1657)),
    (12, (3, 4), 4, 8, (5, 13, 29, 89, 233)),
    (12, (3, 4), 7, 14, (211, 659, 4943, 13063)),
    (15, (3,), 5, 9, (241, 541)),
    (18, (3, 4), 5, 5, (41, 2711)),
    (18, (3,), 7, 126, (43, 127, 449, 631, 2143)),
    (18, (4,), 7, 28, (29, 449, 1373, 17837, 80207)),
    (20, (3, 4), 5, 5, (11, 61, 251)),
    (20, (4,), 4, 5, (11, 61, 251)),
    (20, (3, 4), 7, 14, (29, 71)),
    (24, (3,), 3, 36, (7, 13, 19, 37, 73, 79, 127, 199)),
    (24, (3,), 4, 12, (5, 7, 13, 73, 349)),
    (24, (3,), 5, 30, (11, 31, 241, 601)),
    (24, (3,), 7, 54, (127, 379, 2017, 7561)),
    (24, (4,), 5, 60, (11, 31, 61, 241, 601, 3391, 5791, 17881)),
    (24, (4,), 7, 14, (29, 239, 28771)),
    (30, (3,), 3, 6, (7, 13, 19, 31, 67)),
    (36, (3,), 5, 5, (11, 101)),
    (36, (4,), 5, 5, (11, 101, 311)),
    (36, (3,), 7, 14, (29, 197)),
    (36, (4,), 7, 14, (29, 197, 421, 55987)),
    (48, (3,), 2, 4, (5, 7, 461)),
    (48, (3,), 7, 84, (29, 43, 71, 5209)),
    (48, (3, 4), 3, 6, (7, 13, 37, 61, 181)),
    (48, (3, 4), 5, 5, (11, 541, 911)),
)

# higher-sum levels for base 12: (k, s) -> (levels, expected counts, final)
CUBIC = (
    (6, (13, 157, 19, 7)),
    (18, (80749, 37, 1801, 1657)),
    (90, (22621, 19141, 9781, 661, 61, 35671, 421, 31, 5234401, 30781, 181)),
    (180, (20593, 73)),
    (540, (306829, 39097, 487, 271, 109, 3889, 433, 69661, 541)),
    (1080, (2227777, 193, 127921, 2231857, 241, 2593, 15121)),
)
QUARTIC = (
    (16, (13, 29, 5, 233, 89, 260753, 97, 17)),
    (48, (157, 20593)),
    (144, (80749, 37)),
    (432, (306829, 39097, 109)),
    (2160, (22621, 19141, 9781, 661, 61)),
)
SEVENTH = (
    (14, (4943, 659, 13063, 211)),
    (28, (29, 673)),
    (84, (1885339, 17011, 43)),
)
ELEVENTH = (
    (11, (23,)),
    (33, (5999137, 886381)),
    (66, (5479, 1453, 199, 67)),
    (132, (20593, 6337)),
)
THIRTEENTH = (
    (26, (477517, 222379, 36037, 79)),
    (78, (157, 36973, 859, 313)),
    (156, (20593, 677, 53, 3247609)),
)
HIGHER = (
    (3, 5, CUBIC, (9, 18, 3, 9, 6, 3),
     ((0, 0, 1, 1), (0, 1, 540, 541), (1, 540, 540, 541))),
    (3, 6, CUBIC[:3], (4, 13, 0), ()),
    (4, 5, QUARTIC, (1, 1, 1, 1, 1), ((0, 0, 0, 1),)),
    (6, 5, CUBIC[:4], (3, 2, 1, 0), ()),
    (7, 5, SEVENTH, (2, 1, 0), ()),
    (7, 6, SEVENTH, (14, 3, 0), ()),
    (9, 5, CUBIC[:2], (7, 0), ()),
    (11, 5, ELEVENTH[:3], (132, 79, 0), ()),
    (11, 6, ELEVENTH, (394, 465, 6, 0), ()),
    (13, 5, THIRTEENTH[:2], (8, 0), ()),
    (13, 6, THIRTEENTH, (19, 4, 0), ()),
)

COVERS = (
    (3, 18, (19, 37, 157, 1801, 80749), (6, 9, 3, 18, 9), (48, 102, 69, 36, 12)),
    (4, 8, (5, 13, 29, 89, 233), (4, 2, 4, 8, 8), (12, 12, 12, 12, 12)),
)


# =====================================================  section 1 + 2: hunts
def check_hit_rules(b, s, k, n, where):
    """Enforce the report's claims on one brute-force hit."""
    prim = strip_base(n, b)
    if s == 2:
        check((b, k, prim) in S2_TRIPLES, ('S2 violation', where, b, k, n))
        return
    if s in (3, 4):
        kill = KILL[b][s]
        killed = True if kill == 'all' else any(k % d == 0 for d in kill)
        if killed:
            check((b, k, prim) in EXC_FAMILIES,
                  ('table violation', where, b, s, k, n))
        return
    if b == 12 and s in (5, 6) and k >= 3:
        if s == 6:
            # theorem: k having a factor in {2,3,5,7,11,13} is impossible
            if gcd(k, 30030) > 1:
                check(False, ('s6 violation', where, k, n))
            print('NOTE s6 hit outside theorem factor scope: k=%d n=%d'
                  % (k, n))
            return
        bad = [p for p in (5, 7, 11, 13) if k % p == 0]
        if k % 9 == 0:
            bad.append(9)
        if k % 16 == 0:
            bad.append(16)
        check(not bad, ('s5 factor violation', where, k, n, bad))
        if k % 6 == 0:
            check(k == 6 and prim == 6, ('s5 6|k violation', where, k, n))
        if k == 3:
            check(prim == 3 or (gcd(prim, 12) == 1 and prim > 10 ** 100),
                  ('s5 k3 gap violation', where, k, n))
        if k == 4:
            check(prim == 2 or (gcd(prim, 12) == 1 and prim > 10 ** 100),
                  ('s5 k4 gap violation', where, k, n))
        if k not in (3, 4, 6):
            print('NOTE s5 hit outside stated rules: k=%d n=%d prim=%d'
                  % (k, n, prim))


def section1():
    hits = {}
    for b in BASES:
        for k in range(2, 14):
            for n in range(1, 250001):
                s = digit_sum(b, pow(n, k), cap=7)
                if s <= 6:
                    check_hit_rules(b, s, k, n, 'brute')
                    hits[(b, s, k)] = hits.get((b, s, k), 0) + 1
    for key in sorted(hits):
        print('brute hits b=%d s=%d k=%d count=%d' % (key + (hits[key],)))
    print('section 1 PASS: brute force n<=250000, k<=13, all claims hold')


def section2():
    # deep-k scan for base 12: covers every k >= 14 within n^k <= 2*12^64
    bound = 2 * 12 ** 64
    for k in range(14, 31):
        for n in range(1, 250001):
            v = pow(n, k)
            if v > bound:
                break
            s = digit_sum(12, v, cap=7)
            if s <= 6:
                check_hit_rules(12, s, k, n, 'deepk')
                print('deepk hit k=%d n=%d s=%d' % (k, n, s))
    for k in range(31, 241):
        for n in range(1, 257):
            v = pow(n, k)
            if v > bound:
                break
            s = digit_sum(12, v, cap=7)
            if s <= 6:
                check_hit_rules(12, s, k, n, 'deepk2')
                print('deepk hit k=%d n=%d s=%d' % (k, n, s))
    print('section 2a PASS: deep-k scan base 12 complete to 2*12^64')

    # targeted digit-pattern search: N = b^t * (d + sum of s-d powers b^u)
    found = []
    for b in BASES:
        pw = [b ** i for i in range(15)]
        for s in (3, 4, 5, 6):
            ep, tp = (14, 12) if b == 12 else (10, 8)
            for d in range(1, s + 1):
                for pos in multisets(1, ep, s - d):
                    core = d + sum(pw[i] for i in pos)
                    for t in range(tp + 1):
                        N = core * pw[t]
                        if b <= s and digit_sum(b, N) != s:
                            continue
                        for k in power_exponents_le13(N):
                            r = kth_root_floor(N, k)
                            check_hit_rules(b, s, k, r, 'pattern')
                            found.append((b, s, k, strip_base(r, b)))
    for row in sorted(set(found)):
        print('pattern hit b=%d s=%d k=%d prim=%d' % row)
    print('section 2b PASS: targeted pattern search, all claims hold')


# =====================================================  section 3: censuses
def power_exponents_le13(N):
    """All k in 2..13 with N a perfect k-th power (prime-factor tests)."""
    caps = ((2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1))
    aval = {}
    for p, cap in caps:
        a = 0
        for i in range(1, cap + 1):
            if is_kth_power(N, p ** i):
                a = i
            else:
                break
        aval[p] = a
    out = []
    for k in range(2, 14):
        ok = True
        m = k
        for p in (2, 3, 5, 7, 11, 13):
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            if e > aval[p]:
                ok = False
                break
        if ok and m == 1:
            out.append(k)
    return out


def census(b, s, E, kmax=13):
    """Enumerate all multisets of s exponents in [0, E]; return hit map."""
    pw = [b ** i for i in range(E + 1)]
    hits = {}
    total = 0
    for combo in multisets(0, E, s):
        total += 1
        N = sum(pw[i] for i in combo)
        if s >= b and digit_sum(b, N) != s:
            continue
        for k in power_exponents_le13(N) if kmax == 13 else (
                [2] if is_kth_power(N, 2) else []):
            if k > kmax:
                continue
            r = kth_root_floor(N, k)
            key = (k, strip_base(r, b))
            hits[key] = hits.get(key, 0) + 1
    return hits, total


def section3():
    # ---- base 12, s = 2..6, all k <= 13
    caps = {2: 64, 3: 48, 4: 48, 5: 32, 6: 16}
    res = {}
    for s in (2, 3, 4, 5, 6):
        hits, total = census(12, s, caps[s])
        res[s] = hits
        print('census b=12 s=%d E=%d multisets=%d hit-keys=%d'
              % (s, caps[s], total, len(hits)))
    check(not res[2], ('s2 census not empty', sorted(res[2])))
    check(sorted({k for (k, r) in res[3]}) == [2], ('s3 k set', sorted(res[3])))
    check(sorted(r for (k, r) in res[3] if k == 2) == [5, 6, 17],
          ('s3 roots', sorted(res[3])))
    exp4 = {2, 42} | {12 ** m + 1 for m in range(1, 25)}
    got4 = {r for (k, r) in res[4] if k == 2}
    check(sorted({k for (k, r) in res[4]}) == [2], ('s4 k set', sorted(res[4])))
    check(got4 == exp4, ('s4 roots', sorted(got4 ^ exp4)))
    exp5 = ({4, 7, 59, 161, 499, 521}
            | {6 * 12 ** m + 1 for m in range(1, 16)}
            | {12 ** m + 6 for m in range(1, 17)})
    got5 = {r for (k, r) in res[5] if k == 2}
    check(got5 == exp5, ('s5 k2 roots', sorted(got5 ^ exp5)))
    check(len(exp5) == 37, ('s5 expected count', len(exp5)))
    ks5 = sorted(set(k for (k, r) in res[5]))
    check(ks5 == [2, 3, 4, 6], ('s5 k set', ks5))
    check({r for (k, r) in res[5] if k == 6} == {6}, ('s5 k6 roots',
          sorted(r for (k, r) in res[5] if k == 6)))
    check({r for (k, r) in res[5] if k == 3} == {3}, ('s5 k3 roots',
          sorted(r for (k, r) in res[5] if k == 3)))
    check({r for (k, r) in res[5] if k == 4} == {2}, ('s5 k4 roots',
          sorted(r for (k, r) in res[5] if k == 4)))
    check(not res[6], ('s6 census not empty', sorted(res[6])))
    print('section 3a PASS: base-12 censuses match all claimed classifications')

    # ---- cross-base k=2 census vs the scan's per-base table
    exp = {}
    for b in CENSUS_BASES:
        E2, E3, E4 = 64, (48 if b == 12 else 40), (48 if b == 12 else 36)
        m2 = 24 if b == 12 else 18
        e = {2: set(), 3: set(), 4: {2} | {b ** m + 1 for m in range(1, m2 + 1)}}
        if b == 6:
            e[4] |= {3, 17, 53}
        if b == 12:
            e[3] = {5, 6, 17}
            e[4] = {2, 42} | {12 ** m + 1 for m in range(1, 25)}
        if b == 14:
            e[3] = {4}
        if b == 15:
            e[2] = {4}
            e[4] |= {26}
        if b == 18:
            e[2] = {6}
        if b == 24:
            e[2] = {5}
            e[3] = {7}
        if b == 36:
            e[4] |= {12} | {6 * (36 ** m + 1) for m in range(1, 18)}
        if b == 48:
            e[2] = {7}
            e[3] = {12}
        exp[b] = (E2, E3, E4, e)
    for b in CENSUS_BASES:
        E2, E3, E4, e = exp[b]
        for s, E in ((2, E2), (3, E3), (4, E4)):
            hits, total = census(b, s, E, kmax=2)
            got = {r for (k, r) in hits if k == 2}
            check(got == e[s], ('cross census', b, s, sorted(got ^ e[s])))
            print('cross census b=%d s=%d E=%d classes=%d OK'
                  % (b, s, E, len(got)))
    print('section 3b PASS: cross-base k=2 censuses match the scan table')


# =====================================================  section 4: s = 2
def section4():
    # the five families really give digit sum two
    for (b, k, n0) in sorted(S2_TRIPLES):
        for j in range(4):
            n = n0 * b ** j
            check(digit_sum(b, pow(n, k)) == 2, ('family', b, k, n0, j))
    print('s2 families verified for j=0..3')

    # u = 0 case: n^k = 2*b^t; adic conditions over t mod k are complete
    sols = []
    for b in BASES:
        f = factor(b)
        for k in range(2, 13):
            for t in range(k):
                if all((t * f.get(p, 0) + (1 if p == 2 else 0)) % k == 0
                       for p in set(f) | {2}):
                    # candidate: solve exactly
                    num = 2 * b ** t
                    r = kth_root_floor(num, k)
                    if r ** k == num:
                        sols.append((b, k, t, r))
    check(sorted((b, k, r) for (b, k, t, r) in sols) == [(18, 2, 6)],
          ('u0 solutions', sols))
    print('u=0 case: only (18,2,6) with t odd, verified over t mod k')

    # u = 1 case: 1 + b must be a k-th power, b + 1 <= 49
    sols = []
    for b in BASES:
        for k in range(2, 7):
            r = kth_root_floor(b + 1, k)
            if r ** k == b + 1 and r >= 2:
                f = factor(b)
                check(gcd(*f.values()) == 1, ('gcd alphas', b))
                sols.append((b, k, r))
    check(sorted(sols) == [(15, 2, 4), (15, 4, 2), (24, 2, 5), (48, 2, 7)],
          ('u1 solutions', sols))
    print('u=1 case: exactly four entries from b+1 <= 49')

    # u >= 2 with an odd prime q | k: x^q = 1 + b^u has no solutions
    for b in BASES:
        check(set(factor(b)) <= {2, 3, 5}, ('smooth', b))
        for q in (3, 5, 7, 11, 13):
            for u in range(2, 31):
                check(not is_kth_power(1 + b ** u, q), ('oddq', b, q, u))
    # proof lemmas: x -> x^q bijective mod p for p in {2,3,5}, odd q
    for p in (2, 3, 5):
        for q in (3, 5, 7, 11, 13):
            check(gcd(q, p - 1) == 1, ('bij', p, q))
            img = {pow(x, q, p) for x in range(p)}
            check(len(img) == p, ('bij image', p, q))
    # sum 1+x+...+x^(q-1) == q mod q^2 when x == 1 mod q; and sum > q
    for q in (3, 5, 7, 11, 13):
        for m in range(1, 40):
            x = 1 + q * m
            s = sum(pow(x, i, q * q) for i in range(q)) % (q * q)
            check(s == q % (q * q), ('sum mod q2', q, m, s))
        check(2 ** q - 1 > q, ('size', q))
    print('u>=2 odd-prime case: finite checks to u=30 plus lemmas hold')

    # u >= 2 with k a power of two: reduces to y^2 = 1 + b^u
    for b in BASES:
        for u in range(2, 21, 2):
            r = isqrt(b ** u + 1)
            check(r * r != b ** u + 1, ('even u', b, u))
            check((r + 1) ** 2 - (b ** u + 1) > 1, ('gap', b, u))
    # odd u, base 15: coprime splits of 15^u never differ by two
    for u in range(2, 13):
        for a in range(u + 1):
            x, y = 3 ** a * 5 ** (u - a), 3 ** (u - a) * 5 ** a
            if gcd(x, y) == 1:
                check(abs(x - y) != 2, ('b15 split', u, a))
    # odd u, even bases: gap |A^u - 4B^u| = 4 over all coprime splits
    best = None
    for b in BASES:
        if b % 2:
            continue
        f = factor(b)
        alpha2 = f.get(2, 0)
        odd = b >> alpha2
        for A in range(2, b + 1, 2):
            if b % A or gcd(A, b // A) != 1:
                continue
            B = b // A
            if A <= B or B < 3:
                continue
            ratio = Fraction(A, B)
            if best is None or ratio < best[0]:
                best = (ratio, b, A, B)
            for u in (3, 5, 7, 9, 11, 13, 15):
                check(abs(A ** u - 4 * B ** u) != 4, ('gap eq', b, A, B, u))
        for u in (3, 5, 7):
            r = isqrt(b ** u + 1)
            check(r * r != b ** u + 1, ('isqrt u', b, u))
    check(best is not None and best[0] == Fraction(6, 5) and best[1] == 30,
          ('min ratio', best))
    check(6 ** 9 > 5 ** 10, ('ratio power',))
    print('u>=2 square case: splits, min ratio 6/5 at b=30, (6/5)^9 > 5')
    print('section 4 PASS: digit-sum-two classification support complete')


# =====================================================  section 5: torus
def residue_set_qth(p, q):
    return {pow(x, q, p) for x in range(p)}


def section5a():
    total = 0
    derived = {key: list(qs) for key, qs in MOD.items()}
    # mod-(b-1) kills
    for (b, s), qs in MOD.items():
        for q in qs:
            residues = {pow(x, q, b - 1) for x in range(b - 1)}
            check(s % (b - 1) not in residues, ('mod kill', b, s, q))
    # base 10, s = 3: no k-th power is 3 mod 9, for every k >= 2
    for k in range(2, 13):
        check(3 not in {pow(x, k, 9) for x in range(9)}, ('b10 s3', k))
    derived[(10, 3)] = 'all'
    print('mod-(b-1) kills verified, incl. base 10 sum 3 for all k<=12')

    for (b, sums, q, M, primes) in ROWS:
        f = factor(b)
        for p in primes:
            check(is_prime(p), ('prime', p))
            o = ord_mod(b, p)
            check(M % o == 0, ('order', b, p, o, M))
        for s in sums:
            # nonunit certificate: gcd(d, b) > 1, exponents truncated at 6
            survivors = []
            for d in range(2, s + 1):
                if gcd(d, b) == 1:
                    continue
                for pos in multisets(1, 6, s - d):
                    W = d + sum(b ** i for i in pos)
                    v = {p: val(W, p) for p in f}
                    check(max(v.values()) < 6, ('cap', b, s, q, pos))
                    for t in range(q):
                        if all((f[p] * t + v[p]) % q == 0 for p in f):
                            survivors.append((d, pos, t))
            expected = ([(3, (), q - 1)] if (b, s, q) in ((24, 3, 3), (48, 3, 2))
                        else [])
            check(survivors == expected, ('nonunit', b, s, q, survivors))
            # unit certificate: multisets of s-1 residues mod M
            rows = list(multisets(0, M - 1, s - 1))
            size = len(rows)
            total += size
            for p in primes:
                allowed = residue_set_qth(p, q)
                digs = [pow(b, i, p) for i in range(M)]
                rows = [r for r in rows
                        if (1 + sum(digs[i] for i in r)) % p in allowed]
            check(not rows, ('unit survivors', b, s, q, rows[:3]))
            derived.setdefault((b, s), []).append(q)
            print('row b=%d s=%d q=%d M=%d cells=%d nonunit=%s OK'
                  % (b, s, q, M, size, survivors))
    check(total == 68616, ('total cells', total))
    # derived kill table must equal the report table
    for b in BASES:
        for s in (3, 4):
            got = derived.get((b, s), [])
            if got == 'all':
                continue
            want = KILL[b][s]
            check(sorted(set(got)) == sorted(want),
                  ('kill table', b, s, sorted(set(got)), want))
    print('section 5a PASS: 28 rows, %d cells, kill table matches report' % total)


def section5b():
    for (k, s, levels, want_counts, want_final) in HIGHER:
        period = 1
        rows = {(0,) * (s - 1)}
        all_primes = []  # cumulative (p, exponent)
        counts = []
        for (M, primes) in levels:
            check(M > period and M % period == 0, ('nested', k, s, M, period))
            for p in primes:
                check(is_prime(p), ('prime', p))
                o = ord_mod(12, p)
                check(M % o == 0, ('order', p, o, M))
                all_primes.append((p, (p - 1) // gcd(k, p - 1)))
            # rebuild every cumulative table at the current period: old primes
            # have ord | old period | M, so their residues are well defined
            tests = [(p, e, [pow(12, i, p) for i in range(M)])
                     for (p, e) in all_primes]
            keep = set()
            if period == 1:
                cands = multisets(0, M - 1, s - 1)
            else:
                def gen():
                    for row in rows:
                        pools = [range(r, M, period) for r in row]
                        def rec(i, acc):
                            if i == len(pools):
                                yield tuple(acc)
                                return
                            for v in pools[i]:
                                acc.append(v)
                                yield from rec(i + 1, acc)
                                acc.pop()
                        yield from rec(0, [])
                cands = gen()
            for row in cands:
                ok = True
                for (p, e, tab) in tests:
                    tot = (1 + sum(tab[j] for j in row)) % p
                    if tot and pow(tot, e, p) != 1:
                        ok = False
                        break
                if ok:
                    keep.add(tuple(sorted(row)))
            rows, period = keep, M
            counts.append(len(rows))
        check(tuple(counts) == want_counts, ('counts', k, s, counts))
        check(rows == set(want_final), ('final', k, s, sorted(rows)))
        print('sieve k=%d s=%d counts=%s final=%s OK'
              % (k, s, counts, sorted(rows)))
    print('section 5b PASS: all higher-sum sieves reproduce claimed counts')


def section5c():
    for (k, M, primes, want_orders, want_drop) in COVERS:
        tests = []
        orders = []
        for p in primes:
            check(is_prime(p) and (p - 1) % k == 0, ('cover prime', p, k))
            orders.append(ord_mod(12, p))
            tests.append((p, residue_set_qth(p, k),
                          [pow(12, i, p) for i in range(M)]))
        check(tuple(orders) == want_orders, ('orders', k, orders))
        drop = [0] * len(primes)
        cells = 0
        for a in range(M):
            for b_ in range(M):
                for c in range(M):
                    cells += 1
                    bad = [i for i, (p, res, pw) in enumerate(tests)
                           if (1 + pw[a] + pw[b_] + pw[c]) % p not in res]
                    check(bad, ('cover survivor', k, a, b_, c))
                    if len(bad) == 1:
                        drop[bad[0]] += 1
        check(tuple(drop) == want_drop, ('drop-one', k, drop))
        print('covers k=%d M=%d cells=%d orders=%s drop-one=%s OK'
              % (k, M, cells, orders, drop))
    print('section 5c PASS: joint covers eliminate all cells, irredundancy OK')


def section5d():
    # local valuation facts used by the sum-5/6 normalization
    for terms in multisets(1, 4, 2):
        u = 3 + sum(12 ** a for a in terms)
        check(val(u, 3) == (3 if terms == (1, 1) else 1), ('v3', terms))
    for a in range(1, 5):
        check(val(4 + 12 ** a, 2) == (4 if a == 1 else 2), ('v2', a))
    # digit analyses for s = 5 (d = 2..5) and s = 6 (d = 2..6)
    for a in range(1, 7):
        for b_ in range(1, 7):
            U = 2 + 12 ** a + 12 ** b_ + 12 ** 3
            check(val(U, 2) == 1 and val(U, 3) == 0, ('s5 d2', a, b_))
            U = 3 + 12 ** a + 12 ** b_
            check(val(U, 2) == 0, ('s5 d3 v2', a, b_))
            want = 3 if (a, b_) == (1, 1) else 1
            check(val(U, 3) == want, ('s5 d3 v3', a, b_))
            U = 4 + 12 ** a
            check(val(U, 3) == 0, ('s5 d4 v3', a))
            check(val(U, 2) == (4 if a == 1 else 2), ('s5 d4 v2', a))
    for a in range(1, 7):
        for b_ in range(1, 7):
            for c in range(1, 7):
                U = 3 + 12 ** a + 12 ** b_ + 12 ** c
                check(val(U, 2) == 0, ('s6 d3 v2', a, b_, c))
                ones = sum(1 for x in (a, b_, c) if x == 1)
                if ones == 2:
                    u = max(a, b_, c)
                    check(val(U, 3) <= 3, ('s6 d3 v3', a, b_, c))
                else:
                    check(val(U, 3) == 1, ('s6 d3 v3', a, b_, c))
                U = 4 + 12 ** a + 12 ** b_
                check(val(U, 3) == 0, ('s6 d4 v3', a, b_))
                check(val(U, 2) <= 5, ('s6 d4 v2', a, b_))
    # modular facts
    check(6 not in {x * x % 11 for x in range(11)}, ('sq11',))
    check({5, 6}.isdisjoint({pow(x, 5, 11) for x in range(11)}), ('fifth11',))
    check(2 not in {x * x % 11 for x in range(11)}, ('sq11 two',))
    check({1, 4, 7} & {pow(x, 3, 9) for x in range(9)} == {1}, ('cubes9',))
    check(13 not in {pow(x, 4, 16) for x in range(16)}, ('quart16',))
    check(pow(12, 16, 17) == 1, ('ord17',))
    check({pow(x, 16, 17) for x in range(17)} == {0, 1}, ('sixteenth17',))
    check(12 ** 2 % 9 == 0 and 12 % 9 == 3, ('mod9 powers',))
    check(12 ** 2 % 16 == 0, ('mod16 powers',))
    # families
    check(3 ** 3 == 2 * 12 + 3 and digit_sum(12, 27) == 5, ('fam3',))
    check(2 ** 4 == 12 + 4 and digit_sum(12, 16) == 5, ('fam4',))
    check(6 ** 6 == 12 ** 3 * 27 and digit_sum(12, 6 ** 6) == 5, ('fam6',))
    # residual-gap finite parts
    # The root is greater than one. At one the valuation is infinite.
    for x in range(3, 4000, 2):
        check(val(x * x + 1, 2) == 1, ('v2 x2+1', x))
        v1, v2 = val(x - 1, 2), val(x + 1, 2)
        check(min(v1, v2) == 1, ('one of x±1 has v2 = 1', x))
    for m in range(1, 12):
        check((4 ** m - 1) % 3 == 0, ('4^m-1 div 3', m))
    for x in range(1, 4000):
        if x % 3 == 1:
            check(val(x * x + x + 1, 3) == 1, ('v3 x2+x+1', x))
    # survivor-row mod arguments (cubic rows at period 1080)
    check(pow(12, 1080, 9) == 0, ('12^1080 mod 9',))
    cubes9 = {pow(x, 3, 9) for x in range(9)}
    for row, small in (((0, 0, 1, 1), (1080, 1080, 1, 1)),
                       ((0, 0, 1, 1), (1080, 1080, 1, 1081)),
                       ((0, 1, 540, 541), (1080, 1, 540, 541)),
                       ((1, 540, 540, 541), (1, 540, 540, 541))):
        U = 1 + sum(12 ** e for e in small)
        r = U % 9
        check(r in (4, 7) and r not in cubes9, ('cubic row mod9', row, small, r))
    # quartic survivor (0,0,0,1) at 2160: exponent one gives U == 13 mod 16
    U = 1 + 12 + 3 * 12 ** 2160
    check(U % 16 == 13, ('quartic row mod16', U % 16))
    check(2160 % 16 == 0 and ord_mod(12, 17) == 16, ('2160/16',))
    U = 1 + 3 * 12 ** 2160 + 12 ** 1
    check(U % 17 == 16, ('quartic row mod17', U % 17))
    # targeted Diophantine equations behind the s=6 digit exclusions
    for u in range(3, 61):
        check(not is_kth_power(27 + 12 ** u, 3), ('w3', u))
        check(not is_kth_power(1 + 2 ** (2 * u) * 3 ** (u - 3), 3), ('z3', u))
        check(not is_kth_power(1 + 2 ** (2 * u) * 3 ** (u - 3), 6), ('z6', u))
    for v in range(3, 61):
        check(not is_kth_power(1 + 9 * 12 ** (v - 2), 4), ('z4', v))
    for k in range(3, 14):
        for u in range(1, 41):
            check(not is_kth_power(5 + 12 ** u, k), ('d5s6', k, u))
    print('section 5d PASS: local valuation, modular and gap facts hold')


# =====================================================  section 6: analytic
G = 10 ** 40


def _fl(x):
    return Fraction((x.numerator * G) // x.denominator, G)


def _cl(x):
    return -_fl(-x)


class Iv:
    """Outward-rounded interval of Fractions on grid G."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        if isinstance(lo, Iv):
            self.lo, self.hi = lo.lo, lo.hi
            return
        lo = Fraction(lo)
        hi = lo if hi is None else Fraction(hi)
        self.lo, self.hi = _fl(lo), _cl(hi)
        check(self.lo <= self.hi, 'empty interval')

    def __add__(self, o):
        o = Iv(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-Iv(o))

    def __rsub__(self, o):
        return Iv(o) + (-self)

    def __mul__(self, o):
        o = Iv(o)
        cs = [a * b for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return Iv(min(cs), max(cs))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Iv(o)
        check(o.lo > 0, 'nonpositive denominator')
        return self * Iv(1 / o.hi, 1 / o.lo)

    def __rtruediv__(self, o):
        return Iv(o) / self

    def __pow__(self, n):
        check(self.lo >= 0 and n >= 0, 'pow domain')
        return Iv(self.lo ** n, self.hi ** n)

    def repr12(self):
        def dec(x):
            scaled = x * 10 ** 12
            fl = scaled.numerator // scaled.denominator
            a, b = divmod(fl, 10 ** 12)
            return '%d.%012d' % (a, b)
        hi_scaled = -((-self.hi * 10 ** 12).numerator // (-self.hi * 10 ** 12).denominator)
        a, b = divmod(hi_scaled, 10 ** 12)
        return '[%s, %d.%012d]' % (dec(self.lo), a, b)


def _iv_sqrt(x):
    x = Iv(x)
    check(x.lo >= 0, 'sqrt domain')

    def fl_scaled(t):
        s = t * G * G
        return isqrt(s.numerator // s.denominator)
    return Iv(Fraction(fl_scaled(x.lo), G), Fraction(fl_scaled(x.hi) + 1, G))


def _log2_point():
    z = Fraction(1, 3)
    s = Fraction(0)
    zj = z
    zz = z * z
    for j in range(1, 122, 2):
        s += zj / j
        zj *= zz
    tail = 2 * z ** 123 / (123 * (1 - zz))
    return Iv(2 * s - tail, 2 * s + tail)


LOG2 = _log2_point()


def _log_point(x):
    """Iv containing log(x) for exact Fraction x > 0 (own reduction)."""
    check(x > 0, 'log domain')
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fraction(2) ** k
    while y * y > 2:
        k += 1
        y /= 2
    while y * y < Fraction(1, 2):
        k -= 1
        y *= 2
    z = (y - 1) / (y + 1)
    zz = z * z
    s = Fraction(0)
    zj = z
    for j in range(1, 122, 2):
        s += zj / j
        zj *= zz
    tail = 2 * abs(z) ** 123 / (123 * (1 - zz))
    base = Iv(2 * s - tail, 2 * s + tail)
    return base + k * LOG2


def log_iv(x):
    x = Iv(x)
    check(x.lo > 0, 'log iv domain')
    return Iv(_log_point(x.lo).lo, _log_point(x.hi).hi)


def max_iv(x, y):
    x, y = Iv(x), Iv(y)
    return Iv(max(x.lo, y.lo), max(x.hi, y.hi))


L = log_iv(12)
Y = log_iv(13)
D = log_iv(4)
Z = log_iv(3)
W = log_iv(145)
LOG5 = log_iv(5)
LOG6 = log_iv(6)

ROWS_C = (252, 234, 221, 211, 203, 197, 192, 188, 184, 181, 179)


def laurent_rows(q):
    """Laurent Corollary 2 table rows (formula as published; arithmetic here)."""
    H = log_iv(Fraction(2 * q) / L) + Fraction(38, 100)
    out = {}
    for m, c in zip(range(10, 31, 2), ROWS_C):
        out[m] = (Z + Fraction(c, 10) * L * Y * max_iv(H, m) ** 2) / (q * Y - D)
    return out


def bugeaud(q, const, second=False):
    if second:
        y, c = W, 2
    else:
        y, c = Y, 1
    m = max_iv(4 * L, (log_iv(q + 1) + Fraction(64, 100)) / c)
    v = const * m ** 2 * y / (c * L ** 3 * (q - D / y))
    if second:
        v = v + Fraction(1, q)
    return v


def direct_A(q):
    """Laurent Theorem 2 with rho=5, evaluated at minimal log y (own code)."""
    mu = Fraction(14, 25)
    sigma = (1 + 2 * mu - mu ** 2) / 2
    lam = sigma * LOG5
    h = log_iv(2 * q * lam / (6 * L)) + Fraction(181, 100)
    t = h + LOG5
    H = t / lam
    R = _iv_sqrt(1 + 1 / (4 * H ** 2))
    omega = 2 * (1 + R)
    eta = R + 1 / (2 * H)
    P = 36 * L * Y
    check(h.lo > max(lam.hi, LOG2.hi / 2), ('h cond', q))
    check(P.lo > (lam ** 2).hi, ('P cond', q))
    check(t.lo > 10, ('t cond', q))
    rad = (omega ** 2 / 9
           + 8 * lam * omega * _iv_sqrt(_iv_sqrt(omega * eta)) / (3 * _iv_sqrt(P * H))
           + 4 * lam * omega / (3 * H) * (1 / (6 * L) + 1 / (6 * Y)))
    C = mu / (lam ** 3 * sigma) * (omega / 6 + _iv_sqrt(rad) / 2) ** 2
    Cp = _iv_sqrt(C * sigma * omega * eta / (lam ** 3 * mu))
    J = Cp * t ** 2 * P
    check(log_iv(J).lo > 1, ('J cond', q))
    E = C * t ** 2 * P + _iv_sqrt(omega * eta) * t + log_iv(J) + Z
    return E / (q * Y - D)


def bracket_contains(mine, lo_str, hi_str):
    lo = Fraction(lo_str)
    hi = Fraction(hi_str)
    return mine.lo <= hi and mine.hi >= lo


def section6():
    C536 = Fraction(536, 10)
    C668 = Fraction(668, 10)
    # --- direct Theorem 2 + Bugeaud at the four documented arguments
    targets = {
        4948: ('1.000000269242', '1.000000269243', True),
        4949: ('0.999828770588', '0.999828770589', False),
        5000: ('0.991165983702', '0.991165983703', False),
        7369: ('0.712651158700', '0.712651158701', False),
    }
    for q in sorted(targets):
        lo_s, hi_s, above = targets[q]
        A = direct_A(q)
        B = bugeaud(q, C536)
        tot = A + B
        print('direct q=%d A=%s B=%s sum=%s' % (q, A.repr12(), B.repr12(),
                                                tot.repr12()))
        check(bracket_contains(tot, lo_s, hi_s), ('bracket', q, tot.repr12()))
        if above:
            check(tot.lo > 1, ('4948 must exceed 1', tot.repr12()))
        else:
            check(tot.hi < 1, ('must be below 1', q, tot.repr12()))
    # --- monotonicity + max-branch check on a sample across [4949, 7369]
    prev = None
    for q in range(4949, 7369, 121):
        A = direct_A(q)
        B1 = bugeaud(q, C536)
        B2 = bugeaud(q, C536, second=True)
        tot = A + B1
        check(tot.hi < 1, ('sample below 1', q, tot.repr12()))
        check(B1.lo >= B2.hi and B1.lo >= Fraction(1, 500),
              ('max branch', q, B1.repr12(), B2.repr12()))
        if prev is not None:
            check(tot.hi < prev.lo, ('monotone', q, tot.repr12(), prev.repr12()))
        prev = tot
    A = direct_A(7369)
    tot = A + bugeaud(7369, C536)
    check(prev is None or tot.hi < prev.lo, ('monotone end',))
    print('section 6a PASS: direct brackets match, sums < 1 on [4949,7369],'
          ' decreasing, c=1 branch dominates')

    # --- Laurent table rows at 7150 and 7369 with both constants
    table_targets = {
        (7150, C668): (('1.030234629705', '1.030234629706'),
                       ('1.025761746807', '1.025761746808')),
        (7150, C536): (('0.999742383441', '0.999742383442'),
                       ('0.996181000664', '0.996181000665')),
        (7369, C668): (('0.999614744615', '0.999614744616'),
                       ('0.995274959943', '0.995274959944')),
        (7369, C536): (('0.970028766738', '0.970028766739'),
                       ('0.966573359993', '0.966573359994')),
    }
    for (q, const) in sorted(table_targets, key=lambda x: (x[0], x[1])):
        rows = laurent_rows(q)
        theta = rows[10]
        b1 = bugeaud(q, const)
        b2 = bugeaud(q, const, second=True)
        s1, s2 = theta + b1, theta + b2
        (l1, h1), (l2, h2) = table_targets[(q, const)]
        print('table q=%d const=%s theta=%s sum1=%s sum2=%s'
              % (q, const, theta.repr12(), s1.repr12(), s2.repr12()))
        check(bracket_contains(s1, l1, h1), ('table bracket1', q, const))
        check(bracket_contains(s2, l2, h2), ('table bracket2', q, const))
        if const == C536 or q == 7369:
            check(max(s1.hi, s2.hi) < 1, ('table below 1', q, const))
    # --- per-q optimal row
    for q, want in ((7369, 10), (50000, 10), (10 ** 5, 12), (10 ** 6, 14),
                    (10 ** 8, 18), (10 ** 12, 28)):
        rows = laurent_rows(q)
        best = min(rows, key=lambda m: (rows[m].lo + rows[m].hi) / 2)
        check(best == want, ('optimum', q, best, want))
        others = [rows[m] for m in rows if m != want]
        check(rows[want].hi < min(x.lo for x in others), ('optimum strict', q))
        print('laurent optimum q=%d m=%d theta=%s' % (q, best, rows[best].repr12()))
    check(bracket_contains(laurent_rows(7369)[10],
                           '0.849891765663', '0.849891765664'), ('theta7369',))
    print('section 6b PASS: table brackets, optima and verdicts match')

    # --- seam / switch-point checks
    for offset, q in ((1, 11285), (0, 11286)):
        def thr(n):
            return log_iv(Fraction(n + offset) * L / Y) + Fraction(64, 100)
        check(thr(q).hi < (4 * L).lo < (4 * L).hi < thr(q + 1).lo,
              ('switch', offset, q))
        print('bugeaud offset %d crossing %d-%d OK' % (offset, q, q + 1))
    check((log_iv(Fraction(2 * 18715) / L) + Fraction(38, 100)).hi < 10
          < (log_iv(Fraction(2 * 18716) / L) + Fraction(38, 100)).lo, ('H cross',))
    check((log_iv(226726090) + Fraction(64, 100)).hi < (8 * L).lo
          and (log_iv(226726091) + Fraction(64, 100)).lo > (8 * L).hi,
          ('large q cross',))
    check((C536 * 16 * (Y - W / 2) / L).lo > 1, ('c>=2 absorbed',))
    check((log_iv(5 * 4948) / (4948 * L)).hi < Fraction(1, 1000),
          ('dependent terms',))
    check((5 * LOG2 - L - D / 4948).lo > 0, ('index bound',))
    check((Iv(4949) - D / Y).lo > 4948, ('a > 4948',))
    dep = Iv(1) / (Iv(4949) - D / Y) + log_iv(5 * 4948) / (4948 * L)
    check(dep.hi < Fraction(1, 500), ('dependent < 1/500', dep.repr12()))
    print('section 6c PASS: all seam and switch-point brackets hold')

    # --- corollary for s in {5,6} at prime q >= 5000 (D'=log6, Z'=log5)
    Dp, Zp = LOG6, LOG5
    q = 5000
    check((5000 * Dp - 4999 * D).hi < (q * Y).lo, ('ratio 5000/4999',))
    A5 = direct_A(5000)
    B5 = bugeaud(5000, C536)
    check(A5.hi < Fraction(814102, 10 ** 6), ('A5 < 0.814102', A5.repr12()))
    check(B5.hi < Fraction(177065, 10 ** 6), ('B5 < 0.177065', B5.repr12()))
    check((Zp - Z).hi < 1, ('Zp-Z < 1',))
    check((q * Y - Dp).lo > 9998, ('denominator > 9998',))
    up = Fraction(814102, 10 ** 6) * Fraction(5000, 4999) + Fraction(1, 9998)
    check(up < Fraction(815, 1000), ('upper chain', up))
    lo = Fraction(177065, 10 ** 6) * Fraction(5000, 4999)
    check(lo < Fraction(178, 1000), ('lower chain',))
    check(Y.lo > Dp.hi, ('Y > Dp',))
    e1 = Iv(1) / (Iv(q) - Dp / Y)
    check(e1.hi < Fraction(1, 4999), ('e1 bound', e1.repr12()))
    check(Fraction(185, 1000) - Fraction(178, 1000) == Fraction(7, 1000),
          ('0.007 gap',))
    check(1 - Fraction(815, 1000) == Fraction(185, 1000), ('0.185',))
    print('section 6d PASS: s=5,6 separation corollary chain verified exactly')

    # --- prime census
    ps = primes_upto(7369)
    old = [p for p in ps if 7 <= p < 7369]
    new = [p for p in old if p < 4949]
    check(len(old) == 934 and old[-1] == 7351 and is_prime(7369), ('prime interval',))
    check(len(new) == 658 and new[-1] == 4943, ('remaining', len(new)))
    check(old[len(new)] == 4951, ('first removed', old[len(new)]))
    check(len(old) - len(new) == 276, ('saved',))
    check(not is_prime(4949), ('4949 composite',))
    print('section 6e PASS: 934 primes, 658 remain (last 4943),'
          ' first removed 4951, saved 276')


# =====================================================  section 7: squares
def section7():
    pw = [12 ** i for i in range(122)]
    # short spans: 12^t (1 + 12^a + 12^b + 12^c), 0<=a<=b<=c<=121, t in {0,1}
    hits = set()
    total = [0, 0]
    for c in range(122):
        for b_ in range(c + 1):
            part = 1 + pw[b_] + pw[c]
            for a in range(b_ + 1):
                core = part + pw[a]
                for t in (0, 1):
                    total[t] += 1
                    N = core * pw[t]
                    r = isqrt(N)
                    if r * r == N:
                        hits.add((t, a, b_, c, r))
    expected = {(0, 0, 0, 0, 2), (1, 0, 0, 2, 42)}
    expected |= {(0, m, m, 2 * m, 1 + pw[m]) for m in range(1, 61)}
    check(hits == expected, ('short span hits', sorted(hits ^ expected)))
    check(total == [310124, 310124], ('triple counts', total))
    print('short spans: %d triples per shift, %d solutions OK'
          % (total[0], len(hits)))
    # family digit sums
    for m in range(1, 61):
        check(digit_sum(12, (12 ** m + 1) ** 2) == 4, ('family sq', m))
    check(digit_sum(12, 42 ** 2) == 4 and digit_sum(12, 4) == 4, ('2,42',))
    check(42 ** 2 == 12 * (3 + 12 ** 2), ('42 identity',))
    # long spans: leading blocks at top position 120 and 121
    terms = {i: pw[i] for i in range(122)}
    terms[-1] = 0
    for parity in (0, 1):
        top = 120 + parity
        least = -1 if parity else top - 17
        exceptions = set()
        count = 0
        best = None
        for v in range(least, top + 1):
            for u in range(-1, v + 1):
                count += 1
                B = terms[top] + terms[v] + terms[u]
                r = isqrt(B)
                if r * r == B:
                    exceptions.add((v, u))
                    continue
                w = digit_sum(12, r)
                if best is None or w < best:
                    best = w
        allowed = {(121, 120), (121, 121)} if parity else {(120, 118)}
        check(exceptions == allowed, ('blocks', parity, exceptions))
        check(best == (259 if parity else 157), ('min weight', parity, best))
        want_count = 7626 if parity else 2043
        check(count == want_count, ('block count', parity, count))
        print('top=%d blocks=%d square-blocks=%s min-root-sum=%d OK'
              % (top, count, sorted(exceptions), best))
    print('section 7 PASS: square census complete for span<=121 or s(n)<=156')


# =====================================================  section 8: carries
def section8():
    for b in BASES:
        # carry identity r - s_b(N) = (b-1) * total carries, 3 positions
        for mass in range(0, 2 * b + 2):
            for i in range(mass + 1):
                for j in range(mass - i + 1):
                    c = (i, j, mass - i - j)
                    N = c[0] + c[1] * b + c[2] * b * b
                    h = 0
                    tot = 0
                    for z in c:
                        h = (h + z) // b
                        tot += h
                    while h:
                        h //= b
                        tot += h
                    check(mass - digit_sum(b, N) == (b - 1) * tot,
                          ('carry id', b, c))
                    check((tot > 0) == (max(c) >= b), ('carry iff', b, c))
        check(b + b * b == (b + 1) * b and digit_sum(b, b + b * b) == 2,
              ('nonunique', b))
        check(digit_sum(b, b ** 3) == 1, ('cube', b))
        check(digit_sum(b, (b * b + 1) ** 2) == 4, ('binomial', b))
        # length sets: achievable multiset lengths for value n <= 3b
        lim = 3 * b
        ways = [set() for _ in range(lim + 1)]
        ways[0].add(0)
        coin = 1
        while coin <= lim:
            for i in range(coin, lim + 1):
                if ways[i - coin]:
                    ways[i] |= {1 + x for x in ways[i - coin]}
            coin *= b
        for i in range(1, lim + 1):
            want = set(range(digit_sum(b, i), i + 1, b - 1))
            check(ways[i] == want, ('lengths', b, i, sorted(ways[i] ^ want)))
        # CRT shift systems: brute force over t vs congruence prediction
        f = factor(b)
        ps = sorted(f)
        for k in range(2, 14):
            def rec(idx, acc):
                if idx == len(ps):
                    yield tuple(acc)
                    return
                for v in range(k):
                    acc.append(v)
                    yield from rec(idx + 1, acc)
                    acc.pop()
            for values in rec(0, []):
                actual = {t for t in range(k)
                          if all((f[p] * t + v) % k == 0
                                 for p, v in zip(ps, values))}
                feas = True
                cong = []
                for p, v in zip(ps, values):
                    a = f[p]
                    g = gcd(a, k)
                    if v % g:
                        feas = False
                        break
                    m = k // g
                    if m > 1:
                        r = (-(v // g) * pow(a // g, -1, m)) % m
                        cong.append((r, m))
                if feas:
                    for (r1, m1) in cong:
                        for (r2, m2) in cong:
                            if (r1 - r2) % gcd(m1, m2):
                                feas = False
                check(bool(actual) == feas, ('crt', b, k, values))
        print('carries/lengths/CRT base=%d OK' % b)
    # Witt second-coordinate correction and local power lifts
    for p in (2, 3, 5):
        for r in range(4 * p * p):
            d = r % p
            check(((r - r ** p) // p - (d - d ** p) // p - r // p) % p == 0,
                  ('witt corr', p, r))
        for x in range(p):
            for y in range(p):
                corr = (x ** p + y ** p - (x + y) ** p) // p
                check((x + y) ** p + p * corr == x ** p + y ** p,
                      ('witt add', p, x, y))
        for k in range(2, 14):
            for a in range(p):
                actual = {pow(a + p * t, k, p * p) for t in range(p)}
                pred = {(a ** k + p * k * a ** (k - 1) * t) % (p * p)
                        for t in range(p)}
                check(actual == pred, ('lift', p, k, a))
                if k % p == 0:
                    check(len(actual) == 1, ('lift forced', p, k, a))
    print('section 8 PASS: carry, length-set, CRT and Witt identities hold')


def main():
    section1()
    section2()
    section3()
    section4()
    section5a()
    section5b()
    section5c()
    section5d()
    section6()
    section7()
    section8()
    print('ALL SECTIONS PASS: independent oracle found no counterexample')


if __name__ == '__main__':
    main()
