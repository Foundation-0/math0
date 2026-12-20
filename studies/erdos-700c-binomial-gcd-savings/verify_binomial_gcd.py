"""Exact checks for the binomial-gcd savings study (Erdos 700).

Integers only. Each check prints a line; any failure prints FAIL and exits 1.
"""
import sys
from math import comb, gcd, isqrt

FAILS = []


def check(name, ok, detail):
    print(("PASS " if ok else "FAIL ") + name + ": " + detail)
    if not ok:
        FAILS.append(name)


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def digit_sum(x, p):
    s = 0
    while x:
        s += x % p
        x //= p
    return s


def vp_choose(n, k, p):
    """Legendre: v_p C(n,k) = (s_p(k) + s_p(n-k) - s_p(n)) / (p-1)."""
    return (digit_sum(k, p) + digit_sum(n - k, p) - digit_sum(n, p)) // (p - 1)


def saving(n, fac, k):
    s = 1
    for p, a in fac.items():
        v = vp_choose(n, k, p)
        if v < a:
            s *= p ** (a - v)
    return s


def max_saving(n, fac, stop_above=None):
    best, arg = 0, 0
    for k in range(2, n // 2 + 1):
        s = saving(n, fac, k)
        if s > best:
            best, arg = s, k
            if stop_above is not None and best > stop_above:
                break
    return best, arg


def primes_upto(m):
    sieve = bytearray([1]) * (m + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(m) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(m + 1) if sieve[i]]


# 1. Kicker: gcd(q m, C(q m, q)) = m for every unitary prime power q of n, n not a prime power.
N1 = 1500
cnt = bad = 0
for n in range(4, N1 + 1):
    fac = factor(n)
    if len(fac) < 2:
        continue
    for p, a in fac.items():
        q = p ** a
        cnt += 1
        if gcd(n, comb(n, q)) != n // q or not (1 < q <= n // 2):
            bad += 1
check("kicker_unitary", bad == 0, "n<=%d, %d unitary prime powers, %d failures" % (N1, cnt, bad))

# Negative control: the identity is special to prime-power indices; a unitary divisor q
# with two prime factors often gives gcd(n, C(n,q)) != n/q.
neg = []
for n in range(4, 200):
    fac = factor(n)
    us = [p ** a for p, a in fac.items()]
    for i in range(len(us)):
        for j in range(i + 1, len(us)):
            q = us[i] * us[j]
            if q < n and gcd(n, comb(n, q)) != n // q:
                neg.append((n, q))
check("kicker_needs_prime_power_index", len(neg) > 0,
      "first exception (n,q)=%s, total %d below 200" % (neg[0] if neg else None, len(neg)))

# Negative control: for a prime power n the kicker index q=n is outside 1<k<=n/2.
check("kicker_excludes_prime_powers", all(n > n // 2 for n in (4, 8, 9, 25, 27)),
      "q=n exceeds n/2 for n in 4,8,9,25,27")

# 2. saving divides gcd(n,k); 3. p absent from C(n,k) and p^a | n imply p^a | k.
N2 = 400
pairs = bad2 = bad3 = 0
for n in range(2, N2 + 1):
    fac = factor(n)
    for k in range(1, n + 1):
        c = comb(n, k)
        pairs += 1
        if gcd(n, k) % (n // gcd(n, c)) != 0:
            bad2 += 1
        for p, a in fac.items():
            if c % p != 0 and k % p ** a != 0:
                bad3 += 1
check("saving_dvd_gcd", bad2 == 0, "%d pairs (n<=%d), %d failures" % (pairs, N2, bad2))
check("absent_prime_power_divides_k", bad3 == 0, "%d pairs, %d failures" % (pairs, bad3))

# Legendre valuation cross-check against exact binomials.
badv = 0
for n in range(2, 160):
    for k in range(0, n + 1):
        c = comb(n, k)
        for p in (2, 3, 5, 7, 11):
            v = 0
            while c % p == 0:
                c //= p
                v += 1
            if v != vp_choose(n, k, p):
                badv += 1
check("legendre_vs_exact", badv == 0, "n<160, primes<=11, %d mismatches" % badv)

# 4. f(4r) = 4 for primes 5 <= r < 400 (largest saving equals r).
bad4 = 0
rs = [r for r in primes_upto(399) if r >= 5]
for r in rs:
    n = 4 * r
    best, _ = max_saving(n, {2: 2, r: 1})
    if best != r:
        bad4 += 1
check("f_4r_equals_4", bad4 == 0, "%d primes r in [5,400), %d failures" % (len(rs), bad4))

# 4b. Prime powers: f(p^a) = p, hence n/f = p^(a-1) >= sqrt(n). This is the
# caveat that keeps prime powers harmless for 700(c).
badp = 0
pps = 0
for n in range(4, N1 + 1):
    fac = factor(n)
    if len(fac) == 1:
        p, a = next(iter(fac.items()))
        if a >= 2:
            pps += 1
            best, _ = max_saving(n, fac)
            if best != p ** (a - 1) or best < isqrt(n):
                badp += 1
check("prime_power_caveat", badp == 0,
      "%d prime powers n<=%d with a>=2, n/f=p^(a-1)>=sqrt(n), %d failures" % (pps, N1, badp))

# 5. Six distinct primes: the least hit is 275730 = 2*3*5*7*13*101 with f = 2730.
PR = primes_upto(275730 // 2310 + 1)
six = []


def rec(start, depth, prod, chosen):
    if depth == 6:
        six.append((prod, tuple(chosen)))
        return
    for i in range(start, len(PR)):
        p = PR[i]
        if prod * p ** (6 - depth) > 275730:
            break
        chosen.append(p)
        rec(i + 1, depth + 1, prod * p, chosen)
        chosen.pop()


rec(0, 0, 1, [])
six.sort()
hits = []
for n, ps in six:
    fac = {p: 1 for p in ps}
    best, k = max_saving(n, fac, stop_above=ps[-1])
    if best == ps[-1]:
        hits.append(n)
check("six_prime_least_hit", hits == [275730],
      "%d products of six distinct primes <= 275730; hits %s" % (len(six), hits))
best, k = max_saving(275730, {p: 1 for p in (2, 3, 5, 7, 13, 101)})
check("f_275730", best == 101 and 275730 // best == 2730,
      "n/f = %d, f = %d, first maximising k = %d" % (best, 275730 // best, k))

# Negative control: the least six-prime product is not a hit, with explicit witness.
best, k = max_saving(30030, {p: 1 for p in (2, 3, 5, 7, 11, 13)}, stop_above=13)
check("control_30030_not_hit", best > 13 and gcd(30030, comb(30030, k)) == 30030 // best,
      "k=%d saves %d > 13" % (k, best))

print("SUMMARY %d checks failed" % len(FAILS))
sys.exit(1 if FAILS else 0)
