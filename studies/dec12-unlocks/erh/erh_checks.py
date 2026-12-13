#!/usr/bin/env python3
"""Finite tests of explicit consequences of the extended Riemann hypothesis.

Each check takes a theorem of the form "ERH implies an explicit inequality"
and searches a finite range for a violation.  A violation would refute the
claimed proofs of ERH for Dedekind zeta functions; none is expected, and
passing proves nothing about ERH.  Standard library only.

  A  Bach 1990, Thm 2-3: integers below 2 ln^2 m meet the complement of every
     proper subgroup of (Z/mZ)*.  Checked for prime m as "the integers below
     2 ln^2 p generate (Z/pZ)*".
  B  Miller's test with all bases below 2 ln^2 n is a primality proof.
  C  Hooley 1967: the density of primes with primitive root a.
  D  Bach 1990, Thm 4: prime ideals of norm below 6 ln^2 |D| generate the
     class group of a quadratic field of discriminant D (imaginary case).
"""
import json
import math
import sys
from fractions import Fraction
from math import gcd, isqrt


def strict_log2_bound(c, n):
    """Largest integer a with a < c * ln(n)^2, refusing float ties."""
    v = c * math.log(n) ** 2
    if abs(v - round(v)) < 1e-9:
        raise ArithmeticError(f"bound for {n} too close to an integer")
    return math.floor(v)


def spf_sieve(limit):
    spf = list(range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def prime_factors(n, spf):
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        while n % p == 0:
            n //= p
    return out


# ---------------------------------------------------------------- check A
def least_generating_bound(p, qs):
    """Least k such that 2..k generate (Z/pZ)*, for an odd prime p.

    The integers up to k generate the group exactly when, for every prime
    q dividing p-1, one of them is not a q-th power residue.
    """
    worst = 0
    for q in qs:
        e = (p - 1) // q
        n = 2
        while pow(n, e, p) == 1:
            n += 1
        worst = max(worst, n)
    return worst


def check_bach_generators(limit, spf):
    tightest = (Fraction(0), 0, 0)
    count = 0
    for p in range(5, limit + 1):
        if spf[p] != p:
            continue
        k = least_generating_bound(p, prime_factors(p - 1, spf))
        if k > strict_log2_bound(2, p):
            return {"ok": False, "violation": {"p": p, "k": k}}
        ratio = Fraction(k * 10**6, int(2 * math.log(p) ** 2 * 10**6))
        if ratio > tightest[0]:
            tightest = (ratio, p, k)
        count += 1
    return {"ok": True, "primes": count, "limit": limit,
            "tightest": {"p": tightest[1], "k": tightest[2],
                         "k_over_bound": round(float(tightest[0]), 6)}}


# ---------------------------------------------------------------- check B
def strong_probable_prime(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    x = pow(a, d, n)
    if x in (1, n - 1):
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


def least_strong_witness(n, cap):
    for a in range(2, cap + 1):
        if not strong_probable_prime(n, a):
            return a
    return None


# psi_k: least composite that is a strong probable prime to the first k primes
PSI = {1: 2047, 2: 1373653, 3: 25326001, 4: 3215031751, 5: 2152302898747,
       6: 3474749660383, 8: 341550071728321, 11: 3825123056546413051,
       12: 318665857834031151167461, 13: 3317044064679887385961981}
FIRST_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]


def check_miller(limit, spf):
    worst = (0, 0)
    for n in range(9, limit + 1, 2):
        if spf[n] == n:
            continue
        cap = strict_log2_bound(2, n)
        w = least_strong_witness(n, cap)
        if w is None:
            return {"ok": False, "violation": n}
        if w > worst[0]:
            worst = (w, n)
    records = []
    for k, n in sorted(PSI.items()):
        fooled = all(strong_probable_prime(n, a) for a in FIRST_PRIMES[:k])
        cap = strict_log2_bound(2, n)
        w = least_strong_witness(n, cap)
        if not fooled or w is None:
            return {"ok": False, "violation": {"psi": k, "n": n, "w": w}}
        records.append({"k": k, "n": n, "least_witness": w, "erh_cap": cap})
    return {"ok": True, "limit": limit,
            "largest_least_witness": {"a": worst[0], "n": worst[1]},
            "records": records}


# ---------------------------------------------------------------- check C
def artin_constant(prime_limit=10**6):
    """Product of 1 - 1/(q(q-1)) over primes q, truncated; error < 2/limit."""
    sieve = bytearray([1]) * (prime_limit + 1)
    prod = 1.0
    for q in range(2, prime_limit + 1):
        if sieve[q]:
            prod *= 1 - 1 / (q * (q - 1))
            sieve[q * q::q] = bytearray(len(sieve[q * q::q]))
    return prod


def hooley_density(a, artin):
    """Density for squarefree a > 1 (Hooley's correction when a = 1 mod 4)."""
    if a % 4 != 1:
        return artin
    corr = 1.0
    m, q = a, 2
    mu = 1
    while m > 1:
        if m % q == 0:
            m //= q
            mu = -mu
            corr *= 1 / (q * q - q - 1)
        q += 1
    return artin * (1 - mu * corr)


def check_artin(limit, spf, bases=(2, 3, 5, 6, 7, 10, 13)):
    artin = artin_constant()
    counts = dict.fromkeys(bases, 0)
    total = 0
    for p in range(17, limit + 1):
        if spf[p] != p:
            continue
        total += 1
        qs = prime_factors(p - 1, spf)
        for a in bases:
            if all(pow(a, (p - 1) // q, p) != 1 for q in qs):
                counts[a] += 1
    rows = []
    ok = True
    for a in bases:
        pred = hooley_density(a, artin)
        obs = counts[a] / total
        z = (obs - pred) / math.sqrt(pred * (1 - pred) / total)
        ok = ok and abs(z) < 4
        rows.append({"a": a, "observed": round(obs, 6),
                     "hooley": round(pred, 6), "z": round(z, 2)})
    return {"ok": ok, "primes": total, "limit": limit,
            "artin_constant": round(artin, 9), "rows": rows}


# ---------------------------------------------------------------- check D
def reduce_form(a, b, c):
    while True:
        if c < a:
            a, b, c = c, -b, a
        if -a < b <= a:
            if a == c and b < 0:
                b = -b
            return a, b, c
        r = (b + a) // (2 * a)       # move b into (-a, a]
        if b - 2 * a * r == -a:
            r -= 1
        b, c = b - 2 * a * r, a * r * r - b * r + c


def xgcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def compose(f, g, D):
    a1, b1, _ = f
    a2, b2, _ = g
    s = (b1 + b2) // 2
    d, x, y = xgcd(a1, a2)
    e, t, z = xgcd(d, s)
    x, y = x * t, y * t              # x a1 + y a2 + z s = e
    a3 = a1 * a2 // (e * e)
    b3 = (x * a1 * b2 + y * a2 * b1 + z * (b1 * b2 + D) // 2) // e % (2 * a3)
    c3, rem = divmod(b3 * b3 - D, 4 * a3)
    if rem:
        raise ArithmeticError("composition left the discriminant")
    return reduce_form(a3, b3, c3)


def reduced_forms(D):
    forms = []
    for a in range(1, isqrt(-D // 3) + 1):
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or (a == c and b < 0) or gcd(gcd(a, b), c) != 1:
                continue
            forms.append((a, b, c))
    return forms


def prime_form(p, D):
    for b in range(p + 1):
        if (b * b - D) % (4 * p) == 0:
            return reduce_form(p, b, (b * b - D) // (4 * p))
    return None


def is_fundamental(D, spf):
    def squarefree(n):
        n = abs(n)
        while n > 1:
            p = spf[n]
            n //= p
            if n % p == 0:
                return False
        return True
    if D % 4 == 1:
        return squarefree(D)
    return D % 4 == 0 and (D // 4) % 4 in (2, 3) and squarefree(D // 4)


def generating_norm(D, spf):
    """Class number, and the least B with prime forms of norm <= B generating."""
    h = len(reduced_forms(D))
    identity = reduce_form(1, D % 2, (D % 2 - D) // 4)
    group, gens, p = {identity}, [], 1
    while len(group) < h:
        p += 1
        f = prime_form(p, D) if spf[p] == p else None
        if f is None or f in group:
            continue
        gens.append(f)
        frontier = list(group)
        while frontier:
            fresh = {compose(u, g, D) for u in frontier for g in gens} - group
            group |= fresh
            frontier = list(fresh)
    return h, (p if h > 1 else 0)


def check_class_groups(limit, spf):
    tightest = (0.0, 0, 0, 0)
    fields = 0
    for D in range(-3, -limit - 1, -1):
        if not is_fundamental(D, spf):
            continue
        fields += 1
        h, norm = generating_norm(D, spf)
        if norm > strict_log2_bound(6, -D):
            return {"ok": False, "violation": {"D": D, "norm": norm}}
        ratio = norm / (6 * math.log(-D) ** 2)
        if ratio > tightest[0]:
            tightest = (ratio, D, h, norm)
    return {"ok": True, "fields": fields, "limit": limit,
            "tightest": {"D": tightest[1], "h": tightest[2],
                         "norm": tightest[3],
                         "norm_over_bound": round(tightest[0], 6)}}


def main(argv):
    n_a = int(argv[1]) if len(argv) > 1 else 10**6
    n_d = int(argv[2]) if len(argv) > 2 else 20000
    spf = spf_sieve(max(n_a, n_d))
    out = {"bach_generators": check_bach_generators(n_a, spf),
           "miller": check_miller(n_a, spf),
           "artin_hooley": check_artin(n_a, spf),
           "class_groups": check_class_groups(n_d, spf)}
    out["ok"] = all(v["ok"] for v in out.values())
    json.dump(out, sys.stdout, indent=1)
    print()
    return 0 if out["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
