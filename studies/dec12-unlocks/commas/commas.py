#!/usr/bin/env python3
"""Near-coincidences of powers of 2 and 3 as abc triples.

The Pythagorean, Mercator and later commas are triples 2^p + d = 3^q (or the
reverse).  For each continued-fraction convergent p/q of log_2 3 this prints
the triple, its exact gap d, the abc quality log c / log rad(abc) where d can
be factored, and the exponent kappa in d = c / q^kappa that a Baker-type
bound controls.  It also re-checks Levi ben Gerson's theorem (1343) that
|2^a - 3^b| = 1 only for (1,1), (2,1), (3,2) over a finite range.
Standard library only; all comparisons of powers are exact integers.
"""
import json
import math
import sys
from math import gcd

SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def is_prime(n):
    """Deterministic for n < 3,317,044,064,679,887,385,961,981."""
    if n < 2:
        return False
    if n >= 3317044064679887385961981:
        raise ValueError("outside the proven range of the fixed base set")
    for p in SMALL:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in SMALL:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    for c in range(1, 50):
        x = y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d
    raise ArithmeticError("rho failed")


def factor(n):
    out = {}
    for p in range(2, 10**4):
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if is_prime(m):
            out[m] = out.get(m, 0) + 1
        else:
            f = rho(m)
            stack += [f, m // f]
    return dict(sorted(out.items()))


def log2_3_convergents(count):
    """Convergents p/q of log_2 3, by exact comparison of 3^q with 2^p."""
    # Euclid on the pair (log 3, log 2), held as exact rationals n/d
    p0, q0, p1, q1 = 0, 1, 1, 0
    num, den = (3, 1), (2, 1)  # as exact rationals (n, d) meaning n/d
    out = []
    for _ in range(count):
        a = 0
        n, d = num
        bn, bd = den
        # largest a with (bn/bd)^a <= n/d
        while n * bd >= d * bn:
            n, d = n * bd, d * bn
            a += 1
        num, den = den, (n, d)
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        out.append((p1, q1))
    return out


def levi_ben_gerson(limit):
    hits = []
    for a in range(1, limit + 1):
        b = round(a * math.log(2) / math.log(3))
        for bb in (b - 1, b, b + 1):
            if bb >= 1 and abs(2**a - 3**bb) == 1:
                hits.append((a, bb))
    return hits


def main(argv):
    count = int(argv[1]) if len(argv) > 1 else 10
    limit = int(argv[2]) if len(argv) > 2 else 4000
    rows = []
    for p, q in log2_3_convergents(count):
        two, three = 2**p, 3**q
        c, d = max(two, three), abs(two - three)
        row = {"p": p, "q": q, "sign": "3^q > 2^p" if three > two else "2^p > 3^q",
               "gap_bits": d.bit_length(),
               "kappa": round((math.log(c) - math.log(d)) / math.log(max(q, 2)), 4)}
        if d < 10**24:
            f = factor(d)
            rad = 6
            for r in f:
                rad *= r
            row["d"] = d
            row["d_factors"] = {str(k): v for k, v in f.items()}
            row["quality"] = round(math.log(c) / math.log(rad), 6)
        else:
            row["quality_at_least"] = round(math.log(c) / math.log(6 * d), 6)
        rows.append(row)
    hits = levi_ben_gerson(limit)
    out = {"convergents": rows,
           "levi_ben_gerson": {"range": limit, "solutions": hits,
                               "ok": hits == [(1, 1), (2, 1), (3, 2)]}}
    json.dump(out, sys.stdout, indent=1)
    print()
    return 0 if out["levi_ben_gerson"]["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
