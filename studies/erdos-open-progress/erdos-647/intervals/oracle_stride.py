"""Exhaust a pair of high intervals by CRT lanes and strided bytearray sieves."""

from functools import cache
from hashlib import sha256
from math import gcd, isqrt


@cache
def tau(d):
    return 2 * sum(d % j == 0 for j in range(1, isqrt(d) + 1)) - (isqrt(d) ** 2 == d)


def pairs(n, k, d):
    return 0 < k < n and d > 0 and (n - k) % d == 0 and d * d < n - k and 2 * tau(d) > k + 2


def wheel(lo):
    m = 1
    for p in (2, 2, 3, 2, 3, 5, 7, 11, 13):
        for r in range(1, p):
            for k in range(1, 25):
                d = gcd(m * r - k, p * m)
                if lo >= d * d + k and 2 * tau(d) > k + 2:
                    break
            else:
                raise ArithmeticError(("unproved wheel lift", m, p, r))
        m *= p
    return m


def fermat_kill(n, k, base):
    if not 0 < k < n or n % k:
        return False
    z = n // k - 1
    if not 1 < base < z or gcd(z, k) != 1:
        return False
    budget = (k + 2) // tau(k)
    if budget > 3 or (budget == 3 and isqrt(z) ** 2 == z):
        return False
    return pow(base, z - 1, z) != 1


def killed(n):
    if any(fermat_kill(n, k, 2) for k in (1, 2, 3, 4, 6, 12)):
        return True
    for cap, depth in ((4096, 128), (65536, 512)):
        counts = [0] * (depth + 1)
        if n - depth <= cap * cap:
            raise ArithmeticError("paired divisor sets need not be disjoint")
        for d in range(1, cap + 1):
            for k in range((n - 1) % d + 1, depth + 1, d):
                counts[k] += 2
                if counts[k] > k + 2:
                    return True
    return False


def controls():
    # False local refutations: a prime square is allowed at k=1 even
    # when its base-2 Fermat test fails; equality is not a violation.
    bad = [(p * p + 1, 1, 2) for p in range(3, 110) if tau(p) == 2]
    bad += [(17, 1, 17), (13, 4, 2), (28, 4, 2), (19, 2, 2), (0, 1, 2)]
    boundary = [(5, 1, 2), (10, 2, 2), (14, 2, 5), (24, 24, 1), (24, 0, 1)]
    if any(fermat_kill(*row) for row in bad) or any(pairs(*row) for row in boundary):
        raise ArithmeticError("accepted a false local rejection")
    if not pairs(31, 1, 2) or not fermat_kill(36, 1, 2):
        raise ArithmeticError("missed a valid local rejection")
    return len(bad) + len(boundary)


def scan(lo, hi):
    m = wheel(lo)
    ks = [k for k in range(1, 25) if m % k == 0 and 4 * tau(k) > k + 2]
    ps = [p for p in range(17, 504) if tau(p) == 2]
    if lo < (max(ks) * max(ps)) ** 2 + max(ks):
        raise ArithmeticError("sieve prime too large")
    period = 17 * 19 * 23
    step = m * period
    classes = [r for r in range(period) if all((m*r-k) % p for p in ps[:3] for k in ks)]
    translates = [(p, [(pow(step, -1, p) * k) % p for k in ks], pow(step, -1, p)) for p in ps[3:]]
    tail = []
    for r in classes:
        first = lo + 1 + (m*r - lo - 1) % step
        size = max(0, (hi - first) // step + 1)
        flags = bytearray(b"\1") * size
        for p, roots, inv in translates:
            offset = first * inv % p
            for root in roots:
                j = (root - offset) % p
                flags[j::p] = bytes(len(range(j, size, p)))
        j = flags.find(1)
        while j >= 0:
            tail.append(first + step*j)
            j = flags.find(1, j+1)
    tail.sort()
    digest = sha256("".join(f"{n}\n" for n in tail).encode("ascii")).hexdigest()
    unresolved = [n for n in tail if not killed(n)]
    print(lo, hi, hi // m - lo // m, len(tail), digest, unresolved, flush=True)
    if unresolved:
        raise ArithmeticError("unresolved candidates are not certified barriers")


if __name__ == "__main__":
    print("negative_controls", controls(), flush=True)
    for lower in (10**22, 10**30):
        scan(lower, lower + 10**15)
