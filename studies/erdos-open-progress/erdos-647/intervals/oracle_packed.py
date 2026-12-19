"""Independent verifier: cyclic bit masks followed by partial window factorization."""

import hashlib
from math import isqrt


def primes_to(limit):
    live = bytearray([1]) * (limit + 1)
    for i in range(2, isqrt(limit) + 1):
        if live[i]:
            for j in range(i*i, limit+1, i):
                live[j] = 0
    return [i for i in range(2, limit+1) if live[i]]


def prepare(low):
    modulus = 360360
    divs = [i for i in range(1, modulus+1) if modulus % i == 0]
    allowed = bytearray([1]) * modulus
    for d in divs:
        t = sum(d % s == 0 for s in divs)
        for k in range(1, 2*t-2):
            if low - k > d*d:
                j = k % d
                allowed[j::d] = bytes(len(range(j, modulus, d)))
    if allowed.count(1) != 1 or allowed[0] != 1:
        raise ValueError("incomplete base reduction")
    shifts = []
    for h in range(1, 25):
        if modulus % h == 0:
            t = len([v for v in divs if h % v == 0])
            if 4*t >= h+3:
                shifts.append(h)
    return modulus, shifts


def rest_lb(x):
    if x == 1:
        return 1
    if x > 3 and pow(3, x-1, x) != 1:
        return 3 if isqrt(x)**2 == x else 4
    return 2


def obstruction(n, depth, primes):
    rem = [n-h for h in range(depth+1)]
    mult = [1] * (depth+1)
    for p in primes:
        for h in range(n % p or p, depth+1, p):
            x, a = rem[h], 1
            while x % p == 0:
                x //= p
                a += 1
            rem[h] = x
            mult[h] *= a
            if mult[h] * (1 + (x != 1)) >= h+3:
                return True
    return any(mult[h]*rest_lb(rem[h]) >= h+3 for h in range(1, depth+1))


def regression(small):
    # Incorrect barrier claims, including delayed first violations and
    # cases one unit either side of inclusive-budget / strict-k boundaries.
    families = {
        1: (25, 27, 28, 29, 31, 33),
        2: (26, 30, 32, 38, 42),
        3: (48, 108, 168, 228, 264),
        4: (60, 84, 180, 384, 504),
        5: (720, 1440, 5640),
        14: (604517614941240,),
        18: (5220879216167160,),
    }
    count = 0
    for h, tests in families.items():
        for n in tests:
            if obstruction(n, h-1, small) or not obstruction(n, h, small):
                raise ValueError(("prefix boundary", n, h))
            count += 1
    for n in (2, 3, 4, 5, 6, 8, 10, 12, 24):
        if obstruction(n, n-1, small):
            raise ValueError(("known barrier", n))
    return count


def check_interval(a, b, primes):
    w, banned = prepare(a)
    wheel_primes = [p for p in primes if 13 < p <= 503]
    if any(w % p == 0 or (h*p)**2 >= a-h for h in banned for p in wheel_primes):
        raise ValueError("invalid divisor-pair bound")
    first_index, last_index = a//w + 1, b//w
    span = 17*19
    width = 65536
    tail = []
    for s in range(span):
        if any((s*w-h) % p == 0 for p in (17, 19) for h in banned):
            continue
        masks = []
        for p in wheel_primes[2:]:
            bad = {h % p for h in banned}
            pattern = sum(1 << i for i in range(p) if ((span*i+s)*w) % p not in bad)
            reps = (width + 2*p - 1)//p
            masks.append((p, pattern * (((1 << (reps*p))-1)//((1 << p)-1))))
        start = -((s-first_index)//span)
        stop = (last_index-s)//span+1
        for x in range(start, stop, width):
            bits = (1 << min(width, stop-x))-1
            for p, mask in masks:
                bits &= mask >> (x % p)
            while bits:
                unit = bits & -bits
                t = x + unit.bit_length() - 1
                tail.append((span*t+s)*w)
                bits ^= unit
    tail.sort()
    checksum = hashlib.sha256()
    unaccounted = []
    cheap = [p for p in primes if p <= 251]
    for n in tail:
        checksum.update(str(n).encode() + b"\n")
        if not obstruction(n, 96, cheap) and not obstruction(n, 512, primes):
            unaccounted.append(n)
    print(a, b, last_index-first_index+1, len(tail), checksum.hexdigest(), unaccounted, flush=True)
    if unaccounted:
        raise RuntimeError("incomplete interval exclusion")


if __name__ == "__main__":
    trial = primes_to(65536)
    print("negative_controls", regression(trial), flush=True)
    for a in (10000000000000000000000, 1000000000000000000000000000000):
        check_interval(a, a+1000000000000000, trial)
