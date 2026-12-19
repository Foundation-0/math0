"""Product-form oracle. No dependency on the other oracle or the Zenodo scripts."""
from functools import cache
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent


def source(name, digest):
    data = ROOT.joinpath(name).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError("unrecognized source: " + name)
    return data


def gl(n, q):
    return prod(q**n - q**i for i in range(n))


@cache
def floor_supply(k):
    total = 0
    for d in range(1, k + 1):
        e, dim = k - d, d * (d + 1) // 2
        if e <= dim:
            top = prod(2**dim - 2**i for i in range(e))
            bot = gl(e, 2) * gl(d, 2)
            total += (top + bot - 1) // bot
    return total


def part(n, p):
    v = 1
    while n % p == 0:
        n //= p
        v *= p
    return v


def prime_cap(p, b):
    basic = better = 1  # elementary abelian rank b
    for d in range(1, b):
        first = d * (d + 1) // 2
        rest = sum(first + d * i for i in range(1, b - d))
        basic += p**(first + rest)
        better += (1 + d // 2) * p**(d + rest)
    return min(basic, better)


def certificate():
    small = dict(tuple(map(int, row.split())) for row in source(
        "A000001.txt", "54358f9bf5875f13f2e56c89f55c5942f868cc96f7a7fa653e2b133d1ad5a0f3"
    ).splitlines() if row.strip())
    if set(small) != set(range(2048)):
        raise ValueError("incomplete small table")
    data = json.loads(source("horn.json", "cd157b85425957b049d896d9a834f037e0b2d9a478605b94cc70abd1b935ac78"))["data"]
    exact = {n: small[n] for n in range(1, 2048)}
    for n in range(2048, 4096):
        ns, sol = data[n - 1][:2]
        if min(ns, sol) >= 0:
            exact[n] = ns + sol
    if set(range(1, 4096)) - exact.keys() != {2048, 3072}:
        raise ValueError("unexpected missing order")

    ranks = []
    for d in range(2, 10):
        # Normalizer of a nontrivial cyclic subgroup of order three on the top.
        tor = max(2 * part(gl(d - 2*r, 2) * gl(r, 4), 2) for r in range(1, d//2 + 1))
        alpha = part(gl(d, 2), 3)
        lift = 2**(d * (9 - d))
        ranks.append([d, alpha, tor, lift, alpha * tor * lift * 512])
    upper = (exact[1024] * (1024 + part(gl(10, 2), 3))
             + exact[512] * max(row[-1] for row in ranks))

    blocks, mixed = [], []
    for k in range(2, 13):
        orders = [n for n in range(2**(k-1) + 1, 2**k) if n in exact]
        best = max(orders, key=exact.__getitem__)
        bound = exact[2**k] if k <= 10 else floor_supply(k)
        if exact[best] > bound or (k == 12 and upper > bound):
            raise ValueError(f"dyadic comparison failed at {k}")
        blocks.append([k, len(orders), best, exact[best], bound])
        for q in (3, 5, 7, 9, 15):
            c = q.bit_length()
            if c <= k:
                n = q << (k - c)
                mixed.append([k, q, n, "upper" if n == 3072 else "exact",
                              upper if n == 3072 else exact[n]])

    powers = []
    for p in range(3, 8192, 2):
        if any(p % t == 0 for t in range(3, isqrt(p) + 1, 2)):
            continue
        n, b = p*p, 2
        while n < 1 << 26:
            k = n.bit_length()
            u = exact[n] if n < 2048 else prime_cap(p, b)
            l = exact[2**k] if k <= 10 else floor_supply(k)
            if u > l:
                raise ValueError(f"prime power not certified: {p}^{b}")
            powers.append([p, b, k, u, l])
            n *= p
            b += 1
    return dict(blocks=blocks, mixed=mixed, ranks=ranks, upper3072=upper,
                prime_powers=powers, orbit_supply=[floor_supply(k) for k in range(2, 27)])


if __name__ == "__main__":
    raw = (json.dumps(certificate(), sort_keys=True, separators=(",", ":")) + "\n").encode()
    if len(sys.argv) == 1:
        sys.stdout.buffer.write(raw)
    elif len(sys.argv) == 2:
        if Path(sys.argv[1]).read_bytes() != raw:
            sys.exit(1)
    else:
        sys.exit(2)
