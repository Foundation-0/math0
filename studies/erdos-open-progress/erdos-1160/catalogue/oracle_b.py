"""Recurrence-form oracle using Horn's split catalogue for the whole finite range."""
import hashlib
import json
from math import factorial
from pathlib import Path
import sys


def compute():
    payload = Path(__file__).with_name("horn.json").read_bytes()
    if hashlib.sha256(payload).hexdigest() != "cd157b85425957b049d896d9a834f037e0b2d9a478605b94cc70abd1b935ac78":
        raise RuntimeError("catalogue identity")
    counts = [None]
    for x, y, *_ in json.loads(payload)["data"][:4095]:
        counts.append(None if x < 0 or y < 0 else x + y)
    if [i for i in range(1, 4096) if counts[i] is None] != [2048, 3072]:
        raise RuntimeError("unknown totals")

    # Gaussian Pascal recurrence; orient by dimension up to the needed codomain rank.
    planes = [[1] + [0]*26]
    for dim in range(1, 352):
        prev = planes[-1]
        planes.append([1] + [((1 << j) * prev[j] + prev[j-1]) for j in range(1, 27)])
    lin = [1]
    for d in range(1, 27):
        lin.append(lin[-1] * 2**(d-1) * (2**d-1))
    supply = {}
    for k in range(2, 27):
        value = 0
        for e in range(k):
            d = k - e
            num = planes[d*(d+1)//2][e]
            quot, rem = divmod(num, lin[d])
            value += quot + int(rem != 0)
        supply[k] = value

    def odd_choices(d):
        pairs = d // 2
        f, z = factorial(pairs), 3**pairs
        while not f % 3:
            f, z = f // 3, 3*z
        return z

    rankdata = []
    for d in range(2, 10):
        # Inverting an order-three element may apply Frobenius to its moving part.
        normbits = max(1 + u*(u-1)//2 + ((d-u)//2)*((d-u)//2-1)
                       for u in range(d % 2, d, 2))
        parameters = [d, odd_choices(d), 1 << normbits, (1 << (9-d))**d]
        rankdata.append(parameters + [512 * parameters[1] * parameters[2] * parameters[3]])
    exc = counts[512] * max(x[4] for x in rankdata)
    exc += counts[1024] * (2**10 + odd_choices(10))

    buckets = {k: [] for k in range(2, 13)}
    for order, number in enumerate(counts[3:], 3):
        if number is not None and order & (order - 1):
            buckets[(order-1).bit_length()].append((number, -order))
    blocks = []
    families = []
    for exp, bucket in buckets.items():
        total, neg = max(bucket)
        target = counts[1 << exp] if exp < 11 else supply[exp]
        if max(total, exc if exp == 12 else 0) > target:
            raise ArithmeticError(exp)
        blocks.append([exp, len(bucket), -neg, total, target])
        for co in [3, 5, 7, 9, 15]:
            order = co
            while 2*order < 2**exp:
                order *= 2
            if order < 2**exp:
                val = counts[order]
                families.append([exp, co, order, "exact" if val is not None else "upper",
                                 exc if val is None else val])

    sieve = bytearray([1]) * 8193
    for i in range(2, 91):
        if sieve[i]:
            for j in range(i*i, 8193, i):
                sieve[j] = 0
    rows = []
    for b in range(2, 17):
        for p in range(3, 8193, 2):
            n = p**b
            if n >= 67108864:
                break
            if not sieve[p]:
                continue
            k = (n-1).bit_length()
            if n <= 2047:
                hi = counts[n]
            else:
                naive = sum(p**(b*j*(b-j)//2) for j in range(1, b+1))
                refined = 1
                for j in range(1, b):
                    steps = b-j-1
                    power = j + steps*j*(j+1)//2 + j*steps*(steps+1)//2
                    refined += (j//2 + 1)*p**power
                hi = min(naive, refined)
            lo = counts[1 << k] if k <= 10 else supply[k]
            if hi > lo:
                raise ArithmeticError((n, hi, lo))
            rows.append([p, b, k, hi, lo])
    return {"upper3072": exc, "ranks": rankdata, "mixed": families, "blocks": blocks,
            "orbit_supply": list(supply.values()), "prime_powers": sorted(rows)}


if __name__ == "__main__":
    expected = json.dumps(compute(), separators=(",", ":"), sort_keys=True) + "\n"
    if not sys.argv[1:]:
        print(expected, end="")
    elif len(sys.argv) != 2:
        raise SystemExit(2)
    elif Path(sys.argv[1]).read_bytes() != expected.encode("ascii"):
        raise SystemExit(1)
