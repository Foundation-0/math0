"""Exact independent reconstruction of the six circulant certificates."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
PRIMES = tuple(n for n in range(3, 98, 2)
               if all(n % d for d in range(2, isqrt(n) + 1)))
WORDS = ((0,), (0, 1), (2, 0, 0, 0), (0, 1, 2, 1),
         (0, 0, 1, 2, 0, 2, 1, 0),
         tuple(a*b % 4 for a in range(4) for b in range(4)))


def require(condition):
    if not condition:
        raise ValueError("arithmetic invariant failed")


def real_corr(mask, n, d):
    rotated = ((mask << d) | (mask >> (n-d))) & ((1 << n)-1)
    return n - 2*(mask ^ rotated).bit_count()


def binary_scan():
    hist = Counter()
    solutions = bound = 0
    for mask in range(1 << 16):
        # A difference has magnitude two exactly where the two bytes differ.
        bound = max(bound, 2*int((mask & 255) != (mask >> 8)))
        if mask.bit_count() == 6:
            peak = max(abs(real_corr(mask, 16, d)) for d in range(1, 16))
            hist[peak] += 1
            solutions += peak == 0
        else:
            solutions += all(real_corr(mask, 16, d) == 0 for d in range(1, 16))
    require(sum(hist.values()) == 8008 and min(hist) > 0 and solutions == 0)
    return {"histogram": sorted([k, v] for k, v in hist.items()),
            "masks": 1 << 16, "min_peak": min(hist), "sum_plus_4": sum(hist.values()),
            "zero_autocorr": solutions}, bound


def census(scan):
    rows = []
    for n in range(1, 37):
        if n in (1, 4):
            count = sum(all(real_corr(mask, n, d) == 0 for d in range(1, n))
                        for mask in range(1 << n))
            rows.append([n, 1, count, 0])
        elif n == 16:
            rows.append([n, 0, scan["zero_autocorr"], 2])
        elif n == 36:
            rows.append([n, 0, 0, 3])
        else:
            require(n % 4 or isqrt(n // 4)**2 != n // 4)
            rows.append([n, 0, 0, 1])
    return rows


def reduce36(c):
    v = list(c)
    for i in range(35, 11, -1):
        v[i-6] += v[i]
        v[i-12] -= v[i]
    return v[:12]


def bounds(limit):
    def word(n, mask):
        return [1-2*((mask >> j) & 1) for j in range(n)]

    require(limit == 2 and abs(word(16, 1)[0]-word(16, 1)[8]) == limit)
    # Each pair of reduced coefficients sees just one six-letter column.
    maximum = 0
    for col in product((-1, 1), repeat=6):
        a, b, c, d, e, f = col
        v = [0]*36
        v[::6] = col
        red = reduce36(v)
        require((red[0], red[6]) == (a-c-d+f, b+c-e-f))
        maximum = max(maximum, abs(red[0]), abs(red[6]))
    mask = (1 << 12) | (1 << 18)
    require(maximum == reduce36(word(36, mask))[0] == 4)
    for a in range(36):
        require(max(map(abs, reduce36([6*int(j == a) for j in range(36)]))) == 6)
    return {"phi16": {"masks": 65536, "max_coeff_bound": limit, "target": 4,
                      "witness_mask": 1},
            "phi36": {"max_coeff_bound": maximum, "self_conjugacy": [2**3 % 9, 3 % 4],
                      "target": 6, "witness_mask": mask}}


def gaussian_norm(exps):
    counts = [0]*4
    for a in exps:
        counts[a % 4] += 1
    return (counts[0]-counts[2])**2 + (counts[1]-counts[3])**2


def perfect4(w):
    n = len(w)
    return all(gaussian_norm(a-w[(i+d) % n] for i, a in enumerate(w)) == 0
               for d in range(1, n))


def dft_norm(exps, k, frank=False):
    """Carry-free product of exponent histograms in base 65536."""
    n = len(exps)
    require(n*n < 65536)
    x = y = 0
    for j, e in enumerate(exps):
        r = (e+j*k) % n
        x += 1 << (16*r)
        y += 1 << (16*((-r) % n))
    z = x*y
    z = (z & ((1 << (16*n))-1)) + (z >> (16*n))
    v = [(z >> (16*r)) & 65535 for r in range(n)]
    if frank:
        return [a-b for a, b in zip(v[:8], v[8:])]
    return [a-v[-1] for a in v[:-1]]


def gaussian():
    # Each orbit under a common phase has four words and one with first entry 1.
    counts = [4*sum(perfect4((0,)+tail) for tail in product(range(4), repeat=n-1))
              for n in range(1, 9)]
    witnesses = []
    for w in WORDS:
        norm = gaussian_norm(w)
        require(perfect4(w) and norm == len(w))
        witnesses.append([len(w), w, norm])
    frank = [4*e for e in WORDS[-1]]
    norms = [dft_norm(frank, k, True) for k in range(16)]
    require(all(v == [16]+[0]*7 for v in norms))
    return {"counts_1_to_8": counts, "frank_dft_norms": [v[0] for v in norms],
            "witnesses": witnesses}


def phase_corr(w, d):
    p = len(w)
    v = [0]*p
    for j, e in enumerate(w):
        v[(e-w[(j+d) % p]) % p] += 1
    return v


def prime_rows():
    rows = []
    for p in PRIMES:
        w = [j*j % p for j in range(p)]
        diag = phase_corr(w, 0)
        require(diag == [p]+[0]*(p-1))
        off = 0
        for d in range(1, p):
            v = phase_corr(w, d)
            off = max(off, max(abs(x-v[-1]) for x in v[:-1]))
        norms = [dft_norm(w, k) for k in range(p)]
        flat = all(v == [p]+[0]*(p-2) for v in norms)
        total = sum(v[0] for v in norms)
        require(off == 0 and flat and total == p*p)
        par = Fraction(p*max(v[0] for v in norms), total)
        coh = Fraction(max(v[0] for v in norms), total)
        rows.append([p, diag[0], off, int(flat), total, par.numerator, par.denominator,
                     coh.numerator, coh.denominator])
    require(len(rows) == 24)
    return rows


def even_rows():
    rows = []
    for m in range(2, 7):
        n = 2*m
        v = phase_corr([j*j % n for j in range(n)], m)
        r = (-m*m) % n
        require(v[r] == n)
        rows.append([n, m, r, v[r]**2])
    return rows


def reconstruct():
    scan, maximum = binary_scan()
    return {"ryser_census_1_to_36": census(scan), "n16_exhaustion": scan,
            "turyn_cyclotomic_bounds": bounds(maximum),
            "bh4_census_and_witnesses": gaussian(), "odd_prime_bh_table": prime_rows(),
            "even_naive_chirp_obstructions": even_rows()}


def encode(data):
    def compact(obj):
        return json.dumps(obj, sort_keys=True, separators=(",", ":"))

    lines = [compact(k)+":"+compact(v) for k, v in data.items()]
    return ("{\n"+",\n".join(lines)+"\n}\n").encode("ascii")


def checksum(raw):
    return (sha256(raw).hexdigest()+"  certificate.json\n").encode("ascii")


def main(args):
    data = reconstruct()
    raw = encode(data)
    cert, digest = ROOT/"certificate.json", ROOT/"certificate.sha256"
    if args == ["--emit"]:
        sys.stdout.buffer.write(raw)
    elif args == ["--write"]:
        cert.write_bytes(raw)
        digest.write_bytes(checksum(raw))
    elif not args:
        try:
            stored = cert.read_bytes()
            valid = digest.read_bytes() == checksum(stored) and stored == raw
        except OSError:
            valid = False
        if not valid:
            print("certificate mismatch", file=sys.stderr)
            return 1
        scan = data["n16_exhaustion"]
        counts = data["bh4_census_and_witnesses"]["counts_1_to_8"]
        print(f"n=16 masks={scan['masks']} sum+4={scan['sum_plus_4']} "
              f"min-peak={scan['min_peak']} solutions={scan['zero_autocorr']}")
        print("BH4 counts=" + ",".join(map(str, counts)) +
              f" flat primes={len(data['odd_prime_bh_table'])} even failures=5")
    else:
        raise SystemExit("usage: verify_circulant_bh.py [--emit|--write]")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

