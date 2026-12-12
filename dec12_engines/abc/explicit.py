"""Effective abc diagnostics for swept triples and independent historical hits."""

import argparse
import math
import os
from fractions import Fraction
from pathlib import Path
from subprocess import check_output

# Nitaj, Table I, rows 1, 2, 4, 9. The factorizations here specify inputs only.
RECORDS = {
    "Reyssat": (2, 3**10 * 109, 23**5),
    "de Weger": (11**2, 3**2 * 5**6 * 7**3, 2**21 * 23),
    "Browkin, Brzezinski, Nitaj": (283, 5**11 * 13**2, 2**8 * 3**8 * 17**3),
    "Nitaj": (13 * 19**6, 2**30 * 5, 3**13 * 11**2 * 31),
}


def radical(n):
    if n < 1:
        raise ValueError("positive integer required")
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    return r * n


def threshold(eps):
    """Return the input to tow_6, preserving the exact ceiling."""
    eps = Fraction(eps)
    if eps <= 0:
        raise ValueError("epsilon must be positive")
    return 10**15 * (1 + math.ceil(1 / eps))


def multiplier_power(triple, eps):
    """Exact v-th power of c / rad(abc)^(1+u/v)."""
    a, b, c = triple
    if min(a, b) < 1 or a + b != c or math.gcd(a, b) != 1:
        raise ValueError("expected a primitive positive sum")
    eps = Fraction(eps)
    if eps <= 0:
        raise ValueError("epsilon must be positive")
    r = math.prod(map(radical, triple))
    v = eps.denominator
    return Fraction(c**v, r ** (eps.numerator + v))


def scan(limit):
    executable = Path(os.environ["ENGINE_BIN"]) / "abc_scan"
    lines = check_output([executable.resolve(), str(limit), "--hits"], text=True)
    hits, best = [], []
    for line in lines.splitlines():
        kind, *values = line.split()
        if kind == "scan":
            print(line)
        else:
            if kind == "top":
                best.append(line)
            elif kind == "hit":
                hits.append(tuple(map(int, values[:3])))
    for line in best:
        print(line)
    return hits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=20_000)
    parser.add_argument("--eps", type=Fraction, default=Fraction(1, 2))
    args = parser.parse_args()
    eps = args.eps
    if eps <= 0 or max(eps.denominator, eps.numerator) > 256:
        parser.error("use positive epsilon with numerator and denominator at most 256")
    if not 2 <= args.limit <= 1_000_000:
        parser.error("use a limit between 2 and 1000000")
    hits = scan(args.limit)
    # Every non-hit gives c/R^(1+eps) <= c^(-eps) <= 2^(-eps).
    value, triple = max((multiplier_power(t, eps), t) for t in [(1, 1, 2), *hits])
    v = eps.denominator
    print(f"eps={eps} K=tow_6({threshold(eps)}) sweep_max^{v}={value} at {triple}")
    for name, triple in RECORDS.items():
        value = multiplier_power(triple, eps)
        r = math.prod(map(radical, triple))
        c = triple[2]
        print(
            f"{name} {triple} R={r} q={math.log(c) / math.log(r):.10f} "
            f"threshold/c=K/{c} (K/observed)^{v}=K^{v} * {1 / value}"
        )


if __name__ == "__main__":
    main()
