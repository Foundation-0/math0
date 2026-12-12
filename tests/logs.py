"""Check both logarithm implementations against an independent rational series."""
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
from bounds import ln_unit, log_bounds

TERMS = 96
DEN = lcm(*range(1, TERMS + 1))


@lru_cache(maxsize=None)
def reference_ln(x):
    # Write ln(x) = -ln(1-t) with 0 <= t = a/b <= 1/2. Accumulate
    # sum(t^k/k, k=1..N) exactly over the common denominator DEN*b^N.
    if not 1 <= x <= 2:
        raise ValueError("reference ln outside [1,2]")
    b = x.numerator
    a = b - x.denominator
    numerator, power = 0, 1
    for k in range(1, TERMS + 1):
        power *= a
        numerator = b * numerator + power * (DEN // k)
    scale = b**TERMS
    lower = F(numerator, DEN * scale)
    # Replacing each remaining 1/k with 1/(N+1) gives a geometric tail.
    tail = F(power * a, (TERMS + 1) * (b - a) * scale)
    return lower, lower + tail


def reference_log(x):
    lower, upper = reference_ln(F(2))
    exponent = 0
    while x < 1:
        x *= 2
        exponent -= 1
    while x >= 2:
        x /= 2
        exponent += 1
    a, b = reference_ln(x)
    return exponent + a / upper, exponent + b / lower


def cases():
    values = {F(n, d) for n in range(1, 25) for d in range(1, 25)}
    # Include cases much closer to a power of two than either fixed-point grid.
    for e in range(-58, 59):
        power = F(2)**e
        values.add(power)
        for d in (3, 17, 257, 2**31, 2**32 + 1, 2**48, 2**55 - 1):
            for sign in (-1, 1):
                x = power * F(d + sign, d)
                if max(x.numerator, x.denominator) < 10**18:
                    values.add(x)
    return sorted(values)


def check_interval(x, expected, actual, max_width):
    a, b = expected
    lo, hi = actual
    if not lo <= a <= b <= hi or hi - lo > max_width:
        raise ValueError(f"invalid enclosure at {x}, got {lo} through {hi}")


def main(binary=ROOT / "build" / "logs"):
    values = cases()
    payload = "".join(f"{x.numerator} {x.denominator}\n" for x in values)
    run = subprocess.run([binary], input=payload, capture_output=True, text=True, check=True)
    if run.stderr:
        raise ValueError(run.stderr)
    natural_count = 0
    for x, line in zip(values, run.stdout.splitlines(), strict=True):
        row = tuple(map(F, line.split()))
        bounds = log_bounds(x)
        expected = reference_log(x)
        # Powers of two must give a point interval.
        width = 0 if expected[0] == expected[1] else F(2, 2**32)
        check_interval(x, expected, bounds, width)
        if 1 <= x <= 2:
            natural = ln_unit(x)
            check_interval(x, reference_ln(x), natural, F(1, 2**40))
            bounds += natural
            natural_count += 1
        if row != bounds:
            raise ValueError(f"Python and C differ at {x}")
    print(f"Independent interval checks passed for {len(values)} log2 and {natural_count} ln cases")


if __name__ == "__main__":
    main()
