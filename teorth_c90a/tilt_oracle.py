"""Bound the cubic tilt using a lower approximation to the first 32 atoms."""

import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

PIN = "5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707"


def parameters(data, low=1000):
    sieve = bytearray(10**7 + 1)
    for p in range(2, isqrt(10**7) + 1):
        if not sieve[p]:
            sieve[p * p :: p] = b"x" * ((10**7 - p * p) // p + 1)
    idx = band = 0
    for p in range(37, len(sieve)):
        if sieve[p]:
            continue
        if p <= data["P_R"]:
            d, b = data["deltas_num"][idx], data["delta_scale"]
            idx += 1
        else:
            if p > data["mid_breaks"][band]:
                band += 1
            d, b = data["mid_deltas_num"][band], data["mid_deltas_den"]
        if p > low:
            yield p, d, b


def evaluate(path):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("certificate hash")
    unit = 1 << 85
    law = [unit] + [0] * 31
    count = 0
    for p, d, b in parameters(json.loads(raw)):
        # Common denominator for P(D=1) and 8 P(D=2), each divided by E[D^3].
        cube = (p - 1) ** 3
        normal = ((b - d) * cube + b * (7 * p * p - 2 * p + 1)) * p * p
        one = ((b - d) * p - b) * cube * p
        two = 8 * b * (p - 1) * cube
        if one <= 0 or one + two >= normal:
            raise ValueError("tilted factor")
        for j in range(len(law) - 1, 0, -1):
            law[j] = (law[j] * one + law[j - 1] * two) // normal
        law[0] = law[0] * one // normal
        count += 1
    # Unrepresented probability can be charged at most 1 for each outcome.
    # This includes dropped atoms, rounding loss and all D >= 3.
    missing = unit - sum(law)
    atom = max(law)
    if count != 664579 - 168 or missing < 0:
        raise ValueError("block or atom count")
    bound = Fraction(49 * atom + 27 * missing, 27 * unit)
    print(
        "block size",
        count,
        "mode",
        law.index(atom),
        "atom",
        atom,
        "missing",
        missing,
        "unit",
        unit,
    )
    print("factor with 2", -(-(2 * atom + missing) * 10**6 // unit))
    print("factor with 49/27", -(-bound * 10**6 // 1))
    return bound


if __name__ == "__main__":
    evaluate(sys.argv[1])
