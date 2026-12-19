"""Check both full convolutions directly by modular transforms and CRT."""

import json
from array import array
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from hashlib import sha256
from itertools import repeat
from math import isqrt, prod
from pathlib import Path
from sys import argv


PRIMES = (998244353, 1004535809, 897581057, 985661441,
          935329793, 740294657, 715128833, 683671553)
SEED = "1a95b6b204ae61634c749944ced10ccb40c1238b0737e5a3df26c1811727b815"


def read_seed(path):
    raw = Path(path).read_bytes().replace(b"\r\n", b"\n")
    if sha256(raw).hexdigest() != SEED:
        raise ValueError("Unexpected input digest")
    cells = list(map(int, raw.splitlines()[1:]))
    if len(cells) != 524288 or min(cells) < 0 or sum(cells) != 91795866939857498164:
        raise ValueError("Invalid input")
    return cells


def refine(cells, plan):
    cells = cells.copy()
    for pos, change in plan["patch"]:
        if type(pos) is not int or type(change) is not int or not 0 <= pos < len(cells):
            raise ValueError("Invalid patch entry")
        cells[pos] += change
    slope, shift = plan["tilt"], plan["split"]
    if type(slope) is not int or type(shift) is not int or min(cells) < 0:
        raise ValueError("Invalid refinement")
    refined = []
    for j, h in enumerate(cells):
        # Round to nearest integer, with half-integers rounded upwards.
        q, r = divmod(h * (10**23 + j * slope), 10**23)
        y = q + (2 * r >= 10**23)
        refined.extend((y * (10**14 + shift), y * (10**14 - shift)))
    return refined


def modular_square(cells, p):
    n = 2 * len(cells)
    if n & (n - 1) or (p - 1) % n or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        raise ValueError("Invalid transform size or prime")
    root = pow(3, (p - 1) // n, p)
    if pow(root, n // 2, p) != p - 1:
        raise ValueError("Wrong root order")
    row = [v % p for v in cells] + [0] * len(cells)
    # Forward decimation in frequency leaves the spectrum in bit-reversed order.
    gap = n // 2
    while gap:
        step = pow(root, n // (2 * gap), p)
        factors = [1]
        for _ in range(1, gap):
            factors.append(factors[-1] * step % p)
        for first in range(0, n, 2 * gap):
            for i, w in enumerate(factors, first):
                a, b = row[i], row[i + gap]
                row[i] = (a + b) % p
                row[i + gap] = (a - b) * w % p
        gap //= 2
    row = [a * a % p for a in row]
    # Inverse decimation in time consumes precisely that order.
    gap = 1
    while gap < n:
        step = pow(root, -(n // (2 * gap)), p)
        factors = [1]
        for _ in range(1, gap):
            factors.append(factors[-1] * step % p)
        for first in range(0, n, 2 * gap):
            for i, w in enumerate(factors, first):
                a, b = row[i], row[i + gap] * w % p
                row[i] = (a + b) % p
                row[i + gap] = (a - b) % p
        gap *= 2
    scale = pow(n, -1, p)
    return array("I", (a * scale % p for a in row))


def score(cells, primes):
    # Cauchy-Schwarz bounds each coefficient by the sum of the squares.
    if min(cells) < 0 or sum(a * a for a in cells) >= prod(primes):
        raise ValueError("Outside the unique unsigned reconstruction range")
    with ProcessPoolExecutor(max_workers=4) as pool:
        modulus = 1
        result = [0] * (2 * len(cells))
        for p, row in zip(primes, pool.map(modular_square, repeat(cells), primes)):
            inverse = pow(modulus, -1, p)
            for i, y in enumerate(row):
                x = result[i]
                result[i] = x + modulus * ((y - x) * inverse % p)
            modulus *= p
    mass = sum(cells)
    if result.pop() != 0 or sum(result) != mass**2:
        raise ValueError("Convolution support or mass mismatch")
    top = max(result)
    if result.count(top) != 1:
        raise ValueError("Non-unique peak")
    return dict(mass=mass, maximum=top, index=result.index(top),
                ratio=str(Fraction(2 * len(cells) * top, mass**2)))


def main(path):
    plan = json.loads(Path(__file__).with_name("certificate.json").read_bytes())["peak"]
    cells = read_seed(path)
    initial = score(cells, PRIMES[:4])
    if (initial["maximum"], initial["index"]) != (12075591165117175014653223584509726, 402606):
        raise ValueError("Seed mismatch")
    final = score(refine(cells, plan), PRIMES)
    for key, value in final.items():
        if type(plan[key]) is not type(value) or plan[key] != value:
            raise ValueError(f"Refined {key} mismatch")
    if Fraction(final["ratio"]) >= Fraction(initial["ratio"]):
        raise ValueError("No improvement")
    print("Direct modular convolutions agree with both peak claims.")


if __name__ == "__main__":
    main(*argv[1:])
