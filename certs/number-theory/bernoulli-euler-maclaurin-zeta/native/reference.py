"""Build exact expectations without the modular recurrence or power polynomial."""

from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import sys


def prime(n):
    return all(n % k for k in range(2, isqrt(n) + 1))


PRIMES = [q for q in range(67, 1024) if prime(q)][:128]
ARGUMENTS = (0, 1, 2, 3, 5, 7, 13, 31, 64, 67, 128, 255, 256, 511, 1000, 1024)


def residues(x):
    return [x.numerator * pow(x.denominator, -1, q) % q for q in PRIMES]


def expectations():
    path = Path(__file__).resolve().parents[1] / "certificates" / "bernoulli.json"
    numbers = [Fraction(s) for s in json.loads(path.read_bytes())]
    if len(numbers) != 61:
        raise ValueError("expected B0 through B60")
    for b in numbers:
        yield residues(b)

    # Factor the *observed* denominator. The native side predicts its factors
    # from the index alone, without reading the Bernoulli certificate.
    for b in numbers[2::2]:
        shifted = b + sum(Fraction(1, p) for p in range(2, 62)
                          if prime(p) and b.denominator % p == 0)
        if shifted.denominator != 1:
            raise ValueError("non-integral von Staudt–Clausen shift")
        yield residues(shifted)
    for b in numbers[2::2]:
        yield residues(b.denominator)

    for exponent in range(21):
        for n in ARGUMENTS:
            yield residues(sum(j**exponent for j in range(1, n + 1)))


def array(values):
    return "{" + ", ".join(map(str, values)) + "}"


def main():
    rows = list(expectations())
    if len(sys.argv) == 1:
        print(f"native reference: {len(rows)} rows across {len(PRIMES)} primes")
        return
    if len(sys.argv) != 2:
        raise SystemExit("expected one output file")
    with Path(sys.argv[1]).open("w", encoding="ascii") as out:
        print("static const row primes =", array(PRIMES) + ";", file=out)
        print("static const uint32_t arguments[SAMPLES] =", array(ARGUMENTS) + ";", file=out)
        print("static const results expected = {{", file=out)
        for values in rows:
            print("    " + array(values) + ",", file=out)
        print("}};", file=out)


if __name__ == "__main__":
    main()
