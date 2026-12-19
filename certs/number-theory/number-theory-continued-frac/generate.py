"""Construct the five certificate tables and their SHA-256 manifest."""

import argparse
import hashlib
import json
import math
import struct
from collections import deque
from fractions import Fraction
from pathlib import Path


def quotients(p, q):
    """Euclidean quotients, with floor division also for negative p."""
    terms = []
    while q:
        a, r = divmod(p, q)
        terms.append(a)
        p, q = q, r
    return terms


def matrices(terms):
    """Right-multiply the running matrix by each partial quotient matrix."""
    p, u, q, v = 1, 0, 0, 1
    for a in terms:
        p, u, q, v = a * p + u, p, a * q + v, q
        yield [p, u, q, v]


def rational_inputs():
    for q in range(1, 41):
        for p in range(-2 * q, 2 * q + 1):
            if math.gcd(p, q) == 1:
                yield p, q

    f, g = 0, 1
    for _ in range(500):
        f, g = g, f + g
    yield g, f
    ratio = Fraction(10**100 + 1, 10**80 + 7)
    yield ratio.numerator, ratio.denominator
    yield -ratio.numerator, ratio.denominator


def rationals():
    for p, q in rational_inputs():
        terms = quotients(p, q)
        matrix = list(matrices(terms))[-1]
        yield {"P": p, "Q": q, "terms": terms, "matrix": matrix}


def period_states(D, a0):
    """Expand (sqrt(D) + m) / d starting just after the integer part."""
    m, d, a = 0, 1, a0
    states = []
    while True:
        m = d * a - m
        d, r = divmod(D - m * m, d)
        if r or d <= 0:
            raise ArithmeticError("invalid complete quotient")
        a = (a0 + m) // d
        states.append([m, d, a])
        if (m, d) == (a0, 1):
            return states


def unit_powers(D, unit):
    x, y = unit
    u, v = 1, 0
    for _ in range(8):
        u, v = u * x + D * v * y, u * y + v * x
        yield [u, v]


def roots():
    for D in range(2, 121):
        a0 = math.isqrt(D)
        if a0 * a0 == D:
            continue
        states = period_states(D, a0)
        period = [s[2] for s in states]
        products = matrices([a0] + period * 2)
        pairs = [[p, q] for p, _, q, _ in products]
        length = len(period)
        negative = pairs[length - 1] if length % 2 else None
        positive = pairs[(2 if length % 2 else 1) * length - 1]
        yield {
            "D": D,
            "a0": a0,
            "period": period,
            "states": states,
            "convergents": pairs,
            "negative": negative,
            "positive": positive,
            "powers": list(unit_powers(D, positive)),
        }


def farey():
    for n in range(1, 65):
        a, b, c, d = 0, 1, 1, n
        pairs = [[a, b]]
        while c <= d:
            pairs.append([c, d])
            k = (n + b) // d
            a, b, c, d = c, d, k * c - a, k * d - b
        yield {"N": n, "fractions": pairs}


def tree():
    queue = deque([("", [0, 1], [1, 0])])
    while queue:
        path, left, right = queue.popleft()
        value = [left[0] + right[0], left[1] + right[1]]
        yield {"path": path, "left": left, "right": right, "value": value}
        if len(path) < 9:
            queue.append((path + "L", left, value))
            queue.append((path + "R", value, right))


def floating_terms(x, rounded, count):
    """Round each remainder and reciprocal to the requested precision."""
    for _ in range(count):
        a = math.floor(x)
        yield a
        r = rounded(x - a)
        if r == 0:
            break
        x = rounded(1 / r)


def first_difference(exact, actual):
    for index, (a, b) in enumerate(zip(exact, actual)):
        if a != b:
            return index
    raise ArithmeticError("no divergent quotient in the witness interval")


def ieee():
    # Only the obstruction table uses floating-point arithmetic.
    for D in (61, 109):
        a0 = math.isqrt(D)
        period = [s[2] for s in period_states(D, a0)]
        exact = [a0] + period * 2
        for bits, fmt in ((32, ">f"), (64, ">d")):
            codec = struct.Struct(fmt)

            def rounded(x):
                return codec.unpack(codec.pack(x))[0]

            x = rounded(math.sqrt(D))
            p, q = x.as_integer_ratio()
            rational = quotients(p, q)
            iterated = list(floating_terms(x, rounded, 2 * len(period)))
            yield {
                "D": D,
                "bits": bits,
                "ratio": [p, q],
                "rational_terms": rational,
                "iterated_terms": iterated,
                "rational_first": first_difference(exact, rational),
                "iterated_first": first_difference(exact, iterated),
            }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "data")
    output = parser.parse_args().output
    output.mkdir(parents=True, exist_ok=True)
    manifest = []
    for table in (farey, ieee, rationals, roots, tree):
        name = table.__name__ + ".jsonl"
        digest = hashlib.sha256()
        with (output / name).open("wb") as stream:
            for row in table():
                record = json.dumps(row, sort_keys=True, separators=(",", ":"))
                line = (record + "\n").encode("ascii")
                digest.update(line)
                stream.write(line)
        manifest.append(f"{digest.hexdigest()}  {name}\n")
    (output / "SHA256SUMS").write_bytes("".join(manifest).encode("ascii"))


if __name__ == "__main__":
    main()
