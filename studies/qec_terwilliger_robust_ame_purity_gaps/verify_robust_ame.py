#!/usr/bin/env python3
"""Verify the purity certificates by multiplying signed linear factors."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
import os
from pathlib import Path
import stat
import sys


class MathRejection(Exception):
    """An exact mathematical check failed."""


class DataRejection(Exception):
    """The input cannot serve as a certificate."""


def require(condition, message):
    if not condition:
        raise MathRejection(message)


def checked_root(argument):
    path = Path(argument)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    for part in path.parts[1:]:
        current = current.joinpath(part)
        if not stat.S_ISDIR(os.lstat(current).st_mode):
            raise DataRejection("root component is a symlink or is not a directory")
    root = Path(os.path.realpath(path))
    scratch = os.environ.get("TMPDIR")
    if scratch and Path(os.path.realpath(scratch)).is_relative_to(root):
        raise DataRejection("TMPDIR is inside the bundle")
    return root


def read_regular(path):
    node = os.lstat(path)
    if not stat.S_ISREG(node.st_mode) or node.st_size > 65536:
        raise DataRejection("expected a small regular file")
    data = path.read_bytes()
    if b"\r" in data:
        raise DataRejection("expected LF line endings")
    return data


def binomial(n, j):
    count = 1
    for step in range(1, j + 1):
        count = count * (n - step + 1) // step
    return count


def polynomial(n, t):
    coefficients = [1]
    for site in range(n):
        sign = -1 if site < t else 1
        updated = [0] * (len(coefficients) + 1)
        for j, value in enumerate(coefficients):
            updated[j] += value
            updated[j + 1] += sign * value
        coefficients = updated
    return coefficients


def recurrence_row(n, t):
    row = [1]
    previous = 0
    for j in range(n):
        dividend = (n - 2 * t) * row[-1] - (n - j + 1) * previous
        quotient, remainder = divmod(dividend, j + 1)
        require(remainder == 0, "Krawtchouk recurrence integrality")
        previous = row[-1]
        row.append(quotient)
    return row


def contradicts(s):
    return s < 0


def local_swaps(D):
    """Check the real one-site blocks of I plus or minus the swap."""
    symmetric = D
    antisymmetric = 0
    for a, b in product(range(D), repeat=2):
        if a < b:
            for sign in (-1, 1):
                # A two-vector outer product gives the block on |ab>, |ba>.
                pair = ((a, b), (b, a))
                block = tuple(int(bra == ket) + sign * int(bra == ket[::-1])
                              for bra, ket in product(pair, repeat=2))
                v = (1, sign)
                require(block == tuple(x * y for x in v for y in v), "local swap block")
            symmetric += 1
            antisymmetric += 1
    require(symmetric + antisymmetric == D * D and symmetric - antisymmetric == D,
            "local swap multiplicities")


def swap_case(n, D, t):
    require(n >= 2 and D >= 2 and 0 < t <= n and t % 2 == 0, "swap domain")
    c = polynomial(n, t)
    require(c == recurrence_row(n, t), "linear factors versus recurrence")
    require(c[0] == 1 and c[n] == 1, "swap endpoints")
    require(c == c[::-1], "complement symmetry")
    require(recurrence_row(n, n - t) == [(-value if j % 2 else value) for j, value in enumerate(c)],
            "minus-set reflection")
    require(sum(c) == 0 and sum(value * (-1 if j % 2 else 1)
                                for j, value in enumerate(c)) == (1 << n if t == n else 0),
            "evaluations at plus and minus one")

    k = n // 2
    scale = D ** abs(k)
    ideal = [Fraction(1, D ** abs(min(j, n - j))) for j in range(n + 1)]
    weighted = [D ** abs(k - min(j, n - j)) for j in range(n + 1)]
    s = sum(value * weight for value, weight in zip(c, weighted))
    shadow = Fraction(0)
    for j, p in enumerate(ideal):
        dual = recurrence_row(n, j)[t]
        require(binomial(n, t) * c[j] == binomial(n, j) * dual, "binomial duality")
        require(Fraction(weighted[j], scale) == p, "scaled ideal purity")
        shadow += binomial(n, j) * dual * p
    require(shadow == Fraction(s * binomial(n, t), scale), "shadow scaling")
    odd = recurrence_row(n, 1)
    zero_slack = sum(value * weight for value, weight in zip(odd, weighted))
    require(zero_slack == 0 and not contradicts(zero_slack), "odd sector has zero slack")
    require(contradicts(s), "strictly negative ideal slack")

    interior = c[1:-1]
    mass = sum(max(value, 0) for value in interior)
    require(mass > 0 and 2 * mass == sum(map(abs, interior)) + sum(interior),
            "positive interior mass")
    require(2 * mass == sum(map(abs, c)) - 4, "endpoint exclusion")
    gap = Fraction(-s, scale * mass)
    require(gap * mass * binomial(n, t) == -shadow, "bound normalization")
    require(0 < gap <= 1 - ideal[k], "physical separation and product-state ceiling")
    return {"n": n, "D": D, "t": t, "s": s, "positive_mass": mass,
            "bound": str(gap), "coefficients": c}


def pauli_multiply(left, right):
    """Return a Pauli word and an exponent of i."""
    cyclic = {(1, 2), (2, 3), (3, 1)}
    phase = 0
    for a, b in zip(left, right):
        if a and b and a != b:
            phase += 1 if (a, b) in cyclic else 3
    return tuple(a ^ b for a, b in zip(left, right)), phase % 4


def stabilizer(generators):
    group = {(0, 0, 0, 0): 0}
    for generator in generators:
        added = {}
        for word, exponent in group.items():
            joined, phase = pauli_multiply(word, generator)
            exponent = (exponent + phase) % 4
            require(exponent % 2 == 0 and joined not in group, "stabilizer generators")
            added[joined] = exponent
        group.update(added)
    return group


def projector_control():
    # Labels 1, 2, 3 are X, Y, Z. Group phases are powers of i.
    parent_generators = ((1, 1, 1, 1), (3, 3, 3, 3))
    parent = stabilizer(parent_generators)
    line = stabilizer(parent_generators + ((1, 1, 0, 0), (3, 3, 0, 0)))
    require(len(parent) == 4 and len(line) == 16 and parent.items() <= line.items(),
            "nested stabilizers")
    for group in (parent, line):
        for (u, a), (v, b) in product(group.items(), repeat=2):
            word, phase = pauli_multiply(u, v)
            require(group.get(word) == (a + b + phase) % 4, "signed group closure")

    rank = 16 // len(parent) - 16 // len(line)
    require(rank == 3, "projector rank")
    real_phase = (1, 0, -1, 0)

    def expectation(word):
        parent_term = 4 * real_phase[parent[word]] if word in parent else 0
        line_term = real_phase[line[word]] if word in line else 0
        return Fraction(parent_term - line_term, rank)

    labels = list(product(range(4), repeat=4))
    require(Counter(abs(expectation(word)) for word in labels) ==
            {Fraction(1): 4, Fraction(1, 3): 12, Fraction(0): 240},
            "projector expectations")
    require(all(expectation(word) == 0 for word in labels
                if sum(letter != 0 for letter in word) == 1), "single-site expectations")

    histogram = Counter()
    letters = [(a, b) for a in range(1, 4) for b in range(1, 4) if a != b]
    for i, j in combinations(range(4), 2):
        for (a, b), (p, q) in product(letters, repeat=2):
            u = [0] * 4
            v = [0] * 4
            u[i], u[j], v[i], v[j] = a, p, b, q
            word, phase = pauli_multiply(u, v)
            value = expectation(tuple(u)) * expectation(tuple(v)) * real_phase[phase] * expectation(word)
            histogram[value] += 1

    pairs = sum(histogram.values())
    average = sum(value * count for value, count in histogram.items()) * Fraction(1, pairs)
    require(histogram == {Fraction(-1, 27): 12, Fraction(0): 204}, "signed orbit histogram")
    require(average == Fraction(-1, 486), "signed orbit mean")
    return {"rank": rank, "pairs": pairs, "negative_pairs": histogram[Fraction(-1, 27)],
            "negative_value": "-1/27", "average": str(average)}


def compute():
    # Each row gives n, minus count, and the local dimensions certified there.
    families = (
        (12, 12, (3,)), (13, 12, (2, 3)), (14, 12, (3,)), (15, 12, (2,)),
        (16, 16, (3, 4)), (17, 16, (2, 3)), (18, 16, (2, 3)), (19, 16, (2, 3)),
        (20, 20, (2, 3, 4)), (21, 20, (2, 3)), (22, 20, (2, 3)), (23, 20, (2, 3)),
        (24, 24, (2, 3, 4)), (25, 24, (2, 3, 4)),
    )
    for dimension in (2, 3, 4):
        local_swaps(dimension)
    rows = [swap_case(n, D, t) for n, t, dimensions in families for D in dimensions]
    keys = [(row["n"], row["D"], row["t"]) for row in rows]
    require(len(keys) == len(set(keys)) == 28 and keys == sorted(keys), "parameter coverage")
    return {"schema": 1, "bounds": rows, "projector": projector_control()}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def verify_certificate(raw, expected):
    def unique(items):
        mapping = dict(items)
        if len(mapping) != len(items):
            raise DataRejection("duplicate JSON key")
        return mapping

    def reject_number(_token):
        raise DataRejection("non-integer JSON number")

    if len(raw) > 65536 or b"\r" in raw:
        raise DataRejection("certificate size or line endings")
    supplied = json.loads(raw.decode("utf-8"), object_pairs_hook=unique,
                          parse_float=reject_number, parse_constant=reject_number)
    if canonical(supplied) != canonical(expected):
        raise DataRejection("certificate disagrees with the derived rows")


def main():
    if sys.version_info < (3, 10) or os.name != "posix":
        print("INPUT: requires Python 3.10 or later on POSIX", file=sys.stderr)
        return 5
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--pure-math", action="store_true", help="omit the manifest check")
    parser.add_argument("--certificate-stdin", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.certificate_stdin and not args.pure_math:
        parser.error("--certificate-stdin requires --pure-math")
    try:
        root = checked_root(args.root)
    except (DataRejection, OSError) as exc:
        message = str(exc) if isinstance(exc, DataRejection) else type(exc).__name__
        print(f"INPUT: {message}", file=sys.stderr)
        return 5
    try:
        expected = compute()
    except MathRejection as exc:
        print(f"MATH: {exc}", file=sys.stderr)
        return 2
    except Exception as exc:
        print(f"CRASH: {type(exc).__name__}", file=sys.stderr)
        return 4
    try:
        raw = (sys.stdin.buffer.read(65537) if args.certificate_stdin
               else read_regular(root.joinpath("CERTIFICATES.json")))
        verify_certificate(raw, expected)
        if not args.pure_math:
            line = sha256(raw).hexdigest().encode("ascii") + b"  CERTIFICATES.json"
            if line not in read_regular(root.joinpath("SHA256SUMS.txt")).split(b"\n"):
                raise DataRejection("certificate digest")
    except (DataRejection, UnicodeDecodeError, json.JSONDecodeError) as exc:
        print(f"CERTIFICATE: {exc}", file=sys.stderr)
        return 3
    except Exception as exc:
        print(f"CRASH: {type(exc).__name__}", file=sys.stderr)
        return 4
    print(canonical({"bounds": len(expected["bounds"]), "projector": expected["projector"]}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
