#!/usr/bin/env python3
"""Check binary Krawtchouk sums and a computational-basis projector."""

import argparse
from fractions import Fraction as Q
import hashlib
from itertools import combinations, permutations
import json
import os
from pathlib import Path
from stat import S_ISDIR, S_ISREG
import sys


class InconsistentMath(Exception):
    """A computation violates an independently derived identity."""


class InvalidInput(Exception):
    """An input file or path failed validation."""


def root_directory(name):
    base = Path(name)
    current = Path(base.anchor) if base.is_absolute() else Path(os.getcwd())
    offset = 1 if base.is_absolute() else 0
    for component in base.parts[offset:]:
        current = current.joinpath(component)
        if not S_ISDIR(os.lstat(current).st_mode):
            raise InvalidInput("root component is not a real directory")
    full = Path(os.path.realpath(current))
    temp = os.getenv("TMPDIR")
    if temp:
        temp = Path(os.path.realpath(temp))
        if temp == full or full in temp.parents:
            raise InvalidInput("TMPDIR is inside the bundle")
    return full


def payload(path):
    info = os.lstat(path)
    if not S_ISREG(info.st_mode) or info.st_size > 65536:
        raise InvalidInput("expected a small regular file")
    raw = path.read_bytes()
    if b"\r" in raw:
        raise InvalidInput("expected LF line endings")
    return raw


def pascal(n):
    row = [1]
    for _ in range(n):
        row = [a + b for a, b in zip([0] + row, row + [0])]
    return row


def kraw(n, degree, weight, choose):
    minus, plus = choose[weight], choose[n - weight]
    low = max(0, degree - (n - weight))
    high = min(degree, weight)
    return sum(((-1) ** abs(h)) * minus[h] * plus[degree - h]
               for h in range(low, high + 1))


def negative(slack):
    return slack < 0


def check_local_positivity(dimension):
    """Each I plus or minus F is symmetric and squares to twice itself."""
    width = dimension * dimension
    flip = [(i % dimension) * dimension + i // dimension for i in range(width)]
    if [flip[i] for i in flip] != list(range(width)):
        raise InconsistentMath("local swap involution")
    for sign in (-1, 1):
        op = [[int(i == j) + sign * int(i == flip[j]) for j in range(width)]
              for i in range(width)]
        if (op != list(map(list, zip(*op)))
                or any(sum(op[i][k] * op[k][j] for k in range(width)) != 2 * op[i][j]
                       for i in range(width) for j in range(width))
                or sum(op[i][i] for i in range(width)) != width + sign * dimension):
            raise InconsistentMath("local swap positivity")


def check_row(n, d, t, choose, transform):
    if not (2 <= d and 0 < t <= n and t % 2 == 0):
        raise InconsistentMath("invalid swap sector")
    c = transform[t]
    if c[0] != 1 or c[-1] != (-1) ** abs(t):
        raise InconsistentMath("Krawtchouk boundary")
    if c != c[::-1] or transform[n - t] != [(-1) ** abs(j) * v for j, v in enumerate(c)]:
        raise InconsistentMath("Krawtchouk symmetries")
    for j in range(n):
        prior = c[j - 1] if j else 0
        if (j + 1) * c[j + 1] != (n - 2 * t) * c[j] - (n - j + 1) * prior:
            raise InconsistentMath("Krawtchouk recurrence")
    if sum(c) or sum((-1) ** abs(j) * v for j, v in enumerate(c)) != (1 << n if n == t else 0):
        raise InconsistentMath("Krawtchouk root evaluations")

    ideals = [Q(1, d ** abs(j if 2 * j <= n else n - j)) for j in range(n + 1)]
    by_size = choose[n]
    averaged = sum(v * p for v, p in zip(c, ideals))
    for j, v in enumerate(c):
        if by_size[t] * v != by_size[j] * transform[j][t]:
            raise InconsistentMath("shadow termwise duality")
    shadow = sum(by_size[j] * transform[j][t] * p for j, p in enumerate(ideals))
    if shadow != averaged * by_size[t]:
        raise InconsistentMath("shadow normalization")

    null_value = sum(by_size[j] * transform[j][1] * p for j, p in enumerate(ideals))
    if null_value != 0 or negative(null_value):
        raise InconsistentMath("odd sector is not a contradiction")

    scale = d ** abs(n // 2)
    if scale * min(ideals) != 1:
        raise InconsistentMath("half-system scale")
    scaled = averaged * scale
    if scaled.denominator != 1:
        raise InconsistentMath("non-integer scaled slack")
    s = scaled.numerator
    if not negative(s):
        raise InconsistentMath("missing strict contradiction")

    interior = c[1:n]
    mass = sum(v for v in interior if v > 0)
    # The gap only uses positive shell entries. Test by choosing a box vertex.
    vertices = [int(v > 0) for v in interior]
    if mass <= 0 or mass != sum(v * take for v, take in zip(interior, vertices)):
        raise InconsistentMath("positive coefficient mass")
    if mass + 2 != -sum(v for v in c if v < 0):
        raise InconsistentMath("interior mass excludes both endpoints")
    bound = Q(-s, scale * mass)
    if bound * mass != -averaged or not 0 < bound <= 1 - min(ideals):
        raise InconsistentMath("exact gap and physical ceiling")
    return dict(n=n, D=d, t=t, s=s, positive_mass=mass, bound=str(bound), coefficients=c)


def act(word, column):
    """Apply a Pauli word to a basis column with a phase exponent modulo four."""
    phase = 0
    row = column
    for bit, letter in enumerate(word):
        occupied = (column >> bit) & 1
        if letter in "XY":
            row ^= 1 << bit
        if letter == "Y":
            phase += 1 + 2 * occupied
        if letter == "Z":
            phase += 2 * occupied
    return row, phase % 4


def rank_three():
    # The entries are four times the projector, in the 16-vector basis.
    basis = range(16)
    bell_support = {0, 3, 12, 15}
    matrix = []
    for i in basis:
        row = []
        for j in basis:
            parent_entry = 2 * int(i.bit_count() % 2 == 0 and j in (i, i ^ 15))
            removed_entry = int(i in bell_support and j in bell_support)
            row.append(parent_entry - removed_entry)
        matrix.append(row)
    trace = sum(matrix[i][i] for i in basis)
    if trace != 12 or matrix != list(map(list, zip(*matrix))):
        raise InconsistentMath("rank-three trace and Hermiticity")
    for i in basis:
        for j in basis:
            if sum(matrix[i][a] * matrix[a][j] for a in basis) != 4 * matrix[i][j]:
                raise InconsistentMath("rank-three projector equation")

    units = ((1, 0), (0, 1), (-1, 0), (0, -1))

    def trace_paulis(*words):
        real, imaginary = 0, 0
        for i in basis:
            column, exponent = i, 0
            for word in reversed(words):
                column, phase = act(word, column)
                exponent += phase
            a, b = units[exponent % 4]
            real += matrix[i][column] * a
            imaginary += matrix[i][column] * b
        if imaginary:
            raise InconsistentMath("non-real trace on the commuting orbit")
        return Q(real, trace)

    accumulator = Q(0)
    negatives = zeros = 0
    for sites in combinations(range(4), 2):
        for first in permutations("XYZ", 2):
            for second in permutations("XYZ", 2):
                u = ["I"] * 4
                v = ["I"] * 4
                for i, (a, b) in zip(sites, (first, second)):
                    u[i], v[i] = a, b
                term = trace_paulis(u) * trace_paulis(v) * trace_paulis(u, v)
                accumulator += term
                negatives += int(term == Q(-1, 27))
                zeros += int(term == 0)
    pairs = negatives + zeros
    if (negatives, zeros) != (12, 204):
        raise InconsistentMath("projector orbit contributions")
    mean = accumulator * Q(1, pairs)
    if mean != Q(-1, 486):
        raise InconsistentMath("projector orbit average")
    return dict(rank=trace // 4, pairs=pairs, negative_pairs=negatives,
                negative_value=str(Q(-1, 27)), average=str(mean))


def derive():
    # Length sets are grouped independently by local dimension.
    lengths = {
        2: (13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25),
        3: (12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25),
        4: (16, 20, 24, 25),
    }
    choose = [pascal(n) for n in range(26)]
    for dimension in lengths:
        check_local_positivity(dimension)
    bounds = []
    for n in sorted(set().union(*lengths.values())):
        transform = [[kraw(n, j, t, choose) for j in range(n + 1)] for t in range(n + 1)]
        # The unnormalised binary transform squares to 2^n times the identity.
        for t, row in enumerate(transform):
            for j, column in enumerate(zip(*transform)):
                if sum(a * b for a, b in zip(row, column)) != (1 << n) * int(t == j):
                    raise InconsistentMath("Krawtchouk involution")
        for d, cases in lengths.items():
            if n in cases:
                t = 4 * (n // 4)
                bounds.append(check_row(n, d, t, choose, transform))
    if len(bounds) != 28 or len({(b["n"], b["D"], b["t"]) for b in bounds}) != 28:
        raise InconsistentMath("incomplete parameter coverage")
    return dict(schema=1, bounds=bounds, projector=rank_three())


def verify(raw, expected):
    def reject_number(_):
        raise InvalidInput("unexpected JSON number")

    def object_hook(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise InvalidInput("duplicate key")
            result[key] = value
        return result

    if len(raw) > 65536 or b"\r" in raw:
        raise InvalidInput("certificate size or line endings")
    value = json.loads(raw.decode("utf-8"), parse_constant=reject_number,
                       parse_float=reject_number, object_pairs_hook=object_hook)
    # Serialising both sides keeps booleans distinct from integers.
    if json.dumps(value, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise InvalidInput("certificate differs from binomial and matrix calculations")


def main():
    if os.name != "posix" or sys.version_info[:2] < (3, 10):
        sys.stderr.write("INPUT: requires POSIX and Python 3.10 or later\n")
        return 5
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", default=os.path.dirname(__file__))
    cli.add_argument("--math", "--pure-math", dest="math_only", action="store_true",
                     help="derive and check all the mathematics without the manifest")
    cli.add_argument("--certificate-stdin", action="store_true", help=argparse.SUPPRESS)
    options = cli.parse_args()
    if options.certificate_stdin and not options.math_only:
        cli.error("--certificate-stdin requires --math")
    try:
        root = root_directory(options.root)
    except (InvalidInput, OSError) as exc:
        print("INPUT:", str(exc) if isinstance(exc, InvalidInput) else type(exc).__name__,
              file=sys.stderr)
        return 5
    try:
        result = derive()
    except InconsistentMath as exc:
        print("MATH:", exc, file=sys.stderr)
        return 2
    except Exception as exc:
        print("CRASH:", type(exc).__name__, file=sys.stderr)
        return 4
    try:
        raw = (sys.stdin.buffer.read(65537) if options.certificate_stdin
               else payload(root.joinpath("CERTIFICATES.json")))
        verify(raw, result)
        if not options.math_only:
            digest = hashlib.sha256(raw).hexdigest()
            manifest = payload(root.joinpath("SHA256SUMS.txt"))
            if f"{digest}  CERTIFICATES.json".encode("ascii") not in manifest.splitlines():
                raise InvalidInput("certificate digest mismatch")
    except (InvalidInput, UnicodeDecodeError, json.JSONDecodeError) as exc:
        print("CERTIFICATE:", exc, file=sys.stderr)
        return 3
    except Exception as exc:
        print("CRASH:", type(exc).__name__, file=sys.stderr)
        return 4
    print(json.dumps(dict(bounds=len(result["bounds"]), projector=result["projector"]),
                     separators=(",", ":"), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
