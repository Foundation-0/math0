"""Verify rational power traces by exact Newton sums and symmetric congruence."""

import argparse
import hashlib
import json
import os
import stat
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path

FILES = frozenset((
    "README.md", "MANUSCRIPT.md", "verify_weil_purity_hankel.py",
    "independent_oracle.py", "mutate_weil_purity_hankel.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
))


class GuardReject(Exception):
    pass


def walked_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    components = path.parts
    current = Path(components[0])
    positions = (current,) + tuple(Path(*components[:i]) for i in range(2, len(components) + 1))
    for index, current in enumerate(positions):
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise GuardReject("symbolic link in path")
        is_directory = directory or index < len(positions) - 1
        if not (stat.S_ISDIR(mode) if is_directory else stat.S_ISREG(mode)):
            raise GuardReject("unexpected path type")
    return current.resolve(strict=True)


def guard(raw):
    try:
        walked_path(__file__, False)
        root = walked_path(raw, True)
        for name in sorted(FILES):
            walked_path(Path(raw).joinpath(name), False)
        locations = [os.environ[key] for key in ("TMPDIR", "TEMP", "TMP")
                     if key in os.environ]
        if not locations:
            locations.append("/tmp")
        for raw_temp in locations:
            if not raw_temp:
                raise GuardReject("empty temporary directory")
            location = walked_path(raw_temp, True)
            if location == root or root in location.parents:
                raise GuardReject("temporary directory is inside bundle")
        if {entry.name for entry in root.iterdir()} != FILES:
            raise GuardReject("expected exactly nine bundle files")
        return root, walked_path(locations[0], True)
    except (OSError, RuntimeError, ValueError) as error:
        raise GuardReject("unusable bundle or temporary path") from error


class MathReject(Exception):
    pass


def check(condition, detail):
    if not condition:
        raise MathReject(detail)


def power(base, exponent):
    result = 1
    for _ in range(exponent):
        result *= base
    return result


def convolution(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x * y
    return result


def sums(p, limit):
    # Coefficients in ascending order. The term k*c_k replaces c_k*s_0.
    n = len(p) - 1
    result = [n]
    for k in range(1, limit + 1):
        tail = sum(p[n-j] * result[k-j] for j in range(1, min(k-1, n) + 1))
        result.append(-tail - (k*p[n-k] if k <= n else 0))
    return result


def from_traces(q, traces):
    g = len(traces)
    coefficients = [1]
    for k in range(1, g + 1):
        total = sum(coefficients[k-i] * traces[i-1] for i in range(1, k + 1))
        coefficients.append(Fraction(-total, k))
    low = [power(q, g-k) * coefficients[k] for k in range(g)]
    return low + coefficients[::-1]


def lift(q, reduced):
    g = len(reduced) - 1
    p = [0] * (2*g + 1)
    for k, coefficient in enumerate(reduced):
        for j in range(k + 1):
            p[g+k-2*j] += coefficient * comb(k, j) * power(q, j)
    return p


def reduce_palindromic(q, p):
    g = (len(p) - 1) // 2
    residual = p[:]
    reduced = [0] * (g + 1)
    for k in range(g, -1, -1):
        reduced[k] = residual[g+k]
        for j in range(k + 1):
            residual[g+k-2*j] -= reduced[k] * comb(k, j) * power(q, j)
    check(not any(residual), "palindromic reduction residue")
    return reduced


def transformed_sums(q, p, limit):
    positive = sums(p, limit)
    signed = {k: positive[k] for k in range(limit + 1)}
    for k in range(1, limit + 1):
        signed[-k] = Fraction(positive[k], power(q, k))
    return [Fraction(sum(comb(m, j) * power(q, j) * signed[m-2*j]
                         for j in range(m + 1)), 2)
            for m in range(limit + 1)]


def forms(q, u, g):
    ordinary = [[u[i+j] for j in range(g)] for i in range(g)]
    local = [[4*q*u[i+j] - u[i+j+2] for j in range(g)] for i in range(g)]
    return ordinary, local


def congruence(matrix):
    n = len(matrix)
    a = [[Fraction(v) for v in row] for row in matrix]
    basis = [[int(i == j) for i in range(n)] for j in range(n)]
    diagonal = []

    def change(target, source, factor):
        # Congruence by adding factor times one basis vector to another.
        for i in range(n):
            a[target][i] += factor * a[source][i]
        for i in range(n):
            a[i][target] += factor * a[i][source]
        basis[target] = [v + factor*w for v, w in zip(basis[target], basis[source])]

    remaining = list(range(n))
    pivots = []
    while remaining:
        pivot = next((i for i in remaining if a[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in remaining for j in remaining
                         if i < j and a[i][j]), None)
            if pair is None:
                pivots.extend(remaining)
                diagonal.extend([0] * len(remaining))
                break
            # A zero-diagonal 2-by-2 block has a nonzero pivot on e_i + e_j.
            pivot, other = pair
            change(pivot, other, 1)
        d = a[pivot][pivot]
        remaining.remove(pivot)
        for j in remaining:
            change(j, pivot, Fraction(-a[pivot][j], d))
        pivots.append(pivot)
        diagonal.append(d)
    columns = [basis[i] for i in pivots]
    images = [[sum(x*y for x, y in zip(row, col)) for row in matrix] for col in columns]
    check(all(sum(x*y for x, y in zip(columns[i], images[j])) ==
              (diagonal[i] if i == j else 0)
              for i in range(n) for j in range(n)), "congruence identity")
    return diagonal


def inertia(matrix):
    d = congruence(matrix)
    return (sum(v > 0 for v in d), sum(v == 0 for v in d), sum(v < 0 for v in d))


def is_pure(first, second):
    return first[2] == 0 and second[2] == 0


def row(name, q, p):
    q = Fraction(q)
    g = (len(p) - 1) // 2
    check(q > 0 and g >= 1 and len(p) == 2*g + 1 and p[-1] == 1, "polynomial shape")
    s = sums(p, g)[1:]
    check(from_traces(q, s) == p, "trace reconstruction")
    reduced = reduce_palindromic(q, p)
    u = sums(reduced, 2*g)
    check(u == transformed_sums(q, p, 2*g), "binomial trace identity")
    first, second = (inertia(h) for h in forms(q, u, g))
    return {"name": name, "q": str(q), "p": list(map(str, p)), "Q": list(map(str, reduced)),
            "s": list(map(str, s)), "u": list(map(str, u)),
            "inertia": [list(first), list(second)], "pure": is_pure(first, second)}


def polynomial_at(p, x):
    total = 0
    for coefficient in reversed(p):
        total = total*x + coefficient
    return total


def escape_family(g):
    pure = [1]
    for i in range(1, g + 1):
        pure = convolution(pure, [Fraction(-g-i, g), 1])
    escape = pure[:]
    escape[0] -= Fraction(1, 2*power(3*g, g))
    # Each isolated interior root has a sign change at distance 1/(3g).
    step = Fraction(1, 3*g)
    for i in range(1, g):
        center = Fraction(g+i, g)
        check(polynomial_at(escape, center-step)*polynomial_at(escape, center+step) < 0,
              "escape family interior interval")
    check(polynomial_at(escape, 2) < 0 < polynomial_at(escape, 2+step), "escape interval")
    return lift(1, pure), lift(1, escape)


def sharp_pair(good, bad, g):
    return (good["q"] == bad["q"] and good["pure"] and not bad["pure"]
            and good["s"][:g-1] == bad["s"][:g-1] and good["s"][-1] != bad["s"][-1])


def math_suite():
    cases = []
    controls = [
        ("zero-repeated", 3, [0, 0, 0, 0, 1], (1, 3, 0), (1, 3, 0)),
        ("repeat-interior", 3, [1, -1, -1, 1], (2, 1, 0), (2, 1, 0)),
        ("square-endpoints", 4, [0, -16, 0, 1], (3, 0, 0), (1, 2, 0)),
        ("nonsquare-endpoints", 3, [0, -12, 0, 1], (3, 0, 0), (1, 2, 0)),
        ("nonsquare-outside", 3, [0, -13, 0, 1], (3, 0, 0), (1, 0, 2)),
        ("repeated-endpoint", 4, [16, -8, 1], (1, 1, 0), (0, 2, 0)),
        ("rational-q", Fraction(5, 8), [Fraction(-3, 4), Fraction(1, 2), 1],
         (2, 0, 0), (2, 0, 0)),
        ("fractional-endpoints", Fraction(1, 16), [Fraction(-1, 4), 0, 1],
         (2, 0, 0), (0, 2, 0)),
        ("nonreal-repeat", 1, [1, 0, 2, 0, 1], (1, 2, 1), (1, 2, 1)),
        ("complex-squares-positive", 1, [2, -2, 1], (1, 0, 1), (1, 0, 1)),
        ("quartic-escape", 3, [-6, -2, 1], (2, 0, 0), (1, 0, 1)),
    ]
    for name, q, reduced, first, second in controls:
        record = row(name, q, lift(q, reduced))
        check(record["Q"] == list(map(str, reduced)), "control reduction")
        check(record["inertia"] == [list(first), list(second)], name)
        check(record["pure"] == (first[2] == 0 and second[2] == 0), "control purity")
        cases.append(record)
    check(inertia([[0, 2, 3], [2, 0, 4], [3, 4, 0]]) == (1, 0, 2), "2-by-2 pivot")
    check(inertia([[0, 0], [0, 0]]) == (0, 2, 0), "zero matrix")
    try:
        row("bad-reciprocity", 1, [2, 0, 1])
    except MathReject:
        pass
    else:
        raise MathReject("accepted nonpalindromic polynomial")
    for g in range(1, 6):
        p = [1] + [0] * (2*g-1) + [1]
        if g >= 2:
            bad_p = p[:]
            bad_p[g] = 3
            a = row(f"A{g}-pure", 1, p)
            b = row(f"A{g}-nonreal", 1, bad_p)
            check(sharp_pair(a, b, g) and b["inertia"][0][0] > 0
                  and b["inertia"][0][2] > 0, "family A")
            cases.extend((a, b))
        p, escape = escape_family(g)
        a = row(f"B{g}-pure", 1, p)
        b = row(f"B{g}-escape", 1, escape)
        check(sharp_pair(a, b, g) and b["inertia"][0] == [g, 0, 0]
              and b["inertia"][1] == [g-1, 0, 1], "family B")
        forged = dict(b, s=["999"] + b["s"][1:]) if g > 1 else dict(b, q="2")
        check(not sharp_pair(a, forged, g), "reject unpaired traces or q")
        cases.extend((a, b))
    return cases


def mod_poly(p, divisor):
    p = [c % 3 for c in p]
    for i in range(len(p)-1, len(divisor)-2, -1):
        scale = p[i]
        for j, value in enumerate(divisor):
            p[i-len(divisor)+1+j] = (p[i-len(divisor)+1+j] - scale*value) % 3
    return p[:len(divisor)-1]


def field_moduli():
    irreducibles = []
    for d in range(1, 5):
        layer = []
        for coefficients in product(range(3), repeat=d):
            p = coefficients + (1,)
            if all(any(mod_poly(p, b)) for b in irreducibles if 2*(len(b)-1) <= d):
                layer.append(p)
        irreducibles.extend(layer)
        yield layer


def count_over_extension(modulus):
    degree = len(modulus)-1
    elements = list(product(range(3), repeat=degree))
    basis_values = [power(3, degree-i-1) for i in range(degree)]

    def index(polynomial):
        return sum(a*b for a, b in zip(polynomial, basis_values))

    rows = [[index(mod_poly(convolution(x, y), modulus)) for y in elements] for x in elements]
    one = basis_values[0]
    check(all(one in line for line in rows[1:]), "extension field inverses")
    squares = [0] * len(elements)
    for i, line in enumerate(rows):
        squares[line[i]] += 1

    def count(f):
        total = 1
        for line in rows:
            value = 0
            for c in reversed(f):
                value = line[value]
                value = value % one + ((value // one + c) % 3)*one
            total += squares[value]
        return total

    return count


def curve_suite():
    layers = list(field_moduli())
    check([len(layer) for layer in layers] == [3, 3, 8, 18], "extension degrees")
    squares = [convolution(p, p) for layer in layers for p in layer]
    counts = [count_over_extension(layer[0]) for layer in layers]
    models = [(0, 2, 0, 1)]
    models.extend(f + (1,) for f in product(range(3), repeat=5)
                  if all(any(mod_poly(f + (1,), b)) for b in squares if len(b) <= 6))
    models.extend(((1, 0, 0, 0, 0, 0, 0, 1), (0, 1, 0, 0, 0, 0, 0, 0, 0, 1)))
    check(len(models) == 165, "regenerated model count")
    records = []
    for f in models:
        check(all(any(mod_poly(f, b)) for b in squares if len(b) <= len(f)), "smooth model")
        g = (len(f)-2) // 2
        points = [count(f) for count in counts]
        traces = [power(3, k) + 1 - n for k, n in enumerate(points, 1)]
        p = from_traces(3, traces[:g])
        check(all(Fraction(x).denominator == 1 for x in p), "integral Frobenius polynomial")
        check(sums(p, 4)[1:] == traces, "held-out extension counts")
        record = row("curve", 3, p)
        check(record["pure"], "smooth curve purity")
        records.append({"f": list(f), "points": points, "result": record})
    return records


def packed(document):
    return json.dumps(document, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def replay(root, stage):
    cases = math_suite()
    if stage == "math":
        print("MATH PASS " + hashlib.sha256(packed(cases)).hexdigest())
        return 0
    document = {"schema": 1, "cases": cases, "curves": curve_suite()}
    if stage == "emit":
        print(json.dumps(document, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
        return 0
    if root.joinpath("CERTIFICATES.json").read_bytes() != packed(document) + b"\n":
        print("CERTIFICATE REJECT canonical certificate differs")
        return 21
    print("CERTIFICATE PASS " + hashlib.sha256(packed(document) + b"\n").hexdigest())
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--stage", choices=("math", "certificate", "emit"), default="certificate")
    args = parser.parse_args()
    try:
        root, _ = guard(args.root)
    except GuardReject as error:
        print(f"GUARD REJECT {error}")
        return 22
    try:
        return replay(root, args.stage)
    except MathReject as error:
        print(f"MATH REJECT {error}")
        return 20
    except (OSError, ValueError, TypeError, KeyError, IndexError, RuntimeError) as error:
        print(f"CRASH {args.stage} {type(error).__name__}")
        return 23


if __name__ == "__main__":
    raise SystemExit(main())
