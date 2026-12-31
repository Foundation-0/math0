"""Reconstruct the domain by shearing, then reduce matrices by integer operations."""

import argparse
import json
import os
import stat
import sys
from collections import Counter
from pathlib import Path


class MathRejection(Exception):
    """A field, cycle, or matrix check failed."""


class CertificateRejection(Exception):
    """The certificate did not match the independent replay."""


class EnvironmentRefusal(Exception):
    """The script path or Python environment is not acceptable."""


def insist(test, label):
    if not test:
        raise MathRejection(label)


def direction(value):
    return (value > 0) - (value < 0)


def order(a, b, m):
    """Compare the positive root with -a/b using its defining polynomial."""
    if a == 0 or b == 0 or (a > 0) == (b > 0):
        return direction(a + b)
    polynomial = a * a + m * a * b - b * b
    return -direction(b) * direction(polynomial)


def conjugate_pair(a, b, m):
    return a + b * m, -b


def integer_part(b, m):
    left = min(b * m, b * (m + 1))
    right = max(b * m, b * (m + 1)) + 1
    while left + 1 < right:
        mid = (left + right) // 2
        if order(-mid, b, m) >= 0:
            left = mid
        else:
            right = mid
    return left


def domain_test(point, m, q):
    return rectangle_test(point, conjugate_pair(*point, m), m, q)


def rectangle_test(real, twin, m, q):
    a, b = real
    twin_a, twin_b = twin
    if order(a, b, m) < 0 or order(a - q, b, m) >= 0:
        return False
    if order(twin_a - q, twin_b, m) >= 0:
        return False
    if order(a + m * q, b - q, m) < 0:
        return order(twin_a, twin_b + q, m) > 0
    return order(twin_a - q, twin_b + q, m) > 0


def shear_representatives(m, q):
    representatives = {}
    for b in range(-2 * q, 2 * q + 1):
        left = -integer_part(b, m)
        previous_left = -integer_part(b - q, m)
        for a in range(left, left + q):
            previous_a = previous_left + (a - previous_left) % q
            ya, yb = conjugate_pair(a, b, m)
            old_ya, old_yb = conjugate_pair(previous_a, b - q, m)
            crosses = order(ya - q, yb, m) < 0 and order(old_ya - q, old_yb, m) > 0
            if crosses:
                key = a % q, b % q
                insist(key not in representatives, "shear uniqueness")
                representatives[key] = a, b
    insist(set(representatives) == {(r, s) for r in range(q) for s in range(q)},
           "shear covers the complete grid")
    return representatives


def greedy(point, m, q):
    a, b = point
    beta_a, beta_b = b, a + m * b
    for digit in range(m + 1):
        shifted = beta_a - digit * q
        if order(shifted - q, beta_b, m) < 0:
            insist(order(shifted, beta_b, m) >= 0, "greedy digit lower end")
            return shifted, beta_b
    raise MathRejection("greedy digit upper end")


def cycles(representatives, m, q):
    labels = {}
    for start in representatives.values():
        if start in labels:
            continue
        walk = {}
        point = start
        while point not in walk and point not in labels:
            walk[point] = len(walk)
            point = greedy(point, m, q)
        insist(point == start, "shear walk returns to its own start")
        period = len(walk) - walk[point]
        labels.update(dict.fromkeys(walk, period))
    insist(set(labels) == set(representatives.values()), "cycle support equals shear support")
    return labels


def multiply(left, right):
    return tuple(tuple(sum(left[i][k] * right[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


IDENTITY = ((1, 0), (0, 1))


def power(m, n):
    base = ((0, 1), (1, m))
    result = IDENTITY
    while n:
        n, bit = divmod(n, 2)
        if bit:
            result = multiply(result, base)
        base = multiply(base, base)
    return result


def determinant(matrix):
    (a, b), (c, d) = matrix
    return a * d - b * c


def smith_reduce(matrix):
    """Return P, diagonal, Q with P matrix Q = diagonal."""
    work = [list(row) for row in matrix]
    left = [list(row) for row in IDENTITY]
    right = [list(row) for row in IDENTITY]

    def swap_rows():
        work.reverse()
        left.reverse()

    def swap_columns():
        for array in (work, right):
            for row in array:
                row.reverse()

    def add_row(target, source, multiplier):
        for array in (work, left):
            for j in range(2):
                array[target][j] += multiplier * array[source][j]

    def add_column(target, source, multiplier):
        for array in (work, right):
            for i in range(2):
                array[i][target] += multiplier * array[i][source]

    if work[0][0] == 0:
        if work[1][0]:
            swap_rows()
        else:
            swap_columns()
            if work[0][0] == 0:
                swap_rows()
    insist(work[0][0] != 0, "Smith reduction has a nonzero pivot")
    while True:
        if work[1][0]:
            add_row(1, 0, -(work[1][0] // work[0][0]))
            if work[1][0]:
                swap_rows()
            continue
        if work[0][1]:
            add_column(1, 0, -(work[0][1] // work[0][0]))
            if work[0][1]:
                swap_columns()
            continue
        if work[1][1] % work[0][0]:
            add_row(0, 1, 1)
            continue
        break
    for i in range(2):
        if work[i][i] < 0:
            work[i] = [-entry for entry in work[i]]
            left[i] = [-entry for entry in left[i]]
    return tuple(map(tuple, left)), tuple(map(tuple, work)), tuple(map(tuple, right))


def smith_witness(m, n):
    raised = power(m, n)
    matrix = tuple(tuple(raised[i][j] - IDENTITY[i][j] for j in range(2)) for i in range(2))
    left, diagonal, right = smith_reduce(matrix)
    det = determinant(matrix)
    first, second = diagonal[0][0], diagonal[1][1]
    insist(abs(determinant(left)) == abs(determinant(right)) == 1, "unimodular witnesses")
    insist(multiply(multiply(left, matrix), right) == diagonal, "Smith witness identity")
    insist(diagonal[0][1] == diagonal[1][0] == 0 and first > 0 and second > 0,
           "positive Smith diagonal")
    insist(second % first == 0 and det == -first * second, "Smith determinant and order")
    insist(determinant(raised) == (-1 if n % 2 else 1), "companion power determinant")
    return matrix, right, det, first, second


def solutions(scale, q):
    return tuple(k for k in range(q) if scale * k % q == 0)


def apply(matrix, x, y, q):
    (a, b), (c, d) = matrix
    return (a * x + b * y) % q, (c * x + d * y) % q


def boundary_and_domain_checks(m, q, representatives):
    states = set(representatives.values())
    count = 0
    # A conjugate value determines its unique field element.
    vertical = {(0, 0): True, (-m * q, q): False, (q, 0): False}
    horizontal = {(1, 0), (0, -1), (1, -1)}
    horizontal.update((m - j, -1) for j in range(m + 1))
    for a, b in horizontal:
        vertical[conjugate_pair(a * q, b * q, m)] = False
    for state, expected in vertical.items():
        insist(domain_test(state, m, q) == expected, "exact lattice boundary")
        count += 1
    insist(greedy((-m * q, q), m, q) == (0, 0), "corner maps to zero")
    for real, column in [
        ((-1, 0), ()),
        ((0, 0), (1, 2, 3, 4)),
        ((-m, 1), (1, 2, 3, 4)),
        ((-2 * m, 2), (3, 4)),
        ((1 - m, 1), (3, 4)),
        ((2, 0), ()),
    ]:
        for i, twin in enumerate(((0, -2), (1, -2), (2, -2), (3, -2), (1, 0), (2, 0))):
            insist(rectangle_test(real, twin, m, 2) == (i in column), "two-rectangle edge table")
            count += 1
    for b in range(-2 * q, 2 * q + 1):
        start = -integer_part(b, m)
        for a in range(start - 1, start + q + 1):
            point = a, b
            insist(domain_test(point, m, q) == (point in states), "geometric domain vs crossing")
    return count + 1


def entry_checks(m, q, labels):
    count = 0
    # Seed lattice strips on both sides of the domain and memoize settled paths.
    settled = set(labels)
    for b in range(-6 * q, 6 * q + 1):
        left = -integer_part(b, m)
        for a in range(left, left + q):
            point = a, b
            path = set()
            while point not in settled and point not in path:
                path.add(point)
                point = greedy(point, m, q)
            insist(point in settled, "entry into a settled orbit")
            settled.update(path)
            count += 1
    return count


def count_returns(m, n, q, labels, witness):
    matrix, right, det, first, second = witness
    xs, ys = solutions(first, q), solutions(second, q)
    kernel = {apply(right, x, y, q) for x in xs for y in ys}
    brute = {(x, y) for x in range(q) for y in range(q) if apply(matrix, x, y, q) == (0, 0)}
    insist(kernel == brute and len(kernel) == len(xs) * len(ys), "Smith kernel in original coordinates")
    orbit = {(a, b) for (a, b), period in labels.items() if n % period == 0}
    insist({(a % q, b % q) for a, b in orbit} == brute, "cycle returns vs enumerated kernel")
    rationals = {a for a, b in orbit if b == 0}
    insist(rationals == {p for p in range(q) if apply(matrix, p, 0, q) == (0, 0)},
           "rational axis returns")
    if n == 1:
        digits = {a + b * (m - 1) for a, b in orbit}
        insist(digits == {0} and all(0 <= b * m < m * q and (b * m) % q == 0
                                    for _, b in orbit), "period-one coordinates")
    return [m, n, q, det, first, second, len(orbit), len(rationals)]


def verify(quick=False):
    counts = dict.fromkeys(("boundaries", "domains", "states", "transient_starts",
                            "returns", "smith_matrices", "smith_probes"), 0)
    domains, returns, probes = [], [], []
    for m in range(1, 4 if quick else 7):
        witnesses = {n: smith_witness(m, n) for n in range(1, 25)}
        counts["smith_matrices"] += len(witnesses)
        moduli = list(range(1, 7 if quick else 13))
        if m == 1:
            moduli.extend([16] if quick else [16, 18, 24, 48, 72, 144])
            insist(witnesses[24][-3:] == (-103680, 144, 720), "Fibonacci witness at 24")
            insist(witnesses[4][-3:] == (-5, 1, 5), "Fibonacci witness at 4")
        for q in moduli:
            representatives = shear_representatives(m, q)
            counts["boundaries"] += boundary_and_domain_checks(m, q, representatives)
            labels = cycles(representatives, m, q)
            counts["domains"] += 1
            counts["states"] += len(labels)
            if q <= 4:
                counts["transient_starts"] += entry_checks(m, q, labels)
            histogram = Counter(labels.values())
            domains.append([m, q, [[length, size] for length, size in sorted(histogram.items())]])
            for n, witness in witnesses.items():
                returns.append(count_returns(m, n, q, labels, witness))
                counts["returns"] += 1
        if m == 1:
            matrix, _, det, first, second = witnesses[24]
            (a, b), (c, d) = matrix
            for q in (180, 240, 720, 1440):
                count = len(solutions(first, q)) * len(solutions(second, q))
                rational = sum(apply(matrix, p, 0, q) == (0, 0) for p in range(q))
                if not quick:
                    brute = 0
                    for x in range(q):
                        ax, cx = a * x, c * x
                        for y in range(q):
                            if (ax + b * y) % q == 0 and (cx + d * y) % q == 0:
                                brute += 1
                    insist(brute == count, "large modulus kernel enumeration")
                probes.append([m, 24, q, det, first, second, count, rational])
                counts["smith_probes"] += 1
    return {"counts": counts, "results": {"domains": domains, "returns": returns,
                                         "smith_probes": probes}}


def reject_number(token):
    raise CertificateRejection("noninteger JSON number")


def check_certificate(data, report):
    try:
        record = json.loads(data, parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise CertificateRejection("invalid certificate JSON") from error

    def encoded(value):
        return (json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode("ascii")

    if not isinstance(record, dict) or set(record) != {"counts", "results"} or encoded(record) != data:
        raise CertificateRejection("certificate structure or canonical bytes")
    if encoded(record["results"]) != encoded(report["results"]):
        raise CertificateRejection("certificate results differ from the independent replay")
    counts = record["counts"]
    if (not isinstance(counts, dict) or set(counts) != set(report["counts"]) or
            any(type(value) is not int or value <= 0 for value in counts.values())):
        raise CertificateRejection("invalid primary check counts")
    for key in ("domains", "states", "returns", "smith_matrices", "smith_probes"):
        if counts[key] != report["counts"][key]:
            raise CertificateRejection("replayed check count does not match")
    grids = report["results"]["domains"]
    if counts["boundaries"] != sum(m + 20 for m, _, _ in grids):
        raise CertificateRejection("primary boundary count does not match grid")
    if counts["transient_starts"] != sum(q * (10 * q + 1) for _, q, _ in grids if q <= 4):
        raise CertificateRejection("primary strip count does not match grid")


def bundle_directory():
    """Return the script directory, refusing any symlinked path component."""
    supplied = Path(__file__).absolute()
    for component in (supplied, *supplied.parents):
        if stat.S_ISLNK(os.lstat(component).st_mode):
            raise EnvironmentRefusal("symlinked script path: " + str(component))
    return supplied.resolve().parent


def main():
    if sys.version_info < (3, 10):
        print("Python 3.10 or newer is required", file=sys.stderr)
        return 4
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the saved certificate")
    parser.parse_args()
    try:
        report = verify()
        check_certificate(bundle_directory().joinpath("CERTIFICATES.json").read_bytes(), report)
    except EnvironmentRefusal as error:
        print(error, file=sys.stderr)
        return 4
    except MathRejection as error:
        print(error, file=sys.stderr)
        return 2
    except CertificateRejection as error:
        print(error, file=sys.stderr)
        return 3
    print(json.dumps(report["counts"], sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
