#!/usr/bin/env python3
"""Check the evidence by Weyl matrices, multinomial counts and integer elimination."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
import hashlib
import itertools
import json
from pathlib import Path
import stat
import sys


class InconsistentMath(Exception):
    """A computed identity or sign is false."""


class RefusedEvidence(Exception):
    """The evidence file failed its byte or file type check."""


def insist(condition, explanation):
    if not condition:
        raise InconsistentMath(explanation)


def read_evidence(root, filename):
    candidate = root.joinpath(filename)
    try:
        mode = candidate.lstat().st_mode
        if stat.S_IFMT(mode) != stat.S_IFREG:
            raise RefusedEvidence(filename + " is not a regular file")
        with candidate.open("rb") as stream:
            return stream.read()
    except OSError as error:
        raise RefusedEvidence(filename + " could not be read") from error


def fingerprint(obj):
    content = json.dumps(obj, ensure_ascii=True, separators=(",", ":"), sort_keys=True)
    return hashlib.sha256((content + chr(10)).encode("ascii")).hexdigest()


def terms_fingerprint(coefficients):
    records = []
    for marker in sorted(coefficients):
        i, j, t, p = marker
        records.append([i, j, t, p, str(coefficients[marker])])
    return fingerprint(records)


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(q, x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - (b * d if q == 3 else 0)


def conjugate(q, x):
    return x[0] - (x[1] if q == 3 else 0), -x[1]


def real_part(q, x):
    return Q(x[0]) - Q(x[1], 2) if q == 3 else Q(x[0])


def root_power(q, exponent):
    value = (1, 0)
    period = 3 if q == 3 else 4
    for _ in range(exponent % period):
        value = times(q, value, (0, 1))
    return value


def operator(q, shift, clock):
    order = 3 if q == 3 else 4
    prefactor = 2 * shift * clock if q == 3 else shift * clock
    multiplier = 1 if q == 3 else 2
    return tuple(tuple(root_power(q, (prefactor + multiplier * clock * j) % order)
                       if i == (j + shift) % q else (0, 0) for j in range(q))
                 for i in range(q))


def adjoint(q, matrix):
    return tuple(tuple(conjugate(q, entry) for entry in column) for column in zip(*matrix))


def inner_sum(q, pairs):
    result = (0, 0)
    for x, y in pairs:
        result = plus(result, times(q, x, y))
    return result


def matrix_product(q, first, second):
    columns = tuple(zip(*second))
    return tuple(tuple(inner_sum(q, zip(row, column)) for column in columns) for row in first)


def scale_operator(q, unit, matrix):
    return tuple(tuple(times(q, unit, value) for value in row) for row in matrix)


@cache
def code_moment(q, first, second, product_trace, rank):
    numerator = times(q, first, times(q, conjugate(q, second), product_trace))
    return real_part(q, numerator) * Q(1, rank ** 3)


def pair_marker(first, second):
    common = sum(1 for x, y in zip(first, second) if min(x, y) > 0)
    equal = sum(1 for x, y in zip(first, second) if x == y > 0)
    return len(first) - first.count(0), len(second) - second.count(0), common, equal


def qutrit_transition(a, b):
    x, z = a
    y, w = b
    return ((-y) % 3, (-w) % 3), ((x - y) % 3, (z - w) % 3)


def qutrit_cycles(_directory):
    vectors = tuple(itertools.product(range(3), range(3)))
    operators = {v: operator(3, *v) for v in vectors}
    for x, z in vectors:
        insist(adjoint(3, operators[x, z]) == operators[(-x) % 3, (-z) % 3],
               "qutrit adjoint")
    products = {(v, w): matrix_product(3, adjoint(3, operators[v]), operators[w])
                for v, w in itertools.product(vectors, repeat=2)}
    transitions = {}
    rows = []
    for (a, b), matrix in products.items():
        x, z = a
        y, w = b
        a_new, b_new = qutrit_transition(a, b)
        difference = operators[((y - x) % 3, (w - z) % 3)]
        exponents = [e for e in range(3) if matrix == scale_operator(3, root_power(3, e), difference)]
        insist(len(exponents) == 1, "qutrit Weyl product phase")
        exponent = exponents[0]
        insist(exponent == 2 * (x * w - z * y) % 3, "alternating form")
        cycled_difference = operators[(x, z)]
        insist(products[a_new, b_new] ==
               scale_operator(3, root_power(3, exponent), cycled_difference), "matrix cyclic phase")
        i, j, t, p = pair_marker((3 * x + z,), (3 * y + w,))
        ni, nj, nt, np = pair_marker((3 * a_new[0] + a_new[1],), (3 * b_new[0] + b_new[1],))
        insist((ni, nj, ni + nj - nt - np, nt - np) ==
               (j, i + j - t - p, i, t - p), "qutrit orbit transition")
        transitions[a, b] = a_new, b_new
        value = code_moment(3, operators[a][0][0], operators[b][0][0], matrix[0][0], 1)
        rows.append([x, z, y, w, *a_new, *b_new, exponent, i, j, t, p, str(value)])
    insist(set(transitions.values()) == set(products) and
           all(transitions[transitions[target]] == source for source, target in transitions.items()),
           "qutrit cycle permutation")
    return {"pairs": fingerprint(rows), "count": len(rows)}


def nonnegative_power(base, exponent):
    insist(type(exponent) is int and exponent >= 0, "nonnegative integer exponent")
    result = 1
    while exponent:
        if exponent % 2:
            result *= base
        base *= base
        exponent //= 2
    return result


@cache
def factorial(n):
    value = 1
    for number in range(2, n + 1):
        value *= number
    return value


def allocations(n, slots):
    if slots == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in allocations(n - i, slots - 1):
            yield (i, *rest)


def multinomial(counts):
    divisor = 1
    for count in counts:
        divisor *= factorial(count)
    return factorial(sum(counts)) // divisor


def orbit_counts(q, n, check_total=True):
    nonzero = q ** 2 - 1
    counts = {}
    for partition in allocations(n, 5):
        _, left, right, equal, different = partition
        occupied = equal + different
        counts[left + occupied, right + occupied, occupied, equal] = (
            multinomial(partition) * nonnegative_power(nonzero, left + right + occupied) * nonnegative_power(nonzero - 1, different))
    if check_total:
        insist(sum(counts.values()) == nonnegative_power(q, 4 * n), "total orbit multiplicity")
    return counts


def compression_coefficients(q, n, a, k):
    """Allocate site types in three groups, without polynomial multiplication."""
    nonzero = q ** 2 - 1
    different_choices = nonzero - 1
    signed_pairs = k - a
    unrestricted = n + a - 2 * k
    insist(min(a, signed_pairs, unrestricted) >= 0, "tensor site allocation")
    result = defaultdict(Q)
    free_types = [(part, multinomial(part)) for part in allocations(unrestricted, 5)]
    for contrast_equal in range(a + 1):
        contrast_different = a - contrast_equal
        contrast = multinomial((contrast_equal, contrast_different)) * nonnegative_power(-1, contrast_different)
        for part in allocations(signed_pairs, 3):
            empty, pair_equal, pair_different = part
            pair_count = multinomial(part) * nonnegative_power(-nonzero, empty) * nonnegative_power(different_choices, pair_different)
            for (_, left, right, equal, different), free_count in free_types:
                joint = equal + different
                t = a + pair_equal + pair_different + joint
                p = contrast_equal + pair_equal + equal
                numerator = contrast * pair_count * free_count * nonnegative_power(different_choices, different)
                coefficient = Q(numerator, nonnegative_power(nonzero, k + joint))
                result[k + left + joint, k + right + joint, t, p] += coefficient
    return {position: coefficient for position, coefficient in result.items() if coefficient}


def indices(n):
    return [(a, k) for a in range(n + 1) for k in range(n + 1)
            if a <= k and n + a >= 2 * k]


def common_divisor(a, b):
    while b:
        a, b = b, a % b
    return a


def integer_psd(values):
    """Clear denominators, then take fraction-free Schur complements."""
    order = len(values)
    if any(len(row) != order for row in values):
        return False
    denominator = 1
    for row in values:
        for value in row:
            divisor = Q(value).denominator
            denominator = denominator * divisor // common_divisor(denominator, divisor)
    matrix = [[Q(v).numerator * (denominator // Q(v).denominator) for v in row] for row in values]
    if any(matrix[i][j] != matrix[j][i] for i in range(order) for j in range(i)):
        return False
    previous = 1
    for i in range(order):
        pivot = matrix[i][i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(matrix[i][i + 1:]):
                return False
            continue
        for j in range(i + 1, order):
            for k in range(i + 1, order):
                numerator = pivot * matrix[j][k] - matrix[j][i] * matrix[i][k]
                matrix[j][k], remainder = divmod(numerator, previous)
                insist(remainder == 0, "integer elimination division")
        previous = pivot
    return True


def elimination_tests(_directory):
    controls = (
        (True, [[0, 0], [0, 0]]), (True, [[0, 0], [0, 2]]),
        (True, [[1, -2], [-2, 4]]), (True, [[2, 1], [1, 2]]),
        (False, [[-1]]), (False, [[0, 1], [1, 2]]), (False, [[1, 2], [2, 1]]),
        (False, [[1, 0], [1, 1]]), (False, [[1, 0]]),
    )
    report = []
    for expected, matrix in controls:
        report.append(integer_psd(matrix))
        insist(report[-1] == expected, "integer PSD control")
    return report


def test_subspaces(q, n):
    states = tuple(itertools.product(range(q), repeat=n))
    for rank in (1, 2):
        yield "coordinate", rank, tuple((state, state, (1, 0)) for state in states[:rank])
    if q == 2 and n in (1, 2):
        projector = (((Q(2, 3), 0), (Q(1, 3), Q(-1, 3))),
                     ((Q(1, 3), Q(1, 3)), (Q(1, 3), 0)))
        entries = []
        for row, col in itertools.product(states, repeat=2):
            value = (1, 0)
            for i, j in zip(row, col):
                value = times(q, value, projector[i][j])
            entries.append((row, col, value))
        yield "Bloch", 1, tuple(entries)
    if q == 3:
        ket = ({(0,): (1, 0), (1,): (1, 0)} if n == 1 else
               {(0, 0): (1, 0), (1, 1): (1, 0), (0, 1): (0, 1)})
        scale = (Q(1, len(ket)), 0)
        entries = tuple((i, j, times(q, scale, times(q, x, conjugate(q, y))))
                        for (i, x), (j, y) in itertools.product(ket.items(), repeat=2))
        yield ("plus" if n == 1 else "entangled"), 1, entries


@cache
def trace_on_projector(q, matrices, projector):
    result = (0, 0)
    for row, col, term in projector:
        for matrix, i, j in zip(matrices, row, col):
            value = matrix[j][i]
            if not any(value):
                break
            term = times(q, term, value)
        else:
            result = plus(result, term)
    return result


def sorted_triangle(marker):
    row, col, joint, identical = marker
    triangle = [row, col, row + col - joint - identical]
    triangle.sort()
    return tuple(triangle) + (joint - identical,)


def keep_entry(q, marker):
    distinct = marker[-2] - marker[-1]
    return distinct % 2 == 0 or q != 2


def overlap_operator(q, a, b, operators):
    return matrix_product(q, adjoint(q, operators[a]), operators[b])


def gram_entries(q, rank, words, projector):
    alphabet = range(q ** 2)
    operators = [operator(q, *divmod(letter, q)) for letter in alphabet]
    products = {(a, b): overlap_operator(q, a, b, operators)
                for a, b in itertools.product(alphabet, repeat=2)}
    means = {word: trace_on_projector(q, tuple(operators[a] for a in word), projector)
             for word in words}
    entries = {}
    for left, right in itertools.product(words, repeat=2):
        matrices = tuple(products[ab] for ab in zip(left, right))
        overlap_trace = trace_on_projector(q, matrices, projector)
        entries[left, right] = code_moment(q, means[left], means[right], overlap_trace, rank)
    return entries, means


def sampled_moments(q, n, rank, words, markers, counts, entries, means):
    sums = defaultdict(Q)
    by_word = defaultdict(Q)
    for (left, right), marker in markers.items():
        entry = entries[left, right]
        insist(keep_entry(q, marker) or not entry, "Pauli parity")
        sums[marker] += entry
        by_word[left] += entry
    averages = {key: value * Q(1, counts[key]) for key, value in sums.items()}
    by_triangle = {}
    for key, value in averages.items():
        canonical = sorted_triangle(key)
        insist(by_triangle.setdefault(canonical, value) == value, "mean triangle symmetry")
    zero = (0,) * n
    weights = [Q(0)] * (n + 1)
    mean_rows = defaultdict(Q)
    for (left, right), key in markers.items():
        mean_rows[left] += averages[key]
        insist(entries[left, right] == entries[right, left], "Gram symmetry")
    for word in words:
        diagonal = entries[word, word]
        norm = real_part(q, times(q, means[word], conjugate(q, means[word])))
        insist(rank * rank * diagonal == norm, "Weyl Gram diagonal")
        diag_key = markers[word, word]
        column_key = markers[word, zero]
        insist(diagonal == entries[word, zero] and rank * by_word[word] == nonnegative_power(q, n) * diagonal,
               "Weyl Gram sums")
        insist(averages[diag_key] == averages[column_key] and
               rank * mean_rows[word] == nonnegative_power(q, n) * averages[diag_key], "mean Gram sums")
        weights[diag_key[0]] += averages[diag_key]
    insist(weights[0] == 1 and rank * sum(weights) == nonnegative_power(q, n), "sample weight enumerator")
    return averages, weights


# The first pair in each list uses nonzero phase at both sites.
# The second binary pair isolates odd overlap with nonzero Weyl expectations.
PHASE_ENTRIES = {
    (2, 2, "Bloch"): [(((1, 1), (2, 2)), Q(-16, 729)), (((1, 1), (1, 2)), Q(0))],
    (3, 2, "entangled"): [(((1, 3), (3, 5)), Q(-1, 54))],
}


def phase_witnesses(q, n, name, entries):
    result = []
    for (left, right), expected in PHASE_ENTRIES.get((q, n, name), ()):
        value = entries[left, right]
        insist(value == expected, "two-site Weyl phase witness")
        result.append([list(left), list(right), str(value)])
    return result


def tensor_samples(_directory):
    cases = []
    odd = None
    for q, n in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
        # Check single-site occupation and the sign contributions by hand.
        free = compression_coefficients(q, 1, 0, 0)
        insist(free.get((1, 0, 0, 0)) == 1 and free.get((1, 1, 1, 1)) == Q(1, q ** 2 - 1),
               "free site coefficients")
        insist(compression_coefficients(q, 1, 1, 1).get((1, 1, 1, 0)) == Q(-1, q ** 2 - 1),
               "contrast sign coefficient")
        insist(compression_coefficients(q, 2, 0, 1).get((1, 1, 0, 0)) == -1,
               "paired sign coefficient")
        words = tuple(itertools.product(range(q ** 2), repeat=n))
        labels = {pair: pair_marker(*pair) for pair in itertools.product(words, repeat=2)}
        counts = orbit_counts(q, n)
        explicit_counts = defaultdict(int)
        for mark in labels.values():
            explicit_counts[mark] += 1
        insist(counts == explicit_counts, "orbit multiplicity enumeration")
        tensors = {(a, k): compression_coefficients(q, n, a, k) for a, k in indices(n)}
        moments = []
        for name, rank, projector in test_subspaces(q, n):
            entries, means = gram_entries(q, rank, words, projector)
            if name == "entangled":
                insist(means[(1, 0)] == (Q(2, 3), Q(1, 3)), "entangled qutrit clock expectation")
            witnesses = phase_witnesses(q, n, name, entries)
            averages, weights = sampled_moments(q, n, rank, words, labels, counts, entries, means)
            checked = []
            for (a, k), coefficients in tensors.items():
                top = n + a - k
                grouped = defaultdict(Q)
                for (i, j, t, p), coefficient in coefficients.items():
                    insist((i, j, t, p) in averages and k <= min(i, j) <= max(i, j) <= top,
                           "tensor support")
                    grouped[i, j] += coefficient * averages[i, j, t, p]
                matrix = [[grouped[i, j] for j in range(k, top + 1)] for i in range(k, top + 1)]
                insist(integer_psd(matrix), "sample G1 positive semidefiniteness")
                checked.append([a, k, [[str(v) for v in row] for row in matrix]])
            moments.append({"orbit_values": terms_fingerprint(averages), "blocks": checked,
                            "projector": name, "rank": rank, "phase_witnesses": witnesses,
                            "weights": [str(value) for value in weights]})
            if q == 3 and n == rank == 1 and name == "coordinate":
                raw = entries[(1,), (2,)]
                averaged = averages[labels[(1,), (2,)]]
                insist(raw != 0 and averaged != 0, "one-site odd qutrit entry")
                odd = {"average": str(averaged), "raw": str(raw), "left": [0, 1], "right": [0, 2]}
        cases.append({"n": n, "q": q, "moments": moments, "orbits": terms_fingerprint(counts),
                      "tensors": [[a, k, terms_fingerprint(poly)] for (a, k), poly in tensors.items()]})
    return {"odd_witness": odd, "cases": cases}


def select(n, k):
    if k < 0 or k > n:
        return 0
    return multinomial((k, n - k))


def linear_table(n, rank, distance):
    rows = {}
    for weight in range(n + 1):
        for label in ("macwilliams", "shadow"):
            row = []
            for i in range(n + 1):
                coefficient = sum(select(i, j) * select(n - i, weight - j) *
                                  nonnegative_power(-1, j if label == "macwilliams" else i - j) *
                                  nonnegative_power(3, weight - j)
                                  for j in range(min(i, weight) + 1))
                row.append(rank * coefficient - (nonnegative_power(2, n) if i == weight else 0)
                           if label == "macwilliams" else coefficient)
            if label == "shadow":
                prefix = "SH"
            elif weight < distance:
                prefix = "KL"
            else:
                prefix = "PS" if rank == 1 else "BA"
            rows[f"{prefix}{weight}"] = row
        if weight != 0:
            unit = [int(i == weight) for i in range(n + 1)]
            rows[f"A{weight}"] = unit
            if rank == 1 and weight < distance:
                rows[f"PU{weight}"] = unit
    return rows


def certificate_result(vector, expected):
    origin = (0, 0, 0, 0)
    return (expected < 0 and vector.get(origin, 0) == expected
            and all(not entry for key, entry in vector.items() if key != origin))


def contradiction_controls(_directory):
    origin, other = (0, 0, 0, 0), (0, 1, 1, 0)
    tests = [(True, {origin: -1}, -1), (False, {origin: -1, other: 1}, -1),
             (False, {origin: -2}, -1), (False, {origin: 1}, 1), (False, {}, 0)]
    for expected, vector, constant in tests:
        insist(certificate_result(vector, constant) == expected, "annihilation control")
    return [certificate_result(vector, constant) for _, vector, constant in tests]


def binary_contradictions(directory):
    text = read_evidence(directory, "BINARY_DUALS.json")
    if hashlib.sha256(text).hexdigest() != "326f2a7ca1eda1fb6d78ea91bdd5a8d8f6504f009f9127e90ea248655e522a63":
        raise RefusedEvidence("BINARY_DUALS.json is not the released data")
    report = []
    for item in json.loads(text):
        n, rank, distance = item["n"], item["K"], item["d"]
        rows = linear_table(n, rank, distance)
        point = [Q(number) for number in item["witness"]]
        weights = {name: Q(value) for name, value in item["multipliers"].items()}
        insist(len(point) == n + 1 and point[0] == 1, "LP control dimensions")
        linear_values = [Q(0)] * (n + 1)
        for name, row in rows.items():
            is_equality = name[:2] in {"KL", "PS", "PU"}
            inner = sum(point[i] * row[i] for i in range(n + 1))
            factor = weights.get(name, 0)
            if is_equality:
                insist(not inner, "LP control equality")
            else:
                insist(inner >= 0 and factor >= 0, "LP control inequality or dual sign")
            for i, coefficient in enumerate(row):
                linear_values[i] += factor * coefficient
        counts = orbit_counts(2, n)
        coefficients = defaultdict(Q)
        for i, linear_value in enumerate(linear_values):
            row_count = select(n, i) * nonnegative_power(3, i)
            coefficients[0, i, i, 0] = row_count * (linear_value - weights[f"RS{i}"] * Q(nonnegative_power(2, n), rank))
        for marker, count in counts.items():
            if keep_entry(2, marker):
                coefficients[sorted_triangle(marker)] += count * weights[f"RS{marker[0]}"]
        matrices = {(block["a"], block["k"]): block["matrix"] for block in item["blocks"]}
        insist(len(matrices) == len(item["blocks"]) and sorted(matrices) == indices(n),
               "binary dual index coverage")
        tensors = []
        for (a, k), entries in sorted(matrices.items()):
            matrix = [list(map(Q, row)) for row in entries]
            insist(len(matrix) == n + a - 2 * k + 1 and integer_psd(matrix), "integer dual PSD")
            contraction = compression_coefficients(2, n, a, k)
            for marker, value in contraction.items():
                if keep_entry(2, marker):
                    p, r = marker[:2]
                    coefficients[sorted_triangle(marker)] += value * matrix[p - k][r - k]
            tensors.append([a, k, terms_fingerprint(contraction)])
        insist(certificate_result(coefficients, Q(item["constant"])), "annihilation identity")
        report.append({"code": [n, rank, distance], "constant": str(coefficients[0, 0, 0, 0]),
                       "linear_rows": fingerprint(rows), "orbits": terms_fingerprint(counts),
                       "tensors": tensors})
    return report


STAGES = {"local": qutrit_cycles, "samples": tensor_samples, "psd_controls": elimination_tests,
          "dual_controls": contradiction_controls, "duals": binary_contradictions}


def invalid_number(_token):
    raise RefusedEvidence("CERTIFICATE.json contains a noninteger JSON number")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--check", action="store_true")
    args.parse_args()
    directory = Path(__file__).absolute().parent
    try:
        saved = read_evidence(directory, "CERTIFICATE.json")
        try:
            decoded = json.loads(saved, parse_float=invalid_number, parse_constant=invalid_number)
        except (ValueError, UnicodeError) as error:
            raise RefusedEvidence("CERTIFICATE.json is malformed") from error
        if not isinstance(decoded, dict) or sorted(decoded) != sorted(STAGES):
            raise RefusedEvidence("CERTIFICATE.json has an invalid structure")
        result = {}
        for key in ("local", "duals", "samples", "psd_controls", "dual_controls"):
            result[key] = STAGES[key](directory)
            if decoded[key] != result[key]:
                raise RefusedEvidence("CERTIFICATE.json disagrees with the independent calculation")
        canonical = json.dumps(result, separators=(",", ":"), sort_keys=True).encode("ascii") + b"\n"
        if saved != canonical:
            raise RefusedEvidence("CERTIFICATE.json disagrees with the independent calculation")
    except RefusedEvidence as error:
        print("Certificate refused:", error)
        return 3
    except InconsistentMath as error:
        print("Mathematical failure:", error)
        return 2
    print(f"Oracle PASS | qutrit_pairs={result['local']['count']} | "
          f"sample_lengths={len(result['samples']['cases'])} | binary_duals={len(result['duals'])} | "
          f"dual_psd_blocks={sum(len(row['tensors']) for row in result['duals'])} | "
          f"certificate_sha256={hashlib.sha256(canonical).hexdigest()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
