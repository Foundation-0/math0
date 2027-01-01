#!/usr/bin/env python3
"""Expand the tensor polynomials and check the exact G1 certificates."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from stat import S_ISREG
import sys


class MathematicalFailure(Exception):
    """An explicit mathematical comparison failed."""


class CertificateRefusal(Exception):
    """A required document was missing or disagreed with the live result."""


INPUT_HASH = "326f2a7ca1eda1fb6d78ea91bdd5a8d8f6504f009f9127e90ea248655e522a63"
ONE = {(0, 0, 0, 0): 1}


def demand(ok, label):
    if not ok:
        raise MathematicalFailure(label)


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def digest(value):
    return sha256(encode(value)).hexdigest()


def document(path):
    try:
        if not S_ISREG(path.lstat().st_mode):
            raise CertificateRefusal(f"{path.name} must be a regular file")
        return path.read_bytes()
    except OSError as exc:
        raise CertificateRefusal(f"{path.name} is unavailable") from exc


def alphabet_size(q):
    return q * q - 1


def add(*polynomials):
    coefficients = defaultdict(Fraction)
    for polynomial in polynomials:
        for monomial, value in polynomial.items():
            coefficients[monomial] += value
    return {m: v for m, v in coefficients.items() if v}


def multiply(left, right):
    coefficients = defaultdict(Fraction)
    for (i, j, t, p), value in left.items():
        for (r, s, u, v), other in right.items():
            coefficients[i + r, j + s, t + u, p + v] += value * other
    return {m: v for m, v in coefficients.items() if v}


def nonnegative_power(base, exponent):
    demand(type(exponent) is int and exponent >= 0, "nonnegative integer exponent")
    result = 1
    while exponent:
        if exponent % 2:
            result *= base
        base *= base
        exponent //= 2
    return result


def power(base, exponent):
    demand(exponent >= 0, "polynomial exponent")
    result = ONE
    for _ in range(exponent):
        result = multiply(result, base)
    return result


def orbit_polynomial(q, n):
    l = alphabet_size(q)
    return power({(0, 0, 0, 0): 1, (1, 0, 0, 0): l, (0, 1, 0, 0): l,
                  (1, 1, 1, 1): l, (1, 1, 1, 0): l * (l - 1)}, n)


def tensor_polynomial(q, n, a, k):
    l = alphabet_size(q)
    xyh = {(1, 1, 1, 1): Fraction(1, l), (1, 1, 1, 0): Fraction(l - 1, l)}
    contrast = {(1, 1, 1, 1): Fraction(1, l), (1, 1, 1, 0): Fraction(-1, l)}
    paired = add(xyh, {(1, 1, 0, 0): -1})
    free = add(ONE, {(1, 0, 0, 0): 1, (0, 1, 0, 0): 1}, xyh)
    return multiply(multiply(power(contrast, a), power(paired, k - a)),
                    power(free, n + a - 2 * k))


def blocks(n):
    return [(a, k) for a in range(n + 1) for k in range(a, (n + a) // 2 + 1)]


def catalogue(poly):
    return [[*m, str(v)] for m, v in sorted(poly.items())]


def orbit(left, right):
    return (sum(x != 0 for x in left), sum(y != 0 for y in right),
            sum(x != 0 and y != 0 for x, y in zip(left, right)),
            sum(x == y and x != 0 for x, y in zip(left, right)))


def symmetric_key(marker):
    i, j, t, p = marker
    return (*sorted((i, j, i + j - t - p)), t - p)


def allowed(q, marker):
    return q == 3 or (marker[2] - marker[3]) % 2 == 0


def coefficients_by_word(words, l, a, k):
    rows = []
    for word in words:
        coefficient = 1
        for letter in word[:a]:
            coefficient *= (letter == 1) - (letter == 2)
        for pos in range(a, 2 * k - a, 2):
            x, y = word[pos:pos + 2]
            coefficient *= (x == 0 and y != 0) - (x != 0 and y == 0)
        free_weight = sum(letter != 0 for letter in word[2 * k - a:])
        if coefficient:
            rows.append((word, Fraction(coefficient, nonnegative_power(l, k - a + free_weight))))
    return rows


def contract_explicit(words, orbit_matrix, l, a, k):
    vectors = coefficients_by_word(words, l, a, k)
    normalizer = nonnegative_power(2 * l, a) * nonnegative_power(2, k - a)
    direct = defaultdict(Fraction)
    for left, c in vectors:
        for right, d in vectors:
            direct[orbit_matrix[left, right]] += c * d * Fraction(1, normalizer)
    return {m: v for m, v in direct.items() if v}


def permutation_orbits(words, nonzero):
    """Find the pair orbits by the action of generators, without using marker keys."""
    n = len(words[0])
    generators = []
    for site in range(n):
        for letter in range(1, nonzero):
            generators.append({
                w: w[:site] + (2 * letter + 1 - w[site],) + w[site + 1:]
                if w[site] in (letter, letter + 1) else w for w in words
            })
    for site in range(n - 1):
        generators.append({w: w[:site] + (w[site + 1], w[site]) + w[site + 2:] for w in words})
    unseen = set(product(words, repeat=2))
    while unseen:
        pair = unseen.pop()
        component = [pair]
        for left, right in component:
            for permute in generators:
                image = permute[left], permute[right]
                if image in unseen:
                    unseen.remove(image)
                    component.append(image)
        yield component


def group_average(entries, components):
    # Each image has the same number of preimages in the group.
    result = {}
    for component in components:
        mean = sum(entries[pair] for pair in component) * Fraction(1, len(component))
        result.update(dict.fromkeys(component, mean))
    return result


def compress_moment_direct(words, averaged, l, n, a, k):
    size = n + a - 2 * k + 1
    matrix = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    basis = [(word, coefficient, n - word.count(0) - k)
             for word, coefficient in coefficients_by_word(words, l, a, k)]
    scale = Fraction(1, nonnegative_power(2 * l, a) * nonnegative_power(2, k - a))
    for left, c, i in basis:
        for right, d, j in basis:
            matrix[i][j] += c * d * scale * averaged[left, right]
    return matrix


def schur_psd(matrix):
    size = len(matrix)
    if any(len(row) != size for row in matrix) or matrix != [list(r) for r in zip(*matrix)]:
        return False
    while matrix:
        pivot = matrix[0][0]
        if pivot < 0 or (pivot == 0 and any(matrix[0])):
            return False
        first = matrix[0]
        matrix = [[row[j] - row[0] * first[j] * Fraction(1, pivot)
                   if pivot else row[j] for j in range(1, len(first))]
                  for row in matrix[1:]]
    return True


def psd_controls(_root):
    matrices = [[[0, 0], [0, 0]], [[0, 0], [0, 2]], [[1, -2], [-2, 4]],
                [[2, 1], [1, 2]], [[-1]], [[0, 1], [1, 2]], [[1, 2], [2, 1]],
                [[1, 0], [1, 1]], [[1, 0]]]
    decisions = [schur_psd(matrix) for matrix in matrices]
    demand(decisions == [True] * 4 + [False] * 5, "PSD controls")
    return decisions


def alternating(a, b):
    return (a[1] * b[0] - a[0] * b[1]) % 3


def cyclic(a, b, q):
    return tuple(-y % q for y in b), tuple((x - y) % q for x, y in zip(a, b))


def pauli_phase(a, b):
    c, d = ((x + y) % 2 for x, y in zip(a, b))
    return (a[0] * a[1] + b[0] * b[1] + 2 * a[1] * b[0] - c * d) % 4


def label_pair(index, q):
    return divmod(index, q)


def sample_projectors(q, n):
    # A sparse entry is (row, column, root exponent, rational coefficient).
    digits = list(product(range(q), repeat=n))
    for rank in (1, 2):
        yield "coordinate", rank, [(d, d, 0, 1) for d in digits[:rank]]
    if q == 2 and n in (1, 2):
        bloch = ((0, 0, 0, Fraction(2, 3)), (1, 1, 0, Fraction(1, 3)),
                 (0, 1, 0, Fraction(1, 3)), (0, 1, 3, Fraction(1, 3)),
                 (1, 0, 0, Fraction(1, 3)), (1, 0, 1, Fraction(1, 3)))
        projector = [((), (), 0, 1)]
        for _ in range(n):
            projector = [(row + (i,), col + (j,), a + b, value * other)
                         for row, col, a, value in projector for i, j, b, other in bloch]
        yield "Bloch", 1, projector
    if q == 3:
        amplitudes = [((0,), 0), ((1,), 0)] if n == 1 else [
            ((0, 0), 0), ((1, 1), 0), ((0, 1), 1),
        ]
        yield ("plus" if n == 1 else "entangled"), 1, [
            (row, col, a - b, Fraction(1, len(amplitudes)))
            for (row, a), (col, b) in product(amplitudes, repeat=2)
        ]


def phases(q, labels, projector):
    period = 4 if q == 2 else 3
    distribution = defaultdict(Fraction)
    for row, col, phase, coefficient in projector:
        if all(y == (x + shift) % q for x, y, (shift, _) in zip(row, col, labels)):
            exponent = sum(clock * (2 * digit + shift)
                           for digit, (shift, clock) in zip(row, labels))
            if q == 3:
                exponent *= 2  # In F_3, division by two multiplies by two.
            distribution[(phase + exponent) % period] += coefficient
    a, b, c = (distribution[i] for i in range(3))
    if q == 2:
        b -= distribution[3]
    else:
        b -= c
    return tuple((i, coefficient) for i, coefficient in enumerate((a - c, b)) if coefficient)


@cache
def real_moment(q, rank, a, b, c, phase):
    twice_real = (2, 0, -2, 0) if q == 2 else (2, -1, -1)
    total = sum(na * nb * nc * twice_real[(ea - eb - ec + phase) % len(twice_real)]
                for (ea, na), (eb, nb), (ec, nc) in product(a, b, c))
    return Fraction(total, 2 * rank ** 3)


def local_pairs(_root):
    binary = tuple(product(range(2), repeat=2))
    for a, b in product(binary, repeat=2):
        odd = any(a) and any(b) and a != b
        demand(pauli_phase(a, b) % 2 == odd, "local Pauli parity")
    labels = list(product(range(3), repeat=2))
    records = []
    visited = set()
    coordinate = next(sample_projectors(3, 1))[2]
    for a, b in product(labels, repeat=2):
        u, v = cyclic(a, b, 3)
        before = orbit((labels.index(a),), (labels.index(b),))
        after = orbit((labels.index(u),), (labels.index(v),))
        i, j, t, p = before
        demand(symmetric_key(before) == symmetric_key(after)
               and after[:2] == (j, i + j - t - p), "qutrit orbit cycle")
        phase = -2 * alternating(a, b) % 3
        demand(phase == -2 * alternating(u, v) % 3, "qutrit cyclic phase")
        demand(cyclic(*cyclic(u, v, 3), 3) == (a, b), "qutrit cycle order")
        visited.add((u, v))
        entry = real_moment(3, 1, phases(3, (a,), coordinate), phases(3, (b,), coordinate),
                            phases(3, (v,), coordinate), phase)
        records.append([*a, *b, *u, *v, phase, *before, str(entry)])
    demand(visited == set(product(labels, repeat=2)), "qutrit orbit bijection")
    return {"count": len(records), "pairs": digest(records)}


def moment_matrix(q, rank, words, projector):
    labels = {word: tuple(label_pair(index, q) for index in word) for word in words}
    frequency = {word: phases(q, local, projector) for word, local in labels.items()}
    local_products = {}
    for a, b in product(range(q * q), repeat=2):
        x, y = label_pair(a, q), label_pair(b, q)
        u, v = cyclic(x, y, q)
        exponent = pauli_phase(x, y) if q == 2 else -2 * alternating(x, y) % 3
        local_products[a, b] = (q * u[0] + u[1], q * v[0] + v[1], exponent)
    entries = {}
    for left, right in product(words, repeat=2):
        transformed = [local_products[a, b] for a, b in zip(left, right)]
        _, v, exponents = map(tuple, zip(*transformed))
        entries[left, right] = real_moment(q, rank, frequency[left], frequency[right],
                                            frequency[v], sum(exponents))
    return entries, frequency, local_products


def checked_moments(q, n, rank, words, orbit_matrix, multiplicities, entries, frequency, local_products):
    totals = defaultdict(Fraction)
    row_totals = defaultdict(Fraction)
    for (left, right), marker in orbit_matrix.items():
        value = entries[left, right]
        demand(allowed(q, marker) or not value, "raw moment parity")
        row_totals[left] += value
        totals[marker] += value
    zero = (0,) * n
    weights = [Fraction(0) for _ in range(n + 1)]
    for word in words:
        diagonal = entries[word, word]
        weights[n - word.count(0)] += diagonal
        distribution = dict(frequency[word])
        real, imag = distribution.get(0, 0), distribution.get(1, 0)
        norm = real * real + imag * imag - (real * imag if q == 3 else 0)
        demand(diagonal == Fraction(norm, rank * rank), "raw moment norm")
        demand(diagonal == entries[word, zero] and
               row_totals[word] == Fraction(nonnegative_power(q, n), rank) * diagonal, "raw moment sums")
    for left, right in orbit_matrix:
        u, v = map(tuple, zip(*(local_products[a, b][:2] for a, b in zip(left, right))))
        demand(entries[left, right] == entries[right, left] == entries[u, v], "raw moment cycle")
    averaged = {m: totals[m] * Fraction(1, count) for m, count in multiplicities.items()}
    demand(len({symmetric_key(m) for m in averaged}) ==
           len({(symmetric_key(m), value) for m, value in averaged.items()}), "averaged symmetry")
    averaged_rows = defaultdict(Fraction)
    for (left, _), marker in orbit_matrix.items():
        averaged_rows[left] += averaged[marker]
    averaged_weights = [Fraction(0) for _ in weights]
    for word in words:
        diagonal = averaged[orbit_matrix[word, word]]
        averaged_weights[n - word.count(0)] += diagonal
        demand(diagonal == averaged[orbit_matrix[word, zero]] and
               averaged_rows[word] == Fraction(nonnegative_power(q, n), rank) * diagonal, "averaged moment sums")
    demand(weights == averaged_weights and weights[0] == 1
           and sum(weights) == Fraction(nonnegative_power(q, n), rank), "weight sums")
    return averaged, weights


# The first pair in each list uses nonzero phase at both sites.
# The second binary pair isolates odd overlap with nonzero Weyl expectations.
PHASE_ENTRIES = {
    (2, 2, "Bloch"): [(((1, 1), (2, 2)), Fraction(-16, 729)), (((1, 1), (1, 2)), Fraction(0))],
    (3, 2, "entangled"): [(((1, 3), (3, 5)), Fraction(-1, 54))],
}


def phase_witnesses(q, n, name, entries):
    result = []
    for (left, right), expected in PHASE_ENTRIES.get((q, n, name), ()):
        value = entries[left, right]
        demand(value == expected, "two-site Weyl phase witness")
        result.append([list(left), list(right), str(value)])
    return result


def sample_data(_root):
    samples = []
    witness = None
    for q, lengths in ((2, range(1, 4)), (3, range(1, 3))):
        for n in lengths:
            words = list(product(range(q * q), repeat=n))
            orbit_matrix = {(left, right): orbit(left, right) for left, right in product(words, repeat=2)}
            multiplicities = orbit_polynomial(q, n)
            demand(multiplicities == Counter(orbit_matrix.values()), "explicit orbit counts")
            contractions = []
            for a, k in blocks(n):
                expanded = tensor_polynomial(q, n, a, k)
                direct = contract_explicit(words, orbit_matrix, alphabet_size(q), a, k)
                demand(expanded == direct, "explicit tensor contraction")
                contractions.append((a, k, expanded))
            components = list(permutation_orbits(words, alphabet_size(q)))
            moments = []
            for name, rank, projector in sample_projectors(q, n):
                entries, frequency, local_products = moment_matrix(q, rank, words, projector)
                if name == "entangled":
                    demand(frequency[(1, 0)] == ((0, Fraction(2, 3)), (1, Fraction(1, 3))),
                           "entangled qutrit clock expectation")
                witnesses = phase_witnesses(q, n, name, entries)
                averaged, weights = checked_moments(q, n, rank, words, orbit_matrix, multiplicities,
                                                    entries, frequency, local_products)
                explicit_average = group_average(entries, components)
                matrices = []
                for a, k, direct in contractions:
                    size = n + a - 2 * k + 1
                    matrix = [[Fraction(0) for _ in range(size)] for _ in range(size)]
                    for marker, value in direct.items():
                        i, j, _, _ = marker
                        matrix[i - k][j - k] += value * averaged[marker]
                    direct_matrix = compress_moment_direct(words, explicit_average, alphabet_size(q), n, a, k)
                    demand(matrix == direct_matrix, "explicit moment compression matrix")
                    demand(schur_psd(matrix), "moment compression PSD")
                    matrices.append([a, k, [[str(v) for v in row] for row in matrix]])
                moments.append({"projector": name, "rank": rank, "phase_witnesses": witnesses,
                                "orbit_values": digest(catalogue(averaged)),
                                "weights": list(map(str, weights)), "blocks": matrices})
                if (q, n, rank, name) == (3, 1, 1, "coordinate"):
                    marker = (1, 1, 1, 0)
                    raw = entries[(1,), (2,)]
                    demand(raw > 0 and averaged[marker] > 0 and allowed(q, marker),
                           "odd qutrit witness")
                    witness = {"left": [0, 1], "right": [0, 2], "raw": str(raw),
                               "average": str(averaged[marker])}
            samples.append({"q": q, "n": n, "orbits": digest(catalogue(multiplicities)),
                            "tensors": [[a, k, digest(catalogue(poly))] for a, k, poly in contractions],
                            "moments": moments})
    return {"cases": samples, "odd_witness": witness}


def transform(n, occupied, on_support, off_support):
    coeffs = [1]
    for index in range(n):
        constant, linear = on_support if index < occupied else off_support
        coeffs = [constant * x + linear * y for x, y in zip(coeffs + [0], [0] + coeffs)]
    return coeffs


def enumerator_rows(n, rank, distance):
    result = {}
    for i in range(n + 1):
        macwilliams = transform(n, i, (1, -1), (1, 3))
        shadow = transform(n, i, (-1, 1), (1, 3))
        for j in range(n + 1):
            prefix = "KL" if j < distance else "PS" if rank == 1 else "BA"
            result.setdefault(f"{prefix}{j}", []).append(rank * macwilliams[j] - nonnegative_power(2, n) * (i == j))
            result.setdefault(f"SH{j}", []).append(shadow[j])
        if i:
            unit = [int(i == j) for j in range(n + 1)]
            result[f"A{i}"] = unit
            if rank == 1 and i < distance:
                result[f"PU{i}"] = unit
    return result


def equality(name):
    return name.startswith(("KL", "PS", "PU"))


def add_dual_block(accumulator, n, block):
    a, k = block["a"], block["k"]
    matrix = [[Fraction(v) for v in row] for row in block["matrix"]]
    demand(len(matrix) == n + a - 2 * k + 1 and schur_psd(matrix), "dual block PSD")
    polynomial = tensor_polynomial(2, n, a, k)
    for marker, coefficient in polynomial.items():
        if allowed(2, marker):
            i, j, _, _ = marker
            accumulator[symmetric_key(marker)] += coefficient * matrix[i - k][j - k]
    return [a, k, digest(catalogue(polynomial))]


def valid_dual(residual, constant):
    return constant < 0 and residual == {(0, 0, 0, 0): constant}


def dual_controls(_root):
    zero, off = (0, 0, 0, 0), (0, 1, 1, 0)
    decisions = [valid_dual(row, c) for row, c in
                 [({zero: -1}, -1), ({zero: -1, off: 1}, -1),
                  ({zero: -2}, -1), ({zero: 1}, 1), ({}, 0)]]
    demand(decisions == [True, False, False, False, False], "dual controls")
    return decisions


def dual_data(root):
    raw = document(root.joinpath("BINARY_DUALS.json"))
    if sha256(raw).hexdigest() != INPUT_HASH:
        raise CertificateRefusal("BINARY_DUALS.json differs from the released inputs")
    data = []
    for record in json.loads(raw):
        n, rank, distance = (record[key] for key in ("n", "K", "d"))
        ordered_blocks = [(block["a"], block["k"]) for block in record["blocks"]]
        demand(sorted(ordered_blocks) == blocks(n), "dual block coverage")
        rows = enumerator_rows(n, rank, distance)
        witness = list(map(Fraction, record["witness"]))
        demand(len(witness) == n + 1 and witness[0] == 1, "LP witness normalization")
        for name, row in rows.items():
            value = sum(x * y for x, y in zip(witness, row))
            demand(value == 0 if equality(name) else value >= 0, "LP witness")
        multipliers = {name: Fraction(v) for name, v in record["multipliers"].items()}
        accumulator = defaultdict(Fraction)
        orbit_counts = orbit_polynomial(2, n)
        fixed_row = [orbit_counts.get((0, i, 0, 0), 0) for i in range(n + 1)]
        for name, multiplier in multipliers.items():
            if name.startswith("RS"):
                i = int(name[2:])
                accumulator[0, i, i, 0] -= multiplier * Fraction(nonnegative_power(2, n), rank) * fixed_row[i]
            else:
                demand(equality(name) or multiplier >= 0, "dual multiplier sign")
                for i, value in enumerate(rows[name]):
                    accumulator[0, i, i, 0] += multiplier * value * fixed_row[i]
        for marker, count in orbit_counts.items():
            if allowed(2, marker):
                accumulator[symmetric_key(marker)] += count * multipliers[f"RS{marker[0]}"]
        polynomials = [add_dual_block(accumulator, n, block) for block in record["blocks"]]
        residual = {key: value for key, value in accumulator.items() if value}
        constant = Fraction(record["constant"])
        demand(valid_dual(residual, constant), "binary dual annihilation")
        data.append({"code": [n, rank, distance], "constant": str(residual[0, 0, 0, 0]),
                     "orbits": digest(catalogue(orbit_counts)),
                     "tensors": sorted(polynomials),
                     "linear_rows": digest(rows)})
    return data


STAGES = {"local": local_pairs, "samples": sample_data, "psd_controls": psd_controls,
          "dual_controls": dual_controls, "duals": dual_data}


def reject_number(_token):
    raise CertificateRefusal("CERTIFICATE.json contains a noninteger JSON number")


def parse_certificate(raw):
    try:
        parsed = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeDecodeError, ValueError) as exc:
        raise CertificateRefusal("CERTIFICATE.json is not valid JSON") from exc
    if type(parsed) is not dict or parsed.keys() != STAGES.keys():
        raise CertificateRefusal("CERTIFICATE.json has the wrong fields")
    return parsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).absolute().parent
    path = root.joinpath("CERTIFICATE.json")
    try:
        existing = document(path) if not args.write or path.exists() or path.is_symlink() else None
        saved = parse_certificate(existing) if existing is not None else None
        evidence = {}
        for name in ("local", "duals", "samples", "psd_controls", "dual_controls"):
            evidence[name] = STAGES[name](root)
            if saved is not None and evidence[name] != saved[name]:
                raise CertificateRefusal("CERTIFICATE.json differs from the live result")
        expected = encode(evidence)
        if existing is not None and existing != expected:
            raise CertificateRefusal("CERTIFICATE.json differs from the live result")
        if existing is None:
            try:
                with path.open("xb") as output:
                    output.write(expected)
            except OSError as exc:
                raise CertificateRefusal("CERTIFICATE.json could not be created") from exc
    except CertificateRefusal as exc:
        print(f"Certificate refused: {exc}")
        return 3
    except MathematicalFailure as exc:
        print(f"Mathematical failure: {exc}")
        return 2
    blocks_checked = sum(len(record["tensors"]) for record in evidence["duals"])
    print(f"Primary PASS | qutrit_pairs={evidence['local']['count']} | "
          f"sample_lengths={len(evidence['samples']['cases'])} | binary_duals={len(evidence['duals'])} | "
          f"dual_psd_blocks={blocks_checked} | certificate_sha256={sha256(expected).hexdigest()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
