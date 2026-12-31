#!/usr/bin/env python3
"""Check the certificate by adjacent label swaps and fraction-free elimination."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
import hashlib
import itertools as it
import json
from math import comb
import os
from pathlib import Path
from stat import S_ISDIR, S_ISREG
import sys


DENOMINATOR = 518400000000
ORDERS = 5040
UPPER = Fraction(7, 64)
MINIMUM = Fraction(66534694309, 829440000000)
FOURTH_MOMENT = Fraction(144, 1000)
GOAL = 99328
ATTAINERS = [34961]
EQUALITIES = 10
TYPE_WORDS = {1: (0,), 3: (0, 2), 5: (0, 2, 8, 9, 64, 65, 66, 67, 72, 80, 81, 200)}
DIMENSIONS = (12, 64, 64) + (32,) * 12
RANK_PROFILE = (8, 46, 46, 23, 32, 32, 32, 23, 32, 32, 32, 23, 32, 32, 23)


class InvalidCertificate(Exception):
    pass


def insist(condition, explanation):
    if not condition:
        raise InvalidCertificate(explanation)


def certificate_bytes(root_argument):
    prefix = Path(os.path.sep)
    path = Path(root_argument)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    for component in path.parts[1:]:
        prefix = prefix.joinpath(component)
        insist(S_ISDIR(os.lstat(prefix).st_mode), "root passes through a non-directory or symlink")
    document = prefix.joinpath("CERTIFICATES.json")
    insist(S_ISREG(os.lstat(document).st_mode), "certificate path is not a plain file")
    return document.read_bytes()


def no_number(_):
    raise InvalidCertificate("non-integer JSON token")


def object_from_pairs(items):
    result = {}
    for key, item in items:
        insist(key not in result, "repeated JSON field")
        result[key] = item
    return result


def raw_document(raw):
    insist(b"\r" not in raw, "certificate line endings")
    try:
        doc = json.loads(raw, parse_constant=no_number, parse_float=no_number,
                         object_pairs_hook=object_from_pairs)
    except (UnicodeError, ValueError, RecursionError):
        raise InvalidCertificate("unreadable JSON") from None
    fields = {"format", "matrix_denominator", "blocks", "models", "summary", "products_sha256"}
    insist(isinstance(doc, dict) and set(doc) == fields, "certificate field set")
    insist(type(doc["format"]) is int and doc["format"] == 1, "certificate format")
    insist(type(doc["matrix_denominator"]) is int and doc["matrix_denominator"] == DENOMINATOR,
           "certificate denominator")
    return doc


def matrix_list(doc):
    order = [(t, root) for t in TYPE_WORDS for root in TYPE_WORDS[t]]
    payload = doc["blocks"]
    insist(isinstance(payload, list) and len(payload) == len(order), "missing or extra block")
    answer = []
    for record, (t, root), dim in zip(payload, order, DIMENSIONS):
        insist(isinstance(record, list) and len(record) == 3, "block shape")
        size, label, matrix = record
        insist(type(size) is int and type(label) is int and (size, label) == (t, root), "type word")
        insist(isinstance(matrix, list) and len(matrix) == dim, "matrix dimension")
        for row in matrix:
            insist(isinstance(row, list) and len(row) == dim, "matrix row width")
            insist(all(type(entry) is int for entry in row), "non-integer matrix entry")
        answer.append(matrix)
    return answer


def fraction_list(value):
    return [value.numerator, value.denominator]


def validate_claims(doc):
    expected = {"target": GOAL, "minimizers": ATTAINERS, "minimum": fraction_list(MINIMUM),
                "four_subsets": 35, "tight": EQUALITIES, "bound": fraction_list(UPPER),
                "contrast": fraction_list(FOURTH_MOMENT)}
    summary = doc["summary"]
    insist(type(summary) is dict and set(summary) == set(expected), "wrong summary fields")
    for key, expected_value in expected.items():
        insist(repr(summary[key]) == repr(expected_value), "wrong summary value")
    model_rows = doc["models"]
    insist(isinstance(model_rows, list) and len(model_rows) == 456, "wrong model receipt size")
    last = -1
    for item in model_rows:
        insist(isinstance(item, list) and len(item) == 4 and
               all(type(value) is int for value in item), "bad model record")
        code, stabilizer, incidence, debit = item
        insist(last < code < 2097152 and 1 <= stabilizer <= 5040 and
               0 <= incidence <= 35 and debit >= 0, "bad model record value")
        last = code
    token = doc["products_sha256"]
    insist(isinstance(token, str) and len(token) == 64 and
           all(c in "0123456789abcdef" for c in token), "bad product checksum format")


def bareiss(matrix):
    """The pivot at each nonzero step is a principal determinant."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    insist(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)), "asymmetric block")
    previous = 1
    rank = 0
    for pivot_index in range(n):
        pivot = a[pivot_index][pivot_index]
        insist(pivot >= 0, "negative principal determinant")
        if not pivot:
            insist(all(a[pivot_index][j] == 0 for j in range(pivot_index + 1, n)),
                   "zero pivot with nonzero cross term")
            continue
        rank += 1
        for i in range(pivot_index + 1, n):
            for j in range(i, n):
                numerator = pivot * a[i][j] - a[pivot_index][i] * a[pivot_index][j]
                a[i][j], rem = divmod(numerator, previous)
                insist(rem == 0, "non-exact Bareiss step")
        previous = pivot
    return rank


def slots(order):
    return [(a, b) for b in range(1, order) for a in range(b)]


EDGE_INDEX = {edge: i for i, edge in enumerate(slots(7))}


def is_arc(mask, tail, head):
    if tail < head:
        return bool(mask & (1 << EDGE_INDEX[tail, head]))
    return not is_arc(mask, head, tail)


def encode(order, arc):
    value = 0
    for a, b in reversed(slots(len(order))):
        value = (value << 1) | arc(order[a], order[b])
    return value


def swap_sequence(size):
    """Insert the largest label in alternating directions along the smaller walk."""
    if size == 1:
        return []
    moves = []
    for index, move in enumerate(swap_sequence(size - 1) + [None]):
        journey = range(size - 2, -1, -1) if index % 2 == 0 else range(size - 1)
        moves.extend(journey)
        if move is not None:
            moves.append(move + (index % 2 == 0))
    return moves


def swap_specs(size):
    specs = []
    for lo in range(size - 1):
        hi = lo + 1
        by_shift = defaultdict(int)
        for v in range(size):
            if v not in (lo, hi):
                left = EDGE_INDEX[tuple(sorted((lo, v)))]
                right = EDGE_INDEX[tuple(sorted((hi, v)))]
                by_shift[right - left] |= 1 << left
        specs.append((1 << EDGE_INDEX[lo, hi], tuple(by_shift.items())))
    return specs


def switched(word, spec):
    reversal, transports = spec
    for distance, low_positions in transports:
        toggles = (word ^ (word >> distance)) & low_positions
        word ^= toggles | (toggles << distance)
    return word ^ reversal


def traversal(size):
    moves = swap_sequence(size)
    specs = swap_specs(size)
    start = tuple(range(size))
    labels = list(start)
    visited = {start}
    for step in moves:
        labels[step], labels[step + 1] = labels[step + 1], labels[step]
        visited.add(tuple(labels))
    expected_orders = set(it.permutations(start))
    insist(len(visited) == len(moves) + 1 and visited == expected_orders, "permutation walk")
    for k, spec in enumerate(specs):
        sequence = list(start)
        sequence[k:k + 2] = reversed(sequence[k:k + 2])
        for word in [0] + [1 << j for j in range(len(slots(size)))]:
            insist(switched(word, spec) == encode(sequence, lambda a, b: is_arc(word, a, b)),
                   "signed adjacent swap")
    return [specs[move] for move in moves]


def visit(word, steps):
    images = [word]
    for step in steps:
        word = switched(word, step)
        images.append(word)
    return images


def root_census(size):
    remaining = set(range(1 << len(slots(size))))
    action = traversal(size)
    seen = []
    while remaining:
        root = min(remaining)
        orbit = set(visit(root, action))
        insist(orbit <= remaining, "root orbit overlap")
        seen.append(root)
        remaining.difference_update(orbit)
    return tuple(seen)


def classify_flags():
    groups = {}
    first_basis = None
    block = 0
    for t, roots in TYPE_WORDS.items():
        insist(root_census(t) == roots, "root census")
        size = t + (7 - t) // 2
        labels = tuple(range(t))
        shuffle = [labels + p for p in it.permutations(range(t, size))]
        by_root = {}
        for root in roots:
            base = 1 << len(slots(t))
            representatives = {}
            for word in range(root, 1 << len(slots(size)), base):
                orbit_minimum = min(encode(perm, lambda a, b: is_arc(word, a, b))
                                    for perm in shuffle)
                representatives[word] = orbit_minimum
            basis = sorted(set(representatives.values()))
            insist(len(basis) == DIMENSIONS[block], "extension dimension")
            if not block:
                first_basis = basis
            index = {word: i for i, word in enumerate(basis)}
            by_root[root] = block, {word: index[rep] for word, rep in representatives.items()}
            block += 1
        groups[t] = by_root
    return groups, first_basis


def weight(mask):
    spoke = [is_arc(mask, 0, other) for other in (1, 2, 3)]
    return 3 if spoke[0] == spoke[1] == spoke[2] else -1


def certify_moment(first, basis, singleton):
    coefficients = [0] * 4
    for d in range(4):
        word = encode(range(4), lambda a, b: a == 0 and b <= d)
        coefficients[d] = comb(3, d) * weight(basis[singleton[word]])
    insist(coefficients == [3, -3, -3, 3] and
           Fraction(16 * coefficients[0] ** 2, 1000) == FOURTH_MOMENT, "quartic derivation")
    for n in range(6, 10):
        for d in range(n + 1):
            counts = [comb(d, j) * comb(n - d, 3 - j) for j in range(4)]
            weighted = sum((3 if j in (0, 3) else -1) * c for j, c in enumerate(counts))
            insist(sum(counts) == comb(n, 3) and
                   weighted == 4 * (counts[0] + counts[3]) - comb(n, 3),
                   "sampling without replacement")
    vector = [weight(pattern) for pattern in basis]
    residual = [[1000 * first[i][j] - DENOMINATOR * vi * vj for j, vj in enumerate(vector)]
                for i, vi in enumerate(vector)]
    return bareiss(residual)


def pivot():
    def arc(a, b):
        return b % 2 == 1 if a == 0 else a % 2 == b % 2
    return encode(range(7), arc)


def sign_sample(targets):
    successes = 0
    for red in range(128):
        word = encode(range(7), lambda a, b: ((red >> a) ^ (red >> b)) & 1 == 0)
        successes += word in targets
    return successes


def contains_diamond(word, vertices):
    for v in vertices:
        a, b, c = [u for u in vertices if u != v]
        if is_arc(word, v, a) == is_arc(word, v, b) == is_arc(word, v, c):
            if is_arc(word, a, b) == is_arc(word, b, c) == is_arc(word, c, a):
                return True
    return False


def incidence(word, fours):
    return sum(contains_diamond(word, subset) for subset in fours)


def layouts():
    """Pack the right extension independently of its shared root."""
    out = {}
    for t in TYPE_WORDS:
        size = (7 + t) // 2
        right_order = list(range(t)) + list(range(size, 7))
        edge_slots = slots(size)
        root_bits = len(slots(t))
        locations = [EDGE_INDEX[right_order[i], right_order[j]] for i, j in edge_slots[root_bits:]]
        shift = min(locations)
        selector = [sum(((suffix >> (j - shift)) & 1) << i
                        for i, j in enumerate(locations, root_bits))
                    for suffix in range(1 << (21 - shift))]
        out[t] = (1 << len(edge_slots)) - 1, (1 << root_bits) - 1, shift, selector
    return out


def tally(orbit, multiplicity, flag_groups, packing):
    products = defaultdict(int)
    for t, (left_mask, root_mask, start, selector) in packing.items():
        for image in orbit:
            left = image & left_mask
            root = image & root_mask
            entry = flag_groups[t].get(root)
            if entry is not None:
                block, names = entry
                right = root | selector[image >> start]
                code = block * 4096 + names[left] * 64 + names[right]
                products[code] += multiplicity
    return products


def evaluate(mask, stabilizer, orbit, groups, packing, matrices, fours):
    products = tally(orbit, stabilizer, groups, packing)
    total = DENOMINATOR * ORDERS if mask == GOAL else 0
    for code, multiplicity in products.items():
        block, indices = divmod(code, 4096)
        i, j = divmod(indices, 64)
        total += matrices[block][i][j] * multiplicity
    slack = (ORDERS * DENOMINATOR * UPPER.numerator) - UPPER.denominator * total
    return [mask, stabilizer, incidence(mask, fours), slack], products


def quotient(record, subsets):
    _, _, count, numerator = record
    normalizer = ORDERS * DENOMINATOR * UPPER.denominator
    insist(numerator >= 0 and bool(count) == bool(numerator), "slack sign or tightness")
    insist(numerator * 125 >= normalizer * int(count > 0), "coarse slack inequality")
    if count > 0:
        v = Fraction(numerator * subsets, normalizer * count)
        insist(v >= MINIMUM, "diamond comparison")
        return v
    return None


def model_images(mask, steps):
    images = visit(mask, steps)
    orbit = set(images)
    automorphisms = images.count(mask)
    insist(min(orbit) == mask and len(images) == ORDERS and
           len(orbit) * automorphisms == ORDERS, "model orbit and stabilizer")
    frequencies = defaultdict(int)
    for image in images:
        frequencies[image] += 1
    insist(all(amount == automorphisms for amount in frequencies.values()), "orbit weights")
    return orbit, automorphisms


def run_math(matrices, product_log=None, supplied=None):
    rank_profile = tuple(bareiss(matrix) for matrix in matrices)
    insist(rank_profile == RANK_PROFILE, "PSD rank profile")
    groups, basis = classify_flags()
    remainder = certify_moment(matrices[0], basis, groups[1][0][1])
    insist(remainder == 8, "residual rank")
    fours = tuple(it.combinations(range(7), 4))
    factor = len(fours)
    insist(factor == comb(7, 4) == 35, "four-set normalization")
    insist(sum(contains_diamond(mask, (0, 1, 2, 3)) for mask in range(64)) == 16,
           "four-vertex diamond census")
    steps = traversal(7)
    insist(min(visit(pivot(), steps)) == GOAL, "colored pivot mask")
    successes = sign_sample(set(visit(GOAL, steps)))
    insist(Fraction(successes, 128) == UPPER, "circular construction")
    insist(125 * MINIMUM > 10, "tenfold strictness")
    packing = layouts()

    witness_mask = 34961
    witness_orbit, stab = model_images(witness_mask, steps)
    witness, products = evaluate(witness_mask, stab, witness_orbit, groups, packing, matrices, fours)
    insist(witness[2] == 4, "minimizer incidence")
    insist(sum(n for code, n in products.items() if code < 4096) == ORDERS, "one-root product mass")
    insist(quotient(witness, factor) == MINIMUM, "minimizer quotient")
    if supplied is not None:
        insist(witness in supplied, "minimizer record")

    occupied = bytearray(2097152)
    table = []
    equal = []
    for mask in range(len(occupied)):
        if occupied[mask]:
            continue
        orbit, stabilizer = model_images(mask, steps)
        for label in orbit:
            insist(occupied[label] == 0, "model orbit overlaps")
            occupied[label] = 1
        record, counts = evaluate(mask, stabilizer, orbit, groups, packing, matrices, fours)
        if quotient(record, factor) == MINIMUM:
            equal.append(mask)
        if supplied is not None:
            index = len(table)
            insist(index < len(supplied) and record == supplied[index], "wrong model record")
        table.append(record)
        if product_log is not None:
            line = json.dumps([mask, sorted(counts.items())], separators=(",", ":"))
            product_log.update((line + "\n").encode("ascii"))
    insist(all(occupied) and len(table) == 456, "labeled and canonical coverage")
    insist(sum(record[-1] == 0 for record in table) == EQUALITIES, "equality count")
    insist(equal == ATTAINERS, "full minimizer enumeration")
    return {"models": table, "ranks": list(rank_profile), "remainder_rank": remainder,
            "witness": witness, "circular_hits": successes,
            "products_sha256": product_log.hexdigest() if product_log is not None else None}


def guarded(raw, pure=False):
    try:
        doc = raw_document(raw)
        matrices = matrix_list(doc)
        if not pure:
            validate_claims(doc)
        result = run_math(matrices, None if pure else hashlib.sha256(), None if pure else doc["models"])
        if not pure:
            insist(result["products_sha256"] == doc["products_sha256"], "product checksum mismatch")
        return (0, result)
    except InvalidCertificate as invalid:
        return (2, str(invalid))


def main():
    if os.name != "posix" or sys.version_info[:2] < (3, 10):
        print("A POSIX system with Python 3.10 or later is required.", file=sys.stderr)
        return 2
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--math", "--pure-math", action="store_true")
    args = parser.parse_args()
    try:
        raw = certificate_bytes(args.root)
    except (InvalidCertificate, OSError) as invalid:
        print(f"REJECT {invalid}", file=sys.stderr)
        return 2
    status, output = guarded(raw, args.math)
    if status:
        print(f"REJECT {output}", file=sys.stderr)
    else:
        print("PASS independent exact tournament certificate, minimum", MINIMUM)
    return status


if __name__ == "__main__":
    sys.exit(main())
