#!/usr/bin/env python3
"""Verify the tournament certificate by signed bit actions and rational LDL."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, factorial
import os
from pathlib import Path
import stat
import sys


ORDER = 7
ORDERS = factorial(ORDER)
D = 518400000000
BOUND = Fraction(7, 64)
PENALTY = Fraction(66534694309, 829440000000)
CONTRAST = Fraction(144, 1000)
TARGET = 99328
WITNESSES = [34961]
ROOTS = [(1, 0)] + [(3, x) for x in (0, 2)] + [
    (5, x) for x in (0, 2, 8, 9, 64, 65, 66, 67, 72, 80, 81, 200)
]
RANKS = [8, 46, 46, 23, 32, 32, 32, 23, 32, 32, 32, 23, 32, 32, 23]
TIGHT = 10


class Rejected(Exception):
    """An explicit failed certificate or mathematical check."""


def require(valid, reason):
    if not valid:
        raise Rejected(reason)


def safe_root(argument):
    path = Path(argument).absolute()
    current = Path(path.anchor)
    for part in path.parts[1:]:
        current = current.joinpath(part)
        mode = os.lstat(current).st_mode
        require(not stat.S_ISLNK(mode), "symlink in root")
        require(stat.S_ISDIR(mode), "root component is not a directory")
    return Path(os.path.abspath(path))


def read_certificate(root):
    path = root.joinpath("CERTIFICATES.json")
    require(stat.S_ISREG(os.lstat(path).st_mode), "certificate is not a regular file")
    return path.read_bytes()


def reject_number(token):
    raise Rejected("inexact JSON number")


def distinct_keys(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def parse(raw):
    require(b"\r" not in raw, "certificate line endings")
    try:
        return json.loads(raw, object_pairs_hook=distinct_keys,
                          parse_float=reject_number, parse_constant=reject_number)
    except (ValueError, UnicodeError, RecursionError):
        raise Rejected("malformed certificate") from None


def pair(value):
    return [value.numerator, value.denominator]


def read_matrices(data):
    require(type(data) is dict and data.keys() == {
        "format", "matrix_denominator", "blocks", "models", "summary", "products_sha256"
    }, "certificate fields")
    require(type(data["format"]) is int and data["format"] == 1, "certificate format")
    require(type(data["matrix_denominator"]) is int and data["matrix_denominator"] == D,
            "matrix denominator")
    blocks = data["blocks"]
    require(type(blocks) is list and len(blocks) == len(ROOTS), "block count")
    matrices = []
    for block, (t, root) in zip(blocks, ROOTS):
        dimension = {1: 12, 3: 64, 5: 32}[t]
        require(type(block) is list and len(block) == 3 and
                all(type(x) is int for x in block[:2]) and block[:2] == [t, root],
                "root block")
        rows = block[2]
        require(type(rows) is list and len(rows) == dimension and all(
            type(row) is list and len(row) == dimension and
            all(type(entry) is int for entry in row) for row in rows), "matrix entries")
        matrices.append(rows)
    return matrices


def check_receipts(data):
    summary = data["summary"]
    require(type(summary) is dict and summary.keys() == {
        "bound", "contrast", "four_subsets", "minimum", "minimizers", "target", "tight"
    }, "summary fields")
    expected = {"bound": pair(BOUND), "contrast": pair(CONTRAST), "four_subsets": 35,
                "minimum": pair(PENALTY), "minimizers": WITNESSES,
                "target": TARGET, "tight": TIGHT}
    require(json.dumps(summary, sort_keys=True) == json.dumps(expected, sort_keys=True),
            "summary values")
    rows = data["models"]
    require(type(rows) is list and len(rows) == 456, "model receipt count")
    previous = -1
    for row in rows:
        require(type(row) is list and len(row) == 4 and
                all(type(v) is int for v in row), "model receipt row")
        mask, aut, diamonds, slack = row
        require(previous < mask < 1 << 21 and 0 < aut <= ORDERS and
                0 <= diamonds <= 35 and slack >= 0, "model receipt range")
        previous = mask
    digest = data["products_sha256"]
    require(type(digest) is str and len(digest) == 64 and
            set(digest) <= set("0123456789abcdef"), "product receipt format")


def ldl_rank(matrix):
    require(matrix == list(map(list, zip(*matrix))), "matrix symmetry")
    schur = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    for i, row in enumerate(schur):
        pivot = row[i]
        require(pivot >= 0, "PSD negative pivot")
        if pivot == 0:
            require(not any(row[i + 1:]), "PSD live zero pivot")
            continue
        rank += 1
        for j in range(i + 1, len(matrix)):
            if row[j]:
                coefficient = Fraction(row[j], pivot)
                for k in range(j, len(matrix)):
                    if row[k]:
                        schur[j][k] -= coefficient * row[k]
    return rank


def position(a, b):
    return b * (b - 1) // 2 + a


def direction(word, a, b):
    return (word >> position(min(a, b), max(a, b)) & 1) ^ (a > b)


def pairs(size):
    return [(i, j) for j in range(size) for i in range(j)]


def restriction(word, order):
    return sum(direction(word, order[i], order[j]) << bit
               for bit, (i, j) in enumerate(pairs(len(order))))


def check_root_census():
    for t in (1, 3, 5):
        available = set(range(1 << comb(t, 2)))
        found = []
        orders = list(permutations(range(t)))
        while available:
            first = min(available)
            orbit = {restriction(first, order) for order in orders}
            require(orbit <= available, "root orbit overlap")
            available.difference_update(orbit)
            found.append((t, first))
        require(found == [(u, r) for u, r in ROOTS if u == t], "canonical root census")


def flags(t, root):
    size = (ORDER + t) // 2
    fixed = tuple(range(t))
    orders = [fixed + p for p in permutations(range(t, size))]
    lookup = {}
    reps = []
    for word in range(root, 1 << comb(size, 2), 1 << comb(t, 2)):
        if word in lookup:
            continue
        orbit = {restriction(word, p) for p in orders}
        require(min(orbit) == word and not lookup.keys() & orbit, "extension orbit")
        for image in orbit:
            lookup[image] = len(reps)
        reps.append(word)
    require(len(lookup) == 1 << (comb(size, 2) - comb(t, 2)), "extension coverage")
    return reps, lookup


def embedding_tables():
    """Each order acts by permuting 21 bits and adding an orientation sign."""
    tables = []
    for order in permutations(range(ORDER)):
        sign = restriction(0, order)
        destinations = [0] * 21
        for index, (i, j) in enumerate(pairs(ORDER)):
            a, b = sorted((order[i], order[j]))
            destinations[position(a, b)] = 1 << index
        groups = []
        for start in range(0, 21, 7):
            table = [sign if start == 0 else 0]
            for destination in destinations[start:start + 7]:
                table += [value ^ destination for value in table]
            groups.append(table)
        tables.append(tuple(groups))
    return tables


def relabel(word, tables):
    low, middle, high = word & 127, word >> 7 & 127, word >> 14
    return [a[low] ^ b[middle] ^ c[high] for a, b, c in tables]


def pivot_target():
    colors = (0, 1, 0, 1, 0, 1, 0)
    return sum(1 << bit for bit, (i, j) in enumerate(pairs(ORDER))
               if (colors[j] == 1 if i == 0 else colors[i] == colors[j]))


def degree(word, root, size):
    return sum(direction(word, root, v) for v in range(size) if v != root)


def contrast_value(word):
    return 3 if degree(word, 0, 4) in (0, 3) else -1


def contrast_rank(matrices, library):
    reps, lookup = library[0]
    weights = [contrast_value(word) for word in reps]
    require(all(contrast_value(word) == weights[i] for word, i in lookup.items()),
            "contrast extension invariance")
    # Monomial coefficients of the mean in p = 1/2 + x.
    coeffs = [Fraction(0)] * 4
    for signs in product((0, 1), repeat=3):
        word = sum(sign << position(0, v) for v, sign in enumerate(signs, 1))
        polynomial = [Fraction(1)]
        for sign in signs:
            term = [Fraction(0)] * (len(polynomial) + 1)
            for i, value in enumerate(polynomial):
                term[i] += Fraction(value, 2)
                term[i + 1] += value if sign else -value
            polynomial = term
        for i, value in enumerate(polynomial):
            coeffs[i] += weights[lookup[word]] * value
    require(coeffs == [0, 0, 12, 0] and Fraction(coeffs[2] ** 2, 1000) == CONTRAST,
            "contrast identity")
    # Verify the finite conditional probability by enumerating ordered triples.
    for total in range(3, 9):
        for wins in range(total + 1):
            observed = sum(3 if sum(v < wins for v in batch) in (0, 3) else -1
                           for batch in permutations(range(total), 3))
            expected = 4 * 6 * (comb(wins, 3) + comb(total - wins, 3)) - 6 * comb(total, 3)
            require(observed == expected, "conditional contrast")
    return ldl_rank([[1000 * value - D * weights[i] * weights[j]
                      for j, value in enumerate(row)] for i, row in enumerate(matrices[0])])


def product_tables(library, matrices):
    projections = []
    values = {}
    for t in (1, 3, 5):
        size = (ORDER + t) // 2
        shared = comb(t, 2)
        first = (1 << comb(size, 2)) - 1
        right = tuple(range(t)) + tuple(range(size, ORDER))
        right_bits = [position(right[i], right[j]) for i, j in pairs(size)[shared:]]
        insert = [0]
        for bit in right_bits:
            insert += [word | (1 << bit) for word in insert]
        project = {}
        for block, (u, _) in enumerate(ROOTS):
            if u != t:
                continue
            _, lookup = library[block]
            root_mask = (1 << shared) - 1
            for left_word, left_index in lookup.items():
                for right_word, right_index in lookup.items():
                    if (left_word ^ right_word) & root_mask:
                        continue
                    key = (block << 12) | (left_index << 6) | right_index
                    project[left_word | insert[right_word >> shared]] = key
                    values[key] = matrices[block][left_index][right_index]
        projections.append((first | insert[-1], project))
    return projections, values


def ordered_products(images, projections):
    counts = Counter()
    for keep, lookup in projections:
        histogram = Counter(word & keep for word in images)
        for word, multiplicity in histogram.items():
            key = lookup.get(word)
            if key is not None:
                counts[key] += multiplicity
    return counts


def diamonds(word, fours, diamond_masks):
    return sum(restriction(word, group) in diamond_masks for group in fours)


def slack_row(word, aut, images, prepared, fours, diamond_masks):
    projections, values = prepared
    counts = ordered_products(images, projections)
    score = ORDERS * D * (word == TARGET) + sum(values[k] * n for k, n in counts.items())
    slack = BOUND.numerator * ORDERS * D - BOUND.denominator * score
    return [word, aut, diamonds(word, fours, diamond_masks), slack], counts


def compare_slack(row, four_count):
    _, _, count, slack = row
    scale = BOUND.denominator * ORDERS * D
    require(slack >= 0 and (slack == 0) == (count == 0), "pointwise slack")
    require(125 * slack >= scale * bool(count), "baseline slack")
    if count:
        ratio = Fraction(four_count * slack, scale * count)
        require(ratio >= PENALTY, "pointwise coefficient")
        return ratio
    return None


def orbit_stabilizer(word, images):
    histogram = Counter(images)
    aut = histogram[word]
    require(len(images) == ORDERS and min(histogram) == word and
            len(histogram) * aut == ORDERS and set(histogram.values()) == {aut},
            "canonical orbit")
    return aut, histogram


def circular_count(target_images):
    return sum(sum((signs[i] == signs[j]) << bit for bit, (i, j) in enumerate(pairs(ORDER)))
               in target_images for signs in product((0, 1), repeat=ORDER))


def prove(matrices, digest=None, receipt_rows=None):
    ranks = [ldl_rank(matrix) for matrix in matrices]
    require(ranks == RANKS, "matrix ranks")
    check_root_census()
    library = [flags(t, root) for t, root in ROOTS]
    require([len(reps) for reps, _ in library] == [len(matrix) for matrix in matrices],
            "flag dimensions")
    remainder = contrast_rank(matrices, library)
    require(remainder == 8, "contrast remainder rank")
    fours = list(combinations(range(ORDER), 4))
    factor = comb(ORDER, 4)
    require(factor == len(fours) == 35, "uniform subset count")
    diamond_masks = {word for word in range(64)
                     if sorted(degree(word, v, 4) for v in range(4)) in
                     ([0, 2, 2, 2], [1, 1, 1, 3])}
    require(len(diamond_masks) == 16, "diamond patterns")
    tables = embedding_tables()
    test_orders = permutations(range(ORDER))
    for order, image in zip(test_orders, relabel(1, tables)):
        require(image == restriction(1, order), "signed relabeling")
    require(min(relabel(pivot_target(), tables)) == TARGET, "pivot target")
    hits = circular_count(set(relabel(TARGET, tables)))
    require(Fraction(hits, 128) == BOUND, "circular bound")
    require(PENALTY > 10 * Fraction(1, 125), "strict improvement")

    prepared = product_tables(library, matrices)
    witness_word = 34961
    orders = relabel(witness_word, tables)
    aut, _ = orbit_stabilizer(witness_word, orders)
    witness, products = slack_row(witness_word, aut, orders, prepared, fours, diamond_masks)
    require(witness[2] == 4, "witness diamonds")
    one_root = [n for key, n in products.items() if key >> 12 == 0]
    require(sum(one_root) == ORDERS, "product mass")
    require(compare_slack(witness, factor) == PENALTY, "witness coefficient")
    if receipt_rows is not None:
        require(witness in receipt_rows, "witness receipt")

    seen = bytearray(1 << 21)
    records = []
    minimizers = []
    word = seen.find(b"\x00")
    while word != -1:
        images = relabel(word, tables)
        aut, orbit = orbit_stabilizer(word, images)
        for image in orbit:
            require(not seen[image], "overlapping orbit")
            seen[image] = 1
        row, counts = slack_row(word, aut, images, prepared, fours, diamond_masks)
        if compare_slack(row, factor) == PENALTY:
            minimizers.append(word)
        if receipt_rows is not None:
            require(len(records) < len(receipt_rows) and row == receipt_rows[len(records)],
                    "model receipt mismatch")
        records.append(row)
        if digest is not None:
            serial = [word, sorted(counts.items())]
            digest.update(json.dumps(serial, separators=(",", ":")).encode("ascii") + b"\n")
        word = seen.find(b"\x00", word + 1)
    require(len(records) == 456 and sum(seen) == 1 << 21, "model coverage")
    require(sum(row[3] == 0 for row in records) == TIGHT, "tight count")
    require(minimizers == WITNESSES, "minimizer census")
    return {"models": records, "ranks": ranks, "remainder_rank": remainder,
            "witness": witness, "circular_hits": hits,
            "products_sha256": None if digest is None else digest.hexdigest()}


def guarded(raw, pure=False):
    try:
        data = parse(raw)
        matrices = read_matrices(data)
        if not pure:
            check_receipts(data)
        result = prove(matrices, None if pure else sha256(), None if pure else data["models"])
        if not pure:
            require(result["products_sha256"] == data["products_sha256"], "product receipt")
        return 0, result
    except Rejected as error:
        return 2, str(error)


def main():
    if sys.version_info < (3, 10) or os.name != "posix":
        print("Python 3.10 or later on POSIX is required.", file=sys.stderr)
        return 2
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--pure-math", action="store_true")
    args = parser.parse_args()
    try:
        raw = read_certificate(safe_root(args.root))
    except (Rejected, OSError) as error:
        print(f"REJECT {error}", file=sys.stderr)
        return 2
    code, result = guarded(raw, args.pure_math)
    if code:
        print(f"REJECT {result}", file=sys.stderr)
        return code
    print("PASS 456 models, 2097152 labels, 16 PSD checks, minimum", PENALTY)
    return 0


if __name__ == "__main__":
    sys.exit(main())
