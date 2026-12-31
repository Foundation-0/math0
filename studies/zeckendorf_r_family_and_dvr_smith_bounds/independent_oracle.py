"""Independent checks by greedy decoding, labelled supports and integer minors."""

import argparse
import hashlib
from itertools import combinations, product
import json
from math import gcd
import os
from pathlib import Path
import stat
import sys

INVENTORY = frozenset((
    "MANUSCRIPT.md", "README.md", "CERTIFICATES.json", "BUNDLE_RECEIPT.json",
    "SHA256SUMS.txt", "independent_oracle.py", "mutate_zeckendorf_smith.py",
    "verify_zeckendorf_smith.py", "verify_bundle.py",
))


class BadMath(Exception):
    pass


class BadCertificate(Exception):
    pass


class UnsafePath(Exception):
    pass


def demand(condition, message):
    if not condition:
        raise BadMath(message)


def path_type(path, final_directory):
    absolute = Path.cwd().joinpath(path)
    parts = absolute.parts
    for end in range(1, len(parts) + 1):
        prefix = Path(*parts[:end])
        flags = os.lstat(prefix).st_mode
        checker = stat.S_ISDIR if final_directory or end < len(parts) else stat.S_ISREG
        if not checker(flags):
            raise UnsafePath("unexpected filesystem object")
    return absolute


def open_root(root):
    path_type(__file__, False)
    base = path_type(root, True)
    entries = set(os.listdir(base))
    if entries != INVENTORY:
        raise UnsafePath("unexpected file inventory")
    for entry in entries:
        path_type(base.joinpath(entry), False)
    return base


def serialize(data):
    return (json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n").encode("ascii")


def reject_float(token):
    raise BadCertificate("unexpected numeric token")


def read_certificate(file, evidence):
    incoming = file.read_bytes()
    try:
        decoded = incoming.decode("utf-8", errors="strict")
        document = json.loads(decoded, parse_float=reject_float, parse_constant=reject_float)
        mismatch = incoming != serialize(evidence) or document != evidence
    except (ValueError, RecursionError) as problem:
        raise BadCertificate("could not decode certificate") from problem
    if mismatch:
        raise BadCertificate("certificate fails independent reconstruction")


def sequence():
    numbers = [0, 1]
    while len(numbers) < 40:
        numbers.append(sum(numbers[-2:]))
    return numbers


def ceiling(seq, slots):
    return seq[slots + 2]


def admitted(word, ceiling_value):
    return 0 <= word < ceiling_value


def free_pair(a, b):
    return all(i != j and abs(i - j) != 1 for i, j in product(a, b))


def has_two(count):
    return count > 1


def decode(number, weights):
    chosen = []
    remainder = number
    for index, weight in reversed(list(enumerate(weights))):
        if weight <= remainder:
            chosen.append(index)
            remainder -= weight
    demand(remainder == 0 and all(abs(a - b) > 1 for a, b in combinations(chosen, 2)),
           "greedy decomposition")
    return frozenset(chosen)


def label_supports(sites, rank):
    # Read from left to right. Touching occupied vertices must have the same label.
    bins = [set() for _ in range(rank)]

    def visit(site, previous):
        if site == sites:
            yield tuple(frozenset(group) for group in bins)
            return
        yield from visit(site + 1, -1)
        labels = (previous,) if previous >= 0 else range(rank)
        for label in labels:
            bins[label].add(site)
            yield from visit(site + 1, label)
            bins[label].remove(site)

    yield from visit(0, -1)


def padded_capacity(budget):
    vertices = range(max(0, budget - 1))
    return sum(all(b - a > 1 for a, b in zip(subset, subset[1:]))
               for size in range(len(vertices) + 1) for subset in combinations(vertices, size))


def region_from_budget(sites, rank):
    costs = {}
    for budget in range(sites + 2):
        for size in range(1, padded_capacity(budget) + 1):
            costs.setdefault(size, budget)

    def extend(prefix, remaining):
        if len(prefix) == rank:
            yield prefix
            return
        for size, cost in costs.items():
            if cost <= remaining:
                yield from extend((*prefix, size), remaining - cost)

    return set(extend((), sites + 1))


def displayed_gain(f, a, b):
    return f[a - 2] * f[b - 2]


def high_sites(n, rank):
    return [n - 1 - 2 * j for j in range(rank - 1)]


def witness_sums(decoded, weights, cutoff, rank):
    high = high_sites(len(weights), rank)
    low = set(range(high[-1] - 1))
    groups = [[value for value, support in enumerate(decoded)
               if support <= low and admitted(value, cutoff)]]
    groups += [[0, weights[site]] for site in sorted(high)]
    demand(all(admitted(value, cutoff) for group in groups for value in group),
           "prefix placement")
    demand(all(free_pair(decoded[x], decoded[y]) for left, right in combinations(groups, 2)
               for x, y in product(left, right)), "witness cross compatibility")
    totals = set()
    count = 0
    for choice in product(*groups):
        total = sum(choice)
        demand(total < len(decoded) and total not in totals, "distinct integer sums")
        demand(decoded[total] == frozenset().union(*(decoded[x] for x in choice)),
               "union by greedy decoding")
        totals.add(total)
        count += 1
    demand(0 in totals, "zero belongs to the constructed sumset")
    return totals, count, groups


def multiply(values):
    result = 1
    for value in values:
        result *= value
    return result


def paths():
    f = sequence()
    demand(f[:8] == [0, 1, 1, 2, 3, 5, 8, 13], "weight convention")
    demand(not free_pair({0}, {0}) and not free_pair({0}, {1}) and free_pair({0}, {2}),
           "forbidden edges and shared vertices")
    demand(not admitted(3, 3) and admitted(2, 3), "open upper endpoint")
    demand(not has_two(1) and has_two(2), "singleton exclusion")
    for a, b in product(range(3, 20), repeat=2):
        demand(f[a + b - 1] + f[a + b - 1] - f[a + 1] * f[b + 1]
               == displayed_gain(f, a, b) > 0, "positive exchange difference")

    output = {"regions": [], "maxima": []}
    for n in range(8):
        full = ceiling(f, n)
        weights = f[2:n + 2]
        words = [decode(value, weights) for value in range(full)]
        demand(len(set(words)) == full and full == padded_capacity(n + 1), "window size")
        lower = f[n + 1]
        # Tabulate all independent subsets of each possible touched set.
        capacities = {}
        for size in range(n + 1):
            for subset in map(frozenset, combinations(range(n), size)):
                members = [value for value, word in enumerate(words) if word <= subset]
                capacities[subset] = tuple(sum(admitted(value, cutoff) for value in members)
                                           for cutoff in range(lower, full + 1))
        for rank in range(2, 6):
            region = set()
            best = [0] * (full - lower + 1)
            any_size = 0
            cap_vectors = {tuple(capacities[sites] for sites in assignment)
                           for assignment in label_supports(n, rank)}
            for columns in cap_vectors:
                caps = [column[-1] for column in columns]
                region.update(product(*(range(1, size + 1) for size in caps)))
                any_size = max(any_size, multiply(caps))
                if all(map(has_two, caps)):
                    for index, sizes in enumerate(zip(*columns)):
                        if all(map(has_two, sizes)):
                            best[index] = max(best[index], multiply(sizes))
            demand(region == region_from_budget(n, rank), "size region")
            output["regions"].append(
                [n, rank, len(region), hashlib.sha256(serialize(sorted(region))).hexdigest()])
            if n + 1 < 2 * rank:
                demand(not any(best), "no feasible nontrivial families")
                continue
            expected = multiply([2] * (rank - 1)) * f[n + 4 - 2 * rank]
            demand(all(size == expected for size in best[1:]) and best[0] < expected < any_size
                   and any_size == full, "exact maxima and boundary controls")
            for cutoff in range(lower + 1, full + 1):
                totals, count, witness = witness_sums(words, weights, cutoff, rank)
                demand(len(totals) == count == best[cutoff - lower], "maximizing witness")
            output["maxima"].append([n, rank, lower + 1, full, best[-1], best[0], any_size, witness])
    totals, _, _ = witness_sums([decode(i, [1, 2, 3]) for i in range(5)], [1, 2, 3], 4, 2)
    demand(totals == {0, 1, 3, 4}, "prefix boundary example")
    return output


def bareiss(matrix):
    work = [list(row) for row in matrix]
    sign, previous = 1, 1
    size = len(work)
    for j in range(size - 1):
        pivot_row = next((k for k in range(j, size) if work[k][j]), None)
        if pivot_row is None:
            return 0
        if pivot_row != j:
            work[j], work[pivot_row] = work[pivot_row], work[j]
            sign = -sign
        pivot = work[j][j]
        for row in range(j + 1, size):
            for column in range(j + 1, size):
                entry = pivot * work[row][column] - work[row][j] * work[j][column]
                work[row][column], remainder = divmod(entry, previous)
                demand(remainder == 0, "fraction-free elimination")
            work[row][j] = 0
        previous = pivot
    return sign * work[-1][-1]


def valuation(integer, p):
    demand(integer != 0, "valuation input is nonzero")
    count = 0
    while integer % p == 0:
        integer //= p
        count += 1
    return count


def clipping(e, depth):
    return min(e, depth)


def frame_column_ok(entries, p):
    return gcd(gcd(*entries), p) == 1


def allowed_cost(delta, rank):
    return rank != 1 or delta == 0


def forecast(h, delta):
    gap = sum(h[-1] - level for level in h)
    return min(gap, delta)


def search_allocations(h, budget):
    # Each state stores a best gain and an allocation spending exactly its index.
    states = {0: (0, ())}
    for level in h[:-1]:
        updated = {}
        for used, (gain, allocation) in states.items():
            for cost in range(budget - used + 1):
                total = used + cost
                score = gain + min(h[-1], level + cost) - level
                if total not in updated or score > updated[total][0]:
                    updated[total] = score, (*allocation, cost)
        states = updated
    return states[budget]


def column_loss(frame, image, p, depth, h, delta):
    demand(all(frame_column_ok(column, p) for column in zip(*frame)), "primitive by gcd")
    determinant = bareiss(frame)
    demand(determinant != 0 and valuation(determinant, p) == delta, "independent determinant")
    contents = [min(depth, valuation(gcd(*column), p)) for column in zip(*image)]
    demand(max(contents) <= h[-1] and sum(contents) <= sum(h) + delta, "upper bounds")
    return sum(contents) - sum(h)


def localization():
    demand([clipping(e, 2) for e in (0, 2, 3)] == [0, 2, 2], "exponent cap")
    demand(not frame_column_ok([0, 4], 2) and frame_column_ok([2, 3], 2), "unit entry")
    demand(not allowed_cost(1, 1) and allowed_cost(0, 1) and allowed_cost(1, 2), "rank one")
    demand(valuation(45, 3) == 2 and valuation(-1, 3) == 0, "prime order")
    demand(bareiss([[0, 1], [1, 0]]) == -1 and bareiss([[1, 2], [2, 4]]) == 0,
           "determinant sign and singularity")

    rows = []
    for p, rank in product((2, 3, 5, 7), range(1, 7)):
        limits = [1]
        for _ in range(24):
            limits.append(limits[-1] * p)
        evidence = []
        above = 0
        for profile, depth in product(range(4), range(7)):
            exponents = list(range(profile, profile + rank * (profile + 1), profile + 1))
            h = tuple(clipping(e, depth) for e in exponents)
            for delta in range(9):
                if not allowed_cost(delta, rank):
                    continue
                score, costs = search_allocations(h, delta)
                top = [[limits[cost] if i == j else 0 for j, cost in enumerate(costs)] + [0]
                       for i in range(rank - 1)]
                frame = [row[::-1] for row in [*top, [1 if i % 2 == 0 else -1 for i in range(rank)]]]
                image = [[limits[e] * entry for entry in row] for e, row in zip(exponents, frame)]
                if rank > 1:
                    image[0] = [a - b for a, b in zip(image[0], image[-1])]
                observed = column_loss(frame, image, p, depth, h, delta)
                demand(score == observed == forecast(h, delta), "search attains theorem")
                evidence.append([profile, depth, delta, observed])
                above += delta > sum(h[-1] - level for level in h)
        within = len(evidence) - above
        demand(within > 0 and (above > 0) == (rank > 1), "both determinant regimes")
        rows.append([p, rank, len(evidence), within, above, hashlib.sha256(serialize(evidence)).hexdigest()])

    # Independently sample whole primitive frames, including both determinant signs.
    for p, entries in product((2, 3, 5, 7), product(range(4), repeat=4)):
        a, b, c, d = entries
        matrix = [[a, b], [c, d]]
        determinant = bareiss(matrix)
        if determinant and all(frame_column_ok(col, p) for col in zip(*matrix)):
            delta = valuation(determinant, p)
            image = [[a - p * p * c, b - p * p * d], [p * p * c, p * p * d]]
            loss = column_loss(matrix, image, p, 2, (0, 2), delta)
            demand(loss <= forecast((0, 2), delta), "arbitrary frames satisfy the bound")
    # Rank-three sampled frames: arbitrary small frames and exact maxima.
    for p in (2, 3, 5, 7):
        powers = [1]
        for _ in range(3):
            powers.append(powers[-1] * p)
        entries = [0, 1, powers[1], powers[2]]
        h = (0, 1, 2)
        depth = 2
        best = {}
        columns = [(a, b, 1) for a in entries for b in entries]
        for trial in product(columns, repeat=3):
            frame = [[trial[j][i] for j in range(3)] for i in range(3)]
            determinant = bareiss(frame)
            if determinant == 0:
                continue
            delta = valuation(abs(determinant), p)
            image = [[powers[level] * entry for entry in row] for level, row in zip(h, frame)]
            loss = column_loss(frame, image, p, depth, h, delta)
            best[delta] = max(best.get(delta, -1), loss)
        for delta in range(4):
            demand(best.get(delta) == forecast(h, delta), "rank-three maximum")
        for trial in product((0, 1), repeat=9):
            frame = [list(trial[0:3]), list(trial[3:6]), list(trial[6:9])]
            determinant = bareiss(frame)
            if determinant == 0 or not all(frame_column_ok(col, p) for col in zip(*frame)):
                continue
            delta = valuation(abs(determinant), p)
            image = [[powers[level] * entry for entry in row] for level, row in zip(h, frame)]
            column_loss(frame, image, p, depth, h, delta)
        # Primitivity contrast: M = I, depth 1, V = diag(p, 1) breaks the bound.
        contrast = [[p, 0], [0, 1]]
        demand(not frame_column_ok([p, 0], p), "contrast column is nonprimitive")
        contents = [min(1, valuation(gcd(*column), p)) for column in zip(*contrast)]
        demand(sum(contents) == 1 > forecast((0, 0), 1), "primitivity contrast")
    return rows


def evaluate():
    return {"smith": localization(), "zeckendorf": paths()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    parser.add_argument("--math-only", action="store_true")
    parser.add_argument("--trace-stage", action="store_true")
    options = parser.parse_args()
    try:
        root = open_root(options.root)
    except (OSError, UnsafePath) as problem:
        print(f"GUARD-REJECT {problem}", file=sys.stderr)
        return 12
    if options.trace_stage:
        print("STAGE math", flush=True)
    try:
        evidence = evaluate()
    except BadMath as problem:
        print(f"MATH-REJECT {problem}", file=sys.stderr)
        return 10
    if not options.math_only:
        if options.trace_stage:
            print("STAGE certificate", flush=True)
        try:
            read_certificate(root.joinpath("CERTIFICATES.json"), evidence)
        except BadCertificate as problem:
            print(f"CERT-REJECT {problem}", file=sys.stderr)
            return 11
    sys.stdout.buffer.write(serialize(evidence))
    return 0


if __name__ == "__main__":
    sys.exit(main())
