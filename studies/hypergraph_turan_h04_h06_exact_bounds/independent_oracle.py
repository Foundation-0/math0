"""Recalculate the bundle data by direct enumeration and integer recurrences."""

import argparse
import json
import os
import stat
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial
from pathlib import Path


class ArithmeticMismatch(Exception):
    pass


def confirm(test, label):
    if not test:
        raise ArithmeticMismatch(label)


def inspected_path(value):
    unresolved = Path(value)
    if not unresolved.is_absolute():
        unresolved = Path.cwd().joinpath(unresolved)
    prefix = unresolved.anchor
    for piece in unresolved.parts:
        prefix = os.path.join(prefix, piece)
        if stat.S_ISLNK(os.lstat(prefix).st_mode):
            raise ValueError("symlink component")
    return unresolved, unresolved.resolve(strict=True)


def verify_environment(base, unresolved_base):
    for var in ("TMPDIR", "TEMP", "TMP"):
        if var not in os.environ:
            continue
        literal, normalized = inspected_path(os.environ[var])
        forbidden = (literal.is_relative_to(unresolved_base), literal.is_relative_to(base),
                     normalized.is_relative_to(base))
        if any(forbidden):
            raise ValueError("temporary path inside root")
        if not normalized.is_dir():
            raise ValueError("temporary path must be a directory")


def reject_number(lexeme):
    raise ValueError("only integers are accepted in JSON")


def unique_object(items):
    obj = dict(items)
    if len(obj) != len(items):
        raise ValueError("duplicate JSON key")
    return obj


def normalized_data(value):
    if type(value) is tuple or type(value) is list:
        return [normalized_data(item) for item in value]
    return value


def same_data(actual, expected):
    expected = normalized_data(expected)
    if type(actual) is not type(expected):
        return False
    if type(expected) is list:
        return len(actual) == len(expected) and all(
            same_data(item, wanted) for item, wanted in zip(actual, expected)
        )
    return actual == expected


def find_certificate_error(path, records):
    try:
        decoded = json.loads(path.read_text(encoding="utf-8"), parse_float=reject_number,
                             parse_constant=reject_number, object_pairs_hook=unique_object)
    except ValueError:
        return "encoding"
    if type(decoded) is not dict or decoded.keys() != records.keys():
        return "fields"
    for field in records:
        if not same_data(decoded[field], records[field]):
            return field
    return None


def as_edges(codes):
    return [tuple(map(int, label)) for label in codes.split()]


PENTAGON = as_edges("012 123 234 034 014")
FORBIDDEN = as_edges("012 013 023")
SMALL_GRAPHS = (
    "012",
    "012 013",
    "012 013 024 134 234",
    "012 013 024 035 045 125 134 145 234 235",
)
FLAG_HOSTS = [(5, 0, 2), (5, 1, 3), (6, 2, 4), (6, 3, 3), (7, 3, 5), (7, 0, 3)]
EXPLICIT_HOSTS = [(5, 1, 3, None), (8, 2, 5, None), (9, 1, 3, 1),
                  (12, 4, 11, None), (18, 5, 14, None), (22, 4, 11, None),
                  (27, 1, 3, 3)]


def free_on_four(vertices, edges):
    sets = [frozenset(edge) for edge in edges]
    for four in combinations(vertices, 4):
        region = set(four)
        if sum(edge <= region for edge in sets) >= 3:
            return False
    return True


def upper_count(n):
    return n * comb(n, 2) // 9


def direct_incidence(vertices, edges):
    n, m = len(vertices), len(edges)
    table = {}
    for x, y in combinations(vertices, 2):
        table[x, y] = sum(tuple(sorted((x, y, z))) in edges
                          for z in vertices if z != x and z != y)
    totals = []
    for x, y, z in edges:
        totals.append(table[x, y] + table[x, z] + table[y, z])
        for w in vertices:
            if w in (x, y, z):
                continue
            candidates = ((x, y, w), (x, z, w), (y, z, w))
            hits = sum(tuple(sorted(candidate)) in edges for candidate in candidates)
            confirm(hits < 2, "unique extension")
    squares = sum(value ** 2 for value in table.values())
    confirm(sum(totals) == squares and max(totals, default=0) <= n, "edge double count")
    confirm(sum(table.values()) == 3 * m and squares <= n * m, "pair double count")
    all_pairs = sum((left - right) ** 2 for left in table.values() for right in table.values())
    confirm(2 * (squares * len(table) - (3 * m) ** 2) == all_pairs, "variance identity")
    confirm(9 * m ** 2 <= n * m * len(table) and m <= upper_count(n), "edge inequality")
    return [n, sorted(edges), squares, all_pairs // 2]


def four_vertex_data():
    triples = list(combinations(range(4), 3))
    patterns = []
    for size in range(5):
        for indices in combinations(range(4), size):
            graph = {triples[index] for index in indices}
            found_free = free_on_four(range(4), graph)
            confirm(found_free == (size <= 2), "four-vertex exhaustive check")
            if found_free:
                patterns.append(sum(2 ** index for index in indices))
                direct_incidence(range(4), graph)
    examples = []
    for n in range(3, 7):
        graph = set(as_edges(SMALL_GRAPHS[n - 3]))
        confirm(free_on_four(range(n), graph), "witness check")
        confirm(18 * len(graph) <= n ** 2 * (n - 1) < 18 * (len(graph) + 1),
                "witness sharpness")
        examples.append(direct_incidence(range(n), graph))
    bound_table = []
    for n in range(3, 65):
        quotient, remainder = divmod(n ** 2 * (n - 1), 18)
        confirm(upper_count(n) == quotient and remainder < 18, "floor calculation")
        bound_table.append([n, quotient])
    return sorted(patterns), examples, bound_table


def normalization_data():
    values = []
    for n, roots, flag in FLAG_HOSTS:
        a = flag - roots
        # Choose the two extension sets before labelling the remaining roots.
        reverse_count = comb(n, a) * comb(n - a, a)
        reverse_count *= comb(n - 2 * a, roots) * factorial(roots)
        falling = factorial(n) // factorial(n - roots)
        forward_count = falling * comb(n - roots, a) * comb(n - flag, a)
        confirm(forward_count == reverse_count, "flag sample space")
        values.append([n, roots, flag, reverse_count])
    universe = set(range(6))
    host = {frozenset(t) for t in as_edges(SMALL_GRAPHS[-1])}
    both = singles = neither = 0
    for triple in combinations(universe, 3):
        one = frozenset(triple)
        hits = int(one in host) + int(universe.difference(one) in host)
        both += hits == 2
        singles += hits == 1
        neither += hits == 0
    denom = both + singles + neither
    confirm(denom == 20 and singles % 2 == 0, "flag matrix")
    contribution = Fraction(both + neither - singles, denom)
    objective = Fraction(len(host), denom)
    residual = 1 - (objective + contribution)
    confirm(residual == Fraction(3, 2) and residual + contribution == 1 - objective,
            "flag residual")
    return values, [[[neither, singles // 2], [singles // 2, both]],
                    str(contribution), str(residual)]


def radical_product(first, second):
    result = [0, 0]
    for i, coefficient in enumerate(first):
        for j, other in enumerate(second):
            power = i + j
            result[power % 2] += coefficient * other * 3 ** (power // 2)
    return result


def polynomial_product(left, right):
    terms = [[Fraction(0), Fraction(0)] for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product = radical_product(a, b)
            terms[i + j][0] += product[0]
            terms[i + j][1] += product[1]
    return terms


def square_data():
    # Derive both sides of (alpha - L(y))(1 + y + y^2) = 2r(y - u)^2 with r^2 = 3,
    # alpha = 2r - 3, u = (r - 1)/2 and L(y)(1 + y + y^2) = 3y(1 - y).
    one = [Fraction(1), Fraction(0)]
    alpha = [Fraction(-3), Fraction(2)]
    u = [Fraction(-1, 2), Fraction(1, 2)]
    two_r = [Fraction(0), Fraction(2)]
    left = polynomial_product([alpha], [one, one, one])
    loss = [[Fraction(0), Fraction(0)], [Fraction(3), Fraction(0)],
            [Fraction(-3), Fraction(0)]]
    left = [[a - b for a, b in zip(coefficient, drop)]
            for coefficient, drop in zip(left, loss)]
    shift = [[-c for c in u], one]
    right = polynomial_product([two_r], polynomial_product(shift, shift))
    confirm(left == right, "radical coefficients")
    return [[str(c) for c in coefficient] for coefficient in right]


def colorings():
    checked = 0
    for b_mask in range(1, 31):
        cycle_counts = [sum((b_mask >> i) & 1 for i in triple) for triple in PENTAGON]
        confirm(sum(cycle_counts) == 3 * b_mask.bit_count(), "cyclic incidence")
        confirm(not all(count % 2 for count in cycle_counts), "mixed parity")
        checked += 1
    confirm(checked == 30, "coloring coverage")
    return checked


def cycle_masks():
    triples = list(combinations(range(5), 3))
    flags = {edge: 1 << index for index, edge in enumerate(triples)}
    masks = set()
    for order in permutations(range(5)):
        mask = sum(flags[tuple(sorted(order[i] for i in edge))] for edge in PENTAGON)
        masks.add(mask)
    confirm(len(masks) == 12, "permutation coverage")
    return masks


def has_pentagon(n, edges, masks):
    for subset in combinations(range(n), 5):
        induced = 0
        for index, triple in enumerate(combinations(subset, 3)):
            induced |= int(triple in edges) << index
        if any(induced & mask == mask for mask in masks):
            return True
    return False


def materialize(n, numerator, denominator, depth):
    # Record the first level at which each vertex lies in A.
    level = [0] * n
    parts = []
    end = n
    start = 0
    while end - start >= 3 and (depth is None or len(parts) < depth):
        size = end - start
        a = size - (size * numerator // denominator)
        level[start:start + a] = [len(parts)] * a
        start += a
        parts.append([a, end - start])
    level[start:] = [len(parts)] * (n - start)
    graph = set()
    for x, y, z in combinations(range(n), 3):
        if level[x] == level[y] < level[z]:
            graph.add((x, y, z))
    return parts, graph


def rounded_count(size, p, q, depth):
    if size < 3 or depth == 0:
        return 0
    tail = size * p // q
    return comb(size - tail, 2) * tail + rounded_count(tail, p, q, None if depth is None else depth - 1)


def examples_data():
    masks = cycle_masks()
    pentagon = set(PENTAGON)
    confirm(has_pentagon(5, pentagon, masks), "pentagon positive test")
    confirm(has_pentagon(5, pentagon | {(0, 1, 3)}, masks), "non-induced pentagon")
    for omitted in pentagon:
        confirm(not has_pentagon(5, pentagon - {omitted}, masks), "pentagon omission test")
    table = []
    for n, p, q, depth in EXPLICIT_HOSTS:
        partition, graph = materialize(n, p, q, depth)
        confirm(not has_pentagon(n, graph, masks), "explicit pentagon exclusion")
        m = sum(a * (a - 1) * b // 2 for a, b in partition)
        confirm(m == len(graph) == rounded_count(n, p, q, depth), "explicit recurrence")
        confirm(all(b == (a + b) * p // q for a, b in partition), "rounded parts")
        table.append([n, p, q, depth, partition, m, str(Fraction(m, comb(n, 3)))])
    return table


def stationary_mass(a, b):
    # Solve the linear equation term + tail * density = density.
    single_layer = Fraction(3 * (b - a) ** 2 * a, b ** 3)
    remaining_mass = 1 - Fraction(a ** 3, b ** 3)
    return Fraction(single_layer.numerator * remaining_mass.denominator,
                    single_layer.denominator * remaining_mass.numerator)


def continued_fraction():
    numerator, old_numerator = 1, 0
    denominator, old_denominator = 0, 1
    for index in range(25):
        digit = 1 if index == 0 or index % 2 else 2
        numerator, old_numerator = digit * numerator + old_numerator, numerator
        denominator, old_denominator = digit * denominator + old_denominator, denominator
        if index > 0 and index % 2 == 0:
            yield numerator, denominator


def recursive_count(n, numerator, denominator, steps):
    if steps == 0:
        return 0, []
    tail, remainder = divmod(n * numerator, denominator)
    confirm(remainder == 0, "exact split")
    a = n - tail
    inside, deeper = recursive_count(tail, numerator, denominator, steps - 1)
    return inside + a * (a - 1) * tail // 2, [[a, tail], *deeper]


def sequence_data():
    records = []
    old_ideal = old_count = Fraction(0)
    for order, (p, q) in enumerate(continued_fraction(), 1):
        confirm(3 * q ** 2 - p ** 2 == 2, "Pell residual")
        num, den = p - q, 2 * q
        confirm(0 < num < den and (den + 2 * num) ** 2 < 3 * den ** 2, "recursive weight side")
        ideal = stationary_mass(num, den)
        confirm(ideal * (den ** 3 - num ** 3) == 3 * num * (den - num) ** 2,
                "stationary equation")
        confirm(old_ideal < ideal and (ideal + 3) ** 2 < 12, "ideal ordering")
        budget = min(Fraction(1, 10 ** order), (ideal - old_ideal) * Fraction(1, 2))
        depth = 1
        a, b = num ** 3, den ** 3
        while 2 * budget.denominator * a >= budget.numerator * b:
            depth += 1
            a *= num ** 3
            b *= den ** 3
        weight = Fraction(num, den)
        grid = weight.denominator ** depth
        vertices = grid
        while True:
            count, parts = recursive_count(vertices, weight.numerator, weight.denominator, depth)
            lower = Fraction(6 * count, vertices ** 3)
            if ideal - lower < budget:
                break
            vertices += grid
            confirm(vertices <= 3 * budget.denominator // budget.numerator + grid,
                    "integer error bound")
        confirm(old_count < lower < ideal and ideal - lower < budget, "integer limit")
        confirm(lower <= Fraction(count, comb(vertices, 3)), "finite denominator")
        if order == 1:
            confirm((vertices, weight.numerator, weight.denominator, depth) in EXPLICIT_HOSTS,
                    "enumerated convergent")
        old_ideal, old_count = ideal, lower
        records.append([p, q, str(Fraction(num, den)), str(ideal), depth, vertices,
                        parts, count, str(lower)])
    confirm(len(records) == 12, "convergent coverage")
    floor_value = Fraction(580127, 1250000)
    width = Fraction(1, 10 ** 12)
    confirm(floor_value < old_count and 0 < old_count + 3 and (old_count + 3) ** 2 < 12
            < (old_count + width + 3) ** 2, "final rational interval")
    return records, [str(floor_value), str(width)]


def recompute():
    patterns, witnesses, bounds = four_vertex_data()
    counts, product_check = normalization_data()
    # Rational flag bound recorded in the certificate, lying just above 1/3.
    prior_flag_bound = Fraction(1666666677, 5000000000)
    delta = Fraction(3 * prior_flag_bound.numerator - prior_flag_bound.denominator,
                     3 * prior_flag_bound.denominator)
    confirm(delta == Fraction(31, 15000000000) and prior_flag_bound > Fraction(1, 3),
            "strict flag gap")
    # The tenth lower convergent weight y_10 = 151316/413403.
    reference = stationary_mass(151316, 413403)
    confirm(reference * 256353060613 == 118973869476 and (reference + 3) ** 2 < 12,
            "tenth convergent weight")
    sequence, comparison = sequence_data()
    return {
        "schema": 1,
        "forbidden": [FORBIDDEN, PENTAGON],
        "local_patterns": patterns,
        "witnesses": witnesses,
        "edge_bound": bounds,
        "flag_gap": [str(prior_flag_bound), str(delta)],
        "flag_samples": [counts, product_check],
        "square_coefficients": square_data(),
        "mixed_assignments": colorings(),
        "recursive_examples": examples_data(),
        "convergents": sequence,
        "target": comparison,
        "reference_weight": ["151316/413403", str(reference)],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--pure-math", action="store_true")
    modes.add_argument("--certificate", type=Path)
    args = parser.parse_args()
    try:
        entry, _ = inspected_path(__file__)
        unresolved, root = inspected_path(args.root or entry.parent)
        if not root.is_dir():
            raise ValueError("root must be a directory")
        verify_environment(root, unresolved)
        if not args.pure_math:
            _, path = inspected_path(args.certificate or root.joinpath("CERTIFICATES.json"))
            if not path.is_file():
                raise ValueError("certificate must be a regular file")
    except (OSError, ValueError) as error:
        message = error if type(error) is ValueError else "path"
        print("GUARD-REJECT", type(error).__name__, message)
        return 4
    try:
        records = recompute()
    except ArithmeticMismatch as error:
        print("MATH-REJECT", error)
        return 2
    if args.pure_math:
        print("MATH-PASS oracle")
    else:
        problem = find_certificate_error(path, records)
        if problem is not None:
            print("CERTIFICATE-REJECT", problem)
            return 3
        print("CERTIFICATE-PASS oracle")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
