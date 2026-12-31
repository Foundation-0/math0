"""Independent exact verifier using dual equations and dense row reduction."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from math import factorial
import os
from pathlib import Path
import stat
import sys


ARTIFACTS = ("CERTIFICATES.json", "SHA256SUMS.txt", "BUNDLE_RECEIPT.json",
             "README.md", "MANUSCRIPT.md", "independent_oracle.py",
             "verify_matroid_splitting.py", "mutate_matroid_splitting.py", "verify_bundle.py")


class UnsafeLocation(Exception):
    pass


class InconsistentMath(Exception):
    pass


class BadCertificate(Exception):
    pass


def location(candidate, kind="file", may_be_absent=False):
    spelling = os.fspath(candidate)
    if not os.path.isabs(spelling):
        spelling = os.getcwd() + os.sep + spelling
    tokens = list(filter(None, spelling.split(os.sep)))
    try:
        current = os.sep
        current_mode = os.lstat(current).st_mode
        for offset, name in enumerate(tokens, 1):
            current = os.path.join(current, name)
            try:
                current_mode = os.lstat(current).st_mode
            except FileNotFoundError:
                if may_be_absent and offset == len(tokens):
                    return None
                raise
            if stat.S_ISLNK(current_mode):
                raise UnsafeLocation("symlink component")
            if offset != len(tokens) and not stat.S_ISDIR(current_mode):
                raise UnsafeLocation("path component is not a directory")
        expected_type = stat.S_IFDIR if kind == "directory" else stat.S_IFREG
        if stat.S_IFMT(current_mode) != expected_type:
            raise UnsafeLocation("path has the wrong type")
        return Path(spelling).resolve(strict=True)
    except OSError as error:
        raise UnsafeLocation("unable to inspect path") from error


def check_root(spelling):
    source = location(__file__)
    selected = source.parent if spelling is None else spelling
    root = location(selected, "directory")
    root_lexical = Path(os.path.normpath(os.path.join(os.getcwd(), selected)))
    for variable in ("TMP", "TEMP", "TMPDIR"):
        temp = os.environ.get(variable)
        if temp:
            lexical = Path(os.path.normpath(os.path.join(os.getcwd(), temp)))
            inspected = location(temp, "directory")
            if (root_lexical in (lexical, *lexical.parents)
                    or root in (lexical, *lexical.parents, inspected, *inspected.parents)):
                raise UnsafeLocation("temporary directory inside root")
    for filename in ARTIFACTS:
        location(root.joinpath(filename), may_be_absent=True)
    return root


def check(property_holds, explanation):
    if not property_holds:
        raise InconsistentMath(explanation)


def reduce_rows(matrix, columns):
    """Return a dense RREF and its pivot column indices over the binary field."""
    rows = [row[:] for row in matrix]
    pivots = []
    for column in range(columns):
        start = len(pivots)
        candidate = next((i for i in range(start, len(rows)) if rows[i][column]), None)
        if candidate is None:
            continue
        rows[start], rows[candidate] = rows[candidate], rows[start]
        for i, row in enumerate(rows):
            if i != start and row[column]:
                rows[i] = [(a + b) % 2 for a, b in zip(row, rows[start])]
        pivots.append(column)
        if len(pivots) == len(rows):
            break
    return rows[:len(pivots)], pivots


@cache
def coordinates(rank, ground):
    return tuple(tuple((point >> place) % 2 for point in ground) for place in range(rank))


@cache
def dimension(rank, ground):
    _, pivots = reduce_rows([list(row) for row in coordinates(rank, ground)], len(ground))
    return len(pivots)


def kernel(rows, width):
    reduced, pivots = reduce_rows(rows, width)
    basis = []
    for free in sorted(set(range(width)) - set(pivots)):
        word = [0] * width
        word[free] = 1
        for equation, pivot in zip(reduced, pivots):
            word[pivot] = equation[free]
        basis.append(word)
    return basis


def dual_flat_search(rank, ground):
    whole = (1 << len(ground)) - 1
    zero_sets = []
    for functional in range(1, 1 << rank):
        zero_sets.append(sum(1 << i for i, point in enumerate(ground)
                             if (functional & point).bit_count() % 2 == 0))
    flats = {whole}
    for zero_set in zero_sets:
        flats |= {flat & zero_set for flat in flats}
    independent = []
    for flat in flats:
        if flat.bit_count() > rank:
            continue
        support = tuple(point for i, point in enumerate(ground) if flat & (1 << i))
        if dimension(rank, support) == len(support):
            independent.append(support)
    largest = max(map(len, independent))
    return min(flat for flat in independent if len(flat) == largest), len(flats)


def circuit_supports(rank, ground, weight_limit):
    """Find minimal supports among the zero words of the parity-check matrix."""
    zero_words = set()
    weights = [[] for _ in range(rank + 2)]
    checks = tuple(sum(bit << i for i, bit in enumerate(row)) for row in coordinates(rank, ground))
    for size in range(3, min(weight_limit, rank + 1) + 1):
        for indices in combinations(range(len(ground)), size):
            support = sum(1 << index for index in indices)
            if any((equation & support).bit_count() % 2 for equation in checks):
                continue
            subword = (support - 1) & support
            while subword and subword not in zero_words:
                subword = (subword - 1) & support
            if not subword:
                weights[size].append(indices)
            zero_words.add(support)
    return weights


def levels_from_words(weights, width, rank):
    rows = []
    deficits = []
    for k in range(1, rank + 1):
        for indices in weights[k + 1]:
            row = [0] * width
            for index in indices:
                row[index] = 1
            rows.append(row)
        rows, pivots = reduce_rows(rows, width)
        deficits.append(width - len(pivots))
    return deficits


def score(deficits, cutoff):
    return sum(cutoff - value for value in deficits[:max(0, len(deficits) - 1)]
               if value < cutoff)


def column_sum(rank, support):
    return sum((sum(row) % 2) << index for index, row in enumerate(coordinates(rank, support)))


@cache
def annihilator(rank, subset):
    return tuple(functional for functional in range(1 << rank)
                 if all((functional & point).bit_count() % 2 == 0 for point in subset))


@cache
def span_from_forms(rank, forms):
    return frozenset(p for p in range(1, 1 << rank)
                     if all((p & form).bit_count() % 2 == 0 for form in forms))


@cache
def chord_expansions(rank, subset):
    return {column_sum(rank, terms): frozenset(terms)
            for size in range(len(subset) + 1) for terms in combinations(subset, size)}


def verify_splits(rank, word, ground):
    circuit = frozenset(word)
    ground = frozenset(ground)
    check(column_sum(rank, word) == 0 and dimension(rank, word) + 1 == len(word),
          "circuit is a minimal zero word")
    comparisons = 0
    for retained in combinations(word, len(word) - 2):
        forms = annihilator(rank, retained)
        check(len(forms) * (1 << len(retained)) == 1 << rank, "retained columns are independent")
        span = ground & span_from_forms(rank, forms)
        check(span & circuit == set(retained), "the two deletions separate from the span")
        outside = span - circuit
        check(bool(outside), "closure contains an external point")
        chord = min(outside)
        terms = chord_expansions(rank, retained)
        check(chord in terms and 1 < len(terms[chord]) < len(word) - 1,
              "external point has a nontrivial expansion")
        pieces = ((terms[chord] | {chord}), ((circuit - terms[chord]) | {chord}))
        check((pieces[0] | pieces[1]) - (pieces[0] & pieces[1]) == circuit
              and pieces[0] & pieces[1] == {chord}, "only the chord cancels")
        for piece in pieces:
            support = tuple(sorted(piece))
            check(len(support) < len(word) and column_sum(rank, support) == 0,
                  "both pieces are shorter zero words")
            check(dimension(rank, support) == len(support) - 1, "shorter words are minimal")
        comparisons += 1
    return comparisons


def geometric_orbits(rank, ground, family):
    counts = [0] * (rank + 2)
    examples = []
    # Choose an ordered independent prefix. Its closure size depends on its rank.
    for weight in range(3, rank + 2):
        if family == "affine" and weight % 2:
            continue
        orderings = 1
        prefix = []
        for length in range(weight - 1):
            forms = annihilator(rank, tuple(prefix))
            extensions = [p for p in ground if any((p & form).bit_count() % 2 for form in forms)]
            check(bool(extensions), "geometric independence extensions")
            orderings *= len(extensions)
            prefix.append(max(extensions))
        count, remainder = divmod(orderings, factorial(weight))
        check(remainder == 0, "integral count of geometric circuits")
        last = column_sum(rank, tuple(prefix))
        word = tuple(sorted(prefix + [last]))
        check(last in ground and len(set(word)) == weight
              and dimension(rank, word) == weight - 1 and column_sum(rank, word) == 0,
              "geometric orbit has a circuit representative")
        counts[weight] = count
        examples.append(word)
    return counts, examples


def measure(rank, ground, family=None):
    ground = tuple(sorted(ground))
    width = len(ground)
    check(len(set(ground)) == width and all(point in range(1, 1 << rank) for point in ground),
          "points represent a simple matroid")
    matrix = [list(row) for row in coordinates(rank, ground)]
    check(dimension(rank, ground) == rank, "representation spans its ambient space")
    nullspace = kernel(matrix, width)
    check(len(nullspace) == width - rank and all(
        sum(a * b for a, b in zip(row, word)) % 2 == 0 for row in matrix for word in nullspace
    ), "explicit kernel basis")
    flat, flat_count = dual_flat_search(rank, ground)
    s = len(flat)
    maximum = 3 if family == "projective" else 4 if family == "affine" else rank + 1
    weights = circuit_supports(rank, ground, maximum)
    if family:
        domain = range(1, 1 << rank) if family == "projective" else range(1 << (rank - 1), 1 << rank)
        check(ground == tuple(domain), "complete geometric family")
        counts, candidates = geometric_orbits(rank, ground, family)
        check(all(len(weights[i]) == counts[i] for i in range(3, min(rank + 1, maximum) + 1)),
              "small geometric circuit counts")
    else:
        counts = list(map(len, weights))
        candidates = [tuple(ground[i] for i in word) for layer in weights for word in layer]
    split_counts = [verify_splits(rank, word, ground) for word in candidates if len(word) > s + 2]
    deficits = levels_from_words(weights, width, rank)
    check(not deficits or deficits[-1] == width - len(nullspace), "all circuits span the kernel")
    for index, deficit in enumerate(deficits, 1):
        check(rank <= deficit <= (deficits[index - 2] if index > 1 else width),
              "each span is nested in the kernel")
        if index > s:
            check(deficit == rank, "generation at size s plus two")
    phi = score(deficits, rank + rank)
    target = rank * (rank - s - 1)
    check(phi >= target, "twice-rank inequality")
    for cutoff in (rank + rank, rank, width, 0, width - rank, width + rank):
        check(score(deficits, cutoff) >= max(rank - s - 1, 0) * max(cutoff - rank, 0),
              "general threshold inequality")
    return {"rank": rank, "size": width, "points": list(ground), "s": s,
            "maximum_flat": list(flat), "flats": flat_count, "b": deficits, "phi": phi,
            "rhs": target, "phi_nullity": score(deficits, width - rank), "circuits": counts[3:],
            "long_circuits": sum(counts[s + 3:]), "split_representatives": len(split_counts),
            "two_deletions": sum(split_counts)}


def orbit_partition(rank):
    limit = (1 << rank) - 1
    universe = range(1, limit + 1)
    moves = [{p: 1 << ((p ^ ((((p >> a) & 1) << b))) - 1) for p in universe}
             for a in range(rank) for b in (a - 1, a + 1) if 0 <= b < rank]
    seen = set()
    for first in range(1 << limit):
        if first in seen:
            continue
        seen.add(first)
        todo = [first]
        orbit_size = 0
        while todo:
            field = todo.pop()
            orbit_size += 1
            members = [p for p in universe if field & (1 << (p - 1))]
            for move in moves:
                image = sum(move[p] for p in members)
                if image not in seen:
                    todo.append(image)
                    seen.add(image)
        yield tuple(p for p in universe if first & (1 << (p - 1))), orbit_size


def enumeration(rank):
    representatives = [(ground, total) for ground, total in orbit_partition(rank)
                       if dimension(rank, ground) == rank]
    if rank == 4:
        inputs = representatives
    else:
        ambient = range(1, 1 << rank)
        inputs = [(ground, 1) for bits in range(1 << len(ambient))
                  if dimension(rank, ground := tuple(p for p in ambient if bits >> (p - 1) & 1)) == rank]
    histogram = Counter()
    all_circuits = 0
    direct_deletions = 0
    for ground, total in inputs:
        result = measure(rank, ground)
        histogram[len(ground), result["s"], result["phi"]] += total
        all_circuits += total * result["long_circuits"]
        direct_deletions += result["two_deletions"]
    return {"rank": rank, "orbits": len(representatives), "configurations": sum(histogram.values()),
            "direct": len(inputs), "long_circuits": all_circuits, "two_deletions": direct_deletions,
            "histogram": [list(key) + [histogram[key]] for key in sorted(histogram)]}


def selected_points(start, end, count, seed):
    priorities = {}
    for p in range(start, end):
        seed = (seed * 1664525 + 1013904223) & 4294967295
        priorities[p] = seed
    return sorted(priorities, key=lambda point: priorities[point])[:count]


def witness_inputs():
    inputs = {"empty": (0, [], None), "single-point": (1, [1], None),
              "Fano": (3, list(range(1, 8)), "projective"),
              "dual-Fano": (4, [1, 2, 4, 8, 11, 13, 14], None)}
    for rank in range(4, 7):
        end = 1 << rank
        half = end // 2
        units = [1 << i for i in range(rank)]
        edges = [sum(units[i] for i in edge if i < rank)
                 for edge in combinations(range(rank + 1), 2)]
        for name, points, family in (
            (f"basis-{rank}", units, None),
            (f"single-circuit-{rank}", units + [end - 1], None),
            (f"triangle-with-coloops-{rank}", units + [3], None),
            (f"projective-{rank}", range(1, end), "projective"),
            (f"affine-Reed-Muller-{rank}", range(half, end), "affine"),
            (f"complete-graph-{rank + 1}", edges, None),
            (f"punctured-Reed-Muller-{rank}", selected_points(half, end, min(half - 1, rank * 3 + 1), 941 + rank), None),
            (f"seeded-balanced-{rank}", selected_points(1, end, rank * 3, 173 + rank), None),
            (f"seeded-dense-{rank}", selected_points(1, end, rank * 3 + 2, 521 + rank), None),
        ):
            inputs[name] = (rank, points, family)
    return {label: measure(*data) for label, data in inputs.items()}


def pattern_trials():
    tested = 0
    for length in range(4, 65):
        for split_at in range(2, length - 1):
            # The first part contains unit columns. The last column is all ones.
            left = set(range(split_at)) | {length}
            right = set(range(split_at, length + 1))
            check(left.symmetric_difference(right) == set(range(length)),
                  "symbolic chord cancels in the sum")
            check(len(left) < length and len(right) < length, "proper symbolic pieces")
            for coordinate in range(length - 1):
                left_entry = int(coordinate in left) + int(coordinate < split_at)
                right_entry = int(coordinate in right) + 1 + int(coordinate < split_at)
                check(left_entry % 2 == right_entry % 2 == 0, "chord pieces in explicit kernel")
            tested += 1
    return tested


def inverse_mod_q(value, q):
    """Modular inverse over F_q by direct search, in exact integers."""
    check(any(value * candidate % q == 1 for candidate in range(1, q)), "invertible residue")
    return next(candidate for candidate in range(1, q) if value * candidate % q == 1)


def reduce_rows_mod_q(matrix, columns, q):
    """Dense reduced row echelon form over F_q with exact integer arithmetic."""
    rows = [row[:] for row in matrix]
    pivots = []
    for column in range(columns):
        start = len(pivots)
        candidate = next((i for i in range(start, len(rows)) if rows[i][column] % q), None)
        if candidate is None:
            continue
        rows[start], rows[candidate] = rows[candidate], rows[start]
        scale = inverse_mod_q(rows[start][column], q)
        rows[start] = [(value * scale) % q for value in rows[start]]
        for i, row in enumerate(rows):
            if i != start and row[column] % q:
                factor = row[column] % q
                rows[i] = [(a - factor * b) % q for a, b in zip(row, rows[start])]
        pivots.append(column)
        if len(pivots) == len(rows):
            break
    return rows[:len(pivots)], pivots


def rank_mod_q(vectors, q):
    """Rank of a vector list over F_q."""
    width = len(vectors[0]) if vectors else 0
    _, pivots = reduce_rows_mod_q([list(vector) for vector in vectors], width, q)
    return len(pivots)


def kernel_mod_q(columns, q):
    """Every dependency vector over F_q from an explicit reduced basis."""
    height = len(columns[0])
    width = len(columns)
    matrix = [[column[row] for column in columns] for row in range(height)]
    reduced, pivots = reduce_rows_mod_q(matrix, width, q)
    basis = []
    for column in range(width):
        if column in pivots:
            continue
        word = [0] * width
        word[column] = 1
        for equation, pivot in zip(reduced, pivots):
            word[pivot] = (-equation[column]) % q
        basis.append(word)
    words = []
    for coefficients in product(range(q), repeat=len(basis)):
        word = [0] * width
        for coefficient, row in zip(coefficients, basis):
            if coefficient:
                word = [(a + coefficient * b) % q for a, b in zip(word, row)]
        words.append(word)
    return words


def independent_flat_size(columns, q):
    """Largest independent flat over F_q, by intersecting hyperplanes."""
    height = len(columns[0])
    rank = rank_mod_q(columns, q)
    ground = set(columns)
    functionals = [f for f in product(range(q), repeat=height) if any(f)]
    best = 0
    for size in range(1, rank + 1):
        for subset in combinations(columns, size):
            if rank_mod_q(subset, q) != size:
                continue
            annihilator = [f for f in functionals
                           if all(sum(a * b for a, b in zip(f, vector)) % q == 0
                                  for vector in subset)]
            closure = {point for point in ground
                       if all(sum(a * b for a, b in zip(f, point)) % q == 0
                              for f in annihilator)}
            if closure == set(subset):
                best = size
    return best


def split_step_failure(q):
    """Show the binary circuit recombination fail over F_q, in exact integers."""
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    circuit = [e1, e2, e3, (1, 1, 1)]
    retained = [e1, e2]
    chord = (1, 2, 0)
    recombined = [e3, (1, 1, 1), chord]
    circuit_rank = rank_mod_q(circuit, q)
    check(circuit_rank == 3, "contrast circuit is dependent")
    for indices in combinations(range(4), 3):
        check(rank_mod_q([circuit[i] for i in indices], q) == 3,
              "contrast circuit is minimal")
    check(rank_mod_q(retained, q) == 2, "contrast retained set is independent")
    check(rank_mod_q(retained + [chord], q) == 2, "contrast chord lies in the retained span")
    check(chord not in circuit, "contrast chord is external")
    binary_sums = {tuple((p * a + r * b) % q for a, b in zip(e1, e2))
                   for p in (0, 1) for r in (0, 1)}
    check(chord not in binary_sums, "contrast chord needs a nonbinary coefficient")
    check(rank_mod_q([e3, (1, 1, 1), (1, 1, 0)], 2) == 2,
          "binary chord recombines over F2")
    recombined_rank = rank_mod_q(recombined, q)
    check(recombined_rank == len(recombined), "contrast recombination stays independent")
    return {"circuit": [list(vector) for vector in circuit], "circuit_rank": circuit_rank,
            "retained": [list(vector) for vector in retained], "chord": list(chord),
            "recombined": [list(vector) for vector in recombined],
            "recombined_rank": recombined_rank}


def field_example(q, columns):
    """Compute the rank-two uniform contrast directly over F_q."""
    columns = [tuple(column) for column in columns]
    width = len(columns)
    for first, second in combinations(columns, 2):
        check(not any(tuple(multiplier * v % q for v in first) == second
                      for multiplier in range(q)), "nonparallel finite-field columns")
    rank = rank_mod_q(columns, q)
    check(rank == len(columns[0]), "finite-field columns span their ambient space")
    largest = independent_flat_size(columns, q)
    dependencies = kernel_mod_q(columns, q)
    deficits = []
    for k in range(1, rank + 1):
        generators = [word for word in dependencies
                      if sum(1 for value in word if value % q) <= k + 1]
        deficits.append(width - rank_mod_q(generators, q))
    check(all(value >= rank for value in deficits), "finite-field deficit bound")
    a, b = columns[:2]
    triples = []
    for last in columns[2:]:
        valid = [(x, y, 1) for x in range(1, q) for y in range(1, q)
                 if all((x * i + y * j + k) % q == 0 for i, j, k in zip(a, b, last))]
        check(len(valid) == 1, "normalized finite-field triple")
        u, v, _ = valid[0]
        check(all((u * p + v * r + s) % q == 0 for p, r, s in zip(a, b, last)),
              "finite-field triple satisfies the column relation")
        triples.append([u, v, 1])
    return {"field": q, "columns": [list(column) for column in columns], "s": largest,
            "b": deficits, "phi": score(deficits, rank + rank),
            "rhs": rank * (rank - largest - 1), "triples": triples,
            "split_step": split_step_failure(q)}


def nonbinary_examples():
    return {"uniform-2-4": field_example(3, [(1, j) for j in range(3)] + [(0, 1)]),
            "uniform-2-6": field_example(7, [(1, j) for j in range(6)])}


def probes():
    reduced, pivots = reduce_rows([[1, 1, 0], [1, 0, 1], [0, 1, 1]], 3)
    check(reduced == [[1, 0, 1], [0, 1, 1]] and pivots == [0, 1], "dense matrix RREF")
    check(kernel([[1, 0, 1], [0, 1, 1]], 3) == [[1, 1, 1]], "explicit triangle kernel")
    tests = [
        (2, (1, 2, 3), None, [1, 5, [3, 2], 1, [1], 0]),
        (3, (1, 2, 4, 7), None, [2, 12, [4, 4, 3], 4, [0, 1], 0]),
        (3, (1, 2, 3, 4, 7), None, [2, 13, [5, 3, 3], 4, [2, 1], 0]),
        (3, range(1, 8), "projective", [1, 16, [7, 3, 3], 3, [7, 7], 6]),
        (4, range(8, 16), "affine", [2, 52, [8, 8, 4, 4], 4, [0, 14, 0], 0]),
    ]
    for rank, ground, family, expected in tests:
        calculated = measure(rank, ground, family)
        check([calculated[key] for key in ("s", "flats", "b", "phi", "circuits", "two_deletions")]
              == expected, f"explicit rank-{rank} probe")
    projective = measure(3, range(1, 8))
    check(projective["two_deletions"] == 42, "seven circuits with six deletions each")
    check(projective["maximum_flat"] == [1] and projective["phi_nullity"] == 1,
          "least maximum flat and score at the Fano nullity")
    union = circuit_supports(5, (1, 2, 3, 4, 8, 12, 16), 6)
    check(sum(map(len, union)) == 2, "a six-letter union of triangles is reducible")
    check(sorted(total for ground, total in orbit_partition(2) if dimension(2, ground) == 2)
          == [1, 3], "rank-two coordinate orbits")
    check(score([9, 3, 3], 6) == 3, "exact truncated score")
    example = nonbinary_examples()
    check(example["uniform-2-4"]["s"] == 1 and example["uniform-2-4"]["b"] == [4, 2],
          "ternary uniform contrast computed directly")
    check(example["uniform-2-6"]["s"] == 1 and example["uniform-2-6"]["b"] == [6, 2],
          "septic uniform contrast computed directly")
    check(example["uniform-2-6"]["phi"] == 0, "six-point field contrast")
    for name in sorted(example):
        step = example[name]["split_step"]
        check(step["recombined_rank"] == len(step["recombined"]),
              "binary split step fails over the contrast field")
    check(pattern_trials() == 1891, "range of prescribed chord cases")


def compute():
    probes()
    balanced = Counter()
    splits = Counter()
    for ground in combinations(range(1, 16), 12):
        result = measure(4, ground)
        balanced[result["s"], *result["b"], result["phi"]] += 1
        for label in ("long_circuits", "two_deletions"):
            splits[label] += result[label]
    return {"schema": 1, "balanced_four": [list(key) + [balanced[key]] for key in sorted(balanced)],
            "exhaustive": [enumeration(rank) for rank in range(2, 5)],
            "balanced_splits": dict(splits), "chord_patterns": pattern_trials(), "nonbinary": nonbinary_examples(),
            "witnesses": witness_inputs()}


def inexact_token(text):
    raise BadCertificate("noninteger JSON number")


def mismatch(candidate, reference, prefix=""):
    if type(candidate) is not type(reference):
        return prefix or "certificate fields"
    if isinstance(reference, dict):
        if set(candidate) != set(reference):
            return (prefix + " fields").strip() if prefix else "certificate fields"
        for key in sorted(reference):
            result = mismatch(candidate[key], reference[key], f"{prefix}.{key}" if prefix else key)
            if result:
                return result
    elif isinstance(reference, list):
        if len(candidate) != len(reference) or any(mismatch(a, b, "entry") for a, b in zip(candidate, reference)):
            return prefix
    elif candidate != reference:
        return prefix
    return ""


def encode(report):
    return (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("ascii")


def read_certificate(path):
    data = path.read_bytes()
    try:
        return data, json.loads(data, parse_constant=inexact_token, parse_float=inexact_token)
    except (json.JSONDecodeError, UnicodeError) as error:
        raise BadCertificate("invalid JSON encoding or syntax") from error


def compare_certificate(data, candidate, report):
    difference = mismatch(candidate, report)
    if difference:
        raise BadCertificate(difference)
    if data != encode(report):
        raise BadCertificate("noncanonical certificate bytes")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root")
    choice = cli.add_mutually_exclusive_group()
    choice.add_argument("--pure-math", action="store_true")
    choice.add_argument("--certificate", action="append")
    cli.add_argument("--probes", action="store_true")
    arguments = cli.parse_args()
    if arguments.probes and not arguments.pure_math:
        cli.error("--probes requires --pure-math")
    try:
        root = check_root(arguments.root)
        if arguments.probes:
            probes()
            print("MATH_OK")
            return 0
        paths = []
        if not arguments.pure_math:
            paths = [location(path) for path in (arguments.certificate or [root.joinpath("CERTIFICATES.json")])]
        documents = []
        for path in paths:
            try:
                documents.append(read_certificate(path))
            except BadCertificate as problem:
                documents.append(problem)
        computed = compute()
        if arguments.pure_math:
            sys.stdout.buffer.write(encode(computed))
            return 0
        rejected = 0
        for document in documents:
            try:
                if isinstance(document, BadCertificate):
                    raise document
                compare_certificate(*document, computed)
            except BadCertificate as problem:
                print(f"CERTIFICATE_REJECT: {problem}")
                rejected += 1
            else:
                print("ACCEPT")
        return 21 if rejected else 0
    except UnsafeLocation as problem:
        print(f"GUARD_REJECT: {problem}")
        return 22
    except InconsistentMath as problem:
        print(f"MATH_REJECT: {problem}")
        return 20


if __name__ == "__main__":
    sys.exit(main())
