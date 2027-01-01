"""Exact bit-mask verifier for binary matroid circuit splitting."""

import argparse
from collections import Counter, deque
from functools import cache
from itertools import combinations, product
import json
import os
from pathlib import Path
import stat
import sys


PUBLIC = ("README.md", "MANUSCRIPT.md", "verify_matroid_splitting.py",
          "independent_oracle.py", "mutate_matroid_splitting.py", "verify_bundle.py",
          "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt")


class PathError(Exception):
    pass


class MathError(Exception):
    pass


class CertificateError(Exception):
    pass


def checked_path(raw, directory=False, missing=False):
    absolute = os.fspath(raw)
    if not os.path.isabs(absolute):
        absolute = os.path.join(os.getcwd(), absolute)
    cursor = os.sep
    parts = [part for part in absolute.split(os.sep) if part]
    try:
        mode = os.lstat(cursor).st_mode
        for index, part in enumerate(parts):
            cursor = os.path.join(cursor, part)
            try:
                mode = os.lstat(cursor).st_mode
            except FileNotFoundError:
                if missing and index == len(parts) - 1:
                    return None
                raise
            if stat.S_ISLNK(mode):
                raise PathError("symlink component")
            if index < len(parts) - 1 and not stat.S_ISDIR(mode):
                raise PathError("non-directory ancestor")
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise PathError("unexpected path type")
        return Path(absolute).resolve(strict=True)
    except OSError as error:
        raise PathError("path unavailable") from error


def check_location(raw):
    program = checked_path(__file__)
    raw = raw if raw is not None else program.parent
    root = checked_path(raw, directory=True)
    lexical = Path(os.path.abspath(raw))
    for name in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(name)
        if value:
            target = checked_path(value, directory=True)
            if (Path(os.path.abspath(value)).is_relative_to(lexical)
                    or Path(os.path.abspath(value)).is_relative_to(root)
                    or target.is_relative_to(root)):
                raise PathError("temporary directory inside root")
    for name in PUBLIC:
        checked_path(root.joinpath(name), missing=True)
    return root


def demand(condition, message):
    if not condition:
        raise MathError(message)


def parity_sum(values):
    total = 0
    for value in values:
        total ^= value
    return total


def extend_basis(basis, vector):
    while vector:
        pivot = vector.bit_length()
        if pivot not in basis:
            basis[pivot] = vector
            return True
        vector ^= basis[pivot]
    return False


def binary_rank(vectors):
    basis = {}
    for vector in vectors:
        extend_basis(basis, vector)
    return len(basis)


def flat_data(points):
    ground = frozenset(points)
    spans = {frozenset({0})}
    pending = list(spans)
    independent = []
    while pending:
        space = pending.pop()
        flat = tuple(sorted(ground & space))
        if len(space) == 1 << len(flat):
            independent.append(flat)
        for point in ground - space:
            enlarged = space | {point ^ value for value in space}
            if enlarged not in spans:
                spans.add(enlarged)
                pending.append(enlarged)
    maximum = min(independent, key=lambda flat: (-len(flat), flat))
    return maximum, len(spans)


def masks_of_circuits(points, rank, last_size):
    """Use the sum of the first l-1 columns to locate the last column."""
    lookup = {point: index for index, point in enumerate(points)}
    circuits = set()
    for size in range(3, min(rank + 1, last_size) + 1):
        new = []
        for prefix in combinations(range(len(points)), size - 1):
            last = lookup.get(parity_sum(points[index] for index in prefix), -1)
            if last <= prefix[-1]:
                continue
            mask = (1 << last) | sum(1 << index for index in prefix)
            if all(mask & smaller != smaller for smaller in circuits):
                new.append(mask)
        circuits.update(new)
    return circuits


def weight_counts(points, rank, geometry):
    """Count the single projective or affine orbit at each circuit size."""
    counts = [0] * (rank + 2)
    ordered = 1
    for independent in range(1, rank + 1):
        used = 1 << (independent - 1)
        occupied = used - 1 if geometry == "projective" else (used >> 1)
        if independent == 1 and geometry == "affine":
            occupied = 0
        ordered *= len(points) - occupied
        size = independent + 1
        if size >= 3 and (geometry == "projective" or size % 2 == 0):
            divisor = size
            for factor in range(2, size):
                divisor *= factor
            demand(ordered % divisor == 0, "geometry circuit orbit size")
            counts[size] = ordered // divisor
    return counts


def representative(points, rank, size, geometry):
    basis = tuple(1 << index for index in range(size - 1))
    if geometry == "affine":
        high = 1 << (rank - 1)
        basis = (high,) + tuple(high | (1 << i) for i in range(size - 2))
    circuit = tuple(sorted((*basis, parity_sum(basis))))
    demand(len(set(circuit)) == size and set(circuit) <= set(points),
           "geometric circuit representative")
    return circuit


@cache
def span_expansions(retained):
    span = {0: frozenset()}
    for point in retained:
        span.update({value ^ point: terms | {point} for value, terms in span.items()})
    return span


def split_circuit(circuit, points):
    """Check a chord for each independent subset obtained by two deletions."""
    ground = set(points)
    support = set(circuit)
    demand(parity_sum(circuit) == 0 and binary_rank(circuit) == len(circuit) - 1,
           "minimal dependent support")
    tested = 0
    for omitted in combinations(circuit, 2):
        retained = support - set(omitted)
        span = span_expansions(tuple(sorted(retained)))
        demand(len(span) == 1 << len(retained), "retained set independence")
        demand(not set(omitted) & span.keys(), "omitted points outside span")
        chords = (ground & span.keys()) - support
        demand(bool(chords), "external chord from nonflatness")
        chord = min(chords)
        summands = span[chord]
        demand(2 <= len(summands) <= len(circuit) - 2, "chord support bounds")
        left = summands | {chord}
        right = (support - summands) | {chord}
        demand(left ^ right == support, "binary circuit recombination")
        for piece in (left, right):
            demand(len(piece) < len(circuit) and parity_sum(piece) == 0,
                   "shorter dependent support")
            demand(binary_rank(piece) == len(piece) - 1, "shorter support minimality")
        tested += 1
    return tested


def filtration(circuits, point_count, rank):
    by_size = sorted((row.bit_count(), row) for row in circuits)
    basis = {}
    levels = []
    cursor = 0
    for k in range(1, rank + 1):
        while cursor < len(by_size) and by_size[cursor][0] <= k + 1:
            extend_basis(basis, by_size[cursor][1])
            cursor += 1
        levels.append(point_count - len(basis))
    return levels


def functional(levels, threshold):
    return sum(max(0, threshold - deficit) for deficit in levels[:-1])


def summary(points, rank, geometry=None):
    points = tuple(sorted(points))
    n = len(points)
    demand(len(set(points)) == n and all(0 < point < 1 << rank for point in points),
           "simple configuration")
    demand(binary_rank(points) == rank, "full ambient rank")
    if geometry == "projective":
        demand(points == tuple(range(1, 1 << rank)), "full projective point set")
    if geometry == "affine":
        demand(points == tuple(range(1 << (rank - 1), 1 << rank)), "full affine point set")
    maximum, flat_count = flat_data(points)
    s = len(maximum)
    last_size = {"projective": 3, "affine": 4}.get(geometry, rank + 1)
    circuits = masks_of_circuits(points, rank, last_size)
    histogram = [0] * (rank + 2)
    deletions = 0
    orbit_reps = 0
    if geometry:
        histogram = weight_counts(points, rank, geometry)
        for size in range(3, rank + 2):
            if histogram[size]:
                example = representative(points, rank, size, geometry)
                demand(binary_rank(example) == size - 1 and parity_sum(example) == 0,
                       "circuit representative dependence")
                if size >= s + 3:
                    deletions += split_circuit(example, points)
                    orbit_reps += 1
    else:
        for mask in circuits:
            size = mask.bit_count()
            histogram[size] += 1
            if size >= s + 3:
                support = tuple(point for i, point in enumerate(points) if mask & (1 << i))
                deletions += split_circuit(support, points)
                orbit_reps += 1
    levels = filtration(circuits, n, rank)
    if geometry and rank:
        demand(levels[-1] == rank, "geometric short circuits generate the kernel")
    demand(not rank or levels[-1] == rank, "full dependency span")
    demand(all(left >= right for left, right in zip([n, *levels], levels)),
           "nested dependency spans")
    demand(all(deficit >= rank for deficit in levels), "kernel dimension bound")
    demand(all(value == rank for value in levels[s:]), "short dependencies generate")
    phi = functional(levels, 2 * rank)
    rhs = rank * (rank - 1 - s)
    demand(phi >= rhs, "inequality at twice the rank")
    layers = max(0, rank - 1 - s)
    for threshold in {0, rank, n - rank, 2 * rank, n, n + rank}:
        demand(functional(levels, threshold) >= layers * max(0, threshold - rank),
               "inequality at an arbitrary threshold")
    return dict(rank=rank, size=n, points=list(points), s=s, maximum_flat=list(maximum),
                flats=flat_count, b=levels, phi=phi, rhs=rhs,
                phi_nullity=functional(levels, n - rank),
                circuits=histogram[3:], long_circuits=sum(histogram[s + 3:]),
                split_representatives=orbit_reps, two_deletions=deletions)


def full_rank_subsets(rank):
    """Partition all concrete subsets into invertible coordinate-map orbits."""
    count = (1 << rank) - 1
    rotations = [((v << 1) & count) | (v >> (rank - 1)) for v in range(1, count + 1)]
    swaps = [(v & ~3) | ((v & 1) << 1) | ((v & 2) >> 1) for v in range(1, count + 1)]
    additions = [v ^ ((v & 1) << 1) for v in range(1, count + 1)]
    tables = [tuple(1 << (value - 1) for value in row) for row in (rotations, swaps, additions)]
    pending = set(range(1 << count))
    while pending:
        start = min(pending)
        orbit = {start}
        queue = deque([start])
        pending.remove(start)
        while queue:
            mask = queue.popleft()
            positions = [i for i in range(count) if mask & (1 << i)]
            for table in tables:
                image = sum(table[i] for i in positions)
                if image in pending:
                    pending.remove(image)
                    orbit.add(image)
                    queue.append(image)
        points = tuple(i + 1 for i in range(count) if start & (1 << i))
        if binary_rank(points) == rank:
            yield points, len(orbit)


def exhaust(rank):
    ambient = tuple(range(1, 1 << rank))
    orbits = list(full_rank_subsets(rank))
    histogram = Counter()
    totals = Counter()
    if rank < 4:
        direct = (points for size in range(rank, len(ambient) + 1)
                  for points in combinations(ambient, size) if binary_rank(points) == rank)
        cases = ((points, 1) for points in direct)
    else:
        cases = iter(orbits)
    for points, multiplicity in cases:
        record = summary(points, rank)
        histogram[(len(points), record["s"], record["phi"])] += multiplicity
        totals["configurations"] += multiplicity
        totals["direct"] += 1
        totals["long_circuits"] += multiplicity * record["long_circuits"]
        totals["two_deletions"] += record["two_deletions"]
    return dict(rank=rank, orbits=len(orbits), **totals,
                histogram=[[*key, count] for key, count in sorted(histogram.items())])


def seeded(ambient, size, seed):
    decorated = []
    state = seed
    for point in ambient:
        state = (1664525 * state + 1013904223) % (1 << 32)
        decorated.append((state, point))
    return tuple(sorted(point for _, point in sorted(decorated)[:size]))


def structured():
    yield "empty", 0, (), None
    yield "single-point", 1, (1,), None
    yield "Fano", 3, range(1, 8), "projective"
    # The columns of [A^T | I] for a systematic Fano matrix [I | A].
    yield "dual-Fano", 4, (11, 13, 14, 1, 2, 4, 8), None
    for rank in (4, 5, 6):
        ambient = range(1, 1 << rank)
        affine = range(1 << (rank - 1), 1 << rank)
        basis = tuple(1 << i for i in range(rank))
        yield f"basis-{rank}", rank, basis, None
        yield f"single-circuit-{rank}", rank, (*basis, (1 << rank) - 1), None
        yield f"triangle-with-coloops-{rank}", rank, (*basis, 3), None
        yield f"projective-{rank}", rank, ambient, "projective"
        yield f"affine-Reed-Muller-{rank}", rank, affine, "affine"
        yield f"complete-graph-{rank + 1}", rank, (*basis, *(a | b for a, b in combinations(basis, 2))), None
        yield f"punctured-Reed-Muller-{rank}", rank, seeded(affine, min(len(affine) - 1, 3 * rank + 1), 941 + rank), None
        yield f"seeded-balanced-{rank}", rank, seeded(ambient, 3 * rank, 173 + rank), None
        yield f"seeded-dense-{rank}", rank, seeded(ambient, 3 * rank + 2, 521 + rank), None


def chord_patterns():
    count = 0
    for size in range(4, 65):
        circuit = tuple(1 << i for i in range(size - 1)) + ((1 << (size - 1)) - 1,)
        for length in range(2, size - 1):
            chord = parity_sum(circuit[:length])
            left = (*circuit[:length], chord)
            right = (*circuit[length:], chord)
            demand(chord not in circuit and set(left) ^ set(right) == set(circuit),
                   "prescribed chord recombination")
            demand(max(len(left), len(right)) < size and parity_sum(left) == parity_sum(right) == 0,
                   "prescribed pieces are shorter dependencies")
            count += 1
    return count


def inverse_mod(value, modulus):
    """Modular inverse by the extended Euclidean algorithm, in exact integers."""
    old_r, r = value % modulus, modulus
    old_s, s = 1, 0
    while r:
        quotient = old_r // r
        old_r, r = r, old_r - quotient * r
        old_s, s = s, old_s - quotient * s
    demand(old_r == 1, "invertible determinant")
    return old_s % modulus


def rank_mod_q(vectors, q):
    """Rank of a vector list over F_q by exact Gaussian elimination."""
    rows = [list(vector) for vector in vectors]
    width = len(rows[0]) if rows else 0
    rank = 0
    for column in range(width):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column] % q), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = inverse_mod(rows[rank][column], q)
        rows[rank] = [(value * scale) % q for value in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][column] % q:
                factor = rows[i][column] % q
                rows[i] = [(a - factor * b) % q for a, b in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def kernel_mod_q(columns, q):
    """Every dependency vector over F_q, enumerated from a reduced basis."""
    height = len(columns[0])
    width = len(columns)
    rows = [[column[row] for column in columns] for row in range(height)]
    pivots = []
    rank = 0
    for column in range(width):
        pivot = next((i for i in range(rank, height) if rows[i][column] % q), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = inverse_mod(rows[rank][column], q)
        rows[rank] = [(value * scale) % q for value in rows[rank]]
        for i in range(height):
            if i != rank and rows[i][column] % q:
                factor = rows[i][column] % q
                rows[i] = [(a - factor * b) % q for a, b in zip(rows[i], rows[rank])]
        pivots.append(column)
        rank += 1
        if rank == height:
            break
    basis = []
    for column in range(width):
        if column in pivots:
            continue
        vector = [0] * width
        vector[column] = 1
        for row, pivot in enumerate(pivots):
            vector[pivot] = (-rows[row][column]) % q
        basis.append(vector)
    words = []
    for coefficients in product(range(q), repeat=len(basis)):
        word = [0] * width
        for coefficient, vector in zip(coefficients, basis):
            if coefficient:
                word = [(a + coefficient * b) % q for a, b in zip(word, vector)]
        words.append(word)
    return words


def split_step_failure(q):
    """Show the binary circuit recombination fail over F_q, in exact integers."""
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    circuit = [e1, e2, e3, (1, 1, 1)]
    retained = [e1, e2]
    chord = (1, 2, 0)
    recombined = [e3, (1, 1, 1), chord]
    circuit_rank = rank_mod_q(circuit, q)
    demand(circuit_rank == 3, "contrast circuit is dependent")
    for indices in combinations(range(4), 3):
        demand(rank_mod_q([circuit[i] for i in indices], q) == 3,
               "contrast circuit is minimal")
    demand(rank_mod_q(retained, q) == 2, "contrast retained set is independent")
    demand(rank_mod_q(retained + [chord], q) == 2, "contrast chord lies in the retained span")
    demand(chord not in circuit, "contrast chord is external")
    binary_sums = {tuple((p * a + r * b) % q for a, b in zip(e1, e2))
                   for p in (0, 1) for r in (0, 1)}
    demand(chord not in binary_sums, "contrast chord needs a nonbinary coefficient")
    demand(rank_mod_q([e3, (1, 1, 1), (1, 1, 0)], 2) == 2,
           "binary chord recombines over F2")
    recombined_rank = rank_mod_q(recombined, q)
    demand(recombined_rank == len(recombined), "contrast recombination stays independent")
    return dict(circuit=[list(vector) for vector in circuit], circuit_rank=circuit_rank,
                retained=[list(vector) for vector in retained], chord=list(chord),
                recombined=[list(vector) for vector in recombined],
                recombined_rank=recombined_rank)


def uniform(q, columns):
    """Compute the rank-two uniform contrast directly over F_q."""
    columns = [tuple(column) for column in columns]
    demand(all((a * d - b * c) % q for (a, b), (c, d) in combinations(columns, 2)),
           "uniform pair determinants")
    n = len(columns)
    rank = rank_mod_q(columns, q)
    demand(rank == len(columns[0]), "uniform full rank")
    flat_size = 0
    for size in range(1, rank + 1):
        for subset in combinations(columns, size):
            if rank_mod_q(subset, q) != size:
                continue
            space = {tuple(0 for _ in columns[0])}
            for vector in subset:
                space |= {tuple((a + c * b) % q for a, b in zip(point, vector))
                          for point in space for c in range(q)}
            if all(point in subset for point in columns if point in space):
                flat_size = size
    dependencies = kernel_mod_q(columns, q)
    levels = []
    for k in range(1, rank + 1):
        generators = [word for word in dependencies
                      if sum(1 for value in word if value % q) <= k + 1]
        levels.append(n - rank_mod_q(generators, q))
    demand(all(value >= rank for value in levels), "uniform deficit bound")
    # With a two-column basis, each remaining column supplies a fundamental triple.
    vectors = []
    (a, b), (c, d) = columns[:2]
    determinant = (a * d - b * c) % q
    for x, y in columns[2:]:
        inverse = inverse_mod(determinant, q)
        vectors.append(((-inverse * (d * x - c * y)) % q,
                        (-inverse * (a * y - b * x)) % q))
    demand(all(u and v and (u * a + v * c + x) % q == (u * b + v * d + y) % q == 0
               for (u, v), (x, y) in zip(vectors, columns[2:])), "uniform fundamental triples")
    return dict(field=q, columns=[list(column) for column in columns], s=flat_size,
                b=levels, phi=functional(levels, 2 * rank), rhs=rank * (rank - 1 - flat_size),
                triples=[list(pair) + [1] for pair in vectors],
                split_step=split_step_failure(q))


def contrasts():
    return {"uniform-2-4": uniform(3, ((1, 0), (1, 1), (1, 2), (0, 1))),
            "uniform-2-6": uniform(7, tuple((1, i) for i in range(6)))}


def probes():
    demand(binary_rank((1, 2, 3, 4, 5)) == 3, "dependent row elimination")
    demand(binary_rank((3, 3)) == 1, "repeated non-unit row")
    demand(parity_sum((1, 2, 3)) == 0, "binary addition")
    samples = (
        ((1, 2, 3), 2, None, (1, 5, [3, 2], 1, [1], 0)),
        ((1, 2, 4, 7), 3, None, (2, 12, [4, 4, 3], 4, [0, 1], 0)),
        ((1, 2, 3, 4, 7), 3, None, (2, 13, [5, 3, 3], 4, [2, 1], 0)),
        (tuple(range(1, 8)), 3, "projective", (1, 16, [7, 3, 3], 3, [7, 7], 6)),
        (tuple(range(8, 16)), 4, "affine", (2, 52, [8, 8, 4, 4], 4, [0, 14, 0], 0)),
    )
    for points, rank, geometry, expected in samples:
        observed = summary(points, rank, geometry)
        keys = ("s", "flats", "b", "phi", "circuits", "two_deletions")
        demand(tuple(observed[key] for key in keys) == expected, f"explicit rank-{rank} probe")
    rich = summary(tuple(range(1, 8)), 3)
    demand(rich["two_deletions"] == 42, "all projective two-deletions")
    demand(rich["maximum_flat"] == [1] and rich["phi_nullity"] == 1,
           "least maximum flat and Fano nullity threshold")
    demand(len(masks_of_circuits((1, 2, 3, 4, 8, 12, 16), 5, 6)) == 2,
           "a union of disjoint triangles is not a circuit")
    demand(sorted(total for _, total in full_rank_subsets(2)) == [1, 3],
           "rank-two linear-coordinate orbits")
    demand(functional([9, 3, 3], 6) == 3, "clipped filtration excludes the last term")
    example = contrasts()
    demand(example["uniform-2-4"]["s"] == 1 and example["uniform-2-4"]["b"] == [4, 2],
           "ternary uniform contrast computed directly")
    demand(example["uniform-2-6"]["s"] == 1 and example["uniform-2-6"]["b"] == [6, 2],
           "septic uniform contrast computed directly")
    demand(example["uniform-2-6"]["phi"] == 0, "nonbinary boundary")
    for name in sorted(example):
        step = example[name]["split_step"]
        demand(step["recombined_rank"] == len(step["recombined"]),
               "binary split step fails over the contrast field")
    demand(chord_patterns() == 1891, "prescribed chord coverage")


def evidence():
    probes()
    balanced = Counter()
    deletion_checks = 0
    split_circuits = 0
    for points in combinations(range(1, 16), 12):
        row = summary(points, 4)
        balanced[(row["s"], *row["b"], row["phi"])] += 1
        deletion_checks += row["two_deletions"]
        split_circuits += row["long_circuits"]
    return dict(schema=1, exhaustive=[exhaust(rank) for rank in (2, 3, 4)],
                balanced_four=[[*key, count] for key, count in sorted(balanced.items())],
                balanced_splits=dict(long_circuits=split_circuits, two_deletions=deletion_checks),
                chord_patterns=chord_patterns(), nonbinary=contrasts(),
                witnesses={name: summary(points, rank, geom)
                           for name, rank, points, geom in structured()})


def reject_number(value):
    raise CertificateError("noninteger JSON number")


def load_certificate(path):
    try:
        raw = path.read_bytes()
        return raw, json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise CertificateError("invalid JSON encoding or syntax") from error


def certificate(raw, saved, expected):
    if type(saved) is not dict or saved.keys() != expected.keys():
        raise CertificateError("certificate fields")
    for key, value in expected.items():
        if key in ("witnesses", "nonbinary"):
            if type(saved[key]) is not dict or saved[key].keys() != value.keys():
                raise CertificateError(f"{key} names")
            for name, row in value.items():
                candidate = saved[key][name]
                if type(candidate) is not dict or candidate.keys() != row.keys():
                    raise CertificateError(f"{key}.{name} fields")
                for field, correct in row.items():
                    if candidate[field] != correct or type(candidate[field]) is not type(correct):
                        raise CertificateError(f"{key}.{name}.{field}")
        elif saved[key] != value or type(saved[key]) is not type(value):
            raise CertificateError(key)
    if raw != canonical(expected):
        raise CertificateError("noncanonical certificate bytes")


def canonical(data):
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pure-math", action="store_true")
    mode.add_argument("--certificate", action="append")
    parser.add_argument("--probes", action="store_true")
    args = parser.parse_args()
    if args.probes and not args.pure_math:
        parser.error("--probes requires --pure-math")
    try:
        root = check_location(args.root)
        if args.probes:
            probes()
            print("MATH_OK")
            return 0
        files = [] if args.pure_math else [
            checked_path(name) for name in (args.certificate or [root.joinpath("CERTIFICATES.json")])]
        documents = []
        for path in files:
            try:
                documents.append(load_certificate(path))
            except CertificateError as error:
                documents.append(error)
        report = evidence()
        if args.pure_math:
            sys.stdout.buffer.write(canonical(report))
            return 0
        refused = False
        for document in documents:
            try:
                if isinstance(document, CertificateError):
                    raise document
                certificate(*document, report)
                print("ACCEPT")
            except CertificateError as error:
                print(f"CERTIFICATE_REJECT: {error}")
                refused = True
        return 21 if refused else 0
    except PathError as error:
        print(f"GUARD_REJECT: {error}")
        return 22
    except MathError as error:
        print(f"MATH_REJECT: {error}")
        return 20


if __name__ == "__main__":
    sys.exit(main())
