"""Recompute the obstructions with sparse contractions and affine equation solving."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json
from math import gcd
import os
from pathlib import Path
import stat
import sys


BUNDLE = frozenset((
    "README.md", "MANUSCRIPT.md", "verify_fmm_obstructions.py", "independent_oracle.py",
    "mutate_fmm_obstructions.py", "verify_bundle.py", "CERTIFICATES.json",
    "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
))


class UnsafeLocation(Exception):
    pass


class InvalidArgument(Exception):
    pass


def demand(test, detail):
    if not test:
        raise InvalidArgument(detail)


def secure_path(value, *, is_dir=False, can_be_missing=False):
    name = os.fspath(value)
    if not name.startswith(os.sep):
        name = os.getcwd() + os.sep + name
    prefixes = [os.sep]
    for segment in name.split(os.sep):
        if segment:
            prefixes.append(os.path.join(prefixes[-1], segment))
    try:
        for parent in prefixes[:-1]:
            info = os.lstat(parent)
            if stat.S_ISLNK(info.st_mode):
                raise UnsafeLocation("symlink path component")
            if not stat.S_ISDIR(info.st_mode):
                raise UnsafeLocation("path ancestor must be a directory")
        try:
            info = os.lstat(prefixes[-1])
        except FileNotFoundError:
            if can_be_missing:
                return None
            raise
        if stat.S_ISLNK(info.st_mode):
            raise UnsafeLocation("symlink path component")
        if (stat.S_ISDIR if is_dir else stat.S_ISREG)(info.st_mode):
            return Path(name).resolve(strict=True)
    except OSError as problem:
        raise UnsafeLocation("unavailable path") from problem
    raise UnsafeLocation("unexpected path type")


def open_root(value, pure_math):
    own_file = secure_path(__file__)
    raw = value if value is not None else own_file.parent
    folder = secure_path(raw, is_dir=True)
    for key in ("TMPDIR", "TEMP", "TMP"):
        path = os.environ.get(key)
        if not path:
            continue
        canonical_folder = os.path.normpath(os.path.join(os.getcwd(), raw))
        canonical_path = os.path.normpath(os.path.join(os.getcwd(), path))
        if os.path.commonpath((canonical_folder, canonical_path)) == canonical_folder:
            raise UnsafeLocation("temp path inside root")
        inside = secure_path(path, is_dir=True)
        if os.path.commonpath((folder, inside)) == str(folder):
            raise UnsafeLocation("temp path inside root")
    optional = {"BUNDLE_RECEIPT.json", "SHA256SUMS.txt"}
    if pure_math:
        optional.add("CERTIFICATES.json")
    for file in sorted(BUNDLE):
        secure_path(folder.joinpath(file), can_be_missing=file in optional)
    return folder


def input_tables(directory):
    def reject_fraction(token):
        raise InvalidArgument("non-integer input number")

    def object_from_pairs(items):
        obj = {}
        for key, value in items:
            demand(key not in obj, "duplicate input property")
            obj[key] = value
        return obj

    lines = directory.joinpath("MANUSCRIPT.md").read_text(encoding="utf-8").splitlines()
    start = lines.index("## Numerical tables") + 2
    demand(lines[start] == "```json", "missing numerical tables")
    end = lines.index("```", start + 1)
    tables = json.loads("\n".join(lines[start + 1:end]),
                        parse_float=reject_fraction, parse_constant=reject_fraction,
                        object_pairs_hook=object_from_pairs)

    def verify_table(rows, extents):
        if not extents:
            demand(type(rows) is int, "non-integer input entry")
            return
        demand(type(rows) is list and len(rows) == extents[0], "input dimensions")
        for row in rows:
            verify_table(row, extents[1:])

    dimensions = dict(scheme=(48, 3, 16), pair_flags=(32, 2), selection=(3, 8),
                      embedding=(3, 16, 8), core=(8, 8, 8))
    demand(tables.keys() == dimensions.keys() | {"blocks"}, "input fields")
    for key, extents in dimensions.items():
        verify_table(tables[key], extents)
    demand(len(tables["blocks"]) == 2, "two components")
    for a, b in tables["blocks"]:
        verify_table(a, (16,))
        verify_table(b, (8,))
    return tables


def render(answer):
    return (json.dumps(answer, indent=2, sort_keys=True) + "\n").encode("ascii")


def certificate_agrees(path, computed):
    with path.open("rb") as stream:
        return stream.read() == render(computed)


def nonzero_entries(line):
    return [(i, value) for i, value in enumerate(line) if value]


def build_remainder(tables):
    base = {(4 * a + b, 4 * b + c, 4 * c + a) for a, b, c in product(range(4), repeat=3)}
    whole, fractional = defaultdict(int), defaultdict(int)
    part_a, part_b = [], []
    for label, factors in enumerate(tables["scheme"]):
        u, v, w = factors
        content = gcd(*u) * gcd(*v) * gcd(*w)
        demand(content != 0, "rank-one scheme factors")
        is_integral = content % 4 == 0
        (part_a if is_integral else part_b).append(label)
        for (i, a), (j, b), (k, c) in product(*(nonzero_entries(line) for line in factors)):
            whole[i, j, k] += a * b * c
            if not is_integral:
                fractional[i, j, k] += a * b * c
    demand(len(base) == 64, "cyclic tensor basis")
    demand((len(part_a), len(part_b)) == (32, 16), "term-content partition")
    tensor = {}
    for position in product(range(16), repeat=3):
        demand(whole[position] == (4 if position in base else 0), "sparse multiplication sum")
        quotient, residue = divmod(fractional[position], 4)
        demand(residue == 0, "integer multiplication remainder")
        tensor[position] = quotient
    return tensor, part_a, part_b


def as_sparse(vector):
    return tuple(dict(nonzero_entries(vector[4 * i:4 * i + 4])) for i in range(4))


def compose(left, right):
    result = []
    for row in left:
        combined = defaultdict(int)
        for j, x in row.items():
            for k, y in right[j].items():
                combined[k] += x * y
        result.append({k: v for k, v in combined.items() if v})
    return result


def closed_walk(first, second, third):
    total = 0
    for i, row in enumerate(first):
        for j, x in row.items():
            for k, y in second[j].items():
                total += x * y * third[k].get(i, 0)
    return total


def enumerate_relaxation(free, bs, forbidden):
    a_pos = {label: pos for pos, label in enumerate(free)}
    b_pos = {label: pos for pos, label in enumerate(bs)}
    b_exclusions = [[0] * len(free) for _ in free]
    a_exclusions = [0] * (1 << len(bs))
    impossible_b = set()
    for labels in forbidden:
        a = [a_pos[t] for t in labels if t in a_pos]
        bmask = sum(1 << b_pos[t] for t in labels if t in b_pos)
        if len(a) == 2:
            i, j = sorted(a)
            b_exclusions[j][i] |= bmask
        elif len(a) == 1:
            a_exclusions[bmask] |= 1 << a[0]
        else:
            impossible_b.add(bmask)

    # Every mask inherits the exclusions of its proper submasks.
    for pos in range(len(bs)):
        bit = 1 << pos
        for mask in range(1, 1 << len(bs)):
            if mask & bit:
                a_exclusions[mask] |= a_exclusions[mask ^ bit]
    profile = [[mask, -1, 0, 0] for mask in range(1, 1 << len(bs))]
    b_full = (1 << len(bs)) - 1
    legal_b = [b_full] + [0] * ((1 << len(free)) - 1)
    for index, restrictions in enumerate(b_exclusions):
        high = 1 << index
        removed = [0] * high
        for rest in range(high):
            if rest:
                bit = rest & -rest
                removed[rest] = removed[rest ^ bit] | restrictions[bit.bit_length() - 1]
            legal_b[high | rest] = legal_b[rest] & ~removed[rest]

    for a_mask, b_choices in enumerate(legal_b):
        b_mask = b_choices
        size = a_mask.bit_count()
        while b_mask:
            if not (a_mask & a_exclusions[b_mask]) and not any(
                    edge & b_mask == edge for edge in impossible_b):
                row = profile[b_mask - 1]
                row[3] += 1
                if size > row[1]:
                    row[1:3] = [size, 1]
                elif size == row[1]:
                    row[2] += 1
            b_mask = (b_mask - 1) & b_choices
    return profile


def gauge_obstruction(tables, tensor, part_a, part_b):
    data = [[as_sparse(vector) for vector in term] for term in tables["scheme"]]

    @cache
    def wu(w, u):
        return compose(data[w][2], data[u][0])

    @cache
    def vwu(v, w, u):
        return compose(data[v][1], wu(w, u))

    graph = defaultdict(set)
    flags = dict(tables["pair_flags"])
    demand(sorted(flags) == part_a and all(0 <= flag < 256 for flag in flags.values()),
           "distinct pair flags")
    words = {}
    for a, b in product(part_a, part_b):
        for use_a_first in (False, True):
            left, right = (a, b) if use_a_first else (b, a)
            first = vwu(a, left, b)
            second = vwu(b, right, a)
            trace = sum(x * second[j].get(i, 0)
                        for i, row in enumerate(first) for j, x in row.items())
            if trace % 16:
                demand(trace == 8 and (a, b) not in words, "unique half-integer pair trace")
                graph[a].add(b)
                graph[b].add(a)
                words[a, b] = use_a_first
    demand(len(words) == 256, "six-factor edge count")

    components = []
    unseen = set(part_b)
    mixed_cap = 0
    while unseen:
        seed = min(unseen)
        vertices = set()
        queue = [seed]
        while queue:
            vertex = queue.pop()
            if vertex not in vertices:
                vertices.add(vertex)
                queue.extend(graph[vertex] - vertices)
        blocked = sorted(vertices.intersection(part_a))
        bs = sorted(vertices.intersection(part_b))
        unseen.difference_update(bs)
        demand(len(blocked) == 16 and len(bs) == 8 and
               all(graph[a] == set(bs) for a in blocked), "bipartite graph components")
        demand(all(words[a, b] == bool(flags[a] & (1 << j))
                   for a in blocked for j, b in enumerate(bs)), "source witness choices")
        free = sorted(set(part_a).difference(blocked))
        counts = [0, 0, 0]
        histograms = [[0] * 64 for _ in range(3)]
        obstructions = []
        for triple in combinations(free + bs, 3):
            a_count = sum(label in free for label in triple)
            if a_count == 3:
                continue
            kind = 2 - a_count
            x, y, z = triple
            assignments = tuple(permutations(triple))
            bad_words = 0
            for u_order in ((x, y, z), (y, x, z)):
                next_u = u_order[1:] + u_order[:1]
                for vs, ws in product(assignments, repeat=2):
                    first, second, third = (
                        vwu(v, w, u) for v, w, u in zip(vs, ws, next_u))
                    residue = closed_walk(first, second, third) % 64
                    histograms[kind][residue] += 1
                    bad_words += bool(residue)
            if bad_words:
                obstructions.append(triple)
                counts[kind] += 1
        demand(counts == [384, 256, 0], "obstructed triple counts")
        demand([sum(h) for h in histograms] == [69120, 32256, 4032],
               "trace assignment coverage")
        profiles = enumerate_relaxation(free, bs, obstructions)
        maxima = [-1] * 8
        totals = []
        for mask, size, _, _ in profiles:
            number = mask.bit_count()
            maxima[number - 1] = max(maxima[number - 1], size)
            if size > 0:
                totals.append(size + number)
        demand(maxima == [10, 8, 8, 8, 0, 0, 0, 0] and max(totals) == 12,
               "most surviving terms by component")
        mixed_cap = max(mixed_cap, max(totals))
        word_counts = [sum(h[1:]) for h in histograms]
        demand(word_counts == [576, 576, 0], "nonintegral trace word counts")
        components.append(dict(blocked_a=blocked, free_a=free, b=bs, forbidden=counts,
                               a_maxima=maxima, profiles=profiles, trace_residues=histograms,
                               noninteger_words=word_counts))
    demand([[c["blocked_a"], c["b"]] for c in components] == tables["blocks"],
           "recorded component labels")
    return dict(brent_entries=len(tensor), integral_terms=part_a, fractional_terms=part_b,
                pair_witnesses=len(words), components=components, mixed_cap=mixed_cap)


def verify_core(tables, tensor):
    select = tables["selection"]
    slabs = tables["core"]
    for i, j, k in product(range(8), repeat=3):
        demand(slabs[i][j][k] == tensor[select[0][i], select[1][j], select[2][k]],
               "coordinate projection")
    images = []
    for labels, matrix in zip(select, tables["embedding"]):
        demand(labels == sorted(set(labels)) and all(0 <= a < 16 for a in labels),
               "distinct selected coordinates")
        demand([matrix[a] for a in labels] == [
            [int(i == j) for j in range(8)] for i in range(8)], "embedding left inverses")
        images.append([nonzero_entries(column) for column in zip(*matrix)])
    lifted = defaultdict(int)
    for i, j, k in product(range(8), repeat=3):
        value = slabs[i][j][k]
        if value:
            for (a, x), (b, y), (c, z) in product(images[0][i], images[1][j], images[2][k]):
                lifted[a, b, c] += value * x * y * z
    demand(all(lifted[p] == value for p, value in tensor.items()), "integer embedding contraction")
    return slabs


def solve_affine(forms, right_side):
    # Each pivot stores a coefficient word and its own right hand side.
    pivots = {}
    for form in forms:
        rhs = right_side
        while form:
            bit = form & -form
            if bit not in pivots:
                pivots[bit] = form, rhs
                break
            old_form, old_rhs = pivots[bit]
            form ^= old_form
            rhs ^= old_rhs
        if not form and rhs:
            return 0
    return 1 << (8 - len(pivots))


def binary_obstruction(tables, tensor):
    core = verify_core(tables, tensor)
    bits = tuple(tuple(int(bool(x & (1 << j))) for j in range(8)) for x in range(256))
    supports = [tuple(i for i, flag in enumerate(row) if flag) for row in bits]
    paired = [tuple(sum(row[i] for i in active) & 1 for row in bits) for active in supports]
    back = {}
    for x in range(1, 256):
        matrix = [[sum(core[i][row][col] for i in supports[x]) & 1
                   for col in range(8)] for row in range(8)]
        demand(any(1 in row for row in matrix), "nonzero binary contractions")
        columns = [sum(value << i for i, value in enumerate(column))
                   for column in zip(*matrix)]
        evaluation = [0]
        for column in columns:
            evaluation.extend([image ^ column for image in evaluation])
        if len(set(evaluation)) == 256:
            inverse = dict(zip(evaluation, range(256)))
            demand(all(evaluation[inverse[b]] == b for b in range(256)), "inverse action")
            back[x] = inverse

    invertible = set(back)
    lines = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(invertible, 2)
             if a ^ b in invertible}
    spaces = set()
    for line in lines:
        for outside in invertible.difference(line):
            coset = {outside ^ v for v in (0, *line)}
            if coset <= invertible:
                spaces.add(tuple(sorted(set(line) | coset)))
    demand((3, 20, 23, 165, 166, 177, 178) in spaces, "seven specified invertible slices")
    demand(len(invertible) == 72, "count of invertible matrices")
    tight = set().union(*spaces)
    first = [a for a in range(1, 256) if not any(
        all(paired[a][x] == 0 for x in space) for space in spaces)]
    demand(len(first) == 89 and len(spaces) == 16 and len(tight) == 52, "rank equality geometry")

    passing = []
    linear_span = {0}
    for a in first:
        active = [back[x] for x in sorted(tight) if paired[a][x]]
        count = sum(solve_affine((action[b] for action in active), 1) for b in range(1, 256))
        if count:
            passing.append([a, count])
            linear_span |= {a ^ word for word in linear_span}
    triples = sum(count for _, count in passing)
    dimension = len(linear_span).bit_length() - 1
    demand((len(passing), triples, dimension) == (41, 6216, 6), "affine candidate count and span")
    kernel = [x for x in range(1, 256) if not any(paired[x][v] for v in linear_span)]
    target = 19
    selected = [sum((sum(core[i][r][c] for i in supports[target]) & 1) << c
                    for c in range(8)) for r in range(8)]
    demand(kernel == [19, 167, 180] and target in kernel, "annihilator of first-factor span")
    demand(selected[0] & (1 << 2), "nonzero witness in target contraction")
    return dict(core_entries=512, embedding_entries=4096, nonzero_slices=255,
                invertible=sorted(invertible), spaces=[list(x) for x in sorted(spaces)],
                tight=sorted(tight), eligible_a=first, passing=passing, triples=triples,
                survivor_rank=dimension, annihilator=kernel, target=target,
                target_rows=selected, lower_bound=15)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    parser.add_argument("--pure-math", action="store_true")
    parser.add_argument("--part", choices=("I", "II"))
    parser.add_argument("--certificate", action="append")
    options = parser.parse_args()
    if (options.part and not options.pure_math) or (options.certificate and options.pure_math):
        parser.error("part selection requires pure mathematics with no certificate")
    try:
        directory = open_root(options.root, options.pure_math)
        certificates = [] if options.pure_math else [secure_path(name) for name in
            (options.certificate or [directory.joinpath("CERTIFICATES.json")])]
    except UnsafeLocation as problem:
        print("GUARD_FAILURE", problem, file=sys.stderr)
        return 4
    try:
        tables = input_tables(directory)
        tensor, part_a, part_b = build_remainder(tables)
        answer = {}
        if options.part != "II":
            answer["orbit"] = gauge_obstruction(tables, tensor, part_a, part_b)
        if options.part != "I":
            answer["core"] = binary_obstruction(tables, tensor)
    except InvalidArgument as problem:
        print("MATH_FAILURE", problem, file=sys.stderr)
        return 2
    refused = [i for i, path in enumerate(certificates) if not certificate_agrees(path, answer)]
    if refused:
        for i in refused:
            print("CERTIFICATE_REFUSED", i)
        return 3
    sys.stdout.buffer.write(render(answer))
    return 0


if __name__ == "__main__":
    sys.exit(main())
