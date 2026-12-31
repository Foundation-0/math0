"""Verify both finite arguments using dense products and packed binary rows."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path
import stat
import sys


FILES = (
    "README.md", "MANUSCRIPT.md", "verify_fmm_obstructions.py",
    "independent_oracle.py", "mutate_fmm_obstructions.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)


class GuardFailure(Exception):
    pass


class MathFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise MathFailure(message)


def checked_path(raw, directory=False, optional=False):
    raw = os.fspath(raw)
    absolute = raw if os.path.isabs(raw) else os.path.join(os.getcwd(), raw)
    parts = [part for part in absolute.split(os.sep) if part]
    current = os.sep
    try:
        mode = os.lstat(current).st_mode
        for position, part in enumerate(parts, 1):
            current = os.path.join(current, part)
            try:
                mode = os.lstat(current).st_mode
            except FileNotFoundError:
                if optional and position == len(parts):
                    return None
                raise
            if stat.S_ISLNK(mode):
                raise GuardFailure("symlink path component")
            if position < len(parts) and not stat.S_ISDIR(mode):
                raise GuardFailure("path ancestor must be a directory")
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise GuardFailure("unexpected path type")
        return Path(absolute).resolve(strict=True)
    except OSError as error:
        raise GuardFailure("unavailable path") from error


def check_locations(root_arg, pure_math):
    script = checked_path(__file__)
    raw_root = root_arg if root_arg is not None else script.parent
    root = checked_path(raw_root, directory=True)
    lexical_root = Path(os.path.abspath(raw_root))
    for key in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(key)
        if value:
            if Path(os.path.abspath(value)).is_relative_to(lexical_root):
                raise GuardFailure("temp path inside root")
            if checked_path(value, directory=True).is_relative_to(root):
                raise GuardFailure("temp path inside root")
    optional = set(FILES[-2:])
    if pure_math:
        optional.add("CERTIFICATES.json")
    for name in FILES:
        checked_path(root.joinpath(name), optional=name in optional)
    return root


def reject_number(value):
    raise MathFailure("table contains a non-integer number")


def unique_keys(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate table key")
    return result


def load_tables(root):
    document = root.joinpath("MANUSCRIPT.md").read_text(encoding="utf-8")
    opening = "\n## Numerical tables\n\n```json\n"
    require(document.count(opening) == 1, "numerical table delimiter")
    data = json.loads(document.split(opening)[1].split("\n```", 1)[0],
                      parse_float=reject_number, parse_constant=reject_number,
                      object_pairs_hook=unique_keys)
    shapes = {
        "scheme": (48, 3, 16), "pair_flags": (32, 2),
        "selection": (3, 8), "embedding": (3, 16, 8), "core": (8, 8, 8),
    }

    def shaped(value, shape):
        if not shape:
            return type(value) is int
        return (type(value) is list and len(value) == shape[0]
                and all(shaped(item, shape[1:]) for item in value))

    require(set(data) == {*shapes, "blocks"}, "table keys")
    require(all(shaped(data[key], shape) for key, shape in shapes.items()), "table shapes")
    require(len(data["blocks"]) == 2 and all(
        len(group) == 2 and shaped(group[0], (16,)) and shaped(group[1], (8,))
        for group in data["blocks"]), "block shape")
    return data


def canonical(report):
    return (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("ascii")


def read_certificate(path, report):
    return path.read_bytes() == canonical(report)


def mm_entry(a, b, c):
    return int(a % 4 == b // 4 and b % 4 == c // 4 and c % 4 == a // 4)


def ambient(data):
    scheme = data["scheme"]
    sums = {}
    integral = []
    for t, (u, v, w) in enumerate(scheme):
        require(all(any(factor) for factor in (u, v, w)), "zero scheme factor")
        numerators = [x * y * z for x, y, z in product(u, v, w)]
        if all(value % 4 == 0 for value in numerators):
            integral.append(t)
    expected_integral = sorted(t for a, _ in data["blocks"] for t in a)
    require(integral == expected_integral, "partition by outer-product integrality")
    for i, j, k in product(range(16), repeat=3):
        value = mm_entry(i, j, k)
        total = sum(u[i] * v[j] * w[k] for u, v, w in scheme)
        require(total == 4 * value, "scaled matrix multiplication identity")
        sums[i, j, k] = value - sum(
            scheme[t][0][i] * scheme[t][1][j] * scheme[t][2][k] // 4
            for t in integral)
    return sums


def multiply(left, right):
    return tuple(left[row] * right[col] + left[row + 1] * right[col + 4]
                 + left[row + 2] * right[col + 8] + left[row + 3] * right[col + 12]
                 for row in range(0, 16, 4) for col in range(4))


def trace_two(left, right):
    return sum(a * b for a, b in zip(left, transposed(right)))


@lru_cache(maxsize=4096)
def transposed(matrix):
    return matrix[0::4] + matrix[1::4] + matrix[2::4] + matrix[3::4]


def triple_data(vertices, bs, block):
    forbidden = []
    witnesses = Counter()
    forbidden_counts = Counter()
    residue_histogram = [[0] * 64 for _ in range(3)]
    for triple in combinations(vertices, 3):
        kind = len(set(triple) & bs)
        if not kind:
            continue
        i, j, k = triple
        orders = tuple(permutations(triple))
        residues = residue_histogram[kind - 1]
        noninteger = 0
        for first, second, third in ((i, j, k), (i, k, j)):
            for a, b, c in orders:
                for d, e, f in orders:
                    value = trace_two(multiply(block(first, a, d), block(second, b, e)),
                                      block(third, c, f))
                    residue = value % 64
                    residues[residue] += 1
                    noninteger += bool(residue)
        if noninteger:
            forbidden.append(triple)
            forbidden_counts[kind] += 1
            witnesses[kind] += noninteger
    counts = [forbidden_counts[i] for i in (1, 2, 3)]
    require(counts == [384, 256, 0],
            "forbidden nine-factor triples")
    require([sum(h) for h in residue_histogram] == [960 * 72, 448 * 72, 56 * 72],
            "complete trace orders")
    words = [witnesses[i] for i in (1, 2, 3)]
    require(words == [576, 576, 0], "noninteger nine-factor words")
    return forbidden, counts, words, residue_histogram


def survivor_profiles(free, bs, forbidden):
    a_bits = {a: 1 << i for i, a in enumerate(free)}
    b_bits = {b: 1 << i for i, b in enumerate(bs)}
    constraints = [(sum(a_bits.get(t, 0) for t in triple),
                    sum(b_bits.get(t, 0) for t in triple)) for triple in forbidden]
    profiles = []
    for chosen in range(1, 1 << len(bs)):
        forbidden_a = {a for a, b in constraints if b & chosen == b}
        if 0 in forbidden_a:
            profiles.append([chosen, -1, 0, 0])
            continue
        available = (1 << len(free)) - 1
        for singleton in forbidden_a:
            if singleton.bit_count() == 1:
                available &= ~singleton
        adjacent = [0] * len(free)
        for pair in forbidden_a:
            if pair.bit_count() == 2:
                low = pair & -pair
                high = pair ^ low
                adjacent[low.bit_length() - 1] |= high
                adjacent[high.bit_length() - 1] |= low

        @lru_cache(None)
        def count(mask):
            if not mask:
                return 0, 1, 1
            one = mask & -mask
            rest = mask ^ one
            absent, absent_max, absent_total = count(rest)
            present, present_max, present_total = count(rest & ~adjacent[one.bit_length() - 1])
            present += 1
            maximum = max(absent, present)
            attaining = (absent_max if absent == maximum else 0) + (
                present_max if present == maximum else 0)
            return maximum, attaining, absent_total + present_total

        profiles.append([chosen, *count(available)])
    return profiles


def orbit(data, remainder):
    u, v, w = (tuple(tuple(x) for x in column) for column in zip(*data["scheme"]))
    a_all = sorted(t for a, _ in data["blocks"] for t in a)
    b_all = sorted(t for _, b in data["blocks"] for t in b)
    require(sorted(a_all + b_all) == list(range(48)), "disjoint orbit components")

    @lru_cache(None)
    def uv(i, j):
        return multiply(u[i], v[j])

    @lru_cache(None)
    def block(i, j, k):
        return multiply(uv(i, j), w[k])

    recorded_flags = dict(data["pair_flags"])
    require(sorted(recorded_flags) == a_all and all(0 <= flag < 256 for flag in recorded_flags.values()),
            "pair flag labels")
    neighborhoods = {}
    for b in b_all:
        neighbors = []
        for a in a_all:
            same = trace_two(block(a, a, a), block(b, b, b))
            crossed = trace_two(block(a, a, b), block(b, b, a))
            residues = [value for value in (same, crossed) if value % 16]
            if residues:
                require(residues == [8], "scaled trace of pair")
                neighbors.append(a)
                group = next(bb for aa, bb in data["blocks"] if a in aa)
                require(b in group and (recorded_flags[a] >> group.index(b) & 1) == (same == 8),
                        "six-factor witness flag")
        neighborhoods[b] = neighbors

    pair_count = sum(map(len, neighborhoods.values()))
    require(pair_count == 256, "number of six-factor witnesses")
    components = []
    mixed_cap = 0
    for blocked, bs in data["blocks"]:
        require(all(neighborhoods[b] == blocked for b in bs), "complete bipartite component")
        free = sorted(set(a_all) - set(blocked))
        forbidden, counts, witnesses, residues = triple_data(sorted(free + bs), set(bs), block)
        profiles = survivor_profiles(free, bs, forbidden)
        maxima = [max(row[1] for row in profiles if row[0].bit_count() == k)
                  for k in range(1, 9)]
        require(maxima == [10, 8, 8, 8, 0, 0, 0, 0], "mixed subset sizes")
        cap = max(row[0].bit_count() + row[1] for row in profiles if row[1] > 0)
        require(cap == 12, "mixed relaxation cap")
        mixed_cap = max(mixed_cap, cap)
        components.append(dict(blocked_a=blocked, free_a=free, b=bs,
                               forbidden=counts, noninteger_words=witnesses,
                               trace_residues=residues, profiles=profiles, a_maxima=maxima))
    return dict(brent_entries=len(remainder), integral_terms=a_all, fractional_terms=b_all,
                pair_witnesses=pair_count, components=components, mixed_cap=mixed_cap)


def vector_parity(a, b):
    return (a & b).bit_count() % 2


def row_rank(rows):
    basis = {}
    for row in rows:
        while row:
            top = row.bit_length()
            if top not in basis:
                basis[top] = row
                break
            row ^= basis[top]
    return len(basis)


def inverse_actions(rows):
    work = [row | (1 << (8 + i)) for i, row in enumerate(rows)]
    for i in range(8):
        pivot = next(j for j in range(i, 8) if work[j] >> i & 1)
        work[i], work[pivot] = work[pivot], work[i]
        for j in range(8):
            if i != j and work[j] >> i & 1:
                work[j] ^= work[i]
    require([r & 255 for r in work] == [1 << i for i in range(8)], "binary inverse reduction")
    actions = [sum(vector_parity(row >> 8, b) << i for i, row in enumerate(work))
               for b in range(256)]
    require(all(vector_parity(row, actions[1 << j]) == (i == j)
                for i, row in enumerate(rows) for j in range(8)), "binary inverse product")
    return actions


def verify_projection(data, remainder):
    select, table = data["selection"], data["core"]
    require(all(group == sorted(set(group)) and all(0 <= t < 16 for t in group)
                for group in select), "selection coordinates")
    for i, j, k in product(range(8), repeat=3):
        require(table[i][j][k] == remainder[select[0][i], select[1][j], select[2][k]],
                "selected core entries")
    p, q, r = data["embedding"]
    require(all(matrix[row] == [int(i == j) for j in range(8)]
                for rows, matrix in zip(select, (p, q, r)) for i, row in enumerate(rows)),
            "split embeddings")
    last = [[[sum(table[i][j][k] * row[k] for k in range(8)) for row in r]
             for j in range(8)] for i in range(8)]
    middle = [[[sum(last[i][j][c] * row[j] for j in range(8)) for c in range(16)]
               for row in q] for i in range(8)]
    require(all(remainder[a, b, c] == sum(p[a][i] * middle[i][b][c] for i in range(8))
                for a, b, c in product(range(16), repeat=3)), "ambient embedding identity")


def core_obstruction(data, remainder):
    verify_projection(data, remainder)
    slices = [(0,) * 8]
    for matrix in data["core"]:
        packed = [sum((value % 2) << j for j, value in enumerate(row)) for row in matrix]
        slices += [tuple(a ^ b for a, b in zip(existing, packed)) for existing in slices]
    require(all(any(m) for m in slices[1:]), "first flattening injectivity")
    full = {x for x, rows in enumerate(slices) if row_rank(rows) == 8}
    spaces = {tuple(sorted((x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z)))
              for x, y, z in combinations(sorted(full), 3)
              if {x ^ y, x ^ z, y ^ z, x ^ y ^ z} <= full}
    require((3, 20, 23, 165, 166, 177, 178) in spaces, "explicit seven-slice lower bound")
    require(len(full) == 72, "invertible slice count")
    tight = sorted(set().union(*spaces))
    allowed = [a for a in range(1, 256)
               if all(any(vector_parity(a, x) for x in space) for space in spaces)]
    require((len(spaces), len(tight), len(allowed)) == (16, 52, 89), "tight-slice geometry")
    inverses = {x: inverse_actions(slices[x]) for x in tight}
    ones = [sum(vector_parity(c, y) << c for c in range(256)) for y in range(256)]
    passing = []
    for a in allowed:
        active = [inverses[x] for x in tight if vector_parity(a, x)]
        count = 0
        for b in range(1, 256):
            mask = (1 << 256) - 1
            for action in active:
                mask &= ones[action[b]]
                if not mask:
                    break
            count += mask.bit_count()
        if count:
            passing.append([a, count])
    target = 19
    kernel = [x for x in range(1, 256) if all(not vector_parity(a, x) for a, _ in passing)]
    rank = row_rank(a for a, _ in passing)
    triples = sum(count for _, count in passing)
    require((len(passing), triples, rank) == (41, 6216, 6), "eligible rank-14 factors")
    require(kernel == [19, 167, 180] and target in kernel, "common annihilator")
    require(slices[target][0] >> 2 & 1, "nonzero target entry at row 0 column 2")
    return dict(core_entries=512, embedding_entries=4096, nonzero_slices=255,
                invertible=sorted(full), spaces=[list(space) for space in sorted(spaces)],
                tight=tight, eligible_a=allowed, passing=passing, triples=triples,
                survivor_rank=rank, annihilator=kernel, target=target,
                target_rows=list(slices[target]), lower_bound=15)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    parser.add_argument("--pure-math", action="store_true")
    parser.add_argument("--part", choices=("I", "II"))
    parser.add_argument("--certificate", action="append")
    args = parser.parse_args()
    if (args.part and not args.pure_math) or (args.certificate and args.pure_math):
        parser.error("part selection requires pure mathematics with no certificate")
    try:
        root = check_locations(args.root, args.pure_math)
        paths = [] if args.pure_math else [
            checked_path(path) for path in (args.certificate or [root.joinpath("CERTIFICATES.json")])]
    except GuardFailure as error:
        print("GUARD_FAILURE", error, file=sys.stderr)
        return 4
    try:
        data = load_tables(root)
        remainder = ambient(data)
        report = {}
        if args.part != "II":
            report["orbit"] = orbit(data, remainder)
        if args.part != "I":
            report["core"] = core_obstruction(data, remainder)
    except MathFailure as error:
        print("MATH_FAILURE", error, file=sys.stderr)
        return 2
    refused = [i for i, path in enumerate(paths) if not read_certificate(path, report)]
    if refused:
        for i in refused:
            print("CERTIFICATE_REFUSED", i)
        return 3
    sys.stdout.buffer.write(canonical(report))
    return 0


if __name__ == "__main__":
    sys.exit(main())
