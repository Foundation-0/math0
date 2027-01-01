"""Independent double-six, Cayley–Dickson, and row-list oracle."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
import os
from pathlib import Path
import stat
import sys


class MathematicalFailure(Exception):
    pass


class CertificateFailure(Exception):
    pass


class UnsafePath(Exception):
    pass


def expect(value, message):
    if not value:
        raise MathematicalFailure(message)


def inspect_path(original, want_directory=False):
    if ".." in original.parts:
        raise UnsafePath("parent traversal")
    absolute = Path.cwd().joinpath(original)
    pending = [absolute, *absolute.parents]
    while pending:
        item = pending.pop()
        try:
            mode = os.lstat(item).st_mode
        except OSError as error:
            raise UnsafePath("unavailable component") from error
        wanted = stat.S_ISDIR if item != absolute or want_directory else stat.S_ISREG
        if not wanted(mode):
            raise UnsafePath("unexpected component type")
    return absolute


def reject_float(token):
    raise CertificateFailure("noninteger decimal or constant")


def compact_bytes(record):
    return (json.dumps(record, separators=(",", ":"), sort_keys=True) + "\n").encode()


def certificate_probe(path, derived):
    try:
        stream = path.read_bytes()
        document = json.loads(stream.decode("utf-8", errors="strict"),
                              parse_float=reject_float, parse_constant=reject_float)
        if compact_bytes(document) != stream or compact_bytes(derived) != stream:
            raise CertificateFailure("canonical certificate comparison")
    except CertificateFailure:
        raise
    except (UnicodeError, ValueError, RecursionError, OSError) as error:
        raise CertificateFailure("invalid certificate syntax") from error


def adjacent(left, right):
    a, *x = left
    b, *y = right
    if a == b:
        return a == "c" and not set(x).intersection(y)
    if b == "c":
        return x[0] in y
    if a == "c":
        return y[0] in x
    return x != y


def schlafli():
    indices = range(6)
    labels = [(kind, i) for kind in ("a", "b") for i in indices]
    labels.extend(("c", i, j) for i, j in combinations(indices, 2))
    universe = range(len(labels))
    incident = [tuple(j for j, b in enumerate(labels) if j != i and adjacent(a, b))
                for i, a in enumerate(labels)]
    skew = [set(universe).difference(row, {i}) for i, row in enumerate(incident)]
    expect({len(row) for row in incident} == {10} and {len(row) for row in skew} == {16},
           "double-six incidence")
    for i, j in combinations(universe, 2):
        expect(len(set(incident[i]).intersection(incident[j])) == (1 if j in incident[i] else 5)
               and len(skew[i].intersection(skew[j])) == (10 if j in skew[i] else 8),
               "Schläfli common neighbours")
    triangles = [t for t in combinations(universe, 3)
                 if t[1] in incident[t[0]] and t[2] in incident[t[0]] and t[2] in incident[t[1]]]
    layer = [()]
    for _ in range(6):
        layer = [(*row, v) for row in layer for v in range(row[-1] + 1 if row else 0, 27)
                 if all(v in skew[u] for u in row)]
    expect(len(layer) == 72
           and not any(all(v in skew[u] for u in row) for row in layer for v in universe),
           "tritangents and sixes")
    partners = [(i, j) for i, j in combinations(range(len(layer)), 2)
                if all(sum(v in incident[u] for v in layer[j]) == 5 for u in layer[i])
                and all(sum(u in incident[v] for u in layer[i]) == 5 for v in layer[j])
                and set(layer[i]).isdisjoint(layer[j])]
    expect(Counter(i for pair in partners for i in pair) == dict.fromkeys(range(72), 1),
           "double six partners")
    moves = []
    for k in range(5):
        rename = dict(enumerate(indices))
        rename[k], rename[k + 1] = k + 1, k
        moves.append(tuple(labels.index((kind, *sorted(rename[j] for j in row)))
                           for kind, *row in labels))
    # The Cremona involution in the first three points swaps three pairs of each kind.
    cremona = list(universe)
    for i in range(3):
        other = sorted({0, 1, 2} - {i})
        a, c = labels.index(("a", i)), labels.index(("c", *other))
        cremona[a], cremona[c] = c, a
    for i in range(3, 6):
        other = sorted({3, 4, 5} - {i})
        b, c = labels.index(("b", i)), labels.index(("c", *other))
        cremona[b], cremona[c] = c, b
    moves.append(tuple(cremona))
    edges = {(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)}
    gram = [[2 if i == j else -int(tuple(sorted((i, j))) in edges) for j in range(6)]
            for i in range(6)]
    for move in moves:
        expect(all({move[j] for j in incident[i]} == set(incident[move[i]]) for i in universe),
               "reflection graph automorphism")
    identity = tuple(universe)
    even_moves = [tuple(moves[0][u] for u in move) for move in moves[1:]]
    even_group = {identity}
    pending = [identity]
    while pending:
        g = pending.pop()
        for h in even_moves:
            gh = tuple(h[u] for u in g)
            if gh not in even_group:
                even_group.add(gh)
                pending.append(gh)
    odd = {tuple(moves[0][u] for u in g) for g in even_group}
    expect(len(even_group) == 25920 and odd.isdisjoint(even_group)
           and {g[0] for g in even_group | odd} == set(universe), "even cosets and transitivity")
    # Oriented root actions come from the transposed pairs of each reflection.
    reflections = {tuple(g[s[g.index(v)]] for v in universe) for g in even_group for s in moves[:1]}
    oriented_roots = 2 * len(reflections)
    expect(oriented_roots == 72, "root reflections")
    geometry = {"line_count": len(labels), "meeting_edges": sum(map(len, incident)) // 2,
                "skew_edges": sum(map(len, skew)) // 2, "triangles": triangles,
                "sixes": layer, "double_sixes": partners, "root_count": oriented_roots,
                "orders": [len(even_group) + len(odd), len(even_group)]}
    return geometry, moves, gram


# Quaternion structure constants. Each entry gives (basis index, sign).
HAMILTON = (
    ((0, 1), (1, 1), (2, 1), (3, 1)),
    ((1, 1), (0, -1), (3, 1), (2, -1)),
    ((2, 1), (3, -1), (0, -1), (1, 1)),
    ((3, 1), (2, 1), (1, -1), (0, -1)),
)


def quaternion(a, b):
    result = [0] * 4
    for i, j in product(range(4), repeat=2):
        k, sign = HAMILTON[i][j]
        result[k] += sign * a[i] * b[j]
    return result


def qbar(a):
    return (a[0], -a[1], -a[2], -a[3])


def cd_product(x, y):
    a, b = x[:4], x[4:]
    c, d = y[:4], y[4:]
    ac, db = quaternion(a, c), quaternion(qbar(d), b)
    da, bc = quaternion(d, a), quaternion(b, qbar(c))
    return tuple(ac[i] + db[i] for i in range(4)) + tuple(da[i] + bc[i] for i in range(4))


def cd_norm(x):
    return sum(v * v for v in x[:4]) - sum(v * v for v in x[4:])


def albert_from_cd():
    frame = ((1, 0, 0, 0, 1, 0, 0, 0), (0, -1, 0, 0, 0, 1, 0, 0),
             (0, 0, -1, 0, 0, 0, 1, 0), (0, 0, 0, -1, 0, 0, 0, 1),
             (0, 1, 0, 0, 0, 1, 0, 0), (0, 0, 1, 0, 0, 0, 1, 0),
             (0, 0, 0, 1, 0, 0, 0, 1), (1, 0, 0, 0, -1, 0, 0, 0))
    expect(cd_product(frame[1], frame[2]) == tuple(2 * v for v in frame[6])
           and cd_product(frame[4], frame[5]) == tuple(-2 * v for v in frame[3]),
           "Cayley–Dickson frame orientation")
    zeros = (0,) * 8
    structure = {zeros: zeros}
    for i, vector in enumerate(frame):
        for sign in (-1, 1):
            structure[tuple(2 * sign * x for x in vector)] = tuple(
                sign * int(j == i) for j in range(8))
    table = []
    for x in frame:
        row = []
        for y in frame:
            z = cd_product(x, y)
            expect(z in structure, "integral split table")
            row.append(structure[z])
        table.append(row)
    polynomial = {(0, 1, 2): 1}
    for i, j in combinations(range(8), 2):
        # Frame vectors have been doubled, so a norm value must be divided by four.
        q, remainder = divmod(cd_norm(tuple(a + b for a, b in zip(frame[i], frame[j], strict=True))), 4)
        expect(remainder == 0, "integral off-diagonal norm")
        if q:
            for block in range(3):
                polynomial[block, 3 + 8 * block + i, 3 + 8 * block + j] = -q
    for i, j, k in product(range(8), repeat=3):
        trace, remainder = divmod(cd_product(cd_product(frame[i], frame[j]), frame[k])[0], 4)
        expect(remainder == 0, "integral cyclic trace")
        if trace:
            polynomial[3 + i, 11 + j, 19 + k] = trace
    expect(set(polynomial.values()) == {-1, 1}, "Albert expansion")
    return polynomial, table


def rational_rank(source):
    echelon = {}
    for original in source:
        row = {k: Fraction(v) for k, v in original.items() if v}
        while row:
            key = max(row)
            previous = echelon.get(key)
            if previous is None:
                divisor = row[key]
                echelon[key] = {k: Fraction(v, divisor) for k, v in row.items()}
                break
            factor = -row[key]
            for k, v in previous.items():
                result = row.get(k, 0) + factor * v
                if result == 0:
                    row.pop(k, None)
                else:
                    row[k] = result
    return len(echelon)


def tangent_ranks(polynomial):
    # Assemble columns by multiplying each partial derivative by every coordinate.
    columns = {}
    for target in range(27):
        derivatives = [(tuple(u for u in t if u != target), c)
                       for t, c in polynomial.items() if target in t]
        for source in range(27):
            for quadratic, coefficient in derivatives:
                cubic = tuple(sorted((source, *quadratic)))
                columns.setdefault(cubic, {})[source, target] = coefficient
    equations = list(columns.values())
    results = [rational_rank(equations)]
    for fixed in ((0, 1, 2), (0,), (0, 1)):
        results.append(rational_rank([{(k, i): 1 for k in fixed} for i in range(27)] + equations))
        results.append(rational_rank([{(i, k): 1 for k in fixed} for i in range(27)] + equations))
    expect(results == [651, 677, 677, 668, 668, 677, 677], "exact rational ranks")
    return results


# Inverse dictionary, indexed by Albert coordinate.
INVERSE_SLOTS = (0, 7, 12, 11, 8, 9, 10, 13, 14, 15, 16, 20, 2, 3, 4, 17, 18,
                 19, 5, 1, 24, 22, 21, 23, 25, 26, 6)
D4_NODES = (1, 2, 3, 5)
REFLECTION_PROOF = {
    "P": ((1, 0, 8, 13), (1, 1, 8, 17), (2, 2, 6, 13), (2, 3, 6, 14),
          (5, 0, 8, 13), (5, 1, 6, 12), (5, 1, 8, 17), (5, 3, 6, 14)),
    "R": ((2, 1, 1), (2, 1, 4), (3, 1, 3), (5, 1, 0),
          (5, 1, 1), (5, 2, 1), (5, 2, 4), (5, 3, 3)),
}
EVEN_PROOF = (
    ("EP", 3, 0, 8, 13), ("EP", 3, 0, 9, 14), ("EP", 3, 0, 11, 16), ("EP", 3, 1, 6, 12),
    ("EP", 3, 1, 8, 17), ("EP", 3, 2, 6, 13), ("EP", 3, 2, 9, 21), ("EP", 3, 3, 6, 14),
    ("EP", 3, 4, 11, 26), ("EP", 3, 5, 6, 16), ("EP", 3, 12, 21, 26), ("EP", 5, 0, 8, 13),
    ("EP", 5, 1, 6, 12), ("EP", 5, 1, 8, 17), ("EP", 5, 2, 6, 13),
    ("ER", 1, 0, 5), ("ER", 2, 1, 5), ("ER", 3, 0, 3),
    ("ER", 3, 2, 5), ("ER", 5, 0, 2), ("ER", 5, 3, 0),
)


def explicit_elimination(equations, width, track=False):
    """Sweep left to right on integer lists, optionally tracking row provenance."""
    pivots = {}
    contradiction = None
    for index, (entries, value) in enumerate(equations):
        vector = [0] * (width + 1)
        for column in entries:
            vector[column] ^= 1
        vector[width] = value
        dependency = {index} if track else None
        for k in range(width):
            if not vector[k]:
                continue
            existing = pivots.get(k)
            if existing is None:
                pivots[k] = (vector, [j for j in range(k, width + 1) if vector[j]], dependency)
                break
            _, active, old = existing
            for j in active:
                vector[j] ^= 1
            if track:
                dependency ^= old
        else:
            if vector[width] and contradiction is None:
                contradiction = dependency if track else True
    return pivots, contradiction


def two_ranks(equations, width):
    pivots, odd = explicit_elimination(equations, width)
    return [len(pivots), len(pivots) + int(odd is not None)]


def sign_system(signed, moves, gram, use_even):
    first = int(use_even)
    equations = {}
    if use_even:
        actions = [tuple(moves[0][u] for u in reflection) for reflection in moves]
        inverse = [{u: v for v, u in enumerate(action)} for action in actions]
        p, r = "EP", "ER"
    else:
        actions, inverse = moves, []
        p, r = "P", "R"
    for i in range(first, 6):
        for t in sorted(signed):
            image = tuple(sorted(actions[i][v] for v in t))
            expect(image in signed, "signed action on support")
            equations[(p, i, *t)] = [27 * (i - first) + v for v in t], int(signed[t] != signed[image])
    for i in range(first, 6):
        for j in range(i + (not use_even)):
            for v in range(27):
                u = v
                trail = []
                repeats = 1 if i == j else 2 - gram[i][j]
                for _ in range(repeats):
                    trail.append(27 * (i - first) + u)
                    u = actions[i][u]
                    if use_even:
                        if j != 0:
                            u = inverse[j][u]
                            trail.append(27 * (j - first) + u)
                    else:
                        trail.append(27 * j + u)
                        u = actions[j][u]
                expect(u == v, "closed Coxeter traversal")
                equations[r, i, j, v] = trail, 0
    return equations


def generators(label):
    return set(label[1:2] if label[0] == "P" else label[1:3])


def check_histogram(equations, proof, width):
    expect(len(proof) == len(set(proof)) and all(tag in equations for tag in proof), "XOR row labels")
    rows = [equations[tag] for tag in proof]
    counts = Counter(v for trail, _ in rows for v in trail)
    rhs = sum(b for _, b in rows) % 2
    expect(all(count % 2 == 0 for count in counts.values()) and rhs == 1, "XOR parity histogram")
    expect(two_ranks(rows, width) == [len(proof) - 1, len(proof)], "minimal dependency")


def check_lifting(signed, moves, gram):
    equations = sign_system(signed, moves, gram, False)
    unsigned = [sum(value for tag, (_, value) in equations.items() if tag[:2] == ("P", i))
                for i in range(6)]
    expect(unsigned == [12] * 6, "unlifted sign changes")
    witnesses = []
    subsets = []
    inconsistent = []
    for size in range(1, 7):
        for subset in combinations(range(6), size):
            translate = {k: j for j, k in enumerate(subset)}
            common = [([27 * translate[v // 27] + v % 27 for v in cells], rhs)
                      for tag, (cells, rhs) in equations.items() if generators(tag) <= translate.keys()]
            width = 27 * size
            pivots, illegal = explicit_elimination(common, width)
            rank = len(pivots)
            subsets.append([subset, rank, rank + int(illegal is not None)])
            if illegal:
                inconsistent.append(subset)
            if size == 1:
                expect(illegal is None, "individual involution")
                answer = [0] * width
                for i, (vector, active, _) in sorted(pivots.items(), reverse=True):
                    answer[i] = (vector[width] + sum(answer[j] for j in active if j < width)) % 2
                expect(all(sum(answer[v] for v in trail) % 2 == rhs for trail, rhs in common),
                       "signed reflection action")
                witnesses.append([i for i, b in enumerate(answer) if b])
    expect(inconsistent == [s for s, _, _ in subsets if set(D4_NODES) <= set(s)]
           and [D4_NODES, 102, 103] in subsets and subsets[-1][1:] == [156, 157],
           "parabolic obstruction and ranks")
    proof = [(kind, *tag) for kind, tags in REFLECTION_PROOF.items() for tag in tags]
    expect(len(REFLECTION_PROOF["P"]) == len(REFLECTION_PROOF["R"]) == 8
           and all(generators(tag) <= set(D4_NODES) for tag in proof), "D4 witness scope")
    check_histogram(equations, proof, 162)
    even_equations = sign_system(signed, moves, gram, True)
    # Reverse equation order to derive an obstruction independently of the stored circuit.
    labels = tuple(reversed(even_equations))
    pivots, odd = explicit_elimination([even_equations[tag] for tag in labels], 135, track=True)
    expect(len(pivots) == 129 and odd is not None, "even rank gap")
    check_histogram(even_equations, [labels[i] for i in sorted(odd)], 135)
    check_histogram(even_equations, EVEN_PROOF, 135)
    return {"reflection_row_count": len(equations), "unsigned": unsigned, "individual_signs": witnesses,
            "subsets": subsets, "d4_proof": proof, "even_ranks": [len(pivots), len(pivots) + 1],
            "even_row_count": len(even_equations), "even_proof": EVEN_PROOF}


def torus_directions(triangles, moves):
    # Parameters are a_0,...,a_4,d. Eliminate a_5 using d^3 times the product of all a_i.
    a = [tuple(int(i == j) for j in range(6)) for i in range(5)] + [(-1, -1, -1, -1, -1, -3)]
    b = [(*row[:5], row[5] + 1) for row in a]
    c = [tuple(-x - y - int(k == 5) for k, (x, y) in enumerate(zip(p, q, strict=True)))
         for p, q in combinations(a, 2)]
    chars = a + b + c
    expect(len(set(chars)) == 27 and all(
        all(sum(characters) == 0 for characters in zip(*(chars[u] for u in t), strict=True))
        for t in triangles), "characters in torus parameters")
    ranks = []
    covectors = []
    for s in moves:
        differences = [{j: x - y for j, (x, y) in enumerate(zip(t, chars[s[i]], strict=True))}
                       for i, t in enumerate(chars)]
        ranks.append(rational_rank(differences))
        covectors.append(next(row for row in differences if any(row.values())))
    joint = rational_rank(covectors)
    expect(ranks == [1] * 6 and joint == 6, "joint torus surjectivity")
    return ranks, joint


def math_probe():
    geometry, moves, gram = schlafli()
    polynomial, table = albert_from_cd()
    expect(sorted(INVERSE_SLOTS) == list(range(27)), "slot permutation")
    signed = {tuple(sorted(INVERSE_SLOTS[j] for j in t)): c for t, c in polynomial.items()}
    expect(set(signed) == set(geometry["triangles"]), "tritangent correspondence")
    diagonal = rational_rank([{slot: 1 for slot in t} for t in polynomial])
    expect(diagonal == 21, "diagonal tangent rank")
    reflection_ranks, joint_rank = torus_directions(geometry["triangles"], moves)
    return {"geometry": geometry, "gram": gram, "moves": moves,
            "slots": [INVERSE_SLOTS.index(i) for i in range(27)], "octonion_table": table,
            "cubic": [[*t, c] for t, c in sorted(polynomial.items())], "diagonal_rank": diagonal,
            "reflection_torus_ranks": reflection_ranks, "joint_torus_rank": joint_rank,
            "stabilizer_ranks": tangent_ranks(polynomial), "lifting": check_lifting(signed, moves, gram)}


COMPONENTS = ("README.md", "MANUSCRIPT.md", "verify_cubic_albert_d4.py",
              "independent_oracle.py", "mutate_cubic_albert_d4.py", "verify_bundle.py",
              "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt")


def survey_bundle(root):
    """Inspect every bundle component that is present."""
    for name in COMPONENTS:
        candidate = root.joinpath(name)
        try:
            os.lstat(candidate)
        except FileNotFoundError:
            continue
        except OSError as error:
            raise UnsafePath("inaccessible bundle component") from error
        inspect_path(candidate)


def certificate_targets(root, requested):
    targets = []
    for basename in requested:
        if basename != Path(basename).name:
            raise UnsafePath("certificate basename required")
        targets.append(inspect_path(root.joinpath(basename)))
    return targets


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("."))
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--math", action="store_true")
    actions.add_argument("--emit", action="store_true")
    actions.add_argument("--cases", nargs="+")
    args = parser.parse_args()
    try:
        root = inspect_path(args.root, True)
        inspect_path(Path(__file__))
        survey_bundle(root)
        if args.cases:
            requested = args.cases
        elif args.math or args.emit:
            requested = []
        else:
            requested = ["CERTIFICATES.json"]
        targets = certificate_targets(root, requested)
        observed = math_probe()
        if args.emit:
            sys.stdout.buffer.write(compact_bytes(observed))
        elif args.cases:
            for target in targets:
                try:
                    certificate_probe(target, observed)
                except CertificateFailure:
                    print("CERT-REJECT")
                else:
                    print("PASS")
        else:
            for target in targets:
                certificate_probe(target, observed)
            print("PASS")
    except MathematicalFailure as error:
        print("MATH-REJECT", error)
        return 10
    except CertificateFailure as error:
        print("CERT-REJECT", error)
        return 11
    except UnsafePath as error:
        print("GUARD-REJECT", error)
        return 12
    return 0


if __name__ == "__main__":
    sys.exit(main())
