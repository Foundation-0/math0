"""Exact Picard, Zorn, and signed lifting verifier."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
import os
from pathlib import Path
import stat
import sys


class MathReject(Exception):
    pass


class CertReject(Exception):
    pass


class GuardReject(Exception):
    pass


def require(condition, claim):
    if not condition:
        raise MathReject(claim)


def audit_path(path, directory=False):
    if ".." in path.parts:
        raise GuardReject("parent traversal")
    path = Path.cwd().joinpath(path)
    try:
        for ancestor in reversed(path.parents):
            if not stat.S_ISDIR(os.lstat(ancestor).st_mode):
                raise GuardReject("ancestor is not a directory")
        mode = os.lstat(path).st_mode
    except OSError as error:
        raise GuardReject("unavailable path") from error
    test = stat.S_ISDIR if directory else stat.S_ISREG
    if not test(mode):
        raise GuardReject("unexpected file type")
    return path


def reject_float(token):
    raise CertReject("noninteger JSON number")


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def certificate_probe(path, derived):
    try:
        raw = path.read_bytes()
        supplied = json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
        if raw != canonical(supplied) or raw != canonical(derived):
            raise CertReject("certificate differs from the exact reconstruction")
    except CertReject:
        raise
    except (UnicodeError, ValueError, RecursionError, OSError) as error:
        raise CertReject("invalid UTF-8 or JSON") from error


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def intersection(x, y):
    return x[0] * y[0] - dot(x[1:], y[1:])


def add(x, y, multiple=1):
    return tuple(a + multiple * b for a, b in zip(x, y, strict=True))


def unit(size, index):
    return tuple(int(i == index) for i in range(size))


def cliques(graph, size, candidates):
    if size == 0:
        yield ()
        return
    for first in sorted(candidates):
        tail = {j for j in candidates & graph[first] if j > first}
        if len(tail) >= size - 1:
            for rest in cliques(graph, size - 1, tail):
                yield (first, *rest)


def picard():
    h, *e = [unit(7, i) for i in range(7)]
    anticanonical = (3, -1, -1, -1, -1, -1, -1)
    pairs = list(combinations(range(6), 2))
    lines = e + [add(add(anticanonical, h, -1), x) for x in e]
    lines += [add(add(h, e[i], -1), e[j], -1) for i, j in pairs]
    require(len(set(lines)) == 27, "distinct line classes")
    require(all(intersection(x, x) == -1 and intersection(x, anticanonical) == 1
                for x in lines), "line self-intersection and degree")
    v = set(range(27))
    graph = [{j for j in v if intersection(x, lines[j]) == 1} for x in lines]
    skew = [{j for j in v if intersection(x, lines[j]) == 0} for x in lines]
    for adjacency, degree, common, other in ((graph, 10, 1, 5), (skew, 16, 10, 8)):
        require(all(len(row) == degree for row in adjacency), "graph degree")
        require(all(len(adjacency[i] & adjacency[j]) == (common if j in adjacency[i] else other)
                    for i, j in combinations(v, 2)), "graph common neighbours")
    triangles = list(cliques(graph, 3, v))
    sixes = list(cliques(skew, 6, v))
    require(len(sixes) == 72 and not list(cliques(skew, 7, v)), "clique counts")
    require(all(add(add(lines[i], lines[j]), lines[k]) == anticanonical
                for i, j, k in triangles), "tritangent divisors")
    doubles = [(i, j) for (i, a), (j, b) in combinations(enumerate(sixes), 2)
               if not set(a) & set(b) and all(len(graph[x] & set(b)) == 5 for x in a)
               and all(len(graph[y] & set(a)) == 5 for y in b)]
    require(sorted(x for pair in doubles for x in pair) == list(range(72)),
            "double six partners")
    roots = [add(e[i], e[i + 1], -1) for i in range(5)] + [(1, -1, -1, -1, 0, 0, 0)]
    weights = [add(tuple(3 * a for a in x), anticanonical, -1) for x in lines]
    all_roots = {add(lines[i], lines[j], -1) for i in v for j in skew[i]}
    require(len(all_roots) == 72 and set(roots) <= all_roots, "root enumeration")
    require(all(intersection(r, r) == -2 and intersection(r, anticanonical) == 0
                for r in all_roots), "root norms and degrees")
    require(all(abs(intersection(r, w)) in (0, 3) for r in all_roots for w in weights),
            "minuscule pairings")
    require(all(intersection(w, w) == -12 and intersection(w, anticanonical) == 0
                for w in weights), "weight norms and degrees")
    gram = [[-intersection(a, b) for b in roots] for a in roots]
    require(rank_q([dict(enumerate(r)) for r in roots]) == 6
            and rank_q([dict(enumerate(w)) for w in weights]) == 6, "root and weight spans")
    require({(i, j) for i, j in combinations(range(6), 2) if gram[i][j] == -1}
            == {(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)}
            and all(gram[i][j] in (0, -1) for i, j in combinations(range(6), 2)), "E6 diagram")
    moves = [tuple(lines.index(add(x, r, intersection(x, r))) for x in lines) for r in roots]
    identity = tuple(range(27))
    parity = {identity: 0}
    queue = [identity]
    for g in queue:
        for s in moves:
            gs = tuple(g[i] for i in s)
            if gs not in parity:
                parity[gs] = 1 - parity[g]
                queue.append(gs)
            require(parity[gs] != parity[g], "Weyl parity")
    sizes = [len(queue), sum(p == 0 for p in parity.values())]
    require(sizes == [51840, 25920] and {g[0] for g in queue} == v, "Weyl order and orbit")
    geometry = {"line_count": len(lines), "meeting_edges": sum(map(len, graph)) // 2,
                "skew_edges": sum(map(len, skew)) // 2, "triangles": triangles, "sixes": sixes,
                "double_sixes": doubles, "root_count": len(all_roots), "orders": sizes}
    return geometry, moves, gram, lines, roots


def cross(x, y):
    return tuple(x[(i + 1) % 3] * y[(i + 2) % 3] - x[(i + 2) % 3] * y[(i + 1) % 3]
                 for i in range(3))


def zorn(x, y):
    a, u, v, b = x[0], x[1:4], x[4:7], x[7]
    c, w, z, d = y[0], y[1:4], y[4:7], y[7]
    vw, uw = cross(v, z), cross(u, w)
    return (a * c + dot(u, z), *add(add(tuple(a * q for q in w), u, d), vw, -1),
            *add(add(tuple(c * q for q in v), z, b), uw), b * d + dot(v, w))


def oct_norm(x):
    return x[0] * x[7] - dot(x[1:4], x[4:7])


def albert():
    basis = [unit(8, i) for i in range(8)]
    table = [[zorn(x, y) for y in basis] for x in basis]
    require(table[1][2] == basis[6] and table[4][5] == tuple(-v for v in basis[3]),
            "oriented octonion frame")
    samples = basis + [add(x, y) for x, y in combinations(basis, 2)]
    require(all(oct_norm(zorn(x, y)) == oct_norm(x) * oct_norm(y)
                for x, y in product(samples, repeat=2)), "composition norm")
    terms = {(0, 1, 2): 1}
    for d in range(3):
        for i, j in combinations(range(8), 2):
            coefficient = -oct_norm(add(basis[i], basis[j]))
            if coefficient:
                terms[d, 3 + 8 * d + i, 3 + 8 * d + j] = coefficient
    for i, j, k in product(range(8), repeat=3):
        p = zorn(table[i][j], basis[k])
        if p[0] + p[7]:
            terms[3 + i, 11 + j, 19 + k] = p[0] + p[7]
    require(set(terms.values()) == {-1, 1}, "cubic support and coefficients")
    return terms, table


def rank_q(rows):
    pivots = {}
    for row in rows:
        row = {i: Fraction(x) for i, x in row.items() if x}
        while row:
            i = min(row)
            if i not in pivots:
                inverse = Fraction(1, row[i])
                pivots[i] = {j: x * inverse for j, x in row.items()}
                break
            scale = row[i]
            for j, x in pivots[i].items():
                value = row.get(j, 0) - scale * x
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    return len(pivots)


def stabilizers(terms):
    equations = defaultdict(Counter)
    for triple, coefficient in terms.items():
        for i in triple:
            rest = tuple(k for k in triple if k != i)
            for j in range(27):
                equations[tuple(sorted((*rest, j)))][27 * i + j] += coefficient
    rows = list(equations.values())
    ranks = [rank_q(rows)]
    for point in ((0, 1, 2), (0,), (0, 1)):
        for dual in (False, True):
            fixed = [{27 * j + i if dual else 27 * i + j: 1 for j in point} for i in range(27)]
            ranks.append(rank_q(rows + fixed))
    require(ranks == [651, 677, 677, 668, 668, 677, 677], "tangent and stabilizer ranks")
    return ranks


SLOTS = (0, 19, 12, 13, 14, 18, 26, 1, 4, 5, 6, 3,
         2, 7, 8, 9, 10, 15, 16, 17, 11, 22, 21, 23, 20, 24, 25)

D4 = (1, 2, 3, 5)
D4_PROOF = (
    ("P", 1, 0, 8, 13), ("P", 1, 1, 8, 17), ("P", 2, 2, 6, 13), ("P", 2, 3, 6, 14),
    ("P", 5, 0, 8, 13), ("P", 5, 1, 6, 12), ("P", 5, 1, 8, 17), ("P", 5, 3, 6, 14),
    ("R", 2, 1, 1), ("R", 2, 1, 4), ("R", 3, 1, 3), ("R", 5, 1, 0),
    ("R", 5, 1, 1), ("R", 5, 2, 1), ("R", 5, 2, 4), ("R", 5, 3, 3),
)
EVEN_PROOF = (
    ("EP", 3, 0, 8, 13), ("EP", 3, 0, 9, 14), ("EP", 3, 0, 11, 16), ("EP", 3, 1, 6, 12),
    ("EP", 3, 1, 8, 17), ("EP", 3, 2, 6, 13), ("EP", 3, 2, 9, 21), ("EP", 3, 3, 6, 14),
    ("EP", 3, 4, 11, 26), ("EP", 3, 5, 6, 16), ("EP", 3, 12, 21, 26), ("EP", 5, 0, 8, 13),
    ("EP", 5, 1, 6, 12), ("EP", 5, 1, 8, 17), ("EP", 5, 2, 6, 13),
    ("ER", 1, 0, 5), ("ER", 2, 1, 5), ("ER", 3, 0, 3), ("ER", 3, 2, 5), ("ER", 5, 0, 2),
    ("ER", 5, 3, 0),
)


def reduce_bits(rows, shortest=False):
    """Return coefficient pivots and the first odd dependency, with provenance."""
    pivots = {}
    contradiction = None
    for index, (bits, rhs) in enumerate(rows):
        provenance = 1 << index
        while bits:
            lead = bits & -bits
            if lead not in pivots:
                pivots[lead] = bits, rhs, provenance
                break
            existing, value, trace = pivots[lead]
            bits ^= existing
            rhs ^= value
            provenance ^= trace
        if not bits and rhs and (contradiction is None or
                                 (shortest and provenance.bit_count() < contradiction.bit_count())):
            contradiction = provenance
    return pivots, contradiction


def ranks_bits(rows):
    pivots, contradiction = reduce_bits(rows)
    return [len(pivots), len(pivots) + int(contradiction is not None)]


def solution(rows, columns):
    pivots, contradiction = reduce_bits(rows)
    require(contradiction is None, "single involution consistency")
    answer = 0
    for lead, (bits, rhs, _) in sorted(pivots.items(), reverse=True):
        if (bits & answer).bit_count() % 2 != rhs:
            answer |= lead
    require(all((bits & answer).bit_count() % 2 == rhs for bits, rhs in rows), "explicit lift")
    return [u for u in range(columns) if answer & (1 << u)]


def preservation(coefficients, moves, first, prefix):
    rows = {}
    for i in range(first, len(moves)):
        for t, coefficient in coefficients.items():
            target = tuple(sorted(moves[i][u] for u in t))
            require(target in coefficients, "permutation preserves support")
            bits = sum(1 << (27 * (i - first) + u) for u in t)
            rows[(prefix, i, *t)] = bits, int(coefficient != coefficients[target])
    return rows


def reflection_rows(coefficients, moves, gram):
    rows = preservation(coefficients, moves, 0, "P")
    for i in range(6):
        for j in range(i + 1):
            word = (i, i) if i == j else (i, j) * (2 - gram[i][j])
            for start in range(27):
                u, bits = start, 0
                for k in word:
                    bits ^= 1 << (27 * k + u)
                    u = moves[k][u]
                require(u == start, "reflection word")
                rows["R", i, j, start] = bits, 0
    return rows


def scope(label):
    return {label[1]} if label[0] == "P" else {label[1], label[2]}


def parity_proof(rows, labels, expected_rhs=1):
    bits = rhs = 0
    require(len(set(labels)) == len(labels) and all(label in rows for label in labels), "proof labels")
    for label in labels:
        coefficient, value = rows[label]
        bits ^= coefficient
        rhs ^= value
    require(bits == 0 and rhs == expected_rhs, "odd XOR")


def even_rows(coefficients, moves, gram):
    even = [tuple(moves[0][s[u]] for u in range(27)) for s in moves]
    inverses = [tuple(g.index(u) for u in range(27)) for g in even]
    rows = preservation(coefficients, even, 1, "EP")
    for i in range(1, 6):
        for j in range(i):
            for start in range(27):
                u, bits = start, 0
                for _ in range(2 - gram[i][j]):
                    bits ^= 1 << (27 * (i - 1) + u)
                    u = even[i][u]
                    if j:
                        u = inverses[j][u]
                        bits ^= 1 << (27 * (j - 1) + u)
                require(u == start, "even word")
                rows["ER", i, j, start] = bits, 0
    return rows


def lifting(coefficients, moves, gram):
    rows = reflection_rows(coefficients, moves, gram)
    unsigned = [sum(b for label, (_, b) in rows.items() if label[:2] == ("P", i))
                for i in range(6)]
    require(unsigned == [12] * 6, "raw sign disagreements")
    singles = []
    for i in range(6):
        local = [(bits >> (27 * i), b) for label, (bits, b) in rows.items() if scope(label) == {i}]
        singles.append(solution(local, 27))
    subsets = []
    minimal = []
    for size in range(1, 7):
        for indices in combinations(range(6), size):
            local = [row for label, row in rows.items() if scope(label) <= set(indices)]
            ranks = ranks_bits(local)
            subsets.append([indices, *ranks])
            if ranks[0] != ranks[1] and not any(set(old) <= set(indices) for old in minimal):
                minimal.append(indices)
    require(minimal == [D4] and (D4, 102, 103) in map(tuple, subsets)
            and subsets[-1][1:] == [156, 157], "Coxeter ranks and minimal parabolic")
    require(len(D4_PROOF) == 16 and sum(label[0] == "P" for label in D4_PROOF) == 8
            and all(scope(label) <= set(D4) for label in D4_PROOF), "D4 proof shape")
    parity_proof(rows, D4_PROOF)
    local = [label for label in rows if scope(label) <= set(D4)]
    _, dependency = reduce_bits([rows[label] for label in local], shortest=True)
    require(dependency is not None
            and {label for i, label in enumerate(local) if dependency & (1 << i)} == set(D4_PROOF),
            "derived D4 elimination dependency")
    require(ranks_bits([rows[label] for label in D4_PROOF]) == [15, 16], "D4 proof circuit")
    even = even_rows(coefficients, moves, gram)
    even_rank = ranks_bits(even.values())
    require(even_rank == [129, 130], "even subgroup ranks")
    _, witness = reduce_bits(even.values())
    proof = [label for i, label in enumerate(even) if witness & (1 << i)]
    parity_proof(even, proof)
    require(set(proof) == set(EVEN_PROOF), "derived even elimination dependency")
    require(ranks_bits([even[label] for label in proof]) == [len(proof) - 1, len(proof)],
            "even proof circuit")
    return {"reflection_row_count": len(rows), "unsigned": unsigned, "individual_signs": singles,
            "subsets": subsets, "d4_proof": D4_PROOF, "even_ranks": even_rank,
            "even_row_count": len(even), "even_proof": proof}


def math_probe():
    geometry, moves, gram, lines, roots = picard()
    terms, table = albert()
    triangles = geometry["triangles"]
    line_terms = [tuple(sorted(SLOTS[i] for i in t)) for t in triangles]
    require(sorted(SLOTS) == list(range(27)) and set(line_terms) == terms.keys(), "line-slot bijection")
    diagonal_rank = rank_q([{j: 1 for j in t} for t in triangles])
    require(diagonal_rank == 21, "diagonal rank")
    characters = [tuple(intersection(x, r) for r in roots) for x in lines]
    require(len(set(characters)) == 27 and all(
        not any(sum(characters[u][i] for u in t) for i in range(6)) for t in triangles),
        "distinct weight characters with zero-sum triples")
    directions = [[add(characters[u], characters[s[u]], -1) for u in range(27)] for s in moves]
    reflection_ranks = [rank_q([dict(enumerate(v)) for v in family]) for family in directions]
    joint_rank = rank_q([dict(enumerate(v)) for family in directions for v in family])
    require(reflection_ranks == [1] * 6 and joint_rank == 6, "simultaneous torus directions")
    coefficients = {t: terms[image] for t, image in zip(triangles, line_terms, strict=True)}
    return {"geometry": geometry, "gram": gram, "moves": moves, "slots": SLOTS,
            "octonion_table": table, "cubic": [[*t, terms[t]] for t in sorted(terms)],
            "diagonal_rank": diagonal_rank, "reflection_torus_ranks": reflection_ranks,
            "joint_torus_rank": joint_rank, "stabilizer_ranks": stabilizers(terms),
            "lifting": lifting(coefficients, moves, gram)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("."))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--math", action="store_true")
    mode.add_argument("--emit", action="store_true")
    mode.add_argument("--cases", nargs="+")
    args = parser.parse_args()
    try:
        root = audit_path(args.root, directory=True)
        audit_path(Path(__file__))
        for filename in ("README.md", "MANUSCRIPT.md", "verify_cubic_albert_d4.py",
                         "independent_oracle.py", "mutate_cubic_albert_d4.py", "verify_bundle.py",
                         "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt"):
            candidate = root.joinpath(filename)
            try:
                os.lstat(candidate)
            except FileNotFoundError:
                continue
            except OSError as error:
                raise GuardReject("inaccessible bundle component") from error
            audit_path(candidate)
        names = args.cases or ([] if args.math or args.emit else ["CERTIFICATES.json"])
        if any(Path(name).name != name for name in names):
            raise GuardReject("certificate must be a direct child")
        paths = [audit_path(root.joinpath(name)) for name in names]
        derived = math_probe()
        if args.emit:
            sys.stdout.buffer.write(canonical(derived))
        elif args.cases:
            for path in paths:
                try:
                    certificate_probe(path, derived)
                except CertReject:
                    print("CERT-REJECT")
                else:
                    print("PASS")
        else:
            for path in paths:
                certificate_probe(path, derived)
            print("PASS")
    except (MathReject, CertReject, GuardReject) as error:
        code, label = {MathReject: (10, "MATH-REJECT"), CertReject: (11, "CERT-REJECT"),
                       GuardReject: (12, "GUARD-REJECT")}[type(error)]
        print(label, error)
        return code
    return 0


if __name__ == "__main__":
    sys.exit(main())
