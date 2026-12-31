"""Construct and check strong edge colourings using integer arithmetic."""

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path


class MathRejection(Exception):
    """A failed mathematical obligation."""


class CertificateRejection(Exception):
    """The certificate bytes differ from the live construction."""


class Checks:
    def __init__(self):
        self.counts = Counter()

    def require(self, condition, reason):
        self.counts["checks"] += 1
        if not condition:
            raise MathRejection(reason)


def normalize(matrix):
    return tuple(tuple(entry ^ row[0] ^ matrix[0][j] ^ matrix[0][0]
                       for j, entry in enumerate(row)) for row in matrix)


def switch(matrix, left, right):
    return tuple(tuple(entry ^ left[i] ^ right[j] for j, entry in enumerate(row))
                 for i, row in enumerate(matrix))


def binary_rank(matrix):
    work = [list(row) for row in matrix]
    pivot = 0
    for j in range(len(work[0])):
        for i in range(pivot, len(work)):
            if work[i][j]:
                work[i], work[pivot] = work[pivot], work[i]
                for k in range(pivot + 1, len(work)):
                    if work[k][j]:
                        work[k] = [x ^ y for x, y in zip(work[k], work[pivot])]
                pivot += 1
                break
    return pivot


def lift_complete(matrix):
    p, q = len(matrix), len(matrix[0])
    offset = 2 * p
    return tuple((2 * i + s, offset + 2 * j + (s ^ matrix[i][j]))
                 for i, j, s in product(range(p), range(q), (0, 1)))


def adjacency(order, edges):
    graph = [[0] * order for _ in range(order)]
    for u, v in edges:
        graph[u][v] = graph[v][u] = 1
    return graph


def verify_lift(matrix, edges, graph, checks):
    p, q = len(matrix), len(matrix[0])
    checks.require(len(edges) == len(set(edges)) == 2 * p * q, "lift edge count")
    for i, j, s in product(range(p), range(q), (0, 1)):
        u, v = edges[2 * (i * q + j) + s]
        checks.require(u == 2 * i + s and v // 2 == p + j
                       and (v % 2 + s) % 2 == matrix[i][j], "lift endpoints")
    degrees = [q] * (2 * p) + [p] * (2 * q)
    checks.require([sum(row) for row in graph] == degrees, "lift degrees")
    checks.require(all(u < 2 * p <= v for u, v in edges), "lift bipartition")


def conflict(graph, first, second):
    return any(u == v or graph[u][v] for u in first for v in second)


def check_coloring(graph, edges, colors, budget, checks):
    checks.require(len(colors) == len(edges), "color coverage")
    checks.require(all(type(c) is int and 0 <= c < budget for c in colors), "color range")
    groups = {}
    for edge, c in zip(edges, colors):
        groups.setdefault(c, []).append(edge)
    checks.require(len(groups) == budget, "palette size")
    for group in groups.values():
        for first, second in combinations(group, 2):
            checks.require(not conflict(graph, first, second), "monochromatic conflict")
            checks.counts["same_color_pairs"] += 1
    checks.counts["colorings"] += 1


def max_induced_matching(graph, edges):
    def extend(candidates):
        best = 0
        while len(candidates) > best:
            edge, *candidates = candidates
            possible = [other for other in candidates if not conflict(graph, edge, other)]
            best = max(best, 1 + extend(possible))
        return best

    return extend(edges)


def diagonal_sheets(matrix, triple):
    """Return left sheets for one triple, or None if its parity fails."""
    if len(triple) != 3 or len({i for i, _ in triple}) != 3 or len({j for _, j in triple}) != 3:
        return None
    b = tuple(tuple(matrix[i][j] ^ matrix[k][j] for k, j in triple) for i, _ in triple)
    if any(b[i][j] != b[j][i] for i, j in combinations(range(3), 2)):
        return None
    if b[0][1] ^ b[1][2] ^ b[2][0] != 1:
        return None
    return (0, 1 ^ b[0][1], 1 ^ b[0][2])


def diagonal_triples(matrix):
    for rows in combinations(range(len(matrix)), 3):
        for cols in permutations(range(len(matrix[0])), 3):
            triple = tuple(zip(rows, cols))
            if diagonal_sheets(matrix, triple) is not None:
                yield triple


def find_rank_witness(matrix, checks):
    """Use a nonsingular anchored minor to find a diagonal triple."""
    for i, k in combinations(range(1, len(matrix)), 2):
        for j, l in combinations(range(1, len(matrix[0])), 2):
            if (matrix[i][j] & matrix[k][l]) ^ (matrix[i][l] & matrix[k][j]):
                for cols in permutations((0, j, l)):
                    triple = tuple(zip((0, i, k), cols))
                    if diagonal_sheets(matrix, triple) is not None:
                        return triple
                checks.require(False, "nonsingular minor has a diagonal")
    checks.require(False, "rank two has a nonsingular minor")


def greedy_packing(triples):
    chosen, used = [], set()
    for triple in triples:
        if used.isdisjoint(triple):
            chosen.append(triple)
            used.update(triple)
    return tuple(chosen)


def exact_packing(triples, q):
    masks = tuple(sum(1 << (i * q + j) for i, j in triple) for triple in triples)

    @lru_cache(maxsize=None)
    def search(candidates):
        if not candidates:
            return ()
        first, *tail = candidates
        skip = search(tuple(tail))
        take = (first,) + search(tuple(other for other in tail if not masks[first] & masks[other]))
        return take if len(take) >= len(skip) else skip

    return tuple(triples[k] for k in search(tuple(range(len(triples)))))


def construct_coloring(matrix, packing, checks):
    p, q = len(matrix), len(matrix[0])
    colors = [-1] * (2 * p * q)
    next_color = 0
    for triple in packing:
        sheets = diagonal_sheets(matrix, triple)
        checks.require(sheets is not None, "packing diagonal parity")
        for (i, j), sheet in zip(triple, sheets):
            checks.require(0 <= i < p and 0 <= j < q, "packing cell range")
            k = 2 * (i * q + j)
            checks.require(colors[k:k + 2] == [-1, -1], "packing edge overlap")
            colors[k + sheet] = next_color
            colors[k + (sheet ^ 1)] = next_color + 1
        next_color += 2
    for k in range(0, len(colors), 2):
        if colors[k] == -1:
            colors[k:k + 2] = [next_color, next_color]
            next_color += 1
    checks.require(next_color == p * q - len(packing), "packing color count")
    return colors, next_color


def switch_check(matrix, edges, checks):
    p, q = len(matrix), len(matrix[0])
    left = tuple((i + 1) % 2 for i in range(p))
    right = tuple(j % 2 for j in range(q))
    switched = switch(matrix, left, right)
    canonical = normalize(switched)
    checks.require(canonical == matrix, "switching normalization")
    checks.require(binary_rank(canonical) == binary_rank(matrix), "switching rank")
    switches = left + right
    image = {(u ^ switches[u // 2], v ^ switches[v // 2]) for u, v in edges}
    checks.require(image == set(lift_complete(switched)), "switching edge image")
    checks.counts["switching_lifts"] += 1


def odd_cycle_check(checks):
    base = tuple((i, (i + 1) % 5) for i in range(5))
    flips = (1, 0, 1, 0, 0)
    signs = tuple(flips[u] ^ flips[v] for u, v in base)
    lifted = tuple((2 * u + s, 2 * v + (s ^ signs[k]))
                   for k, (u, v) in enumerate(base) for s in (0, 1))
    original = {(2 * u + s, 2 * v + s) for u, v in base for s in (0, 1)}
    image = {(u ^ flips[u // 2], v ^ flips[v // 2]) for u, v in lifted}
    checks.require(image == original, "cycle switching image")
    graph = adjacency(10, lifted)
    cycle = tuple(2 * i + flips[i] for i in range(5))
    checks.require(len(set(cycle)) == 5 and len(cycle) % 2 == 1
                   and all(graph[u][v] for u, v in zip(cycle, cycle[1:] + cycle[:1])),
                   "lift odd cycle")
    check_coloring(graph, lifted, [k for k in range(5) for _ in (0, 1)], 5, checks)
    checks.counts["odd_cycle_checks"] += 1


def pattern(rows, cols):
    return normalize(tuple(tuple(int(r != c) for c in cols) for r in rows))


def structured_cases():
    yield "three_by_three", pattern("012", "012"), (((0, 0), (1, 1), (2, 2)),)
    four = tuple(tuple(map(int, row)) for row in ("0000", "0101", "0110", "0000"))
    yield "four_by_four", four, (((0, 2), (1, 0), (2, 1)), ((0, 3), (1, 1), (2, 0)))
    five = tuple(tuple(map(int, row)) for row in ("00000", "01001", "01010", "00101", "01001"))
    triples = (((0, 3), (1, 0), (2, 1)), ((0, 4), (1, 1), (2, 0)),
               ((0, 0), (1, 3), (2, 4)), ((0, 1), (1, 4), (2, 3)))
    yield "five_by_five_three", five, triples[:3]
    yield "five_by_five_four", five, triples
    yield "five_by_five_maximum", five, None
    for name, rows, cols, count in (
        ("six_by_six", "001122", "001122", 4),
        ("five_by_eight", "00112", "00112222", 4),
        ("three_by_twelve", "012", "000011112222", 4),
    ):
        cells = [[(i, j) for i, r in enumerate(rows) for j, c in enumerate(cols) if r == c == t]
                 for t in "012"]
        yield name, pattern(rows, cols), tuple(zip(*cells))[:count]


def analyze(matrix, checks, supplied=None):
    p, q = len(matrix), len(matrix[0])
    rank = binary_rank(matrix)
    edges = lift_complete(matrix)
    graph = adjacency(2 * (p + q), edges)
    verify_lift(matrix, edges, graph, checks)
    switch_check(matrix, edges, checks)

    def construct_and_check(packing):
        colors, budget = construct_coloring(matrix, packing, checks)
        check_coloring(graph, edges, colors, budget, checks)
        return colors

    colors = construct_and_check(())
    alpha = None
    triples = tuple(diagonal_triples(matrix))
    greedy = greedy_packing(triples)
    if rank <= 1:
        alpha = max_induced_matching(graph, edges)
        checks.require(alpha == 2, "low-rank induced matching maximum")
        checks.require(not triples, "low-rank diagonal exclusion")
        checks.require(len(edges) == p * q * alpha, "low-rank sharp lower bound")
    else:
        anchored = find_rank_witness(matrix, checks)
        checks.require(anchored in triples, "anchored diagonal witness")
        construct_and_check((anchored,))
        checks.require(bool(greedy), "positive greedy packing")
        construct_and_check(greedy)

    packing = supplied if supplied is not None else exact_packing(triples, q)
    checks.require(all(triple in triples for triple in packing), "packing witness membership")
    if supplied is None:
        checks.require(len(greedy) <= len(packing) <= p * q // 3, "maximum packing bounds")
    else:
        checks.require(len(packing) >= 1, "structured packing is positive")
    if packing:
        colors = construct_and_check(packing)
    return {"rank": rank, "maximum_induced_matching": alpha, "diagonal_count": len(triples),
            "greedy_size": len(greedy), "packing": packing, "colors": colors}


def normalized_matrices(p, q):
    for word in product((0, 1), repeat=(p - 1) * (q - 1)):
        yield ((0,) * q,) + tuple((0,) + word[i * (q - 1):(i + 1) * (q - 1)]
                                  for i in range(p - 1))


def rank_count(m, n, r):
    numerator, denominator = 1, 1
    for i in range(r):
        numerator *= ((1 << m) - (1 << i)) * ((1 << n) - (1 << i))
        denominator *= (1 << r) - (1 << i)
    return numerator // denominator


def validator_controls(checks):
    # Pair of disjoint edges bridged by the middle edge of a four-vertex path.
    path = ((0, 1), (1, 2), (2, 3))
    graph = adjacency(4, path)
    for colors, budget, reason in (
        ([0, 0, 1], 2, "monochromatic conflict"),
        ([0, 1, 0], 2, "monochromatic conflict"),
        ([0, 1], 3, "color coverage"),
        ([0, 1, 3], 3, "color range"),
        ([0, 1, -1], 3, "color range"),
        ([0, 1, True], 3, "color range"),
        ([0, 1, 2], 4, "palette size"),
    ):
        try:
            check_coloring(graph, path, colors, budget, checks)
        except MathRejection as rejection:
            checks.require(str(rejection) == reason, "validator rejects for the wrong reason")
        else:
            checks.require(False, "validator accepts a bad coloring")
    check_coloring(graph, path, [0, 1, 2], 3, checks)


def verify():
    checks = Checks()
    validator_controls(checks)
    odd_cycle_check(checks)
    exhaustive = []
    for p, q in ((1, 1), (1, 4), (4, 1), (2, 2), (3, 3), (3, 4), (4, 4)):
        records = []
        census = Counter()
        seen = set()
        for matrix in normalized_matrices(p, q):
            checks.require(matrix not in seen, "matrix enumeration uniqueness")
            checks.require(len(matrix) == p and all(len(row) == q for row in matrix)
                           and not any(matrix[0]) and not any(row[0] for row in matrix),
                           "matrix enumeration normalization")
            seen.add(matrix)
            record = analyze(matrix, checks)
            records.append({"matrix": matrix, **record})
            census[record["rank"]] += 1
        checks.require(len(seen) == 1 << ((p - 1) * (q - 1)), "matrix enumeration completeness")
        expected = {r: rank_count(p - 1, q - 1, r) for r in range(min(p, q))}
        checks.require(census == expected, "binary rank census")
        checks.counts["matrices"] += len(records)
        checks.counts["rank_at_most_one"] += census[0] + census[1]
        checks.counts["rank_at_least_two"] += len(records) - census[0] - census[1]
        exhaustive.append({"dimensions": [p, q], "records": records})
    structured = []
    for name, matrix, packing in structured_cases():
        record = analyze(matrix, checks, packing)
        checks.require(record["rank"] >= 2, "structured rank")
        if packing is None:
            checks.require(record["greedy_size"] == 5 and len(record["packing"]) == 6,
                           "exact packing improves greedy")
        structured.append({"name": name, "matrix": matrix, **record})
        checks.counts["structured"] += 1
    return {"format": 1, "exhaustive": exhaustive, "structured": structured}, dict(checks.counts)


def encode(document):
    return (json.dumps(document, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def check_certificate(expected_bytes, received_bytes):
    if received_bytes != expected_bytes:
        raise CertificateRejection("certificate differs from the live construction")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--check", action="store_true")
    actions.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).with_name("CERTIFICATES.json")
    try:
        document, counts = verify()
        contents = encode(document)
        if args.write:
            path.write_bytes(contents)
        else:
            check_certificate(contents, path.read_bytes())
    except (MathRejection, CertificateRejection, OSError) as error:
        parser.exit(1, f"verification rejected: {error}\n")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
