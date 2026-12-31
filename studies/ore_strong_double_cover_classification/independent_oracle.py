"""Rebuild the evidence using row spaces and the square of the line graph."""

import argparse
import json
from collections import Counter
from functools import cache
from pathlib import Path


class MathRejection(Exception):
    """An independently checked mathematical claim failed."""


class CertificateRejection(Exception):
    """A malformed or mathematically invalid certificate."""


class Ledger:
    def __init__(self):
        self.totals = Counter()

    def test(self, condition, reason):
        self.totals["checks"] += 1
        if not condition:
            raise MathRejection(reason)


def rank_by_span(matrix):
    span = {0}
    for row in matrix:
        word = sum(bit << index for index, bit in enumerate(row))
        span = span | {old ^ word for old in span}
    return len(span).bit_length() - 1


def rank_by_elimination(matrix):
    # A separate method from rank_by_span: reduce integer row bitmasks to echelon form.
    rows = [sum(bit << j for j, bit in enumerate(row)) for row in matrix]
    rank = 0
    for column in range(len(matrix[0])):
        pivot = next((k for k in range(rank, len(rows)) if rows[k] >> column & 1), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for k in range(len(rows)):
            if k != rank and rows[k] >> column & 1:
                rows[k] ^= rows[rank]
        rank += 1
    return rank


def gauge(matrix):
    # Clear whole columns first, then clear whole rows.
    columns = list(zip(*matrix))
    cleared = [tuple((bit + col[0]) % 2 for bit in col) for col in columns]
    return tuple(tuple((bit + row[0]) % 2 for bit in row) for row in zip(*cleared))


def complete_edges(matrix):
    p, q = len(matrix), len(matrix[0])
    edges = []
    for left in range(2 * p):
        i, s = divmod(left, 2)
        for right in range(2 * p, 2 * (p + q)):
            j, t = divmod(right - 2 * p, 2)
            if (s + t) % 2 == matrix[i][j]:
                edges.append((2 * (i * q + j) + s, left, right))
    return tuple((u, v) for _, u, v in sorted(edges))


def set_bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def line_square(order, edges):
    incident = [0] * order
    for k, (u, v) in enumerate(edges):
        incident[u] |= 1 << k
        incident[v] |= 1 << k
    line = tuple((incident[u] | incident[v]) ^ (1 << k) for k, (u, v) in enumerate(edges))
    square = []
    for k, neighbors in enumerate(line):
        ball = neighbors | (1 << k)
        for j in set_bits(neighbors):
            ball |= line[j]
        square.append(ball)
    return tuple(square)


def validate_colors(square, colors, budget, ledger):
    ledger.test(len(colors) == len(square), "color coverage")
    occupied = {}
    for index, color in enumerate(colors):
        ledger.test(type(color) is int and 0 <= color < budget, "color range")
        previous = occupied.get(color, 0)
        ledger.test(previous & square[index] == 0, "monochromatic line-square conflict")
        ledger.totals["same_color_pairs"] += previous.bit_count()
        occupied[color] = previous | (1 << index)
    ledger.test(len(occupied) == budget, "palette size")
    ledger.totals["colorings"] += 1


def maximum_clique(compatible):
    @cache
    def clique(available):
        if available == 0:
            return 0
        bit = available & -available
        k = bit.bit_length() - 1
        remainder = available ^ bit
        return max(clique(remainder), 1 + clique(remainder & compatible[k]))

    return clique((1 << len(compatible)) - 1)

def triangles(compatible, q, ledger):
    witnesses = {}
    for a, adjacent in enumerate(compatible):
        later = adjacent & ~((1 << (a + 1)) - 1)
        for b in set_bits(later):
            common = later & compatible[b] & ~((1 << (b + 1)) - 1)
            for c in set_bits(common):
                triple = tuple(divmod(k // 2, q) for k in (a, b, c))
                ledger.test(len({i for i, _ in triple}) == len({j for _, j in triple}) == 3,
                            "triangle projects to a diagonal")
                witnesses.setdefault(triple, (a, b, c))
    return witnesses


def mask_of(triple, q):
    return sum(1 << (i * q + j) for i, j in triple)


def largest_packing(witnesses, q):
    # Each key is the union of cells covered by some packing.
    unions = {0: ()}
    for triple in sorted(witnesses):
        cells = mask_of(triple, q)
        for used, packing in tuple(unions.items()):
            if used & cells == 0:
                unions.setdefault(used | cells, packing + (triple,))
    return max(unions.values(), key=len)


def greedy_diagonals(witnesses, q):
    occupied = 0
    packing = []
    for triple in sorted(witnesses):
        cells = mask_of(triple, q)
        if occupied & cells == 0:
            packing.append(triple)
            occupied |= cells
    return tuple(packing)


def palette(p, q, packing, witnesses, ledger):
    classes = []
    used = set()
    for triple in packing:
        ledger.test(triple in witnesses, "packing witness membership")
        first = set(witnesses[triple])
        second = {k ^ 1 for k in first}
        ledger.test(used.isdisjoint(first | second), "packing edge overlap")
        classes.extend((first, second))
        used.update(first | second)
    for k in range(0, 2 * p * q, 2):
        if k not in used:
            classes.append({k, k + 1})
    ledger.test(len(classes) == p * q - len(packing), "packing color count")
    colors = [-1] * (2 * p * q)
    for color, group in enumerate(classes):
        for k in group:
            colors[k] = color
    return colors, len(classes)


def test_switch(matrix, edges, ledger):
    p, q = len(matrix), len(matrix[0])
    flips = tuple(int(i % 2 == 0) for i in range(p)) + tuple(j % 2 for j in range(q))
    changed = tuple(tuple((bit + flips[i] + flips[p + j]) % 2 for j, bit in enumerate(row))
                    for i, row in enumerate(matrix))
    restored = gauge(changed)
    ledger.test(restored == matrix, "switching normalization")
    ledger.test(rank_by_span(restored) == rank_by_span(matrix), "switching rank")
    perm = tuple(2 * i + (sheet + f) % 2
                 for i, f in enumerate(flips) for sheet in range(2))
    image = {(perm[u], perm[v]) for u, v in edges}
    ledger.test(image == set(complete_edges(changed)), "switching edge image")
    ledger.totals["switching_lifts"] += 1


def odd_cycle_case(ledger):
    flips = (1, 0, 1, 0, 0)
    edges = []
    for u in range(5):
        v = (u + 1) % 5
        for sheet in range(2):
            next_sheet = (sheet + flips[u] + flips[v]) % 2
            edges.append((2 * u + sheet, 2 * v + next_sheet))
    # The two images of each vertex under sheet relabelling.
    permutation = (1, 0, 2, 3, 5, 4, 6, 7, 8, 9)
    ledger.test({(permutation[u], permutation[v]) for u, v in edges}
                == {(2 * i + s, 2 * ((i + 1) % 5) + s)
                    for i in range(5) for s in range(2)}, "cycle switching image")
    cycle = (1, 2, 5, 6, 8)
    ledger.test(len(set(cycle)) == 5 and len(cycle) % 2 == 1 and
                set(zip(cycle, cycle[1:] + cycle[:1])).issubset(edges), "lift odd cycle")
    validate_colors(line_square(10, edges), [k // 2 for k in range(10)], 5, ledger)
    ledger.totals["odd_cycle_checks"] += 1


def validation_controls(ledger):
    edges = ((0, 1), (1, 2), (2, 3))
    square = line_square(4, edges)
    bad = (((0, 0, 1), 2, "monochromatic line-square conflict"),
           ((0, 1, 0), 2, "monochromatic line-square conflict"),
           ((0, 1), 3, "color coverage"), ((0, 1, 3), 3, "color range"),
           ((0, 1, -1), 3, "color range"), ((0, 1, True), 3, "color range"),
           ((0, 1, 2), 4, "palette size"))
    for colors, budget, reason in bad:
        try:
            validate_colors(square, colors, budget, ledger)
        except MathRejection as fault:
            ledger.test(str(fault) == reason, "validator rejects for the wrong reason")
        else:
            ledger.test(False, "validator accepts a bad coloring")
    validate_colors(square, (0, 1, 2), 3, ledger)


def scrutinize(matrix, ledger, prescribed=None):
    p, q = len(matrix), len(matrix[0])
    rank = rank_by_span(matrix)
    edges = complete_edges(matrix)
    ledger.test(len(edges) == 2 * p * q and len(set(edges)) == len(edges), "lift edge count")
    ledger.test(all(u < 2 * p <= v for u, v in edges), "lift bipartition")
    for k, (u, v) in enumerate(edges):
        i, j = divmod(k // 2, q)
        ledger.test((u // 2, v // 2 - p, u % 2) == (i, j, k % 2)
                    and u % 2 ^ v % 2 == matrix[i][j], "lift endpoints")
    incidence = Counter(v for edge in edges for v in edge)
    ledger.test(tuple(incidence[k] for k in range(2 * (p + q)))
                == (q,) * (2 * p) + (p,) * (2 * q), "lift degrees")
    test_switch(matrix, edges, ledger)
    square = line_square(2 * (p + q), edges)
    universe = (1 << len(edges)) - 1
    compatible = tuple(universe ^ ball for ball in square)
    witnesses = triangles(compatible, q, ledger)
    greedy = greedy_diagonals(witnesses, q)

    def build_and_test(packing):
        colors, budget = palette(p, q, packing, witnesses, ledger)
        validate_colors(square, colors, budget, ledger)

    build_and_test(())
    alpha = None
    if rank < 2:
        alpha = maximum_clique(compatible)
        ledger.test(alpha == 2 and 2 * p * q == alpha * p * q, "low-rank induced matching maximum")
        ledger.test(not witnesses, "low-rank diagonal exclusion")
    else:
        anchored = [triple for triple in witnesses
                    if triple[0][0] == 0 and any(j == 0 for _, j in triple)]
        ledger.test(bool(anchored), "anchored diagonal witness")
        build_and_test((min(anchored),))
        ledger.test(bool(greedy), "positive greedy packing")
        build_and_test(greedy)
    best = largest_packing(witnesses, q) if prescribed is None else prescribed
    if prescribed is None:
        ledger.test(len(greedy) <= len(best) <= p * q // 3, "maximum packing bounds")
    else:
        ledger.test(rank >= 2 and len(best) >= 1, "structured packing is positive")
    if best:
        build_and_test(best)
    return {"matrix": matrix, "rank": rank, "maximum_induced_matching": alpha,
            "diagonal_count": len(witnesses), "greedy_size": len(greedy),
            "packing_size": len(best), "witnesses": witnesses, "square": square}


def example_cases():
    samples = (
        ("three_by_three", ("000", "001", "010"), (((0, 0), (1, 1), (2, 2)),)),
        ("four_by_four", ("0000", "0101", "0110", "0000"),
         (((0, 2), (1, 0), (2, 1)), ((0, 3), (1, 1), (2, 0)))),
    )
    five = ("00000", "01001", "01010", "00101", "01001")
    packing = (((0, 3), (1, 0), (2, 1)), ((0, 4), (1, 1), (2, 0)),
               ((0, 0), (1, 3), (2, 4)), ((0, 1), (1, 4), (2, 3)))
    samples += (("five_by_five_three", five, packing[:3]), ("five_by_five_four", five, packing))
    for name, bits, chosen in samples:
        yield name, tuple(tuple(int(c) for c in row) for row in bits), chosen
    yield "five_by_five_maximum", tuple(tuple(map(int, row)) for row in five), None
    for name, r, c in (("six_by_six", (2, 2, 2), (2, 2, 2)),
                       ("five_by_eight", (2, 2, 1), (2, 2, 4)),
                       ("three_by_twelve", (1, 1, 1), (4, 4, 4))):
        rows = tuple(t for t in range(3) for _ in range(r[t]))
        cols = tuple(t for t in range(3) for _ in range(c[t]))
        matrix = tuple(tuple(int(i != j and i != 0 and j != 0) for j in cols) for i in rows)
        diagonals = tuple(tuple((sum(r[:t]) + k // c[t], sum(c[:t]) + k % c[t])
                                for t in range(3)) for k in range(4))
        yield name, matrix, diagonals


def enumerated_matrices(p, q):
    total = (p - 1) * (q - 1)
    # Read bits from most to least significant to give the public row-major order.
    for value in range(1 << total):
        interior = tuple((value >> k) & 1 for k in reversed(range(total)))
        yield tuple(tuple(interior[(i - 1) * (q - 1) + j - 1] if i and j else 0
                          for j in range(q)) for i in range(p))


def verify():
    ledger = Ledger()
    validation_controls(ledger)
    odd_cycle_case(ledger)
    exhaustive = []
    for p, q in ((1, 1), (1, 4), (4, 1), (2, 2), (3, 3), (3, 4), (4, 4)):
        matrices = tuple(enumerated_matrices(p, q))
        records = [scrutinize(matrix, ledger) for matrix in matrices]
        census = Counter(record["rank"] for record in records)
        # Expected counts come from rank_by_elimination, not from rank_by_span or a stored table.
        expected = Counter(rank_by_elimination(matrix) for matrix in matrices)
        ledger.test(census == expected, "binary rank census")
        ledger.test(len({record["matrix"] for record in records}) == 1 << ((p - 1) * (q - 1)),
                    "matrix enumeration completeness")
        exhaustive.append(((p, q), records))
        ledger.totals["matrices"] += len(records)
        ledger.totals["rank_at_most_one"] += census[0] + census[1]
        ledger.totals["rank_at_least_two"] += len(records) - census[0] - census[1]
    structured = []
    for name, matrix, chosen in example_cases():
        case = scrutinize(matrix, ledger, chosen)
        if chosen is None:
            ledger.test(case["greedy_size"] == 5 and case["packing_size"] == 6,
                        "exact packing improves greedy")
        structured.append((name, case))
        ledger.totals["structured"] += 1
    return (exhaustive, structured), dict(ledger.totals)


def canonical(document):
    return (json.dumps(document, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def reject_number(_):
    raise CertificateRejection("certificate requires exact integers")


def certificate_record(record, expected, ledger, name=None):
    fields = {"matrix", "rank", "maximum_induced_matching", "diagonal_count", "greedy_size"}
    label = {"name"} if name is not None else set()
    ledger.test(type(record) is dict and record.keys() == fields | label | {"packing", "colors"},
                "certificate record fields")
    ledger.test(canonical({key: record[key] for key in fields}) ==
                canonical({key: expected[key] for key in fields}), "certificate record values")
    if name is not None:
        ledger.test(record["name"] == name, "certificate example name")
    p, q = len(expected["matrix"]), len(expected["matrix"][0])
    packing = record["packing"]
    ledger.test(type(packing) is list and len(packing) == expected["packing_size"],
                "certificate packing size")
    used = set()
    palettes = set()
    colors = record["colors"]
    ledger.test(type(colors) is list, "certificate color list")
    validate_colors(expected["square"], colors, p * q - len(packing), ledger)
    for triple in packing:
        ledger.test(type(triple) is list and len(triple) == 3
                    and all(type(cell) is list and len(cell) == 2
                            and all(type(x) is int for x in cell) for cell in triple),
                    "certificate diagonal shape")
        cells = tuple(map(tuple, triple))
        ledger.test(cells in expected["witnesses"], "certificate diagonal membership")
        ledger.test(used.isdisjoint(cells), "certificate edge overlap")
        used.update(cells)
        pairs = [{colors[2 * (i * q + j)], colors[2 * (i * q + j) + 1]} for i, j in cells]
        pair = pairs[0]
        ledger.test(len(pair) == 2 and all(other == pair for other in pairs), "diagonal palette")
        ledger.test(palettes.isdisjoint(pair), "disjoint palettes")
        palettes.update(pair)
    for i in range(p):
        for j in range(q):
            if (i, j) not in used:
                k = 2 * (i * q + j)
                ledger.test(colors[k] == colors[k + 1] and colors[k] not in palettes,
                            "unpacked edge palette")
                palettes.add(colors[k])


def audit_certificate(contents, expected):
    ledger = Ledger()
    try:
        document = json.loads(contents, parse_float=reject_number, parse_constant=reject_number)
        ledger.test(canonical(document) == contents, "canonical certificate bytes")
        ledger.test(type(document) is dict and document.keys() == {"format", "exhaustive", "structured"}
                    and type(document["format"]) is int and document["format"] == 1,
                    "certificate header")
        exhaustive, structured = expected
        ledger.test(type(document["exhaustive"]) is list and len(document["exhaustive"]) == len(exhaustive),
                    "certificate dimensions coverage")
        for group, (dims, cases) in zip(document["exhaustive"], exhaustive):
            ledger.test(type(group) is dict and group.keys() == {"dimensions", "records"}
                        and canonical(group["dimensions"]) == canonical(dims)
                        and type(group["records"]) is list and len(group["records"]) == len(cases),
                        "certificate matrix coverage")
            for record, case in zip(group["records"], cases):
                certificate_record(record, case, ledger)
        ledger.test(type(document["structured"]) is list and len(document["structured"]) == len(structured),
                    "certificate example coverage")
        for record, (name, case) in zip(document["structured"], structured):
            certificate_record(record, case, ledger, name)
    except (MathRejection, UnicodeError, json.JSONDecodeError) as error:
        raise CertificateRejection(str(error)) from error
    return dict(ledger.totals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.parse_args()
    try:
        cases, counts = verify()
        contents = Path(__file__).with_name("CERTIFICATES.json").read_bytes()
        certificate_counts = audit_certificate(contents, cases)
    except (MathRejection, CertificateRejection, OSError) as error:
        parser.exit(1, f"oracle rejected: {error}\n")
    print(json.dumps({"mathematics": counts, "certificate": certificate_counts}, sort_keys=True))


if __name__ == "__main__":
    main()
