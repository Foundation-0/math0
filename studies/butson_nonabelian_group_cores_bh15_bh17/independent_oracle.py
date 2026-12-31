#!/usr/bin/env python3
"""Independent exhaustive replay using four polynomial coefficients."""
from collections import Counter, defaultdict
from itertools import permutations, product
import argparse
import json
import os
import stat
import sys
from pathlib import Path

MEMBERS = (
    "BUNDLE_RECEIPT.json", "CERTIFICATES.json", "MANUSCRIPT.md", "README.md",
    "SHA256SUMS.txt", "independent_oracle.py", "mutate_butson_nonabelian.py",
    "verify_bundle.py", "verify_butson_nonabelian.py",
)
TYPES = [(3,), (7,), (8,), (4, 2), (2, 2, 2)]
COUNTS = {
    (3,): (78, 2, 4, 4), (7,): (282240, 2, 0, 0), (8,): (2657032, 4, 624, 0),
    (4, 2): (2657032, 6, 832, 0), (2, 2, 2): (2657032, 22, 2688, 0),
}
FULL_GROUPS = {6: (2, 1), 14: (2, 1), 16: (14, 5)}
SEARCH14_GROUPS = {14: (2, 1)}
SEARCH_GROUPS = {14: (2, 1), 16: (6, 2)}
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
MINUS_ONE = (-1, 0, 0, 0)


class FalseEquation(Exception):
    pass


class InvalidRecord(Exception):
    pass


class UnsafeInput(Exception):
    pass


def confirm(statement, description):
    if not statement:
        raise FalseEquation(description)


def reject_float(_token):
    raise InvalidRecord("only integer JSON numbers are accepted")


def stable_bytes(record):
    return (json.dumps(record, ensure_ascii=True, indent=2, sort_keys=True) + "\n").encode("ascii")


def compare_record(expected, incoming):
    try:
        record = json.loads(incoming.decode("utf-8", errors="strict"),
                            parse_float=reject_float, parse_constant=reject_float)
    except (UnicodeError, ValueError) as error:
        raise InvalidRecord("malformed UTF-8 or JSON") from error
    if incoming != stable_bytes(record) or incoming != stable_bytes(expected):
        raise InvalidRecord("canonical certificate differs from independent replay")


def audit_location(raw, leaf_is_file=False):
    path = Path(raw).absolute()
    prefixes = [path, *path.parents]
    for node in reversed(prefixes):
        mode = os.lstat(node).st_mode
        if node == path and leaf_is_file:
            valid = stat.S_ISREG(mode)
        else:
            valid = stat.S_ISDIR(mode)
        if not valid:
            raise UnsafeInput("unexpected path component")
    return path


def locate_root(raw):
    try:
        path = audit_location(raw)
        audit_location(__file__, True)
        for filename in MEMBERS:
            audit_location(path.joinpath(filename), True)
    except OSError as error:
        raise UnsafeInput("unreadable path component") from error
    return path


def multiply(lhs, rhs):
    coefficients = [0] * 7
    for i, a in enumerate(lhs):
        for j, b in enumerate(rhs):
            coefficients[i + j] += a * b
    for k in (6, 5, 4):
        coefficients[k - 2] += coefficients[k]
        coefficients[k - 4] -= coefficients[k]
    return tuple(coefficients[:4])


def plus(lhs, rhs):
    return tuple(a + b for a, b in zip(lhs, rhs))


def conjugate(v):
    a, b, c, d = v
    return (a + c, b, -c, -b - d)


def make_roots():
    coordinate_z = (0, 1, 0, 0)
    powers = [ONE]
    for _ in range(11):
        powers.append(multiply(powers[-1], coordinate_z))
    return tuple(powers)


ROOTS = make_roots()
PRODUCTS = tuple(tuple(multiply(a, conjugate(b)) for b in ROOTS) for a in ROOTS)


def test_polynomials():
    confirm(len(set(ROOTS)) == 12 and all(ROOTS[i + 6] == tuple(-a for a in ROOTS[i])
                                          for i in range(6)), "root cycle")
    confirm(multiply(ROOTS[3], ROOTS[1]) == (-1, 0, 1, 0), "cyclotomic relation")
    confirm(conjugate(ROOTS[1]) == (0, 1, 0, -1), "conjugation")
    confirm(all(PRODUCTS[a][b] == ROOTS[(a - b) % 12]
                for a, b in product(range(12), repeat=2)), "root product table")


def finite_half(shape):
    grid = tuple(product(*(range(period) for period in shape)))
    where = {point: i for i, point in enumerate(grid)}
    addition = tuple(tuple(where[tuple((u + v) % q for u, v, q in zip(x, y, shape))]
                           for y in grid) for x in grid)
    inverse = tuple(where[tuple(-u % q for u, q in zip(x, shape))] for x in grid)
    return addition, inverse


def involutions(addition):
    k = len(addition)
    result = []
    for tail in permutations(range(1, k)):
        f = (0,) + tail
        if any(f[f[i]] != i for i in range(k)):
            continue
        if all(f[addition[x][y]] == addition[f[x]][f[y]] for x in range(k) for y in range(k)):
            result.append((f, tuple(i for i, v in enumerate(f) if i == v)))
    return result


def multiplicities(remaining, slots=12):
    if slots == 1:
        yield (remaining,)
        return
    for first in range(remaining + 1):
        for suffix in multiplicities(remaining - first, slots - 1):
            yield (first,) + suffix


def multinomial(counts):
    weight, so_far = 1, 0
    for count in counts:
        for i in range(1, count + 1):
            so_far += 1
            weight = weight * so_far // i
    return weight


def feasible_compositions(size):
    for counts in multiplicities(size):
        s0, s1, s2, s3 = (sum(n * c for n, c in zip(counts, column)) for column in ROOT_COLUMNS)
        half_sum = (s0, s1, s2, s3)
        doubled = (2 * s0 + 1, 2 * s1, 2 * s2, 2 * s3)
        magnitude = multiply(doubled, conjugate(doubled))
        if magnitude == (2 * size + 1, 0, 0, 0):
            yield counts, half_sum, multinomial(counts)


ROOT_COLUMNS = tuple(zip(*ROOTS))


def pinned_words(counts):
    order = sorted((n, i) for i, n in enumerate(counts) if n)
    _, anchor = order[0]
    tail = [i for i, count in enumerate(counts) for _ in range(count - (i == anchor))]
    while True:
        yield (anchor, *tail)
        pivot = len(tail) - 2
        while pivot >= 0 and tail[pivot] >= tail[pivot + 1]:
            pivot -= 1
        if pivot < 0:
            return
        successor = len(tail) - 1
        while tail[successor] <= tail[pivot]:
            successor -= 1
        tail[pivot], tail[successor] = tail[successor], tail[pivot]
        tail[pivot + 1:] = reversed(tail[pivot + 1:])


def lag_reps(inverse):
    visited = {0}
    out = []
    for j, partner in enumerate(inverse):
        if j not in visited:
            out.append(j)
            visited.update((j, partner))
    return out


def correlation(word, translated):
    values = []
    rows = [PRODUCTS[i] for i in word]
    for lag in translated:
        a = b = c = d = 0
        for row, x in zip(rows, lag):
            p, q, r, s = row[word[x]]
            a += p
            b += q
            c += r
            d += s
        values.append((a, b, c, d))
    return tuple(values)


def complements(vector):
    return tuple((-1 - a, -b, -c, -d) for a, b, c, d in vector)


def outside_product(e, o, f, add):
    values = []
    for j in range(len(add)):
        terms = [PRODUCTS[o[add[j][f[i]]]][a] for i, a in enumerate(e)]
        values.append(tuple(map(sum, zip(*terms))))
    return values


def cross_coefficients(s, action, twist, add, inverse):
    return tuple(plus(t, conjugate(s[inverse[add[action[j]][twist]]])) for j, t in enumerate(s))


def multiply_extension(add, action, twist, a, b):
    size = len(add)
    x, u = a % size, a // size
    y, v = b % size, b // size
    result = add[x][action[y] if u else y]
    return add[result][twist] + size * ((u + v) % 2) if u * v else result + size * (u + v)


def test_coset():
    add, inverse = finite_half((8,))
    action = (0, 5, 2, 7, 4, 1, 6, 3)
    twist = 2
    e = (0, 6, 3, 11, 8, 2, 1, 7)
    o = (5, 0, 1, 3, 9, 8, 7, 9)
    half = outside_product(e, o, action, add)
    full = [ZERO for _ in range(16)]
    word = e + o
    # Accumulate by solving target * y = x independently of the split formula.
    for target in range(16):
        terms = [PRODUCTS[word[multiply_extension(add, action, twist, target, y)]][b]
                 for y, b in enumerate(word)]
        full[target] = tuple(map(sum, zip(*terms)))
    confirm(cross_coefficients(half, action, twist, add, inverse) == tuple(full[8:]), "cross product")
    confirm(tuple(full[8:]) == (
        (2, -4, -3, 5), (4, 4, 0, -2), (-2, 5, -2, 2), (-1, -1, 2, 2),
        (-4, 5, 2, -7), (-1, -4, 0, 2), (-1, -4, 3, -1), (1, -1, -2, -1),
    ), "direct cross control")


def test_keys():
    for shape, count in zip(TYPES, (1, 3, 4, 5, 7)):
        _, inverse = finite_half(shape)
        confirm(len(lag_reps(inverse)) == count, "inverse lag representatives")
    confirm(complements(((-2, 0, 0, 0), ROOTS[1], ONE)) ==
            (ONE, (-1, -1, 0, 0), (-2, 0, 0, 0)), "complement lookup")


def replay(shape):
    add, inverse = finite_half(shape)
    size = len(add)
    actions = involutions(add)
    shifts = [add[j] for j in lag_reps(inverse)]
    pool = list(feasible_compositions(size))
    ordered = sum(row[2] for row in pool)
    known = {}
    pairs = retained = 0
    hits = []
    for counts, s, weight in pool:
        for word in pinned_words(counts):
            retained += 1
            label = (s, *correlation(word, shifts))
            for other in known.get(complements(label), ()):
                pairs += 1
                e, o = (other, word) if other < word else (word, other)
                for action, fixed in actions:
                    half = outside_product(e, o, action, add)
                    for h in fixed:
                        if cross_coefficients(half, action, h, add, inverse).count(MINUS_ONE) == size:
                            hits.append((e, o, action, h))
            known.setdefault(label, []).append(word)
    census = (ordered, len(actions), pairs, len(hits))
    if census != COUNTS[shape] and hits:
        raise FalseEquation(f"case census mismatch with hit {hits[0]}")
    confirm(census == COUNTS[shape], "case census")
    confirm(retained == sum(weight * min(n for n in counts if n) // size
                            for counts, _, weight in pool), "anchor census")
    return {"order": 2 * size + 1, "moduli": shape, "ordered_halves": ordered,
            "normalized_halves": retained, "candidate_pairs": pairs, "hits": sorted(hits),
            "actions": actions, "compositions": sorted(pool)}


def colored_table(table):
    data = []
    for i in range(len(table)):
        powers = [i]
        while powers[-1] != 0:
            powers.append(table[powers[-1]][i])
        commuters = sum(table[i][j] == table[j][i] for j in range(len(table)))
        data.append((len(powers), commuters))
    return data


def same_group(a, b, colors_a, colors_b):
    size = len(a)
    domain = [[v for v in range(size) if colors_b[v] == color] for color in colors_a]

    def extend(mapping, image):
        if len(mapping) == size:
            return True
        next_x = min((i for i in range(size) if i not in mapping), key=lambda i: len(domain[i]))
        for next_y in domain[next_x]:
            pending = [(next_x, next_y)]
            trial, taken = mapping.copy(), image.copy()
            while pending:
                x, y = pending.pop()
                if x in trial:
                    if trial[x] != y:
                        break
                    continue
                if y in taken or colors_a[x] != colors_b[y]:
                    break
                trial[x] = y
                taken.add(y)
                for u, v in trial.items():
                    pending.append((a[x][u], b[y][v]))
                    pending.append((a[u][x], b[v][y]))
            else:
                if extend(trial, taken):
                    return True
        return False

    return extend({0: 0}, {0})


def cover(all_cases, expected):
    by_size = {}
    report = []
    for case in all_cases:
        shape = case["moduli"]
        add, _ = finite_half(shape)
        size = 2 * len(add)
        classes = by_size.setdefault(size, [])
        for action, fixed in case["actions"]:
            for twist in fixed:
                table = tuple(tuple(multiply_extension(add, action, twist, i, j)
                                    for j in range(size)) for i in range(size))
                confirm(all(table[0][i] == table[i][0] == i and
                            set(table[i]) == set(range(size)) for i in range(size)), "group table")
                confirm(all(table[x][table[y][z]] == table[table[x][y]][z]
                            for x in range(size) for y in range(size) for z in range(size)), "associativity")
                colors = colored_table(table)
                for number, (old, other_colors) in enumerate(classes, 1):
                    if Counter(colors) == Counter(other_colors) and same_group(table, old, colors, other_colors):
                        break
                else:
                    classes.append((table, colors))
                    number = len(classes)
                report.append((shape, action, twist, number))
    confirm({n: (len(rows), sum(all(c == n for _, c in colors) for _, colors in rows))
             for n, rows in by_size.items()} == expected, "group classification")
    return report


def matrix_check(control, shape=(3,)):
    e, o, action, twist = min(control["hits"])
    add, _ = finite_half(shape)
    size = 2 * len(add)
    order = size + 1
    word = e + o
    body = []
    for row in range(size):
        body.append(tuple(word[next(x for x in range(size)
                                    if multiply_extension(add, action, twist, x, j) == row)]
                          for j in range(size)))
    matrix = ((0,) * order,) + tuple((0,) + row for row in body)
    adjoint = tuple(tuple(conjugate(ROOTS[a]) for a in col) for col in zip(*matrix))
    for i, row in enumerate(matrix):
        for j in range(order):
            entry = tuple(map(sum, zip(*(multiply(ROOTS[a], adjoint[k][j])
                                         for k, a in enumerate(row)))))
            confirm(entry == ((order, 0, 0, 0) if i == j else ZERO), "witness Gram matrix")
    return matrix


def twisted_control():
    # Order 9 core over the quaternion group: K = C4, action x to -x, twist 2.
    add, inverse = finite_half((4,))
    action = tuple(inverse[i] for i in range(len(add)))
    fixed = tuple(i for i in range(len(add)) if action[i] == i)
    twist = 2
    confirm(twist in fixed and twist != 0, "twisted control setup")
    e = (4, 0, 8, 0)
    o = (4, 8, 8, 4)
    size = len(add)
    order = 2 * size + 1
    sums = []
    for word in (e, o):
        s = ZERO
        for i in word:
            s = plus(s, ROOTS[i])
        sums.append(s)
    confirm(plus(sums[0], sums[1]) == MINUS_ONE, "twisted control sum")
    for s in sums:
        doubled = (2 * s[0] + 1, 2 * s[1], 2 * s[2], 2 * s[3])
        confirm(multiply(doubled, conjugate(doubled)) == (order, 0, 0, 0), "twisted control norm")
    for j in range(1, size):
        lag = ZERO
        for x in range(size):
            lag = plus(lag, PRODUCTS[e[add[j][x]]][e[x]])
            lag = plus(lag, PRODUCTS[o[add[j][x]]][o[x]])
        confirm(lag == MINUS_ONE, "twisted control lag")
    half = outside_product(e, o, action, add)
    confirm(all(v == MINUS_ONE for v in cross_coefficients(half, action, twist, add, inverse)),
            "twisted control coset")
    table = tuple(tuple(multiply_extension(add, action, twist, i, j) for j in range(2 * size))
                  for i in range(2 * size))
    confirm(any(table[x][y] != table[y][x] for x in range(2 * size) for y in range(2 * size)),
            "twisted control nonabelian")
    confirm(sorted(colored_table(table)) == [(1, 8), (2, 8)] + [(4, 4)] * 6,
            "twisted control group")
    matrix_check({"hits": [(e, o, action, twist)]}, (4,))


def anchor_symbol(word):
    counts = tuple(word.count(i) for i in range(12))
    return min((i for i in range(12) if counts[i]), key=lambda i: (counts[i], i))


def normalized_hits(e, o, action, twist, add, inverse):
    # Pinned forms reachable by joint translation, twist change and half swap.
    size = len(e)
    anchor = anchor_symbol(e)
    result = set()
    for p in range(size):
        if e[p] != anchor:
            continue
        et = tuple(e[add[x][p]] for x in range(size))
        ot = tuple(o[add[x][p]] for x in range(size))
        for y in range(size):
            oy = tuple(ot[add[z][y]] for z in range(size))
            shifted = add[add[twist][y]][action[y]]
            result.add((et, oy, action, shifted))
            result.add((oy, et, action, inverse[shifted]))
    return result


def brute_force_control(case):
    # Unpinned direct enumeration at order 7: no pinning, buckets or half swap.
    add, inverse = finite_half(case["moduli"])
    size = len(add)
    order = case["order"]
    actions = involutions(add)
    words = list(product(range(12), repeat=size))
    sums = []
    for word in words:
        s = ZERO
        for i in word:
            s = plus(s, ROOTS[i])
        sums.append(s)
    by_sum = defaultdict(list)
    for index, s in enumerate(sums):
        by_sum[s].append(index)
    tables = {}
    for action, fixed in actions:
        for twist in fixed:
            tables[(action, twist)] = tuple(
                tuple(multiply_extension(add, action, twist, i, j) for j in range(2 * size))
                for i in range(2 * size))
    hits = set()
    for e_index, e in enumerate(words):
        s = sums[e_index]
        target = (-1 - s[0], -s[1], -s[2], -s[3])
        for o_index in by_sum.get(target, ()):
            o = words[o_index]
            good = True
            for j in range(1, size):
                lag = ZERO
                for x in range(size):
                    lag = plus(lag, PRODUCTS[e[add[j][x]]][e[x]])
                    lag = plus(lag, PRODUCTS[o[add[j][x]]][o[x]])
                if lag != MINUS_ONE:
                    good = False
                    break
            if not good:
                continue
            word = e + o
            for (action, twist), table in tables.items():
                inv = tuple(row.index(0) for row in table)
                ok = True
                for u in range(2 * size):
                    total = ZERO
                    for x in range(2 * size):
                        for y in range(2 * size):
                            if table[x][inv[y]] == u:
                                total = plus(total, PRODUCTS[word[x]][word[y]])
                    if total != ((order - 1, 0, 0, 0) if u == 0 else MINUS_ONE):
                        ok = False
                        break
                if ok:
                    hits.add((e, o, action, twist))
    pinned = set((tuple(e), tuple(o), tuple(action), twist)
                 for e, o, action, twist in case["hits"])
    confirm(pinned <= hits, "brute force misses a pinned hit")
    for e, o, action, twist in hits:
        confirm(normalized_hits(e, o, action, twist, add, inverse) & pinned,
                "brute force hit outside the pinned search")


def math_probe(topic):
    test_polynomials()
    if topic == "ring":
        return None
    test_keys()
    if topic == "keys":
        return None
    test_coset()
    if topic == "cross":
        return None
    confirm(set(TYPES) == set(COUNTS), "required half groups")
    if topic == "scope":
        return None
    if topic == "control":
        case = replay((3,))
        matrix_check(case)
        twisted_control()
        brute_force_control(case)
        return None
    if topic == "search":
        first = replay(TYPES[1])
        cover([first], SEARCH14_GROUPS)
        results = [first, replay(TYPES[2])]
        cover(results, SEARCH_GROUPS)
        return None
    cases = [replay(shape) for shape in TYPES]
    twisted_control()
    brute_force_control(cases[0])
    return {"schema": 1, "cases": cases, "coverage": cover(cases, FULL_GROUPS),
            "witness": matrix_check(cases[0])}


def certificate_probe(root, proof):
    compare_record(proof, (root.joinpath("CERTIFICATES.json")).read_bytes())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", default=".")
    cli.add_argument("--math", choices=("full", "ring", "keys", "cross", "scope", "control", "search"))
    cli.add_argument("--emit", action="store_true")
    cli.add_argument("--certificate-probe", action="store_true")
    options = cli.parse_args()
    if options.certificate_probe and (options.emit or options.math):
        cli.error("provide a replayed baseline on standard input for a certificate probe")
    stage = "guard"
    try:
        directory = locate_root(options.root)
        if options.certificate_probe:
            stage = "certificate"
            try:
                proof = json.loads(sys.stdin.buffer.read().decode("utf-8"),
                                   parse_float=reject_float, parse_constant=reject_float)
            except (UnicodeError, ValueError) as error:
                raise InvalidRecord("malformed UTF-8 or JSON") from error
        else:
            stage = "math"
            proof = math_probe(options.math or "full")
        if not options.math:
            stage = "certificate"
            certificate_probe(directory, proof)
        if options.emit:
            sys.stdout.buffer.write(stable_bytes(proof))
        elif options.certificate_probe:
            print("PROBE-PASS certificate")
        elif options.math:
            print("PROBE-PASS math " + options.math)
        else:
            print("PASS")
        return 0
    except FalseEquation as error:
        print("MATH-REJECT", error)
        return 10
    except InvalidRecord as error:
        print("CERT-REJECT", error)
        return 11
    except UnsafeInput as error:
        print("GUARD-REJECT", error)
        return 12
    except (OSError, ValueError, TypeError, KeyError, IndexError, RuntimeError, SyntaxError,
            AttributeError, NameError, AssertionError, ArithmeticError, MemoryError) as error:
        print("CRASH", stage, type(error).__name__, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
