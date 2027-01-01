#!/usr/bin/env python3
"""Exhaustive search using signed radix arithmetic."""
import argparse
from collections import defaultdict
from itertools import combinations_with_replacement, product
import json
from math import factorial, prod
import os
from pathlib import Path
import stat
import sys

FILES = (
    "README.md", "MANUSCRIPT.md", "verify_butson_nonabelian.py",
    "independent_oracle.py", "mutate_butson_nonabelian.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)
CASES = ((3,), (7,), (8,), (4, 2), (2, 2, 2))
EXPECTED = (
    (78, 2, 4, 4), (282240, 2, 0, 0), (2657032, 4, 624, 0),
    (2657032, 6, 832, 0), (2657032, 22, 2688, 0),
)
FULL_GROUPS = [(6, 2, 1), (14, 2, 1), (16, 14, 5)]
SEARCH14_GROUPS = [(14, 2, 1)]
SEARCH_GROUPS = [(14, 2, 1), (16, 6, 2)]


class MathReject(Exception):
    pass


class CertificateReject(Exception):
    pass


class GuardReject(Exception):
    pass


def demand(condition, message):
    if not condition:
        raise MathReject(message)


def reject_float(token):
    raise CertificateReject("non-integer JSON number")


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode()


def check_certificate(path, exact):
    raw = path.read_bytes()
    try:
        data = json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
    except (UnicodeError, ValueError) as error:
        raise CertificateReject("invalid UTF-8 or JSON") from error
    if canonical(data) != raw or raw != canonical(exact):
        raise CertificateReject("certificate differs from the exact replay")


def guard(path, directory):
    # Preserve components until lstat has checked them, including before "..".
    current = Path(path.anchor)
    for part in (None, *path.parts[1:]):
        if part is not None:
            current = current.joinpath(part)
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise GuardReject("symbolic link in input path")
        if current != path or directory:
            if not stat.S_ISDIR(mode):
                raise GuardReject("expected directory")
        elif not stat.S_ISREG(mode):
            raise GuardReject("expected ordinary file")


def checked_root(argument):
    root = Path(argument).absolute()
    try:
        guard(root, True)
        guard(Path(__file__).absolute(), False)
        for name in FILES:
            guard(root.joinpath(name), False)
    except OSError as error:
        raise GuardReject("cannot inspect input paths") from error
    return root


RADIX = 1 << 10


def roots():
    table = [1, RADIX, RADIX * RADIX, RADIX * RADIX * RADIX]
    for i in range(4, 12):
        table.append(table[i - 2] - table[i - 4])
    return table


def coordinates(value):
    result = []
    for _ in range(4):
        digit = (value + RADIX // 2) % RADIX - RADIX // 2
        result.append(digit)
        value = (value - digit) // RADIX
    demand(value == 0, "packed value overflow")
    return tuple(result)


Z = roots()
DIFF = tuple(tuple(Z[(a - b) % 12] for b in range(12)) for a in range(12))


def check_ring():
    demand(len(set(Z)) == 12 and all(Z[i + 6] == -Z[i] for i in range(6)), "root cycle")
    demand(coordinates(Z[4]) == (-1, 0, 1, 0), "cyclotomic relation")
    demand(coordinates(DIFF[0][1]) == (0, 1, 0, -1), "conjugation")


def half_group(moduli):
    points = list(product(*(range(q) for q in moduli)))
    index = {x: i for i, x in enumerate(points)}
    add = [tuple(index[tuple((a + b) % q for a, b, q in zip(x, y, moduli))]
                 for y in points) for x in points]
    neg = tuple(row.index(0) for row in add)
    return points, add, neg


def actions(points, add, moduli):
    idx = range(len(points))
    multiples = []
    for q in moduli:
        rows = []
        for i in idx:
            row = [0]
            for _ in range(q):
                row.append(add[row[-1]][i])
            if row[q] == 0:
                rows.append(row)
        multiples.append(rows)
    result = []
    for rows in product(*multiples):
        mapping = []
        for x in points:
            y = 0
            for row, a in zip(rows, x):
                y = add[y][row[a]]
            mapping.append(y)
        alpha = tuple(mapping)
        if all(alpha[alpha[i]] == i for i in idx):
            result.append((alpha, tuple(i for i in idx if alpha[i] == i)))
    return sorted(result)


def compositions(n, order):
    for symbols in combinations_with_replacement(range(12), n):
        s = sum(Z[i] for i in symbols)
        norm = 4 * sum(DIFF[a][b] for a in symbols for b in symbols)
        norm += 2 * (s + sum(Z[-i] for i in symbols)) + 1
        if norm == order:
            counts = tuple(symbols.count(i) for i in range(12))
            anchor = min(symbols, key=lambda i: counts[i])
            yield counts, s, anchor


def tails(counts, alphabet, depth):
    if not depth:
        yield ()
    else:
        for i in alphabet:
            if counts[i]:
                counts[i] -= 1
                for rest in tails(counts, alphabet, depth - 1):
                    yield (i,) + rest
                counts[i] += 1


def lag_indices(neg):
    return tuple(i for i in range(1, len(neg)) if i <= neg[i])


def autocorrelation(word, shifts):
    rows = tuple(DIFF[a] for a in word)
    return tuple(sum(row[word[j]] for row, j in zip(rows, shift)) for shift in shifts)


def needed(key):
    return tuple(-1 - v for v in key)


def cross_terms(e, o, alpha, add):
    return tuple(sum(DIFF[e[add[j][alpha[k]]]][o[k]] for k in range(len(e)))
                 for j in range(len(e)))


def cross_conjugates(e, o, alpha, add):
    return tuple(sum(DIFF[o[k]][e[add[j][alpha[k]]]] for k in range(len(e)))
                 for j in range(len(e)))


def cross_values(r, rc, alpha, h, add, neg):
    return tuple(r[add[j][h]] + rc[neg[alpha[j]]] for j in range(len(add)))


def extension(add, alpha, h):
    n = len(add)
    table = []
    for u in range(2 * n):
        i, x = divmod(u, n)
        row = []
        for v in range(2 * n):
            j, y = divmod(v, n)
            z = add[x][alpha[y] if i else y]
            if i and j:
                z = add[z][h]
            row.append(z + n * (i ^ j))
        table.append(tuple(row))
    return tuple(table)


def check_cross():
    _, add, neg = half_group((8,))
    alpha = tuple((5 * j) % 8 for j in range(8))
    h = 2
    e = (0, 6, 3, 11, 8, 2, 1, 7)
    o = (5, 0, 1, 3, 9, 8, 7, 9)
    table = extension(add, alpha, h)
    inv = tuple(row.index(0) for row in table)
    word = e + o
    direct = [0] * len(table)
    for x, y in product(range(len(table)), repeat=2):
        direct[table[x][inv[y]]] += DIFF[word[x]][word[y]]
    r = cross_terms(e, o, alpha, add)
    rc = cross_conjugates(e, o, alpha, add)
    demand(cross_values(r, rc, alpha, h, add, neg) == tuple(direct[8:]), "cross product")
    demand(tuple(map(coordinates, direct[8:])) == (
        (2, -4, -3, 5), (4, 4, 0, -2), (-2, 5, -2, 2), (-1, -1, 2, 2),
        (-4, 5, 2, -7), (-1, -4, 0, 2), (-1, -4, 3, -1), (1, -1, -2, -1),
    ), "direct cross control")


def check_search_tools():
    for moduli, count in zip(CASES, (1, 3, 4, 5, 7)):
        _, _, neg = half_group(moduli)
        demand(len(lag_indices(neg)) == count, "inverse lag representatives")
    demand(needed((-2, RADIX, 1)) == (1, -RADIX - 1, -2), "complement lookup")


def run_case(moduli, expected):
    points, add, neg = half_group(moduli)
    n = len(points)
    order = 2 * n + 1
    autos = actions(points, add, moduli)
    shifts = tuple(add[j] for j in lag_indices(neg))
    buckets = defaultdict(list)
    pool = pairs = normalized = 0
    inventory = []
    hits = []
    for counts, s, anchor in compositions(n, order):
        weight = factorial(n) // prod(factorial(m) for m in counts)
        pool += weight
        inventory.append((counts, coordinates(s), weight))
        remaining = list(counts)
        remaining[anchor] -= 1
        alphabet = tuple(i for i, count in enumerate(remaining) if count)
        for tail in tails(remaining, alphabet, n - 1):
            word = (anchor,) + tail
            normalized += 1
            key = (s,) + autocorrelation(word, shifts)
            for partner in buckets.get(needed(key), ()):
                pairs += 1
                e, o = sorted((word, partner))
                for alpha, fixed in autos:
                    r = cross_terms(e, o, alpha, add)
                    rc = cross_conjugates(e, o, alpha, add)
                    for h in fixed:
                        if all(v == -1 for v in cross_values(r, rc, alpha, h, add, neg)):
                            hits.append((e, o, alpha, h))
            buckets[key].append(word)
    census = (pool, len(autos), pairs, len(hits))
    if census != expected and hits:
        raise MathReject(f"case census mismatch with hit {hits[0]}")
    demand(census == expected, "case census")
    demand(normalized == sum(weight * min(m for m in counts if m) // n
                              for counts, _, weight in inventory), "anchor census")
    return dict(moduli=moduli, order=order, ordered_halves=pool, normalized_halves=normalized,
                actions=autos, candidate_pairs=pairs, hits=sorted(hits),
                compositions=sorted(inventory))


def quick_signature(table):
    orders = []
    central = []
    for x, row in enumerate(table):
        y, count = row[0], 1
        while y:
            y = row[y]
            count += 1
        orders.append(count)
        if all(row[z] == table[z][x] for z in range(len(table))):
            central.append(count)
    return tuple(sorted(orders)), tuple(sorted(central)), orders


def generation(table):
    seen = [0]
    instructions = []
    gens = []
    for candidate in range(1, len(table)):
        if candidate in seen:
            continue
        gens.append(candidate)
        for x in seen:
            for i, g in enumerate(gens):
                y = table[x][g]
                if y not in seen:
                    seen.append(y)
                    instructions.append((x, i, y))
        if len(seen) == len(table):
            return gens, instructions
    return gens, instructions


def isomorphic(left, right, orders_left, orders_right):
    gens, steps = generation(left)
    candidates = [[j for j, q in enumerate(orders_right) if q == orders_left[g]] for g in gens]
    for images in product(*candidates):
        mapping = [0] * len(left)
        occupied = {0}
        for x, i, y in steps:
            val = right[mapping[x]][images[i]]
            if val in occupied:
                break
            mapping[y] = val
            occupied.add(val)
        else:
            if all(mapping[left[x][y]] == right[mapping[x]][mapping[y]]
                   for x, y in product(range(len(left)), repeat=2)):
                return True
    return False


def classification(cases, expected):
    catalogs = {}
    coverage = []
    for case in cases:
        moduli, order = case["moduli"], case["order"]
        _, add, _ = half_group(moduli)
        groups = catalogs.setdefault(order - 1, [])
        recorded = 0
        for alpha, fixed in case["actions"]:
            for h in fixed:
                table = extension(add, alpha, h)
                n = len(table)
                demand(all(table[0][i] == table[i][0] == i and 0 in table[i] for i in range(n)),
                       "identity or inverse")
                demand(all(table[table[x][y]][z] == table[x][table[y][z]]
                           for x, y, z in product(range(n), repeat=3)), "associativity")
                shape, center, orders = quick_signature(table)
                for i, (s, c, os_, rep) in enumerate(groups):
                    if (shape, center) == (s, c) and isomorphic(table, rep, orders, os_):
                        break
                else:
                    i = len(groups)
                    groups.append((shape, center, orders, table))
                coverage.append((moduli, alpha, h, i + 1))
                recorded += 1
        demand(recorded == sum(len(fixed) for _, fixed in case["actions"]), "extension coverage")
    demand([(n, len(g), sum(len(c) == n for _, c, _, _ in g)) for n, g in catalogs.items()]
           == expected, "group classification")
    return coverage


def witness(case):
    e, o, alpha, h = case["hits"][0]
    _, add, _ = half_group(case["moduli"])
    table = extension(add, alpha, h)
    inv = tuple(row.index(0) for row in table)
    c = e + o
    matrix = ((0,) * 7,) + tuple((0,) + tuple(c[table[x][inv[y]]] for y in range(6))
                                 for x in range(6))
    demand(all(sum(DIFF[a][b] for a, b in zip(row, other)) == (7 if i == j else 0)
               for i, row in enumerate(matrix) for j, other in enumerate(matrix)), "witness Gram matrix")
    return matrix


def twisted_control():
    # Order 9 core over the quaternion group: K = C4, action x to -x, twist 2.
    points, add, neg = half_group((4,))
    alpha = tuple(neg[i] for i in range(len(points)))
    fixed = tuple(i for i in range(len(points)) if alpha[i] == i)
    h = 2
    demand(h in fixed and h != 0, "twisted control setup")
    e = (4, 0, 8, 0)
    o = (4, 8, 8, 4)
    n = len(points)
    order = 2 * n + 1
    demand(sum(Z[i] for i in e) + sum(Z[i] for i in o) == -1, "twisted control sum")
    for word in (e, o):
        s = sum(Z[i] for i in word)
        norm = 4 * sum(DIFF[a][b] for a in word for b in word)
        norm += 2 * (s + sum(Z[-i] for i in word)) + 1
        demand(norm == order, "twisted control norm")
    for j in range(1, n):
        lag = sum(DIFF[e[add[j][x]]][e[x]] for x in range(n))
        lag += sum(DIFF[o[add[j][x]]][o[x]] for x in range(n))
        demand(lag == -1, "twisted control lag")
    r = cross_terms(e, o, alpha, add)
    rc = cross_conjugates(e, o, alpha, add)
    demand(all(v == -1 for v in cross_values(r, rc, alpha, h, add, neg)), "twisted control coset")
    table = extension(add, alpha, h)
    size = len(table)
    demand(any(table[x][y] != table[y][x] for x in range(size) for y in range(size)),
           "twisted control nonabelian")
    shape, center, _ = quick_signature(table)
    demand(shape == (1, 2, 4, 4, 4, 4, 4, 4) and center == (1, 2), "twisted control group")
    inv = tuple(row.index(0) for row in table)
    c = e + o
    matrix = ((0,) * order,) + tuple((0,) + tuple(c[table[x][inv[y]]] for y in range(size))
                                     for x in range(size))
    demand(all(sum(DIFF[a][b] for a, b in zip(row, other)) == (order if i == j else 0)
               for i, row in enumerate(matrix) for j, other in enumerate(matrix)),
           "twisted control Gram matrix")


def anchor_symbol(word):
    counts = tuple(word.count(i) for i in range(12))
    return min((i for i in range(12) if counts[i]), key=lambda i: (counts[i], i))


def normalized_hits(e, o, alpha, h, add, neg):
    # Pinned forms reachable by joint translation, twist change and half swap.
    n = len(e)
    anchor = anchor_symbol(e)
    result = set()
    for p in range(n):
        if e[p] != anchor:
            continue
        et = tuple(e[add[x][p]] for x in range(n))
        ot = tuple(o[add[x][p]] for x in range(n))
        for y in range(n):
            oy = tuple(ot[add[z][y]] for z in range(n))
            shifted = add[add[h][y]][alpha[y]]
            result.add((et, oy, alpha, shifted))
            result.add((oy, et, alpha, neg[shifted]))
    return result


def brute_force_control(case):
    # Unpinned direct enumeration at order 7: no anchor, buckets or half swap.
    points, add, neg = half_group(case["moduli"])
    n = len(points)
    order = case["order"]
    autos = actions(points, add, case["moduli"])
    words = list(product(range(12), repeat=n))
    sums = [sum(Z[i] for i in w) for w in words]
    by_sum = defaultdict(list)
    for index, s in enumerate(sums):
        by_sum[s].append(index)
    tables = {}
    for alpha, fixed in autos:
        for h in fixed:
            tables[(alpha, h)] = extension(add, alpha, h)
    hits = set()
    for e_index, e in enumerate(words):
        for o_index in by_sum.get(-1 - sums[e_index], ()):
            o = words[o_index]
            if any(sum(DIFF[e[add[j][x]]][e[x]] for x in range(n)) +
                   sum(DIFF[o[add[j][x]]][o[x]] for x in range(n)) != -1
                   for j in range(1, n)):
                continue
            c = e + o
            for (alpha, h), table in tables.items():
                inv = tuple(row.index(0) for row in table)
                if all(sum(DIFF[c[x]][c[y]] for x in range(2 * n) for y in range(2 * n)
                           if table[x][inv[y]] == u) == (order - 1 if u == 0 else -1)
                       for u in range(2 * n)):
                    hits.add((e, o, alpha, h))
    pinned = set((tuple(e), tuple(o), tuple(alpha), h) for e, o, alpha, h in case["hits"])
    demand(pinned <= hits, "brute force misses a pinned hit")
    for e, o, alpha, h in hits:
        demand(normalized_hits(e, o, alpha, h, add, neg) & pinned,
               "brute force hit outside the pinned search")


def math_probe(topic):
    check_ring()
    if topic == "ring":
        return None
    check_search_tools()
    if topic == "keys":
        return None
    check_cross()
    if topic == "cross":
        return None
    demand(CASES == ((3,), (7,), (8,), (4, 2), (2, 2, 2)), "required half groups")
    if topic == "scope":
        return None
    if topic == "control":
        case = run_case(CASES[0], EXPECTED[0])
        witness(case)
        twisted_control()
        brute_force_control(case)
        return None
    if topic == "search":
        first = run_case(CASES[1], EXPECTED[1])
        classification([first], SEARCH14_GROUPS)
        results = [first, run_case(CASES[2], EXPECTED[2])]
        classification(results, SEARCH_GROUPS)
        return None
    results = [run_case(m, count) for m, count in zip(CASES, EXPECTED)]
    twisted_control()
    brute_force_control(results[0])
    return dict(schema=1, cases=results, coverage=classification(results, FULL_GROUPS),
                witness=witness(results[0]))


def certificate_probe(root, exact):
    check_certificate(root.joinpath("CERTIFICATES.json"), exact)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    parser.add_argument("--math", choices=("full", "ring", "keys", "cross", "scope", "control", "search"))
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--certificate-probe", action="store_true")
    args = parser.parse_args()
    if args.certificate_probe and (args.math is not None or args.emit):
        parser.error("certificate probes use an already replayed baseline on standard input")
    stage = "guard"
    try:
        root = checked_root(args.root)
        stage = "math"
        if args.certificate_probe:
            exact = None
        else:
            exact = math_probe(args.math or "full")
        if args.math is None:
            stage = "certificate"
            if args.certificate_probe:
                try:
                    exact = json.loads(sys.stdin.buffer.read().decode("utf-8"),
                                       parse_float=reject_float, parse_constant=reject_float)
                except (UnicodeError, ValueError) as error:
                    raise CertificateReject("invalid UTF-8 or JSON") from error
            certificate_probe(root, exact)
        if args.emit:
            sys.stdout.buffer.write(canonical(exact))
        elif args.certificate_probe:
            print("PROBE-PASS certificate")
        elif args.math:
            print("PROBE-PASS math " + args.math)
        else:
            print("PASS")
        return 0
    except MathReject as error:
        print("MATH-REJECT", error)
        return 10
    except CertificateReject as error:
        print("CERT-REJECT", error)
        return 11
    except GuardReject as error:
        print("GUARD-REJECT", error)
        return 12
    except (OSError, ValueError, TypeError, KeyError, IndexError, RuntimeError, SyntaxError,
            AttributeError, NameError, AssertionError, ArithmeticError, MemoryError) as error:
        print("CRASH", stage, type(error).__name__, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
