"""Dense contractions and scalar evaluation on each basis vector."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def load(name):
    title, *lines = (HERE / name).read_text(encoding="ascii").splitlines()
    check(title == "kk 4 22" and len(lines) == 22, "tensor header")
    rows = [list(map(int, line.split())) for line in lines]
    check(all(len(row) == 28 for row in rows), "factor width")
    parts = [[row[a:b] for row in rows] for a, b in ((0, 6), (6, 12), (12, 28))]
    check(all(any(v) for part in parts for v in part), "zero factor")
    return parts


def skew(k):
    i, j = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)][k]
    matrix = [[0] * 4 for _ in range(4)]
    matrix[i][j] = 1
    matrix[j][i] = -1
    return matrix


def errors(maps):
    left, right, final = maps
    wrong = 0
    for i, j in product(range(6), repeat=2):
        a, b = skew(i), skew(j)
        for p, q in product(range(4), repeat=2):
            want = sum(a[p][k] * b[k][q] for k in range(4))
            got = sum(left[t][i] * right[t][j] * final[t][4*p+q] for t in range(22))
            wrong += got != want
    return wrong


def check_program(maps):
    src = iter((HERE / "circuit.txt").read_text(encoding="ascii").splitlines())

    def numbers(n):
        line = list(map(int, next(src).split()))
        check(len(line) == n, "field count")
        return line

    for s, target in enumerate(maps):
        n, cost, size = numbers(3)
        check([n, cost, size] == [[6, 12, 22], [6, 12, 22], [22, 30, 16]][s], "cost")
        ops = [numbers(2) for _ in range(cost)]
        output = numbers(size)
        needed = set(map(abs, output))
        for i in reversed(range(cost)):
            check(n + i + 1 in needed, "unused addition")
            needed.update(map(abs, ops[i]))
        for j in range(n):
            state = [int(i == j) for i in range(n)]

            def value(ref):
                check(1 <= abs(ref) <= len(state), "invalid operand")
                return state[ref - 1] if ref > 0 else -state[-ref - 1]

            for x, y in ops:
                state.append(value(x) + value(y))
            actual = [value(ref) for ref in output]
            expected = target[j] if s == 2 else [v[j] for v in target]
            check(actual == expected, "stage mismatch")
    check(next(src, None) is None, "trailing program data")


def oriented(x):
    return max(tuple(x), tuple(-v for v in x))


def fixed_map_facts(old, ternary):
    counts = []
    for side in old:
        distinct = {oriented(v) for v in side if sum(map(abs, v)) > 1}
        counts.append(len(distinct))
    check(counts == ([17, 13, 18] if ternary else [15, 18, 21]), "distinct forms")
    if ternary:
        # U row 14 needs an extra intermediate.
        t = set(map(oriented, old[0]))
        t.update(tuple(int(i == j) for i in range(6)) for j in range(6))
        goal = oriented(old[0][13])
        check(sum(map(abs, goal)) == 5, "U row")
        for x, y in combinations_with_replacement(t, 2):
            for sign in (-1, 1):
                check(oriented([a + sign*b for a, b in zip(x, y)]) != goal, "shortcut")
    units = [tuple(int(i == j) for i in range(16)) for j in range(16)]
    terminals = sorted(distinct.union(units))
    size = len(terminals)
    check(len({tuple(x % 2 for x in v) for v in terminals}) == size, "residues")
    check(all(any(x % 2 for x in v) for v in terminals), "even terminal")
    triples, multiplicity = set(), Counter()
    for i, j in combinations_with_replacement(range(size), 2):
        for sign in (-1, 1):
            z = oriented([x + sign*y for x, y in zip(terminals[i], terminals[j])])
            if z in terminals:
                triples.add(tuple(sorted((i, j, terminals.index(z)))))
            elif any(z):
                multiplicity[z] += 1
    census = Counter(multiplicity.values())
    check(census == ({1: 1097, 2: 19, 3: 1} if ternary else {1: 1320, 2: 17}), "pairs")
    check(len(triples) == (6 if ternary else 5), "triples")
    for h in range(4 if ternary else 5):
        one_helper = sum(sorted(multiplicity.values(), reverse=True)[:h])
        capacity = len(triples) + one_helper + h*(h-1)//2 + h
        check(capacity < counts[2] + h, "helper bound")


def main():
    new, old = load("factors.txt"), load("reference.txt")
    prior = load("ternary.txt")
    for data, height, weights in [(new, 1, [40, 49, 51]), (old, 2, [54, 68, 133]),
                                  (prior, 1, [60, 44, 99])]:
        check(max(abs(x) for part in data for v in part for x in v) == height, "height")
        check([sum(x != 0 for v in part for x in v) for part in data] == weights, "support")
        check(errors(data) == 0, "tensor mismatch")
    fixed_map_facts(old, False)
    fixed_map_facts(prior, True)
    check_program(new)
    new[0][0][2] *= -1
    check(errors(new) == 9, "sign tamper escaped")
    print("PASS kk4 Z | 576 coordinates | 22 products | 12+12+30=54 | height 1 | 140 nonzeros | fixed costs >=65, >=59 | tamper rejected")


if __name__ == "__main__":
    main()
