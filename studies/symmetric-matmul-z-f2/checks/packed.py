"""Positional encoding over Z, parallel truth tables over the binary field."""
import itertools
import re
from pathlib import Path


def insist(ok):
    if not ok:
        raise ValueError("packed check failed")


def load(name, counts, binary):
    with Path("data", name + ".txt").open(encoding="ascii") as f:
        factors = []
        for _ in range(15):
            line = f.readline().split()
            insist([len(s) for s in line] == [6, 6, 9])
            insist(all(set(s) <= set("0+" if binary else "0+-") for s in line))
            factors.append([[int(c == "+") - int(c == "-") for c in s] for s in line])
        layers = []
        for n, size in zip(counts, [15, 15, 9]):
            insist(int(f.readline()) == n)
            pairs = [list(map(int, f.readline().split())) for _ in range(n)]
            taps = list(map(int, f.readline().split()))
            insist(len(taps) == size and all(len(p) == 2 for p in pairs))
            layers.append((pairs, taps))
        insist(not f.read().strip())
    return factors, layers


def published(source):
    # Decode the original expressions, keeping the authors' product order.
    lines = Path("data/kgp.txt").read_text(encoding="ascii").strip().split("\n\n")
    def terms(text, tag, size):
        row = [0] * size
        for sg, pos in re.findall(r"([+-]?) *" + tag + r"(\d+)", text):
            row[int(pos)-1] = -1 if sg == "-" else 1
        return row
    w = [terms(line, "m", 15) for line in lines[1].splitlines()]
    for r, line in enumerate(lines[0].splitlines()):
        insist(source[r] == [terms(line, "a", 6), terms(line, "b", 6),
                             [row[r] for row in w]])
    for block, cost in zip(zip(*source), (12, 15, 15)):
        insist(len({tuple(map(abs, v)) for v in block if sum(map(abs, v)) > 1}) == cost)


def run(name, sizes, weight):
    two = name == "binary"
    rows, program = load(name, sizes, two)
    if name == "published":
        published(rows)
    insist(sum(abs(x) for r in rows for col in r for x in col) == weight)
    insist(all(any(col) for r in rows for col in r))
    # The 64-bit digit spacing exceeds the signed growth from all stages.
    # Exponents i + 6*j uniquely encode ordered monomials.
    def vectors(offset):
        if two:
            return [sum(((q >> (i+offset)) & 1) << q for q in range(4096))
                    for i in range(6)]
        return [1 << (64*i*(6 if offset else 1)) for i in range(6)]
    a, b = vectors(0), vectors(6)
    def combine(x, y):
        return x ^ y if two else x + y
    def product(x, y):
        return x & y if two else x * y
    def linear(x, coefficients):
        s = 0
        for v, c in zip(x, coefficients, strict=True):
            if c:
                s = combine(s, v * c)
        return s
    positions = list(itertools.combinations_with_replacement(range(3), 2))
    def ix(i, j):
        return positions.index(tuple(sorted((i, j))))
    want = [linear([product(a[ix(i, k)], b[ix(k, j)]) for k in range(3)], [1]*3)
            for i, j in itertools.product(range(3), repeat=2)]

    def evaluate():
        p = [product(linear(a, x), linear(b, y)) for x, y, _ in rows]
        return [linear(p, z) for z in zip(*(r[2] for r in rows))]
    insist(evaluate() == want)
    coef = gates = picks = 0
    for triple in rows:
        for col in triple:
            for j, old in enumerate(col):
                for alt in ([0, 1] if two else [-1, 0, 1]):
                    if alt != old:
                        col[j] = alt
                        insist(evaluate() != want)
                        coef += 1
                col[j] = old

    def simulate(layer, inputs):
        mem = [0, *inputs]
        for i, j in layer[0]:
            if not 0 < i < len(mem) or not 0 < abs(j) < len(mem):
                return None
            if i == abs(j) or (two and j < 0):
                return None
            mem.append(combine(mem[i], mem[j]) if j > 0 else mem[i] - mem[-j])
        if any(not 0 < u < len(mem) for u in layer[1]):
            return None
        return [mem[u] for u in layer[1]]

    top = simulate(program[0], a)
    bot = simulate(program[1], b)
    insist(simulate(program[2], list(map(product, top, bot))) == want)
    for s, layer in enumerate(program):
        n = 15 if s == 2 else 6
        src = [1 << (i if two else 64*i) for i in range(n)]
        maps = [r[s] for r in rows]
        expected = [linear(src, z) for z in (zip(*maps) if s == 2 else maps)]
        insist(simulate(layer, src) == expected)
        for h, pair in enumerate(layer[0], n):
            for side, old in enumerate(pair):
                for value in range(-h if side and not two else 0, h+2):
                    if value == old:
                        continue
                    pair[side] = value
                    insist(simulate(layer, src) != expected)
                    gates += 1
                pair[side] = old
        for j, old in enumerate(layer[1]):
            for value in range(n+len(layer[0])+2):
                if value != old:
                    layer[1][j] = value
                    insist(simulate(layer, src) != expected)
                    picks += 1
            layer[1][j] = old
    print(name, "packed", "4096 pairs" if two else "324 coefficients",
          "rejected", coef, gates, picks)


run("published", [12, 15, 21], 108)
run("integer", [13, 13, 21], 115)
run("binary", [12, 12, 20], 122)


def output_obstruction(name, sizes, first_choices, uncovered, best_left):
    # Independent small lower bound for each displayed output map.
    rows, _ = load(name, sizes, name == "binary")
    targets = {sum(1 << i for i, x in enumerate(c) if x) for _, _, c in rows}

    def closure(available):
        while True:
            pairs = {x ^ y for x, y in itertools.combinations(available, 2)}
            new = (targets & pairs) - available
            if not new:
                return targets - available, pairs - available, available
            available |= new

    missing, helpers, fixed = closure({1 << i for i in range(9)})
    insist((len(missing), len(helpers)) == (uncovered, first_choices))
    insist(min(len(closure(fixed | {h})[0]) for h in helpers) == best_left)
    print(name, "first auxiliaries", first_choices, "minimum targets still missing", best_left)


output_obstruction("integer", [13, 13, 21], 104, 3, 2)
output_obstruction("binary", [12, 12, 20], 86, 5, 3)
