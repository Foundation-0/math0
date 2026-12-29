"""Dense F3 replay, basis evaluation and direct comparison with the sources."""

import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import re

ROOT = Path(__file__).resolve().parent
SHAPES = ((6, 13, 14), (6, 12, 14), (14, 22, 9))


def require(truth, why):
    if not truth:
        raise ValueError(why)


def centred(x):
    return (x + 1) % 3 - 1


def factors(file):
    header, *lines = (ROOT / file).read_text("ascii").splitlines()
    require(header == "ss 3 14" and len(lines) == 14, file)
    data = [tuple(map(int, line.split())) for line in lines]
    for row in data:
        require(len(row) == 21 and set(row) <= {-1, 0, 1}, "coefficient")
        require(any(row[:6]) and any(row[6:12]) and any(row[12:]), "zero factor")
    return [tuple(r[a:b] for r in data) for a, b in ((0, 6), (6, 12), (12, 21))]


def read_source():
    def parse(text, name, width):
        result = [0] * width
        tail = text.replace(" ", "")
        while tail:
            match = re.match(r"([+-]?)([0-9/]*)" + name + r"([0-9]+)", tail)
            require(match, "source term")
            sign, value, index = match.groups()
            f = Fraction(value or "1")
            coeff = f.numerator * pow(f.denominator, -1, 3)
            result[int(index)-1] = centred(-coeff if sign == "-" else coeff)
            tail = tail[match.end():]
        return tuple(result)

    left, right, out = [], [], []
    for line in (ROOT / "published.txt").read_text("ascii").splitlines():
        if not line:
            continue
        label, formula = map(str.strip, line.split("="))
        if label.startswith("m"):
            require(label == "m" + str(len(left)+1), "term numbering")
            a, b = formula[1:-1].split(")(")
            left.append(parse(a, "a", 6))
            right.append(parse(b, "b", 6))
        else:
            require(label == "c" + str(len(out)+1), "result numbering")
            out.append(parse(formula, "m", 14))
    return [tuple(left), tuple(right), tuple(zip(*out))]


def read_stages():
    lines = iter((ROOT / "circuit.txt").read_text("ascii").splitlines())
    answer = []
    for width, count, size in SHAPES:
        require(tuple(map(int, next(lines).split())) == (width, count, size), "stage")
        gates = []
        for i in range(count):
            a, b = map(int, next(lines).split())
            require(0 < abs(a) <= width+i and 0 < abs(b) <= width+i, "gate operand")
            gates.append((a, b))
        outs = tuple(map(int, next(lines).split()))
        require(len(outs) == size and all(0 < abs(i) <= width+count for i in outs), "read")
        needed = set(map(abs, outs))
        for i in reversed(range(count)):
            require(width+i+1 in needed, "unused gate")
            needed.update(map(abs, gates[i]))
        answer.append((gates, outs))
    require(next(lines, None) is None, "trailing lines")
    return answer


def apply(stage, xs):
    tape = [0, *xs]

    def get(i):
        return tape[i] if i > 0 else -tape[-i]

    for p, q in stage[0]:
        tape.append(centred(get(p) + get(q)))
    return tuple(get(i) for i in stage[1])


def units(n):
    return [tuple(int(j == i) for i in range(n)) for j in range(n)]


def execute(program, x, y):
    left = apply(program[0], x)
    right = apply(program[1], y)
    return apply(program[2], [centred(a*b) for a, b in zip(left, right, strict=True)])


def matrix(row):
    a, b, c, d, e, f = row
    return ((a, b, c), (b, d, e), (c, e, f))


def dot(a, b):
    return centred(sum(x*y for x, y in zip(a, b, strict=True)))


def standard(x, y):
    return tuple(dot(row, col) for row in matrix(x) for col in zip(*matrix(y)))


def decomposition(data, x, y):
    u, v, w = data
    products = [dot(x, a)*dot(y, b) for a, b in zip(u, v, strict=True)]
    return tuple(dot(products, row) for row in zip(*w))


def tensor(data):
    return all(decomposition(data, x, y) == standard(x, y)
               for x, y in product(units(6), repeat=2))


def support(data):
    return tuple(sum(v != 0 for row in part for v in row) for part in data)


def normal(a):
    neg = tuple(-x for x in a)
    return max(a, neg)


def excludes(rows, width, extra):
    """Branch over every attainable extra sum after exhausting requested rows."""
    inputs = frozenset(units(width))
    wanted = frozenset(map(normal, rows))

    @lru_cache(maxsize=8192)
    def options(a, b, s):
        return normal(tuple(centred(x + s*y) for x, y in zip(a, b)))

    def can(current, depth):
        while True:
            candidates = {options(a, b, s)
                          for a, b in combinations(current, 2) for s in (-1, 1)}
            new = (wanted & candidates) - current
            if not new:
                break
            current = current | new
        if wanted <= current:
            return True
        if not depth:
            return False
        return any(can(current | {x}, depth-1) for x in candidates-current)

    return not can(inputs, extra)


def main():
    data = factors("factors.txt")
    source = factors("reference.txt")
    other = factors("comparison.txt")
    require(read_source() == source, "rational reduction")
    raw = json.loads((ROOT / "reed.json").read_text("ascii"))
    require(other == [tuple(tuple(map(centred, row)) for row in raw[m]) for m in "UVW"],
            "field reduction")
    require(support(source) == (39, 39, 62) and support(other) == (34, 41, 45), "baselines")
    require(support(data) == (38, 34, 47), "new support")
    require(all(tensor(t) for t in (source, other, data)), "tensor")
    for ref, expected, depth in ((source, (13, 13, 13), 2), (other, (11, 14, 14), 1)):
        counts = tuple(len(set(map(normal, part))-set(units(len(part[0])))) for part in ref)
        require(counts == expected, "distinct outputs")
        require(excludes(ref[0], 6, 0) and excludes(ref[2], 9, depth), "reference cost")
    require(excludes(other[1], 6, 0), "second input")

    circuit = read_stages()
    for k, (width, _, _) in enumerate(SHAPES):
        columns = tuple(apply(circuit[k], x) for x in units(width))
        require((columns if k == 2 else tuple(zip(*columns))) == data[k], "stage factors")
    for x, y in product(units(6), repeat=2):
        require(execute(circuit, x, y) == standard(x, y), "basis execution")
    rng = Random(672347)
    for _ in range(10000):
        x, y = [tuple(rng.randrange(-1, 2) for _ in range(6)) for _ in range(2)]
        require(standard(x, y) == execute(circuit, x, y) == decomposition(data, x, y), "random")

    for part, step in product(range(3), (-1, 1)):
        changed = [list(map(list, block)) for block in data]
        for row in changed[part]:
            for j, v in enumerate(row):
                row[j] = centred(v+step)
                require(not tensor(changed), "accepted altered coefficient")
                row[j] = v
    for gates, _ in circuit:
        for j, (a, b) in enumerate(gates):
            gates[j] = (-a, b)
            require(any(execute(circuit, x, y) != standard(x, y)
                        for x, y in product(units(6), repeat=2)), "undetected sign")
            gates[j] = (a, b)
    print("F3 symmetric 3x3 | 14 products | 13+12+22 additions | height 1 | 38+34+47 nonzeros")
    print("324 coordinates | 10000 random pairs | 588 factor changes and 47 gate changes rejected")


if __name__ == "__main__":
    main()
