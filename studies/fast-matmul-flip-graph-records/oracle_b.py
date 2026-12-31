"""Sparse outer products, signed edge joins and symbolic wire propagation."""
import itertools
import os

base = os.path.dirname(os.path.realpath(__file__))


def expect(value, expected):
    if value != expected:
        raise RuntimeError((value, expected))


def decode(filename):
    with open(os.path.join(base, filename), encoding="ascii") as stream:
        expect(stream.readline().strip(), "kk 4 22")
        terms = []
        for line in stream:
            fields = tuple(int(s) for s in line.split())
            expect(len(fields), 28)
            terms.append((fields[:6], fields[6:12], fields[12:]))
    expect(len(terms), 22)
    return terms


def nonzeros(seq):
    return {i: z for i, z in enumerate(seq) if z}


def tensor(terms):
    acc = [0] * 576
    for term in terms:
        sparse = [nonzeros(part) for part in term]
        if not all(sparse):
            raise ArithmeticError("empty factor")
        for i, a in sparse[0].items():
            for j, b in sparse[1].items():
                for k, c in sparse[2].items():
                    acc[k*36 + i*6 + j] += a*b*c
    return acc


def spec():
    locations = {}
    for label, (p, q) in enumerate(itertools.combinations(range(4), 2)):
        locations[p, q] = (label, 1)
        locations[q, p] = (label, -1)
    expected = [0 for _ in range(576)]
    for row, middle, col in itertools.product(range(4), repeat=3):
        if row != middle and middle != col:
            a, sa = locations[row, middle]
            b, sb = locations[middle, col]
            expected[36*(4*row + col) + 6*a + b] += sa*sb
    expect(sum(map(abs, expected)), 36)
    return expected


def symbolic():
    with open(os.path.join(base, "circuit.txt"), encoding="ascii") as data:
        tokens = iter(map(int, data.read().split()))
        blocks = []
        costs = []
        for width, arity in [(6, 22), (6, 22), (22, 16)]:
            expect(next(tokens), width)
            gates = next(tokens)
            expect(next(tokens), arity)
            wires = {k: {k-1: 1} for k in range(1, width+1)}
            parents = {}

            def expand(key):
                idx = abs(key)
                if idx not in wires:
                    raise IndexError("dangling wire")
                return {i: (-v if key < 0 else v) for i, v in wires[idx].items()}

            for pos in range(width+1, width+1+gates):
                a, b = next(tokens), next(tokens)
                parents[pos] = (abs(a), abs(b))
                vec = expand(a)
                for i, v in expand(b).items():
                    vec[i] = vec.get(i, 0) + v
                wires[pos] = {i: v for i, v in vec.items() if v}
            signs = [next(tokens) for _ in range(arity)]
            forms = [expand(key) for key in signs]
            active = set(map(abs, signs))
            for child in sorted(parents, reverse=True):
                if child in active:
                    active.update(parents[child])
            expect(active, set(wires))
            costs.append(len(active) - width)
            blocks.append([tuple(row.get(i, 0) for i in range(width)) for row in forms])
        expect(next(tokens, None), None)
    expect(costs, [12, 12, 30])
    expect(sum(costs), 54)
    return list(zip(blocks[0], blocks[1], zip(*blocks[2])))


def sign_key(v):
    for c in v:
        if c:
            return tuple(-x for x in v) if c < 0 else v
    return ()


def historical_bound(terms, bound):
    a, b, w = zip(*terms)
    dims = []
    for rows in (a, b, w):
        axes = set()
        for i in range(len(rows[0])):
            axes.add((0,)*i + (1,) + (0,)*(len(rows[0])-1-i))
        family = axes | set(map(sign_key, rows))
        dims.append(len(family)-len(axes))
    extra = 0
    if bound == 59:
        expect(dims, [17, 13, 18])
        signed = set(a)
        signed.update(tuple(int(i == j) for j in range(6)) for i in range(6))
        signed.update([tuple(-z for z in row) for row in signed])
        blocked = {target for target in a if sum(map(abs, target)) > 1 and
                   all(tuple(v-z for v, z in zip(target, row)) not in signed for row in signed)}
        expect(blocked, {(0, 1, 1, 1, -1, -1)})
        extra = 1
    else:
        expect(dims, [15, 18, 21])
    residues = {sum((v & 1) << i for i, v in enumerate(row)) for row in family}
    expect((len(residues), 0 in residues), (len(family), False))
    relations = set()
    ways = {}
    for p in family:
        for q in family:
            for r in (q, tuple(-x for x in q)):
                total = sign_key(tuple(map(int.__add__, p, r)))
                if total in family:
                    relations.add(tuple(sorted((p, q, total))))
                elif total:
                    ways.setdefault(total, set()).add(tuple(sorted((p, q))))
    expect(len(relations), 6 if extra else 5)
    expect(sum(len(pairs) == 2 for pairs in ways.values()), 19 if extra else 17)
    expect(sum(len(pairs) == 3 for pairs in ways.values()), extra)
    expect(max(map(len, ways.values())), 2 + extra)
    for h in range(22):
        capacity = len(relations) + min(h, extra) + 3*h + h*(h-1)//2
        if capacity >= dims[2] + h:
            expect(sum(dims) + extra + h + len(terms) - 16, bound)
            break
    else:
        raise RuntimeError("missing bound")


def verify():
    goal = spec()
    candidate = symbolic()
    expect(candidate, decode("factors.txt"))
    reference = decode("reference.txt")
    earlier = decode("ternary.txt")
    for terms, size, limit in [(reference, 255, 2), (earlier, 203, 1), (candidate, 140, 1)]:
        vals = [abs(z) for term in terms for seq in term for z in seq]
        expect(len(vals), 616)
        expect((len(vals)-vals.count(0), max(vals)), (size, limit))
        expect(tensor(terms), goal)
    historical_bound(reference, 65)
    historical_bound(earlier, 59)
    left, right, col = candidate[-1]
    flipped = col[:6] + (-col[6],) + col[7:]
    changed = tensor(candidate[:-1] + [(left, right, flipped)])
    expect(sum(abs(x-y) for x, y in zip(changed, goal)), 6)
    print("PASS kk4 Z | 576 coordinates | 22 products | 12+12+30=54 | height 1 | 140 nonzeros | fixed costs >=65, >=59 | tamper rejected")


if __name__ == "__main__":
    verify()
