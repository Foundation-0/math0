"""Read the file as a stream and expand selected wires backwards."""
from collections import defaultdict
from pathlib import Path
from random import Random
import re


def verify(tag, budget, nz):
    stream = iter(Path("data/" + tag + ".txt").read_bytes().split())
    binary = tag == "binary"
    decode = {48: 0, 43: 1}
    if not binary:
        decode[45] = -1
    numbers = []
    data = [[] for _ in range(3)]
    for _ in range(15):
        for stage, length in enumerate((6, 6, 9)):
            vals = list(map(decode.__getitem__, next(stream)))
            if len(vals) != length or not any(vals):
                raise ArithmeticError("malformed term")
            numbers.extend(vals)
            data[stage].append(vals)
    if sum(v != 0 for v in numbers) != nz:
        raise ArithmeticError("wrong weight")
    wires = []
    for size, expected in enumerate(budget):
        if int(next(stream)) != expected:
            raise ArithmeticError("wrong gate count")
        count = 9 if size == 2 else 15
        circuit = [int(next(stream)) for _ in range(2*expected + count)]
        wires.append(circuit)
        numbers.extend(circuit)
    if next(stream, None) is not None:
        raise ArithmeticError("trailing input")
    # Every scalar in the named Lean definition must be the matching file value.
    src = Path("lean/Symmetric.lean").read_text(encoding="utf-8")
    definition = src.split("def " + tag + " : Scheme where\n")[1].split("\n\n")[0]
    if numbers != list(map(int, re.findall(r"-?\d+", definition))):
        raise ArithmeticError("proof data mismatch")

    def reduce(v):
        return v & 1 if binary else v

    def expand(s):
        # Multiplicity of each wire in the requested outputs, starting at the taps.
        tape = wires[s]
        width = (6, 6, 15)[s]
        last = width + budget[s]
        width_out = len(tape) - 2*budget[s]
        adj = [[0]*width_out for _ in range(last + 1)]
        for k, address in enumerate(tape[-width_out:]):
            if address < 1 or address > last:
                return None
            adj[address][k] = 1
        for node in range(last, width, -1):
            pos = (node-width-1)*2
            x, y = tape[pos:pos+2]
            if x <= 0 or y == 0 or max(x, abs(y)) >= node or x == abs(y):
                return None
            if y < 0 and binary:
                return None
            for k, mult in enumerate(adj[node]):
                adj[x][k] += mult
                adj[abs(y)][k] += mult if y > 0 else -mult
        mat = adj[1:width+1]
        oriented = mat if s == 2 else zip(*mat)
        return [list(map(reduce, vector)) for vector in oriented]

    for s in range(3):
        if expand(s) != data[s]:
            raise ArithmeticError("wire expansion")
    layout = (0, 1, 2, 1, 3, 4, 2, 4, 5)
    monomials = defaultdict(int)
    for output in range(9):
        r, c = divmod(output, 3)
        for inner in range(3):
            monomials[layout[3*r+inner], layout[3*inner+c], output] += 1

    def polynomial():
        d = defaultdict(int)
        for u, v, w in zip(*data):
            for i, x in enumerate(u):
                if x:
                    for j, y in enumerate(v):
                        if y:
                            for k, z in enumerate(w):
                                if z:
                                    d[i, j, k] += x*y*z
        return {key: reduce(v) for key, v in d.items() if reduce(v)}
    if polynomial() != monomials:
        raise ArithmeticError("coefficient identity")
    failures = [0, 0, 0]
    for table in data:
        for line in table:
            for index, before in enumerate(line):
                for new in decode.values():
                    if new == before:
                        continue
                    line[index] = new
                    if polynomial() == monomials:
                        raise ArithmeticError("accepted coefficient")
                    failures[0] += 1
                line[index] = before
    for s, tape in enumerate(wires):
        for index, old in enumerate(tape):
            tap = index >= 2*budget[s]
            top = (15 if s == 2 else 6) + min(index // 2, budget[s])
            low = -top if index % 2 and not (tap or binary) else 0
            for replacement in range(low, top+2):
                if replacement != old:
                    tape[index] = replacement
                    if expand(s) == data[s]:
                        raise ArithmeticError("accepted gate or tap")
                    failures[1 + tap] += 1
            tape[index] = old

    def calc(stage, values):
        p = [None] + values
        tape = wires[stage]
        cut = 2*budget[stage]
        for i in range(0, cut, 2):
            x, y = tape[i:i+2]
            p.append(reduce(p[x] + (p[y] if y > 0 else -p[-y])))
        return [p[v] for v in tape[cut:]]

    gen = Random(101)
    for j in range(4096 if binary else 10000):
        xs = ([(j >> k) & 1 for k in range(12)] if binary else
              [gen.randint(-10**9, 10**9) for _ in range(12)])
        a, b = xs[:6], xs[6:]
        left, right = calc(0, a), calc(1, b)
        observed = calc(2, [u*v for u, v in zip(left, right)])
        exact = [reduce(sum(a[layout[3*i+h]] * b[layout[3*h+k]] for h in range(3)))
                 for i in range(3) for k in range(3)]
        if observed != exact:
            raise ArithmeticError("numerical replay")
    print(tag, "reverse map and polynomials, pairs", j+1, "rejected", *failures)


verify("binary", (12, 12, 20), 122)
verify("integer", (13, 13, 21), 115)
verify("published", (12, 15, 21), 108)
