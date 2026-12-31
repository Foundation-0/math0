"""Sparse symbolic arithmetic and direct scalar replay on the six coordinates."""

import random
from itertools import combinations_with_replacement
from pathlib import Path
from re import fullmatch

BASE = Path(__file__).parent
AXES = list(combinations_with_replacement(range(3), 2))


def stop(reason):
    raise RuntimeError(reason)


def numbers(text):
    if not fullmatch(r"-?[0-9]+(?: -?[0-9]+)*", text):
        stop("integer syntax")
    return [int(token) for token in text.split(" ")]


def load_terms(filename):
    with (BASE / filename).open(encoding="ascii") as stream:
        if stream.readline() != "ss 3 14\n":
            stop("wrong tensor")
        terms = []
        for line in stream:
            row = numbers(line.removesuffix("\n"))
            if len(row) != 21 or max(map(abs, row)) > 1:
                stop("factor row")
            terms.append([row[0:6], row[6:12], row[12:21]])
    if len(terms) != 14:
        stop("wrong length")
    return terms


def sparse(v):
    return {k: x % 3 for k, x in enumerate(v) if x % 3}


def accumulate(dst, scale, src):
    for index, value in src.items():
        c = (dst.get(index, 0) + scale*value) % 3
        if c:
            dst[index] = c
        else:
            dst.pop(index, None)


def expansion(t):
    result = {}
    for a, b, c in t:
        for i, u in sparse(a).items():
            for j, v in sparse(b).items():
                for k, w in sparse(c).items():
                    key = i, j, k
                    result[key] = result.get(key, 0) + u*v*w
    return {key: n % 3 for key, n in result.items() if n % 3}


def expected():
    table = {}
    for i, pair in enumerate(AXES):
        for j, other in enumerate(AXES):
            for row, a in set((pair, pair[::-1])):
                for b, col in set((other, other[::-1])):
                    if a == b:
                        key = i, j, row*3+col
                        table[key] = table.get(key, 0)+1
    return table


def decode():
    source = (BASE / "circuit.txt").read_text(encoding="ascii").splitlines()
    result = []
    for start, finish in [(6, 14), (6, 14), (14, 9)]:
        w, n, m = numbers(source.pop(0))
        if w != start or m != finish or n < 0:
            stop("dimensions")
        nodes = []
        for step in range(n+1):
            refs = numbers(source.pop(0))
            if len(refs) != (m if step == n else 2):
                stop("arity")
            parsed = []
            for ref in refs:
                if ref == 0 or abs(ref) > w+step:
                    stop("wire out of range")
                parsed.append((abs(ref)-1, 1 if ref > 0 else 2))
            nodes.append(parsed)
        result.append(nodes)
    if source or [len(x)-1 for x in result] != [13, 12, 22]:
        stop("gate total")
    return result


def symbolic(nodes, basis):
    tape = list(basis)
    for gate in nodes[:-1]:
        row = {}
        for index, multiplier in gate:
            accumulate(row, multiplier, tape[index])
        tape.append(row)
    result = []
    for index, multiplier in nodes[-1]:
        row = {}
        accumulate(row, multiplier, tape[index])
        result.append(row)
    return result


def wires(program):
    left, right, out = program
    units = [{i: 1} for i in range(6)]
    a = symbolic(left, units)
    b = symbolic(right, units)
    columns = symbolic(out, [{k: 1} for k in range(14)])
    weighted = [{j: col[k] for j, col in enumerate(columns) if k in col} for k in range(14)]
    formal = [{(i, j): (x*y) % 3 for i, x in a[k].items() for j, y in b[k].items()}
              for k in range(14)]
    coeff = {(i, j, k): x for k, row in enumerate(symbolic(out, formal))
             for (i, j), x in row.items()}
    return list(zip(a, b, weighted)), coeff


def numeric(plan, source):
    t = source.copy()
    for (i, x), (j, y) in plan[:-1]:
        t.append((x*t[i] + y*t[j]) % 3)
    return [scale*t[at] % 3 for at, scale in plan[-1]]


def direct(a, b):
    r, s, t, u, v, w = a
    h, i, j, k, l, m = b
    return [c % 3 for c in (
        r*h+s*i+t*j, r*i+s*k+t*l, r*j+s*l+t*m,
        s*h+u*i+v*j, s*i+u*k+v*l, s*j+u*l+v*m,
        t*h+v*i+w*j, t*i+v*k+w*l, t*j+v*l+w*m)]


def check():
    goal = expected()
    if len(goal) != 27:
        stop("index join")
    for file, sizes in [("reference.txt", [39, 39, 62]), ("comparison.txt", [34, 41, 45]),
                        ("factors.txt", [38, 34, 47])]:
        rows = load_terms(file)
        if expansion(rows) != goal:
            stop(file)
        if [sum(len(sparse(term[j])) for term in rows) for j in range(3)] != sizes:
            stop("support")
    plan = decode()
    forms, actual = wires(plan)
    if actual != goal or forms != [tuple(sparse(f) for f in term) for term in rows]:
        stop("symbolic circuit")
    if any(not form for triple in forms for form in triple):
        stop("degenerate factor")
    stream = random.Random(314159265)
    for _ in range(10000):
        a = [stream.randint(0, 2) for i in AXES]
        b = [stream.randint(0, 2) for i in AXES]
        u = numeric(plan[0], a)
        v = numeric(plan[1], b)
        z = numeric(plan[2], [u[k]*v[k] for k in range(14)])
        if z != direct(a, b):
            stop("numeric mismatch")

    count = 0
    for triple in rows:
        for form in triple:
            for k in range(len(form)):
                old = form[k]
                for replacement in set(range(-1, 2)) - {old}:
                    form[k] = replacement
                    if expansion(rows) == goal:
                        stop("mutated tensor")
                    count += 1
                form[k] = old
    if count != 588:
        stop("mutation coverage")
    for stage in plan:
        for node in stage[:-1]:
            i, sign = node[1]
            node[1] = (i, 3-sign)
            if wires(plan)[1] == goal:
                stop("gate sign")
            node[1] = (i, sign)
    print("F3 symmetric 3x3 | 14 products | 13+12+22 additions | height 1 | 38+34+47 nonzeros")
    print("324 coordinates | 10000 random pairs | 588 factor changes and 47 gate changes rejected")


if __name__ == "__main__":
    check()
