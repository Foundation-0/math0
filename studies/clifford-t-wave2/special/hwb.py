"""Resynthesize HWB using shortest paths in spaces of Boolean functions.

All coordinates are complete 128-bit truth tables. Quotient by constants
and by reversible linear gates. Each AND replaces one coordinate by its
XOR with a product of two retained coordinates. Search two small windows.
"""

import itertools
from collections import Counter
from functools import cache
from pathlib import Path

BASE = Path(__file__).resolve().parent
N = 7
ONE = (1 << (1 << N)) - 1
INPUT = [sum(1 << j for j in range(1 << N) if j >> i & 1) for i in range(N)]


def seed():
    lines = (BASE.parent / "reference/qc/hwb6.qc").read_text().splitlines()
    wires = next(x.split()[1:] for x in lines if x.startswith(".v "))
    y = INPUT[:]
    states = [y.copy()]
    for line in lines[lines.index("BEGIN") + 1 : lines.index("END")]:
        gate, *args = line.split()
        p = [wires.index(w) for w in args]
        if gate == "X":
            y[p[0]] ^= ONE
        elif gate == "tof":
            y[p[1]] ^= y[p[0]]
        elif gate in ("Z", "Zd"):
            a, b, t = p
            y[t] ^= y[a] & y[b]
            states.append(y.copy())
    # Updates 2+3 and 10+11 each span one edge. Reconstruct them below.
    del states[10], states[2]
    return wires, states, y


def reduce(x, m, B):
    while x and x.bit_length() in B:
        y, k = B[x.bit_length()]
        x ^= y
        m ^= k
    return x, m


def elim(g):
    B = {}
    for i, (x, m) in enumerate(g):
        y, q = reduce(x, 1 << i, B)
        if y:
            B[y.bit_length()] = y, q
    return B


def parity(x):
    return min(x, x ^ ONE)


def base(x):
    t = set()
    for v in x:
        p = parity(v)
        for u in sorted(t, reverse=True):
            p = min(p, p ^ u)
        if p:
            t = {min(r, r ^ p) for r in t} | {p}
    return tuple(sorted(t))


def span(x):
    r = [0]
    for v in x:
        r += [v ^ a for a in r]
    return r


def red(v, w):
    for u in w[::-1]:
        v = min(v, v ^ u)
    return v


@cache
def pairs(a, b):
    return [
        j
        for j in range(1, 128)
        if not ((a & j).bit_count() % 2 or (b & j).bit_count() % 2)
    ]


@cache
def succ(x, y):
    X = span(x)
    Y = span(y)
    W = {r: i for i, r in enumerate(X)}
    u = [W[r] for r in Y if r in W]
    v = {red(r, x): r for r in Y}
    ans = {}
    for a in range(1, 128):
        for b in range(a + 1, 128):
            if a ^ b < b:
                continue
            p = X[a] & X[b]
            q = red(p, x)
            if not q or q not in v:
                continue
            z = v[q]
            t = W[z ^ p]
            if t in u:
                continue
            for j in pairs(a, b):
                if not (j & t).bit_count() % 2:
                    continue
                if any((j & h).bit_count() % 2 for h in u):
                    continue
                pivot = j & -j
                k = [
                    X[1 << i] if not (1 << i) & j else X[(1 << i) ^ pivot]
                    for i in range(7)
                ]
                k[(pivot.bit_length() - 1)] = z
                ans[base(k)] = (X[a], X[b], j)
    return ans


@cache
def paths(x, y):
    if x == y:
        return [[x]]
    return [[x] + p for v in succ(x, y) for p in paths(v, y)]


@cache
def step(x, y):
    a, b, j = succ(x, y)[y]
    return a, b, x[(j & -j).bit_length() - 1], j


def repair(path):
    free = [(ONE, None)]
    for j, x in enumerate(path):
        for a, b in itertools.combinations_with_replacement(x, 2):
            free.append((a & b, (j, a, b)))
    basis = elim(free)
    res = [
        reduce(a & b & t, 0, basis)[0]
        for a, b, t, j in (step(x, y) for x, y in itertools.pairwise(path))
    ]
    sol = {0: 0}
    for i, r in enumerate(res):
        for k, m in list(sol.items()):
            if (k ^ r) not in sol or (sol[k ^ r]).bit_count() < m.bit_count() + 1:
                sol[k ^ r] = m | (1 << i)
    return len(res) - sol[0].bit_count(), sol[0], len(basis)


def correction(path, active):
    """Choose translated square differences. Signs are repaired separately."""
    options = []
    for i in active:
        x, y = path[i : i + 2]
        a, b, _, _ = step(x, y)
        common = set(span(x)) & set(span(y))
        options.append(
            sorted({tuple(sorted((w, w ^ a, w ^ b, w ^ a ^ b))) for w in common})
        )

    def weight(group):
        counts = Counter(v for p in group for v in p if v)
        return (sum(c % 2 for c in counts.values()), len(counts))

    squares = min(itertools.product(*options), key=weight)
    terms = {}
    error = 0
    for i, sq in zip(active, squares):
        x, y = path[i : i + 2]
        a, b, _, _ = step(x, y)
        w = sq[0]
        error ^= a & b & w
        for v, k in ((w, -1), (w ^ a, 1), (w ^ b, 1), (w ^ a ^ b, -1)):
            if v:
                j, c = terms.get(v, (i, 0))
                terms[v] = j, c + k
    return terms, error


def final_linear(xs, target):
    """Express target rows in the available frame and reduce back to I."""
    table = span(xs)
    mat = [table.index(parity(v)) for v in target]
    gates = []

    def add(a, b):
        mat[b] ^= mat[a]
        gates.append(("CNOT", a, b))

    for i in range(N):
        if not (mat[i] >> i) & 1:
            j = next(k for k in range(i + 1, N) if (mat[k] >> i) & 1)
            add(j, i)
        for j in range(N):
            if j != i and (mat[j] >> i) & 1:
                add(i, j)
    return gates[::-1] + [("X", k) for k, v in enumerate(target) if v != parity(v)]


def build(path, active, target):
    terms, error = correction(path, active)
    x = list(map(parity, INPUT))
    frames, stages = [], []
    for i, (before, after) in enumerate(itertools.pairwise(path)):
        a, b, _, _ = step(before, after)
        changes = [j for j, v in enumerate(x) if red(v, after)]

        def price(t, changes=changes, a=a, b=b):
            rows = [
                v ^ (x[t] if j != t and j in changes else 0) for j, v in enumerate(x)
            ]
            s = span(rows)
            return sum(s.index(q).bit_count() for q in (a, b))

        t = min(changes, key=price)
        gates = []
        for j in changes:
            if j != t:
                gates.append(("CNOT", t, j))
                x[j] ^= x[t]
        frames.append(x.copy())
        s = span(x)
        body = []
        for v, (pos, n) in terms.items():
            if i == pos and n:
                q = [k for k in range(N) if s.index(v) >> k & 1]
                compute = [("CNOT", r, q[0]) for r in q[1:]]
                body.extend(
                    compute
                    + [("T" if n > 0 else "T*", q[0])] * (abs(n) % 2)
                    + [("S" if n > 0 else "S*", q[0])] * (abs(n) // 2)
                    + compute[::-1]
                )
        if i not in active:
            error ^= a & b & x[t]
            body.append(("S*", t))
        body.append(("H", t))
        for c, k in ((a, "T"), (b, "T*"), (a, "T"), (b, "T*")):
            body.append((k, t))
            body.extend(("CNOT", j, t) for j in range(N) if s.index(c) >> j & 1)
        body.append(("H", t))
        if i not in active:
            body.append(("S", t))
        x[t] ^= a & b
        if base(x) != after:
            raise ValueError("edge did not reach its destination")
        stages.append((gates, body))
    frames.append(x)
    stages.append(([], final_linear(x, target)))
    src = []
    for i, x in enumerate(frames):
        for a, b in itertools.combinations_with_replacement(range(N), 2):
            src.append((x[a] & x[b], (i, a, b)))
    src.sort(key=lambda z: z[1][1] != z[1][2])
    defect, support = reduce(error, 0, elim(src))
    if defect:
        raise ValueError("unsolved sign")
    answer = [("X", j) for j, v in enumerate(INPUT) if v != parity(v)]
    for i, (gates, body) in enumerate(stages):
        answer.extend(gates)
        for p, (_, (pos, a, b)) in enumerate(src):
            if i == pos and support >> p & 1:
                if a == b:
                    answer.append(("Z", a))
                else:
                    answer.extend(
                        [("S", a), ("S", b), ("CNOT", a, b), ("S*", b), ("CNOT", a, b)]
                    )
        answer.extend(body)
    return answer


if __name__ == "__main__":
    wires, states, target = seed()
    states = list(map(base, states))
    candidates = []
    left = paths(states[0], states[3])
    right = paths(states[3], states[7])
    for a, b in itertools.product(left, right):
        path = a[:-1] + b[:-1] + states[7:]
        size, m, _ = repair(path)
        active = [i for i in range(len(path) - 1) if not (m >> i & 1)]
        candidates.append((size, active, path))
    size, active, path = min(candidates, key=lambda x: x[0])
    gates = build(path, active, target)
    header = [".v " + " ".join(wires), ".i " + " ".join(wires), "BEGIN"]
    qc = [" ".join([k] + [wires[i] for i in q]) for k, *q in gates]
    (BASE / "out").mkdir(exist_ok=True)
    (BASE / "out/hwb6.qc").write_text("\n".join(header + qc + ["END", ""]))
    print("windows", len(left), len(right), "residual positions", active)
    print("hwb6", dict(Counter(g[0] for g in gates)))
