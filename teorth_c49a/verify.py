"""Independent integer check of a 15-bit sunflower walk and its lower bound."""

import argparse
import itertools
import json
from pathlib import Path


class Rejected(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def read_walk(text):
    lines = iter(text.splitlines())

    def row():
        fields = next(lines, "").split()
        require(fields and all(f.isascii() and f.isdecimal() for f in fields),
                "expected a row of nonnegative integers")
        return tuple(map(int, fields))

    def count():
        values = row()
        require(len(values) == 1, "expected one count")
        return values[0]

    n = count()
    require(n >= 2, "missing terminal state")
    relation = set()
    for _ in range(count()):
        triple = row()
        require(len(triple) == 3 and max(triple) < n, "bad state triple")
        require(triple not in relation, "duplicate state triple")
        relation.add(triple)
    edges = {}
    for _ in range(count()):
        values = row()
        require(len(values) >= 4, "empty edge")
        i, a, size, *words = values
        require(max(i, a) < n and (i, a) not in edges, "bad edge")
        require(len(words) == size, "wrong list length")
        require(max(words) < 1 << 15, "word out of range")
        require(len(set(words)) == size, "duplicate word")
        edges[i, a] = words
    require(not list(lines), "trailing data")
    require(all((s, s, s) in relation for s in range(n)), "missing diagonal")
    require((0, 0, 1) in relation, "missing start triple")
    require((0, 1, 1) not in relation, "forbidden terminal triple")
    for triple in relation:
        require(all(t in relation for t in itertools.permutations(triple)),
                "asymmetric relation")
    return n, relation, edges


def third_words(index, shift, bits):
    """Each bit of table[x][y] represents one possible third word z."""
    full = (1 << len(index)) - 1
    table = [[full]]
    for pos in range(shift, shift + bits):
        ones = sum(tag for word, tag in index.items() if word & (1 << pos))
        zeros = full ^ ones
        # The bit pair 00 leaves z free, 01 and 10 force 0 and 11 forces 1.
        low, high = [], []
        for row in table:
            off = [v & zeros for v in row]
            low.append(row + off)
            high.append(off + [v & ones for v in row])
        table = low + high
    return table


def check_layers(relation, edges):
    index = {w: 1 << j for j, w in enumerate(sorted(set().union(*edges.values())))}
    mask = {e: sum(index[w] for w in words) for e, words in edges.items()}
    lo = third_words(index, 0, 8)
    hi = third_words(index, 8, 7)
    split = {e: [(w & 255, w >> 8) for w in words] for e, words in edges.items()}

    # A simultaneous permutation of three walks preserves every condition.
    order = sorted(edges, key=lambda e: len(edges[e]))
    transitions = {tuple(sorted(t)): set() for t in relation}
    allowed = live = 0
    for p, e in enumerate(order):
        for q in range(p, len(order)):
            f = order[q]
            compatible = 0
            for r, x in enumerate(edges[e]):
                a, b = lo[x & 255], hi[x >> 8]
                if e == f:
                    # Hold out x = y = z for the single-edge layer test.
                    compatible |= (a[x & 255] & b[x >> 8]) ^ index[x]
                    pairs = split[f][r + 1:]
                else:
                    pairs = split[f]
                for u, v in pairs:
                    compatible |= a[u] & b[v]
            if e == f:
                require(not compatible & mask[e], "same-edge layer violation")
                compatible |= mask[e]  # Restore held-out words for mixed edges.
            for g in order[q:]:
                source = tuple(sorted((e[0], f[0], g[0])))
                if source not in transitions:
                    continue
                multiplicity = 1 if e == g else 3 if e == f or f == g else 6
                allowed += multiplicity
                if not compatible & mask[g]:
                    continue
                live += multiplicity
                target = tuple(sorted((e[1], f[1], g[1])))
                require(target in transitions, "relation not forward closed")
                require(target[0] != target[2] or e == g, "mixed-edge layer violation")
                transitions[source].add(target)

    reached = {(0, 0, 0), (0, 0, 1), (1, 1, 1)}
    pending = list(reached)
    while pending:
        for successor in transitions[pending.pop()] - reached:
            reached.add(successor)
            pending.append(successor)
    require(reached == transitions.keys(), "unreachable state triple")
    return allowed, live


def matrix(n, edges):
    return [[len(edges.get((i, j), ())) for j in range(n)] for i in range(n)]


def apply(m, v):
    return [sum(a * x for a, x in zip(row, v)) for row in m]


def read_certificate(text):
    def invalid(_):
        raise Rejected("noninteger number")

    def unique(pairs):
        require(len(pairs) == len(dict(pairs)), "duplicate key")
        return dict(pairs)

    cert = json.loads(text, parse_float=invalid, parse_constant=invalid,
                      object_pairs_hook=unique)
    keys = {"n", "M", "subEig", "P_num", "Q_den", "K0_init", "D_init",
            "bound_num", "bound_den", "bound"}
    require(type(cert) is dict and cert.keys() == keys, "certificate fields")
    for key in keys - {"M", "subEig", "bound"}:
        require(type(cert[key]) is int and cert[key] > 0, "expected positive integer")
    return cert


def check_rate(m, c):
    n = len(m)
    require(c["n"] == n and c["M"] == m and
            all(type(t) is int for row in c["M"] for t in row), "matrix mismatch")
    v = c["subEig"]
    require(type(v) is list and len(v) == n and
            all(type(t) is int and t > 0 for t in v), "invalid vector")
    p, q = c["P_num"], c["Q_den"]
    require(all(p * x <= q * y for x, y in zip(v, apply(m, v))), "subeigenvector")
    finish = [1, 1] + [0] * (n - 2)
    for _ in range(c["K0_init"]):
        finish = apply(m, finish)
    require(all(x <= c["D_init"] * y for x, y in zip(v, finish)), "terminal cover")
    a, b = c["bound_num"], c["bound_den"]
    require(c["bound"] == f"{a}/{b}", "bound label")
    require(a ** 15 * q < b ** 15 * p, "rate inequality")
    return a, b


def comparison(m, a, b):
    # For x > 0, min_i (Mx)_i/x_i <= rho(M) <= max_i (Mx)_i/x_i.
    v = [1] * len(m)
    for _ in range(80):
        v = apply(m, v)
    require(min(v) > 0, "comparison vector")
    w = apply(m, v)
    require(all(y * b ** 15 < x * a ** 15 for x, y in zip(v, w)),
            "strict improvement unproved")
    scale = 10 ** 18
    left, right = 0, scale * (1 + max(map(sum, m)))
    while left + 1 < right:
        mid = (left + right) // 2
        if all(x * mid ** 15 < y * scale ** 15 for x, y in zip(v, w)):
            left = mid
        else:
            right = mid
    require(all(y * scale ** 15 < x * right ** 15 for x, y in zip(v, w)),
            "comparison interval too wide")
    print(f"{left}/{scale} < old rate < {right}/{scale} < {a}/{b}"
          if right * b < a * scale else f"old rate < {a}/{b}")


def mutations(data, text, m):
    # Each test must trip its intended check. Crashes do not count.
    killed = 0

    def reject(label, reason, fn, *args):
        nonlocal killed
        try:
            fn(*args)
        except Rejected as exc:
            if str(exc) == reason:
                killed += 1
                print(f"Rejected {label} ({reason})")
                return
            raise RuntimeError(f"{label} failed the wrong check") from exc
        raise RuntimeError(f"{label} was accepted")

    n, relation, edges = read_walk(data)
    lines = data.splitlines()
    t = len(relation)
    triples, rows = lines[2:2+t], lines[3+t:]

    def altered(label, reason, ts=triples, es=rows):
        values = [str(n), str(len(ts)), *ts, str(len(es)), *es]
        reject(label, reason, read_walk, "\n".join(values))

    altered("duplicate triple", "duplicate state triple", triples + [triples[0]])
    altered("out-of-range state", "bad state triple", triples + [f"0 0 {n}"])
    altered("missing 111", "missing diagonal", [s for s in triples if s.split() != list("111")])
    altered("missing 001", "missing start triple", [s for s in triples if s.split() != list("001")])
    altered("missing 100", "asymmetric relation", [s for s in triples if s.split() != list("100")])
    altered("insert 011", "forbidden terminal triple", triples + ["0 1 1", "1 0 1", "1 1 0"])
    altered("duplicate edge", "bad edge", es=rows + [rows[0]])
    altered("wrong size", "wrong list length", es=rows[1:] + [rows[0] + " 0"])
    prefix = rows[0].split()[:2]
    altered("16th bit", "word out of range", es=rows[1:] + [" ".join(prefix + ["1", "32768"])])
    altered("repeated word", "duplicate word", es=rows[1:] + [" ".join(prefix + ["2", "1", "1"])])

    orbit = set(itertools.permutations((0, 1, 2)))
    reject("drop reachable orbit", "relation not forward closed", check_layers, relation - orbit, edges)
    # Keep only the offending transitions to isolate each layer failure.
    x = edges[0, 0][0]
    reject("copy to second start", "mixed-edge layer violation", check_layers,
           relation, {(0, 0): [x], (1, 0): [x]})
    reject("copy to second end", "relation not forward closed", check_layers,
           relation, {(0, 0): [x], (0, 1): [x]})
    reject("three distinct petals", "same-edge layer violation", check_layers,
           relation, {(0, 0): [1, 256, 16384]})
    reject("comparable words", "same-edge layer violation", check_layers,
           relation, {(0, 0): [1, 257]})
    reject("prune transitions", "unreachable state triple", check_layers,
           relation, {(0, 0): [x]})

    c = read_certificate(text)
    v = c["subEig"]
    a, b = c["bound_num"], c["bound_den"]

    def rate(label, reason, **changes):
        def check(value):
            check_rate(m, read_certificate(value))
        reject(label, reason, check, json.dumps(dict(c, **changes)))

    rate("wrong dimension", "matrix mismatch", n=n+1)
    rate("wrong edge size", "matrix mismatch", M=[[m[0][0]+1, *m[0][1:]], *m[1:]])
    rate("zero entry", "invalid vector", subEig=[0, *v[1:]])
    rate("negative entry", "invalid vector", subEig=[-1, *v[1:]])
    rate("boolean entry", "invalid vector", subEig=[True, *v[1:]])
    rate("short vector", "invalid vector", subEig=v[:-1])
    rate("inflate quotient", "subeigenvector", P_num=c["Q_den"] * (1 + max(map(sum, m))))
    rate("zero divisor", "expected positive integer", Q_den=0)
    rate("insufficient cover", "terminal cover", D_init=1,
         subEig=[(1 + max(map(sum, m))) ** c["K0_init"] * y for y in v])
    rate("wrong label", "bound label", bound="0/1")
    rate("inflate rate", "rate inequality", bound_num=2*b, bound=f"{2*b}/{b}")
    reject("self comparison", "strict improvement unproved", comparison, m, a, b)
    print(f"{killed}/{killed} negative controls rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("automaton", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--compare", type=Path, metavar="OLD_AUTOMATON")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    data = args.automaton.read_text(encoding="ascii")
    text = args.certificate.read_text(encoding="ascii")
    n, relation, edges = read_walk(data)
    c = read_certificate(text)
    m = matrix(n, edges)
    a, b = check_rate(m, c)
    allowed, live = check_layers(relation, edges)
    if args.compare:
        size, _, old = read_walk(args.compare.read_text(encoding="ascii"))
        comparison(matrix(size, old), a, b)
    print(f"{n} states, {len(edges)} edges, {sum(map(sum, m))} words")
    print(f"{len(edges) ** 3} ordered edge triples, {allowed} with allowed sources,"
          f" {live} of these with compatible labels")
    print(f"{len(relation)} reachable ordered state triples, zero violations")
    print(f"Certified lower bound > {a}/{b}")
    if args.test:
        mutations(data, text, m)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        raise SystemExit(f"Rejected: {exc}") from None
