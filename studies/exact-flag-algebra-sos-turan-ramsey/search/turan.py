"""Build matrix witnesses from exact seeds using the standalone C11 engine."""

import argparse
import itertools
import json
import pathlib
import subprocess
from random import Random

ROOT = pathlib.Path(__file__).resolve().parents[1]
SEEDS = json.loads((ROOT / "prior_art/turan_seeds.json").read_text())


def sparse6(s):
    """Only the small n < 63 sparse6 variant used in these tables."""
    n = ord(s[1]) - 63
    width = (n - 1).bit_length() + 1
    bits = "".join(format(ord(c) - 63, "06b") for c in s[2:])
    a = [0] * n
    v = 0
    for j in range(0, len(bits) - width + 1, width):
        v += int(bits[j])
        x = int(bits[j + 1 : j + width], 2)
        if x >= n or v >= n:
            break
        if x > v:
            v = x
        else:
            a[v] |= 1 << x
            a[x] |= 1 << v
    return a


def matrix(vertices, rule):
    return [
        sum(1 << j for j, y in enumerate(vertices) if i != j and rule(x, y))
        for i, x in enumerate(vertices)
    ]


def polarity(q):
    points = [(1, i, j) for i in range(q) for j in range(q)]
    points += [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    return matrix(points, lambda x, y: sum(a * b for a, b in zip(x, y)) % q == 0)


def biplane56():
    """Search the Hall biplane for a polarity having eight absolute points."""
    lines = []
    for h in SEEDS["B20"]:
        r = int(h, 16)
        lines.extend((r, sum(1 << (j ^ 1) for j in range(56) if (r >> j) & 1)))
    if any((a & b).bit_count() != 2 for a, b in itertools.combinations(lines, 2)):
        raise ValueError("not a biplane")
    all_lines = (1 << 56) - 1
    incidence = [sum(1 << j for j, r in enumerate(lines) if (r >> i) & 1) for i in range(56)]
    chosen = [0] * 56

    def backtrack(domains, trace):
        if not domains:
            return trace == 8
        i = min(domains, key=lambda j: (domains[j].bit_count(), j))
        choices = domains[i]
        while choices:
            flag = choices & -choices
            choices -= flag
            r = lines[flag.bit_length() - 1]
            t = trace + ((r >> i) & 1)
            if t > 8:
                continue
            rest = {}
            for j, pool in domains.items():
                if j == i:
                    continue
                valid = incidence[i] if r & (1 << j) else ~incidence[i]
                pool &= valid & ~flag
                if not pool:
                    break
                rest[j] = pool
            else:
                chosen[i] = r
                if backtrack(rest, t):
                    return True
        return False

    if not backtrack(dict.fromkeys(range(56), all_lines), 0):
        raise ValueError("polarity missing")
    return [r & ~(1 << i) for i, r in enumerate(chosen)]


def norm51():
    """Projective norm graph over GF(16), with prime subfield of order 2."""

    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & 16:
                a ^= 0b10011
        return c

    def norm(x):
        return mul(mul(mul(mul(x, x), x), x), x)

    scalars = sorted({norm(x) for x in range(1, 16)})
    vertices = list(itertools.product(range(17), scalars))

    def edge(x, y):
        i, a = x
        j, b = y
        if i == j:
            return False
        return (1 if 16 in (i, j) else norm(i ^ j)) == mul(a, b)

    return matrix(vertices, edge)


def prune(graph, n):
    """Multi-start minimum-degree deletion with random tie breaking."""
    source = Random(6100 + n)
    best = -1
    for _ in range(128):
        active = (1 << len(graph)) - 1
        while active.bit_count() > n:
            k = min(
                (i for i in range(len(graph)) if active & (1 << i)),
                key=lambda j: ((graph[j] & active).bit_count(), source.getrandbits(32)),
            )
            active ^= 1 << k
        keep = [i for i in range(len(graph)) if active & (1 << i)]
        count = sum((graph[i] & active).bit_count() for i in keep)
        if count > best:
            best = count
            sub = matrix(keep, lambda i, j: (graph[i] >> j) & 1)
    return sub


def polarity8():
    def mul(x, y):
        t = 0
        while y:
            if y & 1:
                t ^= x
            y >>= 1
            x <<= 1
            if x & 8:
                x ^= 0b1011
        return t

    vertices = [(1, i, j) for i in range(8) for j in range(8)]
    vertices += [(0, 1, i) for i in range(8)] + [(0, 0, 1)]
    graph = matrix(vertices, lambda x, y: mul(x[0], y[0]) ^ mul(x[1], y[1]) ^ mul(x[2], y[2]) == 0)
    return graph


def jobs():
    for name, options in sorted(SEEDS.items()):
        if name in ("B20", "extra"):
            continue
        kind = name[:2].upper()
        for s in options:
            g = sparse6(s)
            e = sum(x.bit_count() for x in g) // 2
            if f"_n{len(g)}e{e}." not in name:
                raise ValueError(name)
            yield kind, g
            yield kind, g + [0]
            if len(g) in (49, 41):
                for k in range(2, 6):
                    yield kind, g + [0] * k
    for q in (5, 7):
        yield "C4", polarity(q)
    d = {pow(i, 4, 37) for i in range(1, 37)}
    yield "K23", matrix(range(37), lambda x, y: (x + y) % 37 in d)
    b = biplane56()
    yield "K23", b
    yield "K23", b + [0]
    p = [
        (a, b) for a, b in itertools.product(range(11), repeat=2) if (a, b) < ((-a) % 11, (-b) % 11)
    ]
    yield "K23", matrix(p, lambda x, y: (x[0] * y[1] + x[1] * y[0]) % 11 in (1, 10))
    z = norm51()
    yield "K33", [r % (1 << 48) for r in z[:48]]
    yield "K33", z
    yield "K33", z + [0] * 14
    for n in range(25, 31):
        yield "C4", prune(polarity(5), n)
    for n in range(50, 57):
        yield "C4", prune(polarity(7), n)
    yield "C4", prune(polarity8(), 65)


def furedi9():
    # F_9 = F_3[t]/(t^2+1). Representatives modulo the scalar -1.
    def plus(x, y):
        return ((x % 3 + y % 3) % 3) + 3 * ((x // 3 + y // 3) % 3)

    def times(x, y):
        a, b = x % 3, x // 3
        c, d = y % 3, y // 3
        return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)

    p = [
        (a, b)
        for a, b in itertools.product(range(9), repeat=2)
        if (a, b) < (times(2, a), times(2, b))
    ]
    return matrix(p, lambda x, y: plus(times(x[0], y[1]), times(x[1], y[0])) in (1, 2))


def extra(best):
    def graph(kind, n):
        return [int(row[::-1], 2) for row in best[kind, n][1]]

    def resize(g, n):
        if n >= len(g):
            return g + [0] * (n - len(g))
        return prune(g, n)

    for name, s in sorted(SEEDS["extra"].items()):
        yield name[:2].upper(), sparse6(s)
    for n in range(58, 65):
        yield "C4", resize(graph("C4", 57), n)
        yield "C4", prune(polarity8(), n)
    for n in range(47, 66):
        yield "C6", resize(graph("C6", 46), n)
        # A one-point union cannot create cycles spanning both blocks.
        left = min(n - 24, 41)
        right = n + 1 - left
        if left >= 25:
            known = {
                len(sparse6(s)): sparse6(s) for k, s in SEEDS["extra"].items() if k.startswith("c6")
            }
            a = known[left] if left < 37 else graph("C6", left)
            b = known[right]
            yield "C6", a[:-1] + [a[-1] | (b[0] << (left - 1))] + [r << (left - 1) for r in b[1:]]
    for n in range(25, 66):
        for seed in (graph("K23", 37), furedi9(), graph("K23", 56), graph("K23", 60)):
            if abs(n - len(seed)) <= 12:
                yield "K23", resize(seed, n)
        yield "K33", resize(graph("K33", 51), n)
        if n > 51:
            yield "K33", resize(graph("K33", 65), n)


def run_jobs(binary, inputs, best, steps, start):
    rows = []
    for seed, (kind, g) in enumerate(inputs, start):
        n = len(g)
        bits = " ".join(format(x, f"0{n}b")[::-1] for x in g)
        rows.append(f"{kind} {n} {steps} {seed} {bits}\n")
    run = subprocess.run(
        [binary], input="".join(rows), text=True, stdout=subprocess.PIPE, check=True
    )
    for line in run.stdout.splitlines():
        kind, n, m, bad, *a = line.split()
        n, m = int(n), int(m)
        if bad != "0" or len(a) != n:
            raise ValueError((kind, n, m, bad))
        if (kind, n) not in best or best[kind, n][0] < m:
            best[kind, n] = (m, a)
    if len(run.stdout.splitlines()) != len(rows):
        raise ValueError("incomplete output")
    print("searches", len(rows), "steps per search", steps)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("out", type=pathlib.Path)
    parser.add_argument("--steps", type=int, default=15000)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True)
    best = {}
    run_jobs(args.binary, jobs(), best, args.steps, 61)
    run_jobs(args.binary, extra(best), best, min(args.steps, 1200), 1061)
    if len(best) != 4 * 41:
        raise ValueError("missing order")
    for (kind, n), (m, a) in sorted(best.items()):
        doc = dict(kind="turan", forbid=kind, n=n, edges=m, matrix=a)
        path = args.out / f"turan_{kind}_{n}.json"
        path.write_text(json.dumps(doc, indent=2) + "\n")
        print(kind, n, m)


if __name__ == "__main__":
    main()
