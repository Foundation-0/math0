"""Emit canonical graph certificates or whitespace-delimited native fixtures."""

import argparse
import hashlib
import json
import sys
from itertools import product


def adjacency(n, related):
    return [[j for j in range(n) if related(i, j)] for i in range(n)]


def petersen():
    # Outer pentagon, spokes, inner pentagram.
    adj = [[] for _ in range(10)]
    for i in range(5):
        for a, b in ((i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)):
            adj[a].append(b)
            adj[b].append(a)
    return [sorted(row) for row in adj]


def paley(q):
    if q == 9:
        # a+bi has label a+3b, with i^2 = -1 over F_3.
        squares = {((a*a - b*b) % 3, (2*a*b) % 3)
                   for a, b in product(range(3), repeat=2) if a or b}
        return adjacency(q, lambda x, y: ((x % 3 - y % 3) % 3,
                                         (x // 3 - y // 3) % 3) in squares)
    squares = {x*x % q for x in range(1, q)}
    return adjacency(q, lambda x, y: (x - y) % q in squares)


def canonical(values):
    return min(values, tuple((-x) % 5 for x in values))


def projective_group():
    return sorted({canonical((a, b, c, d))
                   for a, b, c, d in product(range(5), repeat=4)
                   if (a*d - b*c) % 5 == 1})


def psl5():
    def mul(left, right):
        a, b, c, d = left
        e, f, g, h = right
        return canonical(((a*e + b*g) % 5, (a*f + b*h) % 5,
                          (c*e + d*g) % 5, (c*f + d*h) % 5))

    group = projective_group()
    identity = (1, 0, 0, 1)
    involutions = [g for g in group if g != identity and mul(g, g) == identity]
    index = {g: i for i, g in enumerate(group)}
    return [sorted(index[mul(g, s)] for s in involutions) for g in group]


def configuration(n, d):
    """Use digest order as a reproducible shuffle of the labelled stubs."""
    for trial in range(1000):
        def key(i):
            return hashlib.sha256(f"{n}/{d}/{trial}/{i}".encode("ascii")).digest()

        order = sorted(range(n*d), key=key)
        adj = [[] for _ in range(n)]
        for left, right in zip(order[::2], order[1::2], strict=True):
            u, v = left // d, right // d
            if u == v or v in adj[u]:
                break
            adj[u].append(v)
            adj[v].append(u)
        else:
            return [sorted(row) for row in adj]
    raise ValueError("configuration search exhausted")


def graphs():
    for n in (4, 6):
        yield f"K{n}", adjacency(n, lambda i, j: i != j)
    yield "Petersen", petersen()
    for q in (5, 9, 13, 17, 29):
        yield f"Paley{q}", paley(q)
    yield "Cyclic11", adjacency(11, lambda i, j: (i - j) % 11 in (1, 3, 8, 10))
    yield "PSL5", psl5()
    for d in range(3, 8):
        yield f"Q{d}", [sorted(i ^ (1 << b) for b in range(d)) for i in range(1 << d)]
    yield "Disjoint", adjacency(10, lambda i, j: i != j and i // 5 == j // 5)
    bridge = adjacency(12, lambda i, j: i != j and i // 6 == j // 6)
    for i, j in ((0, 1), (6, 7)):
        bridge[i].remove(j)
        bridge[j].remove(i)
    for i in (0, 1):
        bridge[i].append(i + 6)
        bridge[i + 6].insert(0, i)
    yield "Dumbbell", bridge
    yield "Random12", configuration(12, 3)
    yield "Random14", configuration(14, 4)
    for n in (16, 48):
        yield f"Circulant{n}", adjacency(n, lambda i, j: (i - j) % n in (1, 2, n-2, n-1))
    yield "K4,4", adjacency(8, lambda i, j: i // 4 != j // 4)


def spectrum(adj):
    """Compute power sums from walk counts, then apply Newton's identities."""
    n = len(adj)
    paths = [[int(i == j) for j in range(n)] for i in range(n)]
    traces = [n]
    for _ in range(max(16, n)):
        paths = [list(map(sum, zip(*(paths[j] for j in row)))) for row in adj]
        traces.append(sum(row[i] for i, row in enumerate(paths)))
    char = [1]
    for k in range(1, n + 1):
        numerator = -sum(char[j] * traces[k - j] for j in range(k))
        coefficient, remainder = divmod(numerator, k)
        if remainder:
            raise ArithmeticError("nonintegral polynomial coefficient")
        char.append(coefficient)
    return char, traces[2:17:2]


def cut(name, adj):
    n, d = len(adj), len(adj[0])
    if name == "PSL5":
        # Pull back three points under g -> g(infinity) on the projective line.
        return [i for i, (a, _, c, _) in enumerate(projective_group())
                if c and a * pow(c, -1, 5) % 5 in (0, 1, 2)]
    if name == "Paley29":
        # Deleting these two vertices leaves 54 internal edges.
        return [i for i in range(16) if i not in (3, 12)]
    if name.startswith("Q") and n > 17:
        return list(range(0, n, 2))
    if name == "Circulant48":
        return list(range(n // 2))

    # The Gray code toggles one vertex per step. Each edge from that vertex
    # to an existing member changes the boundary by -1 upon insertion.
    masks = [sum(1 << j for j in row) for row in adj]
    members = boundary = size = 0
    best, best_boundary, best_size = 1, d, 1
    for step in range(1, 1 << n):
        toggle = step & -step
        sign = -1 if members & toggle else 1
        neighbors = masks[toggle.bit_length() - 1]
        boundary += sign * (d - 2 * (neighbors & members).bit_count())
        members ^= toggle
        size += sign
        if 2 * size <= n and boundary * best_size < best_boundary * size:
            best, best_boundary, best_size = members, boundary, size
    return [i for i in range(n) if best & (1 << i)]


def certificate(name, adj):
    n, d = len(adj), len(adj[0])
    char, moments = spectrum(adj)
    lazy = [[1] + [0] * (n - 1)]
    for _ in range(6):
        x = lazy[-1]
        lazy.append([d*x[i] + sum(x[j] for j in row) for i, row in enumerate(adj)])

    def partition(side):
        rest = sorted(set(range(n)).difference(side))
        return [side, rest]

    # The independent sets in Petersen and Paley9 have centered indicators
    # in the -2 eigenspace. The parity classes give eigenvalue -d on cubes.
    sharp = {"K4": [0], "K6": [0], "Petersen": [0, 2, 8, 9], "Paley9": [0, 4, 8],
             "Disjoint": list(range(5)), "K4,4": list(range(4))}
    if name.startswith("Q"):
        sharp[name] = [i for i in range(n) if i.bit_count() % 2 == 0]
    equal = partition(sharp[name]) if name in sharp else []

    fail, ray = [], []
    if name in ("Disjoint", "Dumbbell", "Circulant48", "Q7"):
        side = list(range(0, n, 2)) if name == "Q7" else list(range(n // 2))
        fail = partition(side)
        ray = [1 if i in side else -1 for i in range(n)]
    return dict(name=name, adj=adj, char=char, moments=moments, cut=cut(name, adj),
                ray=ray, equal=equal, fail=fail, lazy=lazy)


def kernel_fixture(adj):
    n, d = len(adj), len(adj[0])
    print(n, d)
    for row in adj:
        print(*row)
    # Use symmetry to count length-four returns via two-step coincidences.
    masks = [sum(1 << j for j in row) for row in adj]
    trace4 = sum((a & b).bit_count()**2 for a in masks for b in masks)
    v = [i % 7 - 3 for i in range(n)]
    av = [sum(v[j] for j in row) for row in adj]
    quad = sum(a*b for a, b in zip(v, av, strict=True))
    energy = sum(a*a for a in av)
    edges = sum(j % 3 == 0 for row in adj[::2] for j in row)
    two = [(masks[0] & mask).bit_count() + 2*d*(i in adj[0]) + d*d*(i == 0)
           for i, mask in enumerate(masks)]
    print(trace4, quad, energy, edges, sum(x*x for x in two))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernels", action="store_true", help="emit native verifier inputs")
    args = parser.parse_args()
    cases = list(graphs())
    if args.kernels:
        print(len(cases))
        for _, adj in cases:
            kernel_fixture(adj)
    else:
        for name, adj in cases:
            record = json.dumps(certificate(name, adj), sort_keys=True, separators=(",", ":"))
            sys.stdout.buffer.write(record.encode("ascii") + b"\n")


if __name__ == "__main__":
    main()
