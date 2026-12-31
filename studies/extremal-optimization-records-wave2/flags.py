"""Rebuild the two input inequalities directly from their integer factors."""
from functools import cache
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, comb
from pathlib import Path
import hashlib
import json
import lzma
import sys


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def pinned(path, digest):
    raw = path.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, "factor digest")
    return raw


@cache
def edges(n):
    return [(i, j) for j in range(n) for i in range(j)]


def matrix(n, mask):
    rows = [0] * n
    for k, (i, j) in enumerate(edges(n)):
        if (mask >> k) & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    return tuple(rows)


def code(a, p):
    return sum(((a[p[i]] >> p[j]) & 1) << k for k, (i, j) in enumerate(edges(len(p))))


def canonical(a):
    # The signature is invariant under relabelling. Try all orders within ties.
    d = [r.bit_count() for r in a]
    groups = {}
    for i, row in enumerate(a):
        key = d[i], tuple(sorted(d[j] for j in range(len(a)) if (row >> j) & 1))
        groups.setdefault(key, []).append(i)
    return min(code(a, sum(parts, ())) for parts in product(
        *(permutations(groups[key]) for key in sorted(groups))))


@cache
def classes(n):
    if n == 1:
        return [0]
    # Delete a vertex of minimum degree. All its possible attachments are tried.
    out = set()
    for g in classes(n - 1):
        for r in range(1 << (n - 1)):
            a = matrix(n, g + (r << comb(n - 1, 2)))
            if r.bit_count() == min(x.bit_count() for x in a):
                out.add(canonical(a))
    check(len(out) == (1, 1, 2, 4, 11, 34, 156, 1044, 12346)[n], "class count")
    return sorted(out)


def gram(rows, size):
    check(rows and all(len(r) == size and all(type(x) is int for x in r)
                       for r in rows), "Gram factor")
    cols = list(zip(*rows))
    g = [[0] * size for _ in cols]
    for i, u in enumerate(cols):
        for j in range(i + 1):
            g[i][j] = g[j][i] = sum(a*b for a, b in zip(u, cols[j]))
    return g


def types7(t):
    # Root types ordered by first occurrence in lexicographic edge encoding.
    ps = list(permutations(range(t)))
    done = set()
    for z in range(1 << comb(t, 2)):
        if z in done:
            continue
        rows = [0]*t
        for k, (i, j) in enumerate(combinations(range(t), 2)):
            if (z >> k) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        enc = [(sum(((rows[p[i]] >> p[j]) & 1) << k
                    for k, (i, j) in enumerate(combinations(range(t), 2))), p)
               for p in ps]
        done.update(x for x, _ in enc)
        _, p = min((x, p) for x, p in enc if
                   [rows[i].bit_count() for i in p] == sorted(r.bit_count() for r in rows))
        yield code(rows, p)


def read7(raw):
    data = json.loads(raw, parse_float=str)
    check(data['D_FAC'] == 10**8 and len(data['blocks']) == 39, "order seven")
    result = {}
    for t in (1, 3, 5):
        m = (7-t)//2
        for i, root in enumerate(types7(t)):
            b = next(b for b in data['blocks'] if (b['t'], b['tau']) == (t, i))
            check(b['denom'] * factorial(m)**2 == factorial(7), "denominator")
            width = t*m + comb(m, 2)
            # Remove root bits and reverse the order of the two edge loops.
            indices = [j*(j-1)//2+i-comb(t, 2)
                       for i, j in combinations(range(t+m), 2) if j >= t]
            enc = lambda z: sum(((z >> j) & 1) << k for k, j in enumerate(indices))
            labels = sorted(range(1 << width), key=enc)
            result[t, root] = labels, gram(b["R"], b["nf"])
    return result


def read8(raw):
    f = iter(lzma.decompress(raw).splitlines())
    check(list(map(int, next(f).split())) ==
          [8, 6, 10**12, 340, 8280981029, 250000000000000, -2], "order eight")
    blocks = {}
    for _ in range(340):
        t, m, root, size, rank, mode, c = map(int, next(f).split())
        check(mode == 1 and t+2*m == 8, "root mode")
        block = [next(f) for _ in range(rank+1)]
        check(len(block[0].split()) == size and c in (0, 1), "block header")
        blocks[c, t, root] = block
    check(len(blocks) == 340 and next(f, None) is None, "block count")
    result = {}
    for (c, t, root), block in blocks.items():
        if c:
            check(block == blocks[0, t, root], "complement factors")
            continue
        labels = [int(z) >> comb(t, 2) for z in block[0].split()]
        result[t, root] = labels, gram([tuple(map(int, r.split())) for r in block[1:]], len(labels))
    return result


def prepare(n, factors):
    # Each labelled root gets precisely the orders identifying its block.
    atlas = {}
    for (t, root), (labels, g) in factors.items():
        m = (n-t)//2
        r = comb(t, 2)
        index = {}
        k = 0
        for z in labels:
            if z in index:
                continue
            a = matrix(t+m, root + (z << r))
            for p in permutations(range(t, t+m)):
                index[code(a, tuple(range(t))+p) >> r] = k
            k += 1
        check(len(index) == 1 << (m*t+comb(m, 2)) and
              len(set(index.values())) == len(g), "flag coverage")
        a = matrix(t, root)
        for p in permutations(range(t)):
            numbered = code(a, p)
            order = tuple(p.index(i) for i in range(t))
            rec = atlas.setdefault((t, numbered), (g, index, []))
            check(rec[0] is g, "duplicate root type")
            rec[2].append(order)
    for t in range(n % 2, n, 2):
        check(all((t, z) in atlas for z in range(1 << comb(t, 2))), "root coverage")
    return atlas


@cache
def plan(n, t):
    m = (n-t)//2
    v = tuple(range(n))
    out = []
    for root in combinations(v, t):
        rest = tuple(i for i in v if i not in root)
        splits = []
        for left in combinations(rest, m):
            if left[0] != rest[0]:
                continue
            splits.append((left, tuple(j for j in rest if j not in left)))
        out.append((root, splits))
    return out


@cache
def compress(order):
    return [sum(((r >> x) & 1) << i for i, x in enumerate(order)) for r in range(256)]


def total(a, t, atlas):
    n = len(a)
    m = (n-t)//2
    s = 0
    for root, splits in plan(n, t):
        bits = compress(root)
        z = sum((bits[a[root[j]]] & ((1 << j)-1)) << (j*(j-1)//2) for j in range(1, t))
        g, idx, orders = atlas[t, z]
        for p in orders:
            key = compress(tuple(root[i] for i in p))
            if m == 1:
                (i,), (j,) = splits[0]
                s += g[idx[key[a[i]]]][idx[key[a[j]]]]
            elif m == 2:
                for (i, j), (u, v) in splits:
                    x = key[a[i]] + (key[a[j]] << t) + (((a[i] >> j) & 1) << (2*t))
                    y = key[a[u]] + (key[a[v]] << t) + (((a[u] >> v) & 1) << (2*t))
                    s += g[idx[x]][idx[y]]
            else:
                def flag(vertices):
                    x = 0
                    for j, v in enumerate(vertices):
                        mask = key[a[v]]
                        for i in range(j):
                            mask |= ((a[v] >> vertices[i]) & 1) << (t+i)
                        x |= mask << (j*t+j*(j-1)//2)
                    return idx[x]
                for left, right in splits:
                    s += g[flag(left)][flag(right)]
    return s * 2 * factorial(m)**2


def cliques(a, k):
    return sum(all((a[i] >> j) & 1 for i, j in combinations(v, 2))
               for v in combinations(range(len(a)), k))


def replay(n, factors, scale, lower):
    atlas = prepare(n, factors)
    full = (1 << comb(n, 2)) - 1
    covered = set()
    best = None
    den = factorial(n)*scale**2
    for z in classes(n):
        if z in covered:
            continue
        a, b = matrix(n, z), matrix(n, full-z)
        if n == 8:
            covered.update((z, canonical(b)))
            obj = (cliques(a, 6)+cliques(b, 6))*(den//28)
            cost = sum(total(c, t, atlas) for c in (a,b) for t in (0,2,4,6))
        else:
            covered.add(z)
            obj = (cliques(a, 5)+21*cliques(b, 7))*(den//21)
            cost = sum(total(a, t, atlas) for t in (1,3,5))
        margin = obj-cost
        check(margin*lower.denominator >= lower.numerator*den, f"failed order {n} graph {z}")
        best = margin if best is None else min(best, margin)
    check(covered == set(classes(n)), "ambient coverage")
    print(n, "vertices,", len(covered), "classes, minimum", Q(best, den), flush=True)
    return Q(best, den)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    small = pinned(path/"pairs.json", "a0d639b7b4f658d99894dff18c41fdf817aefe7b3dd98aea7963316c7be1a7f3")
    big = pinned(path/"sextic.xz", "6fc1a65ed64022e891261364bb931117d077149fca4574fda3d187d748d516a3")
    for n, fac, scale in ((7, read7(small), 10**8), (8, read8(big), 10**12)):
        # Force the all-blue graph to fail by adding a large square on its empty flag.
        g = fac[n % 2, 0][1]
        g[0][0] += 2 * scale**2
        try:
            replay(n, fac, scale, Q(0))
        except ValueError as exc:
            check(str(exc) == f"failed order {n} graph 0", "unexpected control failure")
        else:
            raise ValueError("corrupt Gram matrix passed")
    print("Rejected both corrupted Gram matrices.", flush=True)
    seven = replay(7, read7(small), 10**8, Q(14554831, 10**12))
    check(seven == Q(95516079721, 6562500000000000), "seven minimum")
    base = Q(8280981029, 250000000000000)
    eight = replay(8, read8(big), 10**12, base)
    check(eight-base == Q(112016854832021, 56000000000000000000000000), "eight slack")
