"""Independent column elimination and reverse search on sparse CSS JSON."""
from pathlib import Path
import json
import sys


def require(truth, why):
    if not truth:
        raise ValueError(why)


def support(row, n):
    require(type(row) is list and row and all(type(q) is int and 0 <= q < n
                                             for q in row), 'range')
    require(row == sorted(set(row)), 'support')
    return sum(1 << i for i in row)


def columns(rows, n):
    a = [0] * n
    for j, row in enumerate(rows):
        for i in row:
            a[i] += 1 << j
    return a


def kernel(cols):
    # Each dependency has a new largest coordinate. Thus they form a basis.
    equations, relations = {}, []
    for i, x in enumerate(cols):
        mask = 1 << i
        while x:
            key = x.bit_length()
            if key not in equations:
                equations[key] = (x, mask)
                break
            a, b = equations[key]
            x ^= a
            mask ^= b
        else:
            relations.append(mask)
    return relations


def outside(mask, relations):
    return any((mask & r).bit_count() & 1 for r in relations)


def exclude(n, period, rows, cols, relations, bound):
    # A nonempty word has even weight if the sum of all checks is all ones.
    if bound % 2 and all(x.bit_count() % 2 for x in cols):
        bound -= 1
    # Low-degree blocks first. The rest remain available for later roots.
    blocks = sorted(range(0, n, period), key=lambda q: (cols[q].bit_count(), -q))
    # Keep collisions, including nonempty zero-syndrome tails.
    tails = {}
    single = [(x, 1 << i) for i, x in enumerate(cols)]
    for i, (x, m) in enumerate(single):
        tails.setdefault(x, []).append(m)
        for y, v in single[:i]:
            tails.setdefault(x ^ y, []).append(m | v)
    # With no repeated row pair each selected qubit is the unique
    # intersection of its incident checks. Delete those intersections
    # while packing odd rows, then restore them on backtracking.
    keep, options = [0], [[]]
    for i, row in enumerate(rows):
        mask = 1 << i
        for q in row:
            other = cols[q] ^ (1 << i)
            require(not (mask & other), 'repeated intersection')
            mask |= other
        keep.append(~mask)
        options.append([])
    changes = []
    for q, (x, bit) in enumerate(single):
        pending = x
        ops = []
        while pending:
            idx = pending.bit_length()
            pending ^= 1 << (idx-1)
            if pending:
                ops.append((idx, pending))
        while len(ops) < 2:
            ops.append((0, 0))
        require(len(ops) == 2, 'degree')
        (a, b), (c, d) = ops
        changes.append((x, bit, a, b, c, d))
    for i, row in enumerate(rows):
        options[i+1] = [changes[q] for q in reversed(row)]
    count = hits = 0

    def visit(s, live, word, left):
        nonlocal count, hits
        count += 1
        if not s:
            require(not outside(word, relations), 'shorter logical')
            return
        if left <= 2:
            hits += 1
            for t in tails.get(s, ()):
                if t & live == t and t.bit_count() <= left:
                    require(not outside(t | word, relations), 'shorter logical')
            return
        pivot = s.bit_length()
        rest = s & keep[pivot]
        room = left - 1
        while rest:
            if not room:
                return
            rest &= keep[rest.bit_length()]
            room -= 1
        for x, bit, a, b, c, d in options[pivot]:
            if bit & live:
                live ^= bit
                keep[a] ^= b
                keep[c] ^= d
                visit(s ^ x, live, word | bit, left - 1)
                keep[c] ^= d
                keep[a] ^= b

    available = (1 << n) - 1
    for b in blocks:
        q = b + period - 1
        x, bit, a, u, c, v = changes[q]
        keep[a] ^= u
        keep[c] ^= v
        visit(x, available ^ bit, bit, bound - 1)
        keep[c] ^= v
        keep[a] ^= u
        for _, _, a, u, c, v in changes[b:b+period]:
            keep[a] ^= u
            keep[c] ^= v
        available ^= ((1 << period) - 1) << b
    return count, hits


def verify(obj, p, w):
    n, k = obj['n'], obj['k']
    require(obj['code_type'] == 'CSS' and obj['schema_version'] == '0.8', 'type')
    require(type(n) is int and type(k) is int and 0 < k < n <= 1000
            and 0 < p <= n and n % p == 0, 'parameters')
    h, dist = obj['checks'], obj['distance']
    require(set(h) == set('XZ') and set(dist) == {'X', 'Z', 'd'}, 'keys')
    dx, dz = [dist[t]['value'] for t in 'XZ']
    require(all(type(y) is int and 3 <= y <= 24 for y in (dx, dz, dist['d']))
            and min(dx, dz) == dist['d'], 'distance')
    mat = {t: [support(r, n) for r in h[t]] for t in 'XZ'}
    require(max(map(int.bit_count, mat['X'] + mat['Z'])) == w, 'weight')
    require(all((x & z).bit_count() % 2 == 0 for x in mat['X']
                for z in mat['Z']), 'commutation')
    # Check invariance as multisets, without assuming a particular row order.
    ends = sum(1 << j for j in range(p-1, n, p))
    for a in mat.values():
        require(sorted(a) == sorted(((r & ~ends) << 1) | ((r & ends) >> (p-1))
                                   for r in a), 'orbit')
    cols = {t: columns(h[t], n) for t in 'XZ'}
    null = {t: kernel(cols[t]) for t in 'XZ'}
    ranks = [n-len(null[t]) for t in 'XZ']
    require(k + sum(ranks) == n, 'dimension')
    for s, t in ('XZ', 'ZX'):
        op = support(dist[s]['witness'], n)
        require(dist[s]['confidence'] == 'exact' and op.bit_count() == dist[s]['value']
                and all((op & r).bit_count() % 2 == 0 for r in mat[t])
                and outside(op, null[s]), 'witness')
    results = [exclude(n, p, h[t], cols[t], null[s], dist[s]['value'] - 1)
               for s, t in ('XZ', 'ZX')]
    return [n, k, w, p, min(dx, dz), *ranks, dx, dz, *results[0], *results[1]]


if __name__ == '__main__':
    print('n,k,w,p,d,rx,rz,dx,dz,x_prefixes,x_lookups,z_prefixes,z_lookups')
    catalogue = json.loads(Path('data/points.json').read_bytes())
    for name in sorted(sys.argv[1:] or catalogue):
        info = catalogue[name]
        record = json.loads(Path('data/codes', name + '.json').read_bytes())
        answer = verify(record, info['period'], info['w'])
        require(name == f'{answer[0]}-{answer[1]}-{answer[4]}', 'label')
        print(*answer, sep=',', flush=True)
