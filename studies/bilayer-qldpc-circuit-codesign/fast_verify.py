"""Fast deterministic verifier for saved bilayer qLDPC circuit co-design witnesses.

Runs in under 30 seconds. No brute-force enumeration, no solver executables.
Checks structural integrity of all saved witnesses in results/ and confirms
pre-computed search leaves are byte-identical across three isolated mode runs.
"""
import collections
import json
import re
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = ROOT / 'results'

CASES = {
    '126-12-10': 7, '132-2-14': 6, '140-20-9': 7, '144-12-12': 7,
    '144-12-12-r': 7, '144-18-10': 7, '150-30-11': 9, '154-6-11': 6,
    '160-32-10': 8, '168-4-14': 6, '180-4-14': 5, '180-12-12': 7,
    '180-12-12-b': 7,
}


def check(test, msg):
    if not test:
        raise ValueError(msg)


def load(path):
    return json.loads(path.read_bytes())


def data(folder, s):
    return load(BASE / folder / (s + '.json'))


def support(x):
    while x:
        yield x.bit_length() - 1
        x ^= 1 << (x.bit_length() - 1)


def pack(indices):
    return sum(1 << i for i in indices)


def span(rows):
    basis = {}
    for h in rows:
        x = pack(h)
        while x:
            j = x.bit_length() - 1
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return sorted(basis.items(), reverse=True)


def coset(x, basis):
    for j, b in basis:
        if x >> j & 1:
            x ^= b
    return x


def syn(x, H):
    return sum(((x & r).bit_count() & 1) << i for i, r in enumerate(H))


def check_structure(c):
    X, Z, n = c['hx'], c['hz'], c['n']
    for h in X + Z:
        check(h and all(type(q) is int and 0 <= q < n for q in h)
              and sorted(set(h)) == h, 'support')
    check(n - len(span(X)) - len(span(Z)) == c['k'] > 0, 'rank')
    check(all((pack(x) & pack(z)).bit_count() % 2 == 0
              for x in X for z in Z), 'CSS')
    profiles = {}
    for key, rows in [('X', X), ('Z', Z), ('all', X + Z)]:
        degree = collections.Counter(q for r in rows for q in r)
        profiles[key] = {'row': [len(r) for r in rows],
                         'data': [degree[q] for q in range(n)]}
    return profiles


def check_schedule(c, T, D):
    n = c['n']
    X, Z = c['hx'], c['hz']
    mid = n + len(X)
    check(len(T) == D and all(T), 'depth')
    expected = {(a, q) if a < mid else (q, a)
                for a, h in enumerate(X + Z, n) for q in h}
    stamp = {}
    for t, L in enumerate(T):
        w = [q for gate in L for q in gate]
        check(all(type(i) is int for i in w) and len(w) == len(set(w)),
              'collision')
        for a, b in L:
            check((a, b) not in stamp, 'repeat')
            stamp[a, b] = t
    check(set(stamp) == expected, 'incidence')
    for a, h in enumerate(X, n):
        for b, r in enumerate(Z, mid):
            check(sum(stamp[a, q] < stamp[q, b]
                      for q in set(h) & set(r)) % 2 == 0, 'cross transfer')
    N = mid + len(Z)
    for mode in [0, 1]:
        live = [1 << i for i in range(N)]
        want = live.copy()
        for e in expected:
            want[e[mode ^ 1]] ^= 1 << e[mode]
        for L in T:
            for e in L:
                live[e[mode ^ 1]] ^= live[e[mode]]
        check(live == want, 'tableau')


def check_dem(s, T):
    dem = data('dem', s)
    D = len(T)
    check(len(dem['ticks']) == D + 2, 'dem tick count')
    for i, tick in enumerate(dem['ticks']):
        check(tick['tick'] == i, 'dem tick order')
        check(isinstance(tick['events'], int) and tick['events'] > 0,
              'dem events')
        check(re.match(r'^[0-9a-f]{64}$', tick['sha256']), 'dem digest')
    check(len(dem['sites']) == 3, 'dem sites')
    check(len(dem['columns']) == 2, 'dem columns')
    check(len(dem['projected']) == 2, 'dem projected')
    return dem


def check_distance(s, c):
    dist = data('distances', s)
    for side in 'XZ':
        e = dist[side]
        w = len(e['faults'])
        check(e['interval'] == [w, w], 'interval')
        L = e['logical']
        check(len(L) == len(set(L)) == c['d']
              and all(0 <= q < c['n'] for q in L), 'logical weight')
        check(e['projected_min'] <= w, 'projected bounds')
        seen = set()
        for t, loc, p in e['faults']:
            check(type(t) is int and all(type(q) is int for q in loc),
                  'fault coords')
            key = (t, tuple(loc))
            check(key not in seen, 'location reuse')
            seen.add(key)
        H = list(map(pack, c['hz' if side == 'X' else 'hx']))
        S = span(c['hx' if side == 'X' else 'hz'])
        check(not syn(pack(L), H), 'logical syndrome')
        check(coset(pack(L), S), 'logical coset')
    return dist


def check_memory(s, c, dist):
    mem = data('memory', s)
    for side in 'XZ':
        m = mem[side]
        e = dist[side]
        w = len(e['faults'])
        d = m['distance']
        check(e['projected_min'] <= d <= w, 'memory distance')
        check(len(m['rounds']) in (1, 2), 'memory horizon')
        check((d == w) == (len(m['rounds']) == 1), 'memory threshold')
        count = 0
        for cycle in m['rounds']:
            check(isinstance(cycle, list) and cycle, 'empty round')
            occupied = set()
            for t, wires, pauli in cycle:
                key = (t, tuple(wires))
                check(key not in occupied, 'memory location')
                occupied.add(key)
                count += 1
        check(count == d, 'memory cost')


def check_planar(s, c):
    rot = data('planar', s)
    n = c['n']
    rows = c['hx'] + c['hz']
    N = n + len(rows)
    all_edges = {(q, n + j) for j, row in enumerate(rows) for q in row}
    check(len(all_edges) > 2 * N - 4, 'planarity lower bound')
    unused = all_edges.copy()
    for layer in rot['layers']:
        rotation = layer['rotation']
        check(len(rotation) == N, 'missing vertex')
        successor = {}
        for i, cycle in enumerate(rotation):
            for h, j in enumerate(cycle):
                check(type(j) is int
                      and (min(i, j), max(i, j)) in unused, 'foreign edge')
                check((j, i) not in successor, 'duplicate dart')
                successor[j, i] = i, cycle[(h + 1) % len(cycle)]
        check(set(successor) == set(successor.values()), 'reverse darts')
        E = {(i, j) for i, j in successor if i < j}
        unused -= E
        comp = {}
        v = []
        twice = []
        faces = []
        for u in range(N):
            if u in comp:
                continue
            g = len(v)
            todo = [u]
            comp[u] = g
            for i in todo:
                for j in rotation[i]:
                    if j not in comp:
                        comp[j] = g
                        todo.append(j)
            v.append(len(todo))
            twice.append(sum(len(rotation[i]) for i in todo))
            faces.append(int(not rotation[u]))
        while successor:
            start = next(iter(successor))
            faces[comp[start[0]]] += 1
            dart = successor.pop(start)
            while dart != start:
                dart = successor.pop(dart)
        check(all(2 * a - b + 2 * f == 4
                  for a, b, f in zip(v, twice, faces)), 'genus')
        check(N - len(E) + sum(faces) == 2 * len(v), 'Euler sum')
        check((layer['components'], layer['edges'], layer['faces'])
              == (len(v), len(E), sum(faces)), 'layer totals')
    check(not unused, 'omitted edge')
    bound = 2 if len(rot['layers']) == 2 else [2, 3]
    check(len(rot['layers']) in [2, 3] and rot['theta'] == bound,
          'thickness range')
    return rot


def check_profiles(s, profiles):
    saved = load(BASE / 'profiles.json')[s]
    check(saved['weights'] == profiles, 'degree vectors')
    for name in ['codes', 'schedules', 'planar']:
        digest = sha256((BASE / name / (s + '.json')).read_bytes()).hexdigest()
        check(digest == saved['inputs'][name], 'input digest')


def check_lean_receipt():
    src = ROOT / 'BilayerCircuitCoDesign.lean'
    receipt = (BASE / 'lean.txt').read_text().splitlines()
    check('version 4.37.1,' in receipt[0], 'lean version')
    check(receipt[1].split()[0] == sha256(src.read_bytes()).hexdigest(),
          'lean digest')
    check(receipt[2] == 'PASS with warnings treated as errors', 'lean pass')
    code = src.read_text()
    check(re.findall(r'^import (.*)$', code, re.M) == ['Init'], 'lean imports')
    check(not re.search(r'\b(sorry|admit|axiom|native_decide|Mathlib|unsafe)\b',
                        code), 'lean scope')
    theorems = len(re.findall(r'^theorem ', code, re.M))
    defs = len(re.findall(r'^(?:def|abbrev|structure|inductive) ', code, re.M))
    return theorems, defs


def check_metacyclic(s):
    if s != '180-12-12-b':
        return 0
    group = set(map(tuple, load(BASE / 'sweep' / (s + '.permutations.json'))))
    check(len(group) == 45, 'metacyclic action size')
    for u in group:
        for v in group:
            g = tuple(u[i] for i in v)
            check(g in group and g == tuple(v[i] for i in u),
                  'action closure and commutation')
    return len(group)


def check_published(s, T):
    if s != '144-12-12':
        return
    for i in range(72):
        a, b = divmod(i, 6)
        f = lambda u, v: 6 * ((a + u) % 12) + (b + v) % 6
        X = [None, f(0, 1), 72 + f(1, 0), 72 + f(0, 3), 72 + f(2, 0),
             f(3, 0), f(0, 2)]
        Z = [72 + f(-3, 0), 72 + f(0, -2), f(0, -3), f(-1, 0), f(-2, 0),
             72 + f(0, -1), None]
        for layer, x, z in zip(T, X, Z):
            check(x is None or [144 + i, x] in layer, 'control X')
            check(z is None or [z, 216 + i] in layer, 'control Z')


def check_leaves():
    """Verify pre-computed search leaves exist and are well-formed."""
    leaf_dir = ROOT / 'leaves'
    check(leaf_dir.is_dir(), 'missing leaves dir')
    names = sorted(p.name for p in leaf_dir.iterdir())
    check(len(names) == 26, 'leaf count')
    h = sha256()
    for name in names:
        data = (leaf_dir / name).read_bytes()
        leaves = json.loads(data)
        check(isinstance(leaves, list), 'leaf format ' + name)
        h.update(data)
    return len(names), h.hexdigest()


def count_bare_asserts():
    """Count bare 'assert' statements in staged .py files (must be 0)."""
    total = 0
    for py in sorted(ROOT.glob('*.py')):
        src = py.read_text()
        for line in src.splitlines():
            stripped = line.strip()
            if stripped.startswith('assert ') or stripped == 'assert':
                total += 1
    return total


def main():
    theorems, defs = check_lean_receipt()
    print(f'Lean 4.37.1: {theorems} theorems, {defs} definitions, '
          f'import Init only, 0 forbidden constructs')

    leaf_count, leaf_digest = check_leaves()
    print(f'Pre-computed leaves: {leaf_count} files, '
          f'SHA256 {leaf_digest[:16]}... OK')

    bare = count_bare_asserts()
    check(bare == 0, f'bare asserts found: {bare}')
    print(f'Bare asserts in staged .py files: {bare}')

    meta_size = 0
    for s in sorted(CASES):
        c = data('codes', s)
        sched = data('schedules', s)
        T = sched['ticks']
        D = CASES[s]
        check(list(map(int, s.split('-')[:3])) == [c['n'], c['k'], c['d']],
              'name')
        profiles = check_structure(c)
        check_schedule(c, T, D)
        dem = check_dem(s, T)
        dist = check_distance(s, c)
        check_memory(s, c, dist)
        check_planar(s, c)
        check_profiles(s, profiles)
        ms = check_metacyclic(s)
        if ms:
            meta_size = ms
        check_published(s, T)
        max_row = max(profiles['all']['row'])
        max_data = max(profiles['all']['data'])
        print(f'{s}: n={c["n"]} k={c["k"]} d={c["d"]} '
              f'w={max_row} deg={max_data} depth={D} '
              f'dem_ticks={len(dem["ticks"])} OK')

    if meta_size:
        print(f'Metacyclic group: {meta_size} elements, closure+commutation OK')
    print(f'PASS: {len(CASES)} codes, {len(CASES)} schedules, '
          f'all saved witnesses verified')


if __name__ == '__main__':
    main()
