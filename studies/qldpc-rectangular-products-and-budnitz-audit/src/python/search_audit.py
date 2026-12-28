"""Rebuild the signed two-sheet lifts and test the old short cycles."""

from collections import Counter, defaultdict
from itertools import combinations, permutations
import json
import re
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, cap, eight, require, six

# The header supplies only the voltage data. All lift and graph operations are separate.
def voltage_table():
    source = (ROOT / 'src/cpp/search_twists.hpp').read_text()
    rows = re.findall(r'\{"([01]+)",\s*\{([0-9,\-]+)\},\s*\{([0-9,\-]+)\}\}', source)
    require(len(rows) == 5, 'wrong number of voltage tables')
    data = {6: [], 8: []}
    for s, u, v in rows:
        w = 6 if len(s) == 48 else 8
        a, b = list(map(int, u.split(','))), list(map(int, v.split(',')))
        require(len(s) == len(a) == len(b) == (48 if w == 6 else 24), 'bad table')
        data[w].append(list(zip(map(int, s), a, b)))
    return data


TABLES = voltage_table()


def template(w, twist, params):
    mat, pi, h = (six if w == 6 else eight)(*params[:-2])
    q, r = params[-2:]
    voltages = iter(TABLES[w][twist])
    result = [{} for _ in range(2*len(mat))]
    for i, row in enumerate(mat):
        for j, a in row:
            swap, u, v = next(voltages)
            a -= h[j] if j < pi[j] else 0
            b = q*u + r*v
            result[2*i][2*j+swap] = a + b
            result[2*i+1][2*j+1-swap] = a - b
    return result, [2*j+t for j in pi for t in range(2)]


def formal(w, twist):
    # Pair whole integer forms, before any modular reduction.
    tables = [template(w, twist, [int(i == j) for i in range(w)]) for j in range(w)]
    mat, pi = tables[0]
    for i, a in enumerate(mat):
        for l, b in enumerate(mat):
            c = Counter(tuple(m[i][j]+m[l][pi[j]] for m, _ in tables)
                        for j in a if pi[j] in b)
            require(all(v % 2 == 0 for v in c.values()), 'unpaired formal difference')
    return mat


def graph6():
    # Keep separate labels even when some terms later cancel.
    units = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    rows = [six(*x)[0] for x in units]
    terms = [cap(*x) for x in units]
    graph = defaultdict(list)
    for i, row in enumerate(rows[0]):
        checks = defaultdict(list)
        for l, (j, _) in enumerate(row):
            for k, (u, _) in enumerate(terms[0]):
                if u == j:
                    z = tuple(t[k][1]-r[i][l][1] for t, r in zip(terms, rows))
                    checks[z].append((j, k))
        for a, b in checks.values():
            graph[a].append((i, b))
            graph[b].append((i, a))
    require(len(graph) == 23, 'six pattern size')
    return graph


def graph8(J):
    # In each determinant term the first slot marks the qubit block.
    # The other three slots select one column for each check row.
    graph = defaultdict(list)
    for a in permutations(J):
        for i in range(3):
            b = list(a)
            b[0], b[i+1] = b[i+1], b[0]
            graph[a].append((i, tuple(b)))
    return graph


def propagates(mat, p, graph, sheet):
    # Fix one residue by translation. Each prescribed cancellation forces
    # exactly one sheet and residue on the next term of this connected graph.
    first = next(iter(graph))
    known = {first: (sheet, 0)}
    stack = [first]
    while stack:
        a = stack.pop()
        t, z = known[a]
        j = 2*a[0]+t
        for i, b in graph[a]:
            row = mat[2*i+int(j not in mat[2*i])]
            k = 2*b[0]+int(2*b[0] not in row)
            value = (k % 2, (z - row[j] + row[k]) % p)
            if b not in known:
                known[b] = value
                stack.append(b)
            elif known[b] != value:
                return False
    require(len(known) == len(graph), 'disconnected pattern')
    return True


def verify_group(mat, p, d):
    # CRT splits r into a cyclic factor and a factor acted on by sign.
    require(p % d == 0, 'invalid dihedral factor')
    edges = []
    for i in range(0, len(mat), 2):
        for j, x in mat[i].items():
            y = mat[i+1][j^1]
            require((x-y) % (p//d) == (x+y) % d == 0, 'wrong CRT action')
            edges.append((x % d, j % 2))
    require(any((a+(-1)**s*b-b-(-1)**t*a) % d
                for a, s in edges for b, t in edges), 'commuting translations')


def walks(mat, p):
    by_col = defaultdict(list)
    for i, row in enumerate(mat):
        for j, s in row.items():
            by_col[j].append((i, s))
    adj = [[(l, (s-t) % p) for j, s in row.items() for l, t in by_col[j] if l != i]
           for i, row in enumerate(mat)]
    require(all(len(u) == len(set(u)) for u in adj), 'length four cycle')
    x = y = 0
    for row in adj:
        cnt = Counter((j, (d+e) % p) for i, d in row for j, e in adj[i])
        x += sum(cnt[v] for v in row)
        y += sum(k*(k-1)//2 for k in cnt.values())
    return [x, y]



def obstructions():
    # These cycles have different prescribed cancellations from graph6.
    data = json.loads((ROOT/'data/search_obstructions.json').read_text())
    require([x['twist'] for x in data] == [0, 2], 'wrong obstructed templates')
    for item in data:
        units = [tuple(int(i == j) for i in range(6)) for j in range(6)]
        mats = [template(6, item['twist'], u) for u in units]
        mat, pi = mats[0]
        terms, blocks = item['terms'], item['blocks']
        require(len(terms) == 23 and all(0 <= j < 36 and len(t) == 6 for j,t in terms),
                'invalid symbolic support')
        for i, row in enumerate(mat):
            syndrome = Counter(tuple(t[k]-m[i][j] for k,(m,_) in enumerate(mats))
                               for j, t in terms if j in row)
            require(all(c % 2 == 0 for c in syndrome.values()), 'nonzero syndrome')
            require(sum(pi[j] in blocks for j in row) % 2 == 0, 'dual syndrome')
        require(sum(j in blocks for j, _ in terms) % 2 == 1, 'even intersection')
    print(json.dumps(dict(w=6, universal_upper=23, twists=[x['twist'] for x in data])))


def main():
    obstructions()
    patterns = {6: [graph6()], 8: [graph8(J) for J in combinations(range(8), 4)]}
    for w, tables in TABLES.items():
        for t in range(len(tables)):
            formal(w, t)
    reports = defaultdict(Counter)
    for item in map(json.loads, (ROOT/'results/search.jsonl').read_text().splitlines()):
        w, t, p = item['w'], item['twist'], item['p']
        mat, _ = template(w, t, item['shifts'])
        require(walks(mat, p) == item['short_walk_counts'], 'walk count mismatch')
        d = item['dihedral_factor']
        if d != 1:
            verify_group(mat, p, d)
        if 'planted_ratio' in item:
            a, b, c = (mat[i][6]-mat[i][0] for i in (0, 2, 4))
            require((a-b) % p == item['planted_ratio']*(p//13) and
                    (a-c) % p == p//13, 'orbit differences')
        row = reports[(w, 'orbit' if 'planted_ratio' in item else
                       'dihedral' if d != 1 else 'cyclic')]
        row['draws'] += item['draws']
        row['kept'] += item['kept']
        row['selected'] += 1
        row['patterns'] += 2*len(patterns[w])
        row['consistent'] += sum(propagates(mat, p, g, sheet)
                                 for sheet in range(2) for g in patterns[w])
    for (w, family), counts in sorted(reports.items()):
        print(json.dumps(dict(w=w, family=family, **counts), sort_keys=True))


if __name__ == '__main__':
    main()
