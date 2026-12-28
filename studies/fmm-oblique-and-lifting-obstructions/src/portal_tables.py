"""Check all circuits linked in the addition table and join the three snapshot tables."""
import csv
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("unexpected table, wire or coefficient")


def expand(rows, fresh, width):
    wires = [{i: 1} for i in range(width)]
    def row(expr):
        result = {}
        for x in expr:
            i, v = x['index'], x['value']
            require(type(i) is int and 0 <= i < len(wires))
            require(type(v) is int and abs(v) == 1)
            for j, w in wires[i].items():
                result[j] = result.get(j, 0) + v*w
        return {k: v for k, v in result.items() if v}

    for expr in fresh:
        wires.append(row(expr))
    return [row(expr) for expr in rows]


def reduced(path, exe):
    s = json.loads(path.read_text())
    (a, b, c), r = s['n'], s['m']
    require(s['z2'] is False)
    require([len(s[x]) for x in 'uvw'] == [r, r, a*c])
    maps = [expand(s[x], s[x+'_fresh'], n) for x, n in zip('uvw', (a*b, b*c, r))]
    naive = sum(len(row)-1 for m in maps for row in m)
    counts = [sum(len(row)-1 for row in (s[x+'_fresh'] + s[x])) for x in 'uvw']
    require(all(row for x in 'uvw' for row in s[x+'_fresh'] + s[x]))
    require(s['complexity']['naive'] == naive and s['complexity']['reduced'] == sum(counts))
    u, v, wt = maps
    w = [{i*c+j: wt[j*a+i][k] for i in range(a) for j in range(c) if k in wt[j*a+i]}
         for k in range(r)]
    lines = [f'{a} {b} {c} {r} 1']
    for term in zip(u, v, w):
        for z in term:
            require(z and all(abs(x) == 1 for x in z.values()))
            lines.append(str(len(z))+' '+' '.join(f'{i} {v}' for i, v in z.items()))
    subprocess.run([exe], input='\n'.join(lines)+'\n', text=True, check=True, stdout=subprocess.PIPE)
    return [f'{a}x{b}x{c}', r, sum(counts), naive, *counts]


def main():
    he, perminov, exe = sys.argv[1:]
    ranks = {}
    for line in (Path(perminov)/'docs/ranks.md').read_text().splitlines():
        if re.match(r'^\|\s*`[0-9]', line):
            dims, zt, z, q = (s.strip(' `') for s in line.split('|')[1:5])
            ranks[dims] = [int(zt), int(z), int(q)]
    require(len(ranks) == 680)
    additions = {}
    for line in (Path(perminov)/'docs/additions.md').read_text().splitlines():
        if 'reduced.json' not in line:
            continue
        dims, r, ring, col, naive, uvw = (s.strip(' `') for s in line.split('|')[1:7])
        n, rel = re.fullmatch(r'\[(\d+)\]\(\.\./(.*)\)', col).groups()
        path = Path(perminov)/rel
        values = [dims, int(r), int(n), int(naive), *map(int, uvw.split('/'))]
        if ring != "ZT" or values != reduced(path, exe):
            raise ValueError(rel)
        require(dims not in additions)
        additions[dims] = [*values[1:], rel, hashlib.sha256(path.read_bytes()).hexdigest()]
    require(len(additions) == 117)
    other = {}
    data = json.loads((Path(he)/'results_summary.json').read_text())
    for entry in data['records']:
        dims = 'x'.join(map(str,entry['format']))
        other[dims] = [entry[x] for x in ['rank','denominator','master_sota','gain','file']]
    require(len(other) == 58)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['format','ZT','Z','Q','circuit_rank','sums','naive','U','V','W','reduced_path',
                     'reduced_sha256','oblique_rank','denominator','historical_best','gain','oblique_path'])
    for dims in sorted(set(ranks) | set(other), key=lambda s: tuple(map(int, s.split('x')))):
        writer.writerow([dims, *ranks.get(dims,['']*3), *additions.get(dims,['']*8),
                         *other.get(dims,['']*5)])


if __name__ == '__main__':
    main()
