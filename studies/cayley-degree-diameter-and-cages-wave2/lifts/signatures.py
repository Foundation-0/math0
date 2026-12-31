"""Deck-order obstructions from formal voltages over integer lattices."""
from itertools import combinations
from pathlib import Path
import json


def capacities(base, dmax):
    # Normalize the BFS tree to identity. Every chord contributes one variable.
    tree = set()
    queue = [0]
    for x in queue:
        for y in base[x]:
            if y not in queue:
                tree.add(tuple(sorted((x, y))))
                queue.append(y)
    chords = [(x, y) for x in queue for y in base[x] if x < y and (x, y) not in tree]
    rank = len(chords)
    maxima = [[0]*(dmax+1) for _ in range(2)]
    unit = 2*dmax+1
    # Each coefficient is between -dmax and dmax. Balanced digits encode
    # lattice points without collisions. Masks encode chord reflections.
    for mask in range(1 << rank):
        labels = [[(0, 0) for y in base] for x in base]
        for i, (x, y) in enumerate(chords):
            t = (mask >> i) & 1
            labels[x][y] = (unit**i, t)
            labels[y][x] = ((2*t-1)*unit**i, t)
        cap = [10**20]*(dmax+1)
        for source in queue:
            layer = [(source, 0, 0)]
            visited = [[set(), set()] for _ in base]
            visited[source][0].add(0)
            for radius in range(1, dmax+1):
                nxt = []
                for x, z, s in layer:
                    for y in base[x]:
                        c, t = labels[x][y]
                        a, i = z + (1-2*s)*c, s ^ t
                        if a not in visited[y][i]:
                            visited[y][i].add(a)
                            nxt.append((y, a, i))
                layer = nxt
                b = 2 if mask else 1
                cap[radius] = min(cap[radius], b * min(len(r[e]) for r in visited for e in range(b)))
        target = maxima[int(bool(mask))]
        for radius in range(2, dmax+1):
            target[radius] = max(target[radius], cap[radius])
    return maxima


rows = json.loads(Path('sources/tables.json').read_text())['General_Graphs']['tables'][0]
print('base,degree,D,reference,needed,abelian_cap,generalized_dihedral_cap')
for name, base, dmax in (
        ('K4', [[j for j in range(4) if i != j] for i in range(4)], 10),
        ('K5', [[j for j in range(5) if i != j] for i in range(5)], 6),
        ('Petersen', [[j for j, b in enumerate(combinations(range(5), 2))
                       if set(a).isdisjoint(b)] for a in combinations(range(5), 2)], 8)):
    d = len(base[0])
    ref = next(r for r in rows if r[0] == str(d))
    ab, gd = capacities(base, dmax)
    for D in range(2, dmax+1):
        n = int(ref[D-1].replace(' ', ''))
        print(name, d, D, n, n//len(base)+1, ab[D], gd[D], sep=',')
