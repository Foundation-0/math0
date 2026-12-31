"""Count the faces of larger cliques, or the subsets seen by each vertex."""
import collections
import itertools
import math
import sys

catalog = [
    ('j58', 66, (-5, -8)), ('j67', 66, (-6, -7)),
    ('k8', 70, (-5, 8)), ('k9', 75, (-5, 9)),
    ('square', 52, (4, 4, 22)), ('double', 87, (22, 22, 4, 4)),
    ('pair', 19, (23, 23, 23)), ('triple', 31, (33, 33, 33))
]

def analyze(g, item):
    n = len(g)
    if item > 10:
        s, t = divmod(item, 10)
        occurrences = collections.Counter()
        for row in g:
            vertices = [v for v in range(n) if (1<<v) & row]
            occurrences.update(itertools.combinations(vertices, s))
        high = max(occurrences.values(), default=0)
        if high >= t:
            sys.exit('forbidden')
        return 'B'+str(item), math.comb(n, s), high

    target = abs(item) - (2 if item < 0 else 1)
    count = 0
    used = set()

    def walk(mask, taken, needed):
        nonlocal count
        if needed == 0:
            count += 1
            if mask and item > 0:
                sys.exit('forbidden')
            # Each extension here is a clique in descending order. Its faces
            # need not be prefixes. A repeated face has two distinct tips.
            while mask:
                bit = 1 << (mask.bit_length()-1)
                mask -= bit
                larger = taken | bit
                more = larger
                while more:
                    face = larger ^ (more & -more)
                    if face in used:
                        sys.exit('forbidden')
                    used.add(face)
                    more &= more-1
            return
        while mask.bit_count() >= needed:
            v = mask.bit_length()-1
            mask ^= 1<<v
            walk(mask & g[v], taken | (1<<v), needed-1)
    walk((1<<n)-1, 0, target)
    return ('K' if item > 0 else 'J')+str(abs(item)), count, int(bool(used))

def run(label, order, avoid, file):
    with open(file, 'rb') as stream:
        raw = stream.read()
    if len(raw) != order*(order+1):
        sys.exit('format')
    graphs = [[0]*order for _ in avoid]
    for k, v in enumerate(raw):
        u, w = divmod(k, order+1)
        if w == order or u == w:
            if v != (10 if w == order else ord('x')):
                sys.exit('format')
        elif not (0 <= v-48 < len(avoid)) or raw[w*(order+1)+u] != v:
            sys.exit('format')
        else:
            graphs[v-48][u] |= 1<<w
    for j, shape in enumerate(avoid):
        print(label, order, j, *analyze(graphs[j], shape))
    if label == 'k8':
        print(label, order, 1, *analyze(graphs[1], -9))

if len(sys.argv) not in (1,3):
    sys.exit(2)
for entry in catalog:
    if len(sys.argv)==1:
        run(*entry, entry[0]+'.txt')
    elif entry[0]==sys.argv[1]:
        run(*entry, sys.argv[2])
        break
else:
    if len(sys.argv)!=1:
        sys.exit(2)
