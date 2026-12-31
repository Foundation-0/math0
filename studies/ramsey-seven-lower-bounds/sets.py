"""Enumerate eligible sets and intersect ordinary Python neighbour sets."""
from itertools import combinations
from pathlib import Path
import sys

CASES = {
    'j58': (66, ['J5', 'J8']), 'j67': (66, ['J6', 'J7']),
    'k8': (70, ['J5', 'K8']), 'k9': (75, ['J5', 'K9']),
    'square': (52, ['K4', 'K4', 'B22']),
    'double': (87, ['B22', 'B22', 'K4', 'K4']),
    'pair': (19, ['B23'] * 3), 'triple': (31, ['B33'] * 3)
}

def cores(neighbors, pool, left, chosen):
    if left == 0:
        yield chosen
        return
    while len(pool) >= left:
        first = min(pool)
        pool.remove(first)
        yield from cores(neighbors, pool & neighbors[first], left-1, chosen + [first])

def inspect(name, path):
    n, tags = CASES[name]
    parts = Path(path).read_bytes().split(b'\n')
    if len(parts) != n+1 or parts.pop() != b'' or any(len(r) != n for r in parts):
        sys.exit('format')
    for i, r in enumerate(parts):
        if r[i] != 120:
            sys.exit('format')
        for j in range(i):
            if r[j] != parts[j][i] or not 48 <= r[j] < 48+len(tags):
                sys.exit('format')
    tests = list(enumerate(tags))
    if name == 'k8':
        tests.append((1, 'J9'))
    for color, tag in tests:
        sets = [{i for i, x in enumerate(r) if x == 48+color} for r in parts]
        if tag[0] == 'B':
            limit = int(tag[2])
            choices = combinations(range(n), int(tag[1]))
        else:
            limit = 1 if tag.startswith('K') else 2
            choices = cores(sets, set(range(n)), int(tag[1])-limit, [])
        count = biggest = 0
        for side in choices:
            count += 1
            size = len(set.intersection(*(sets[i] for i in side)))
            if size >= limit:
                sys.exit('forbidden')
            biggest = max(biggest, size)
        print(name, n, color, tag, count, biggest)

if len(sys.argv)==1:
    for key in CASES:
        inspect(key, key+'.txt')
elif len(sys.argv)==3 and sys.argv[1] in CASES:
    inspect(*sys.argv[1:])
else:
    sys.exit(2)
