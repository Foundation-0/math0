"""Count maximum free and independent sets by trace on the unique triangle."""
from functools import cache
from itertools import combinations
from json import loads
from pathlib import Path

doc = loads(Path(__file__).with_name('tight-41.json').read_text())
V = frozenset(range(41))
E = frozenset(tuple(e) for e in doc['edges'])
N = {x: frozenset(y for y in V if (min(x,y), max(x,y)) in E) for x in V}
T = (10,17,34)
if len(E) != 176 or [t for t in combinations(range(41),3) if set(combinations(t,2)) <= E] != [T]:
    raise ValueError('incorrect triangle')
@cache
def best(s):
    if not s:
        return 0, 1
    x = min(s)
    r = s - {x}
    m, a = best(r)
    h, b = best(r - N[x])
    h += 1
    return (h, b) if h > m else ((m, a) if m > h else (m, a+b))

def solve():
    print('trace\tmax_size\tcount')
    for size in range(3):
        for P in combinations(T, size):
            A = V - set(T)
            for x in P:
                A = A - N[x]
            k,c = best(A)
            print(','.join(map(str,P)) or '-',k+size,c,sep='\t')

if __name__ == '__main__':
    solve()
