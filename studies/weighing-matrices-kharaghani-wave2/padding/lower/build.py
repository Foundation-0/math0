"""Build T-sequences from a compact projection of the Koukouvinos table."""
from pathlib import Path

here = Path(__file__).resolve().parent
lengths = [*range(24,48), 53, 55, 57]


def check(t, vectors):
    if len(vectors) != 4 or any(len(x)!=t for x in vectors):
        raise ValueError('length')
    if any(sum(abs(u) for u in v)!=1 for v in zip(*vectors)):
        raise ValueError('disjoint support')
    for j in range(t):
        if sum(a*b for x in vectors for a,b in zip(x, x[j:])) != t*(j==0):
            raise ValueError('aperiodic correlation')


def split_pair(a, b, c, d):
    def pair(u,v,eps):
        return [(x+eps*y)//2 for x,y in zip(u,v)]
    return ([pair(a,b,k)+[0]*len(c) for k in (1,-1)] +
            [[0]*len(a)+pair(c,d,k) for k in (1,-1)])


def construct(t, base):
    if t == 1:
        return [[1],[0],[0],[0]]
    if t % 2:
        return split_pair(*base[t//2])
    x = construct(t//2, base)
    h = ((1,1,1,1), (1,-1,1,-1), (1,1,-1,-1), (1,-1,-1,1))
    rows = [[sum(a*b for a,b in zip(col,signs)) for col in zip(*x)] for signs in h]
    return split_pair(*rows)


def verify():
    data = (here/'lower.txt').read_text().splitlines()
    if [int(line.split()[0]) for line in data] != lengths:
        raise ValueError('coverage')
    for line in data:
        t,*words = line.split()
        check(int(t), [['-0+'.index(u)-1 for u in w] for w in words])
    return len(data)


if __name__=='__main__':
    base = {}
    for line in (here/'base.txt').read_text().splitlines():
        n, source_line, *words = line.split()
        n = int(n)
        x = [[{'+':1,'-':-1}[c] for c in w] for w in words]
        if [len(r) for r in x] != [n+1,n+1,n,n]:
            raise ValueError('bad length')
        if any(sum(a*b for row in x for a,b in zip(row,row[k:])) for k in range(1,n+1)):
            raise ValueError('base sequence')
        base[n]=x
    with (here/'lower.txt').open('w') as f:
        for t in lengths:
            rows=construct(t,base)
            check(t,rows)
            print(t,*(''.join('-0+'[u+1] for u in row) for row in rows),file=f)
    print('T-sequences checked',verify())
