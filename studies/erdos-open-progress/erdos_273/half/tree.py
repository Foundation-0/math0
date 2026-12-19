from math import gcd,lcm
from pathlib import Path
import sys

def read_rows(f):
    rows = []
    for line in Path(f).read_text().splitlines():
        q,a=map(int,line.split())
        if q<3 or q in dict(rows) or not 0<=a<q:
            raise ValueError('row')
        p=2*q+1
        i=3
        while i*i<=p:
            if p%i==0:
                raise ValueError('composite')
            i+=2
        rows.append((q,a))
    return rows

def visit(rows,L,k=1,b=0):
    candidates=[]
    for q,a in rows:
        g=gcd(q,k)
        if (b-a)%g:
            continue
        if g==q:
            return (1,L//k)
        candidates.append((q,a))
    if not candidates:
        raise ValueError(f'hole {b}')
    d=min(q//gcd(q,k) for q,a in candidates)
    p=next(u for u in range(2,d+1) if d%u==0)
    n=total=0
    for j in range(p):
        m,t=visit(candidates,L,k*p,b+k*j)
        n+=m
        total+=t
    return n,total

def verify(f):
    rows=read_rows(f)
    L=lcm(*(q for q,a in rows))
    n,total=visit(rows,L)
    if total!=L:
        raise ValueError('partition')
    print('parity q>=3 rows',len(rows),'max_q',max(dict(rows)),'leaves',n,'mass',total,'/',L)
if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'rows.txt')
