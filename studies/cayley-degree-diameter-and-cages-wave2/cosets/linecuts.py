"""Check base structure and the incidence bounds proved in AUDIT.md."""
import json
from pathlib import Path

def cut(adj):
    n=len(adj)
    d=len(adj[0])
    m=d*d+1
    if d not in (3,7) or n!=m*d:
        raise ValueError('orders')
    blocks=[set(range(i*d,i*d+d)) for i in range(m)]
    targets=[row[0]//d for row in adj]
    if any(len(row)!=d or set(row)!=blocks[targets[x]] for x,row in enumerate(adj)):
        raise ValueError('line digraph')
    base=[{targets[x] for x in b} for b in blocks]
    for i,a in enumerate(base):
        if i in a or len(a)!=d:
            raise ValueError('base degree')
        for j,b in enumerate(base):
            if (i in b)!=(j in a) or (i!=j and len(a&b)!=int(j not in a)):
                raise ValueError('base intersections')
    # The nontrivial adjacency eigenvalues solve t² + t + 1 - d = 0.
    l=1 if d==3 else 2
    low=-1-l
    coeff=2*d+low-l
    # Signed and absolute-value Rayleigh bounds from the proof.
    top=max((2*d*d*m*t-(d-low)*t*t)//(m*coeff) for t in range(d*m+1))
    if d==7:
        lower=n*d//2-(m*d*d+top)//4
    else:
        # Three or more mixed edges give V <= 4 (15-3).
        largest=(m*d*d+(d+l)*(n//2-3))//4
        # One mixed edge has even endpoint y values in {-2,0,2}.
        for u in range(-2,3,2):
            for v in range(-2,3,2):
                for h in range(9):
                    t=abs(u)+abs(v)+8+2*h
                    square=u*u+v*v+8+8*h
                    if square>top or m*coeff*square>2*d*d*m*t-(d-low)*t*t-2*d*m*abs(u+v):
                        continue
                    largest=max(largest,(m*d*d+square-2)//4)
        lower=n*d//2-largest
    if d==3:
        vals=iter('000000212222220')
        assignment={(i,j):int(next(vals)) for i,a in enumerate(base) for j in sorted(a) if i<j}
        side=[]
        for x,j in enumerate(targets):
            i=x//d
            copies=assignment[min(i,j),max(i,j)]
            if copies==2 or (copies==1 and i<j):
                side.append(x)
        if len(side)*2!=n or sum(y not in side for x in side for y in adj[x])!=lower:
            raise ValueError('crossing count')
        return lower,side
    return lower,None

if __name__=='__main__':
    for n in (30,350):
        a=json.loads(Path(__file__).with_name('line'+str(n)+'.json').read_text())['adj']
        print(n,cut(a))
