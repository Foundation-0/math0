"""A small exact multiplier restriction on the two-circulant BH(n,10) search."""
from itertools import product

def trial(p,g):
    ids=[-1]*p
    ids[0]=0
    t=0
    for a in range(1,p):
        if ids[a]!=-1: continue
        t+=1
        while ids[a]==-1:
            ids[a]=t
            a=a*g%p
    z=[1,128,16384,2097152,2097152-16384+128-1]
    z+=[-x for x in z]
    pairs=set()
    for c in product(range(10),repeat=t):
        code=(0,*c)
        w=[code[j] for j in ids]
        f=tuple(sum(z[w[k]-w[k-s]] for k in range(p)) for s in range(1,p//2+1))
        pairs.add(tuple(-x for x in f))
        if f in pairs:
            raise ValueError('complementary pair found')
    print(2*p,10,g,10**t,len(pairs),0)

if __name__=='__main__':
    for p,g in [(11,10),(13,3),(15,2),(15,7)]:
        trial(p,g)
