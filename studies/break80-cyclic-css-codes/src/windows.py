"""Budget curves for all thresholds in the two hardware windows."""
import csv
from pathlib import Path
from collections import Counter


def pool(name):
    with Path('data',name+'.csv').open() as f:
        return [tuple(int(r[k]) for k in ('n','k','d','w')) for r in csv.DictReader(f)]


def capacity(n,w,d):
    best = [0]*(n+1)
    for m,k,r,v in entries:
        if v<=w and r>=d and m<=n and best[m]<k:
            for i in range(m,n+1):
                best[i] = max(best[i],k+best[i-m])
    return best


def shortest(a,b,c):
    # Periods (a,0), (b,c). At height j*c use the closest horizontal translate.
    best = a
    j = 1
    while j*c < best:
        best = min(best,j*c + min(j*b % a,-j*b % a))
        j += 1
    return best


entries = pool('board') + pool('prior')
torus = Counter()
for m in range(1,201):
    for a in range(1,m+1):
        if m%a==0:
            for b in range(a):
                torus[2*m,shortest(a,b,m//a)] += 1
print('w,d,n_from,n_to,max_k,first_torus_n,lattices_scanned')
for w,lo,hi,d0,d1 in [(4,40,400,6,14),(6,72,240,8,16)]:
    for d in range(d0,d1+1):
        k = capacity(hi,w,d)
        first = count = ''
        if w==4:
            count = sum(torus.values())
            first = min(n for n,s in torus if s>=d)
            if first != d*d+d%2 or k[first]<2 or k[first-1]>=2:
                raise ValueError(d)
            if any(k[b] < 2*(b//first) for b in range(lo,hi+1)):
                raise ValueError('combination')
        start = lo
        for n in range(lo,hi+1):
            if n==hi or k[n+1]!=k[n]:
                print(w,d,start,n,k[n],first,count,sep=',')
                start = n+1
