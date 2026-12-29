"""A dyadic oblique deletion scheme, followed by support-reducing unimodular shears."""
from catalogue import *
import gzip
from collections import Counter
from math import lcm

def baseline():
    h=json.load(gzip.open(next(Path('.work/oblique/schemes_classic_le16').glob('9x11x11*gz'))))
    def dense(cols,n):
        v=[0]*n
        for i,x in cols:v[i]=num(x)
        return v
    return [[dense(v,n) for v,n in zip(row,[99,121,99])] for row in zip(*(h[t+'_sparse'] for t in 'uvw'))]
def coordinates(h,d):
    for m,w,row in [(h,d[(h+1)%3],h!=2),((h-1)%3,d[h-1],h==0)]:
        for k in range(w):
            yield m,[z*w+k if row else k*d[h]+z for z in range(d[h])]
def optimize(b,d=(9,11,11)):
    factors=[lcm(*(x.denominator for z in b for x in z[k])) for k in range(3)]
    t=[[[int(x*f) for x in v] for f,v in zip(factors,r)] for r in b]
    trace=[]
    while True:
        gains=Counter()
        for h in range(3):
            for m,ids in coordinates(h,d):
                for z in t:
                    v=[z[m][k] for k in ids]
                    for j,x in enumerate(v):
                        if x:
                            for i,y in enumerate(v):
                                if i==j:continue
                                a,b=(i,j) if h==m else (j,i)
                                if y==0:gains[h,a,b,0]-=1
                                elif abs(x)==abs(y):gains[h,a,b,-y//x if h==m else y//x]+=1
        diff,h,i,j,s=max((v+gains[h,i,j,0],h,i,j,s) for (h,i,j,s),v in gains.items() if s)
        if diff<=0:break
        trace.append([h,i,j,s,diff])
        for m,ids in coordinates(h,d):
            a,b,c=(i,j,s) if h==m else (j,i,-s)
            for z in t:z[m][ids[a]]+=c*z[m][ids[b]]
        print(trace[-1],nnz(t),flush=True)
    u=[[[num(Fraction(x,f)) for x in v] for f,v in zip(factors,r)] for r in t]
    return u,trace
if __name__=='__main__':
    t=baseline()
    print(nnz(t),flush=True)
    u,trace=optimize(t)
    Path('results/oblique_steps.json').write_text(json.dumps(trace)+'\n')
    Path('.work/he.json').write_text(json.dumps(u,default=str))
