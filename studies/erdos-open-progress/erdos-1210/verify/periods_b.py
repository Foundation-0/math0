"""Independent CRT enumeration and 6-bit prime-capacity optimization."""
from itertools import product
from fractions import Fraction as Q
P=(2,3,5,7,11,13)
D=720720
L=30030
rows=[None]*L
terms=[L//p*pow(L//p,-1,p) for p in P]
for classes in product(*map(range,P)):
    key=sum(a*b for a,b in zip(classes,terms))%L
    hits=[0]*17
    for j,(p,b) in enumerate(zip(P,classes)):
        for i in range(b or p,17,p):
            hits[i]+=1<<j
    dp={0:0}
    ref=0
    result=[]
    for i,mask in enumerate(hits[1:],1):
        w=D//i
        if not any(mask&(1<<j) and p<=i for j,p in enumerate(P)): ref+=w
        if not mask:
            dp={m:v+w for m,v in dp.items()}
        else:
            update=dp.copy()
            for m,val in dp.items():
                if mask&m==0 and val+w>update.get(m+mask,0):
                    update[m+mask]=val+w
            dp=update
        result.append(max(dp.values())-ref)
    if rows[key] is not None: raise RuntimeError("duplicate residue")
    rows[key]=result
for row in rows: print(*row)
for i,column in enumerate(zip(*rows)): print("mean",i+1,Q(sum(column),L*D))
