"""One-border multiplier obstruction at order 55 over fifth roots."""
from itertools import product
from math import gcd


def possible(a,b):
    data=[sum(v*w[(i+j)%5] for w in (a,b) for i,v in enumerate(w)) for j in range(3)]
    return data[0]==data[1]+28 and data[1]==data[2]


pairs=[]
for tail in product(range(12),repeat=4):
    a=(27-sum(tail),*tail)
    b=tuple(11-x-(k==0) for k,x in enumerate(a))
    if min(a+b)>=0 and possible(a,b):
        pairs.append((a,b))
if len(pairs)!=8 or any(sum(x%2 for x in w)!=3 for p in pairs for w in p):
    raise ValueError('unexpected fifth-root histogram')
for g in range(2,27):
    if gcd(g,27)>1:
        continue
    powers={pow(g,j,27) for j in range(1,19)}
    if not powers.intersection({10,26}):
        raise ValueError('unhandled multiplier')
    if 10 in powers:
        fixed=sum(i%3!=0 and (i+9)%27 in {i*t%27 for t in powers} for i in range(27))
        if 2*fixed<=10:
            raise ValueError('insufficient forced agreements')
print('All nonidentity common multipliers excluded at size 55 in one-border cyclic blocks')
