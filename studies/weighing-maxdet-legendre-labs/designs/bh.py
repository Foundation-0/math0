"""Construct logarithms of Butson matrices, including two-circulant pairs."""
from itertools import product
from pathlib import Path
import json

out=Path('../results/weighing_butson')

def emit(q,h,method):
    n=len(h)
    (out/f'BH{n}_{q}.json').write_text(json.dumps(dict(
        n=n,q=q,matrix=h,kind='BH',source=method,verdict='N0'),separators=(',',':'))+'\n')

def pair(m,g):
    # Index the six unit vectors by their coordinates on 1,z, where z²=z−1.
    z=(1,256,255,-1,-256,-255)
    ids=[-1]*m
    ids[0]=0
    cnt=0
    for i in range(1,m):
        if ids[i]>=0: continue
        j=i
        cnt+=1
        while ids[j]<0:
            ids[j]=cnt
            j=g*j%m
    pairs={}
    for code in product(range(6),repeat=cnt):
        c=(0,)+code
        b=[c[i] for i in ids]
        f=tuple(sum(z[b[i]-b[i-s]] for i in range(m)) for s in range(1,1+m//2))
        if f in pairs:
            a=pairs[f]
            return [[a[(j-i)%m] for j in range(m)]+[b[(j-i)%m] for j in range(m)] for i in range(m)]+[
              [(3-b[(i-j)%m])%6 for j in range(m)]+[(-a[(i-j)%m])%6 for j in range(m)] for i in range(m)]
        pairs[tuple(-v for v in f)]=b
    return None

for m in (7,11,13,17):
    for g in {7:[6,2,1],11:[3,10],13:[3,12],17:[4]}[m]:
        h=pair(m,g)
        if h:
            emit(6,h,f'Cyclotomic two-circulant search, multiplier {g}')
            break
    if not h: raise ValueError(m)
for q in (3,4,5,7,8,9,10,12):
    emit(q,[[i*j%q for j in range(q)] for i in range(q)],'Fourier')
emit(6,[[((3*((i//9)*(j//9)))+2*((i//3)*(j//3)+i*j))%6 for j in range(18)] for i in range(18)],
     'Fourier Z/2 x Z/3 x Z/3')
s=Path('BH21-3.seed').read_text().strip()[6:]
if len(s)!=441: raise ValueError('seed length')
emit(6,[[2*int(s[21*i+j]) for j in range(21)] for i in range(21)],
     'https://wiki.aalto.fi/download/attachments/120482261/BH-21-3.txt line 1, exponents doubled')
seed=Path('BH31-6.seed').read_text().splitlines()
if len(seed)!=31 or any(len(row)!=31 or set(row)-set('1245') for row in seed):
    raise ValueError('expected unreal BH31')
emit(6,[[int(x) for x in row] for row in seed],
     'https://github.com/nia-e/hadamard-adjacent-stuff/blob/main/tensor/bh31.txt')
