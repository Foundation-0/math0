"""Cross-check the files, the density ratio, and elementary numerical inequalities."""
import ast
from fractions import Fraction as F
import math
from pathlib import Path
import re

def require(c, label):
    if not c:
        raise ValueError(label)

for f in sorted(Path('.').rglob('*.py')):
    for t in ast.walk(ast.parse(f.read_text())):
        require(not isinstance(t,ast.Assert),f)
        require(not isinstance(t,ast.Constant) or not isinstance(t.value,float),f)
for f in sorted(Path('.').rglob('*.cpp')):
    require(not re.search(r'\b(float|double|assert)\b',f.read_text()),f)
require(not list(Path('.').rglob('*.pyc')), 'cache')
require(not re.search(r'\b(axiom|admit|native_decide)\b',Path('half/Half.lean').read_text()+Path('half/Reduction.lean').read_text()), 'Lean')
require(Path('half/rows.txt').read_bytes()==Path('construction/exp8532.txt').read_bytes(), 'half')
print('Source checks OK')
rows=[tuple(map(int,t.split())) for t in Path('construction/best.txt').read_text().splitlines()]
ms=dict(rows)
require(len(rows)==len(ms)==35443, 'size')
require(all(m>=4 and 0<=a<m and 32%m!=a for m,a in rows), 'domain or sample gap')
require(max(ms)+1==98465401,'max')
def prime(p):
    return p>=2 and all(p%i for i in range(2,math.isqrt(p)+1))
base=9979200
ps=[p for p in range(13,5000) if prime(p)]
require(len(ps)==664,'layer count')
divs={j for k in range(1,math.isqrt(base)+1) if not base%k for j in (k,base//k)}
official=[d for d in sorted(divs) if d>=4 and prime(d+1)]
require(len(official)==139,'base count')
for p in ps:
    candidates=[p*d for d in sorted(divs) if not d%2 and d<=20000 and prime(p*d+1)]
    official.extend(candidates if p<32 else candidates[:p])
require(sorted(official)==sorted(ms),'prime or pool')
r=Path('construction/best.count').read_text().splitlines()
N,L=(int(w[2:]) for w in r[-2:])
require(math.lcm(*ms)==L==base*math.prod(ps),'period')
require(Path('construction/best.log').read_text().splitlines()[-2:]==r[-2:], 'counts')
require(10**12*N//L==13559902724,'density')
print('Full-period trial',len(rows),'classes, 32 missed, scaled uncovered floor',10**12*N//L,'per 10^12')
missing=(8,24,32,48,64,144,216,288,324,384)
require(not any(prime(m+1) for m in missing),'omissions')
require(sum(F(1,m)for m in missing)==F(2645,10368)>F(1,4),'3-smooth')
require(F(384636486599,10**11)*(1-F(1,50))>F(37,10),'initial')
require((4*10**23)**1783<(13*10**41)**1000,'upper')
require((2*10**23)**1217>(2*10**28)**1000,'lower')
require(8*55**16<6*10**28,'tail')
require(F(27,40*13*10**41*102)>F(4,10**45),'gap')
require(F(11,4)**50<2*10**23<4*10**23<F(27,10)**55,'log bounds')
print('Elementary budget calculations OK')
