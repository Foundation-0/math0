"""Exact augmented Gram optimisation. Input is the frozen rational table, no solver imports."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from pathlib import Path
from math import comb
import json
import re

root = Path(__file__).resolve().parent
text = (root/'live/decoded/chunk9.txt').read_text()
pairs = [(int(j), int(c)) for j,c in re.findall(r'\((\d+), (\d+)\)',text.split('def markedSpecs9 :')[1].split('def basis15 :')[0])]
basis = [(j,0) for j in range(1,7)] + pairs
raw = [[F(int(a),int(b)) for a,b in re.findall(r'\((-?\d+) : Rat\) / (\d+)',line)]
       for line in text.split('def G15_ref_tbl')[1].splitlines()[1:25]]
def require(test, message):
    if not test:
        raise ValueError(message)

require(len(set(basis))==len(raw)==24 and all(len(r)==24 for r in raw),'table shape')
scale = [1 if c else 2**j for j,c in basis]
gram = [[x*scale[i]*scale[k] for k,x in enumerate(row)] for i,row in enumerate(raw)]
require(gram==list(map(list,zip(*gram))),'asymmetry')

def moments(j,c):
    # The hat is 1-x. Integrate the correction over the left half by the binomial theorem.
    def moment(a,b,hat=False):
        return sum(F((-1)**r*comb(b,r),2**(a+b+1))*
                   (F(1,a+r+1)-(F(1,2*(a+r+2)) if hat else 0)) for r in range(b+1))
    if c==0:
        d = F(1,2*(j+1))
        return (F(1,2)+d, F(1,24)+d/3-2**(j-1)*moment(0,j,True)-2**(j+1)*d*moment(0,j+1,True))
    n = j+c+1
    f = F(1,n*comb(n-1,c))
    h = f/(n+1)-F(1,2*(n+1)*comb(n,c+1))
    a = -f/2**n-h/2**(n+1)
    hat = (a/2+f/(6*2**n)+moment(c,j,True)/2+moment(c,j+1,True)/(j+1)
           +f*moment(0,n,True)+h*moment(0,n+1,True))
    return a,hat
values = [moments(*p) for p in basis]
old = F(5872578967643,6012138051253)
def fmt(q):
    with localcontext() as ctx:
        ctx.prec=40
        return format(Decimal(q.numerator)/q.denominator,'.22f')

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def solve(ids):
    # Maximise 2*w·(a+t*b) - w·G*w + 5t/3 - 3t²/4 jointly in w,t.
    a = [values[i][0] for i in ids]
    p = [sum(values[i]) for i in ids]
    g = [[gram[i][k] for k in ids]+[x] for i,x in zip(ids,p)] + [p+[F(3,4)]]
    rhs = a+[F(5,6)]
    m = [r+[v] for r,v in zip(g,rhs)]
    pivots = []
    for k,row in enumerate(m):
        require(row[k]>0,'nonpositive Schur pivot')
        pivots.append(row[k])
        for r in m[k+1:]:
            f = r[k]/row[k]
            for l in range(k,len(r)):
                r[l] -= f*row[l]
    z = []
    for row in reversed(m):
        k = len(m)-1-len(z)
        z.insert(0,(row[-1]-dot(row[k+1:-1],z))/row[k])
    require([dot(r,z) for r in g]==rhs and z[-1]>0,'stationarity')
    return dot(rhs,z),z,pivots

rows = []
def record(label,ids):
    score,z,pivots = solve(ids)
    n = len(ids)
    rows.append(dict(label=label,family=[('mk1 %s %s'%basis[i] if basis[i][1] else 'x^%s'%basis[i][0]) for i in ids],
        indices=ids[:],rank=n,exact_num=str(score.numerator),exact_den=str(score.denominator),
        decimal_pct=fmt(100*score),margin_over_novarax_pp=fmt(100*(score-old)),
        exact_margin=str(score-old),estimated_lean_terms=n*n+2*n+1,
        t=str(z[-1]),weights=list(map(str,z[:-1])),pivots=list(map(str,pivots))))
    print(label,n,rows[-1]['decimal_pct'])
    return score

base=[0,1,3]
marks=[i for i,(_,c) in enumerate(basis) if c]
require(record('ordinary',base)==F(1821503,1864813),'ordinary')
for i in marks:
    s=record('single '+str(i),base+[i])
    if i==6:
        require(s==old,'NovaraX')
    if i==7:
        require(s==F(4061265542324,4157771773255),'December 23 baseline')
record('pair',base+[6,7])
chosen=base[:]
for k in range(1,18):
    j=max((i for i in marks if i not in chosen),key=lambda i:solve(chosen+[i])[0])
    chosen.append(j)
    record('greedy '+str(k),chosen)
    if k in (2,3,4,5,17):
        record('with higher powers '+str(k),chosen+[2,4,5,19])
full=record('full',list(range(24)))
require(all(F(int(r['exact_num']),int(r['exact_den']))<=full for r in rows),'maximality')
out=dict(basis=basis,gram=[list(map(str,r)) for r in gram],moments=[list(map(str,v)) for v in values],
         estimate='scalar terms in augmented quadratic, excluding analytic lemmas',families=rows)
(root/'marked_search_table.json').write_text(json.dumps(out,indent=2)+'\n')
