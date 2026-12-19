"""Geometric and integer controls. Run with isolated Python."""
from math import comb, gcd
from pathlib import Path
from runpy import run_path

oracle = run_path(str(Path(__file__).with_name("oracle.py")))
v = oracle["valuation"]
require = oracle["require"]

def C(x,y):
    return -2*x*x+2*x*y+y*y+4*x-5*y

grids = 0
for i,(m,d,A,loss) in oracle["TABLE"].items():
    for t in range(i):
        for x in range(t+1):
            y = t-x
            if i==4:
                weight = 3*((x==0)+(y==0))+2*((x==1)+(y==1))
                weight += 2*(t==2)+3*(t==3)+((t-1)*(t-2)==x*y)
                extra = 2*((x==0)+(y==0))+(x==y)+(C(x,y)==0)+(C(y,x)==0)
                require(extra>=(7,2,3,2)[t],'extra conic')
                if t==1:
                    require(abs(C(x,y)) in (2,4),'row-one values')
            else:
                k = 2*i//3
                weight = max(0,k-x)+max(0,k-y)+max(0,k-i+1+t)
                require(3*k-i+1==m and d==3*A and 2*A==k*(k+1),'degrees')
            require(weight>=m, 'multiplicity')
            grids += 1

require((10**100000).bit_length()==332193,'decimal comparison')
require(32**5<2*(32-2)**3*(32-3)**2,'conic constant')
require(2**(512//6)>16*512,'exponential base')
require(2*512**6 > 513**6,'exponential step')

count = 0
for i in (4,5,6,8):
    for n,j in [(2*(i+h),i+h) for h in range(1,9)] + [(28,14) if i==5 else (39,18)]:
        g = gcd(comb(n,i),comb(n,j))
        ps = [p for p in range(i,n+1) if all(p%t for t in range(2,p))]
        exact = [p for p in ps if g%p==0]
        legendre = [p for p in ps if v(n,i,p)>0 and v(n,j,p)>0]
        require(exact==legendre and len(legendre)>0,'false counterexample accepted')
        if (n,i,j)==(28,5,14):
            require(exact==[5] and g==1080,'prime equality')
        count += 1
print(f'grid_points={grids} false_counterexamples_rejected={count}/{count} integer_bounds=PASS')
