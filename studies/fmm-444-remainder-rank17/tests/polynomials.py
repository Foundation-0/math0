"""Verify coefficients by exterior products of columns and test homogeneous lines."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from math import prod
import json

data = Path(__file__).resolve().parents[1] / 'data'


def require(ok):
    if not ok:
        raise ArithmeticError('polynomial certificate')


def coefficients(t,m):
    # State keys are the ordered rows of a minor. A monomial is a sorted
    # string of variable indices with repetitions.
    values = {():{'':1}}
    for j in range(8):
        current = {}
        for rows in combinations(range(8),j+1):
            out = defaultdict(int)
            for h,i in enumerate(rows):
                minor = values[rows[:h]+rows[h+1:]]
                for k in range(8):
                    a,b,c = (k,i,j)[-m:]+(k,i,j)[:-m] if m else (k,i,j)
                    v = (-1)**(j+h)*t[a][b][c]
                    if v:
                        for mon,coef in minor.items():
                            out[''.join(sorted(mon+str(k)))] += coef*v
            current[rows] = {mon:v for mon,v in out.items() if v}
        values = current
    return {''.join(str(mon.count(str(j))) for j in range(8)):coef
            for mon,coef in values[tuple(range(8))].items()}


def line(poly,q,a,b):
    # F4 = F2[z]/(z^2+z+1), F8 = F2[z]/(z^3+z+1).
    def times(x,y):
        if q==3:
            return x*y%3
        v = 0
        while y:
            if y&1:
                v ^= x
            x *= 2
            if x>=q:
                x ^= {4:7,8:11}[q]
            y //= 2
        return v
    mul = [[times(x,y) for y in range(q)] for x in range(q)]
    plus = [[(x+y)%3 if q==3 else x^y for y in range(q)] for x in range(q)]

    def trim(x):
        while x and x[-1]==0:
            x.pop()
        return x

    def multiply(x,y):
        z = [0]*(len(x)+len(y)-1)
        for i,u in enumerate(x):
            for j,v in enumerate(y):
                z[i+j] = plus[z[i+j]][mul[u][v]]
        return trim(z)

    def mod(x,y):
        x = x.copy()
        while len(x)>=len(y):
            c = mul[y[-1]].index(x[-1])
            for i,v in enumerate(reversed(y)):
                x[-1-i] = plus[x[-1-i]][mul[c][(-v)%3 if q==3 else v]]
            trim(x)
        return x

    f = [0]*9
    for mon,z in poly.items():
        v = [z%(3 if q==3 else 2)]
        for j,h in enumerate(mon):
            for _ in range(int(h)):
                v = multiply(v,[a[j],b[j]])
        for j,u in enumerate(v):
            f[j] = plus[f[j]][u]
    require(f[-1]!=0)
    # A reducible octic has a factor of degree one through four.
    x = [0,1]
    for _ in range(4):
        v = [1]
        for _ in range(q):
            v = mod(multiply(v,x),f)
        x = v
        g = v+[0]*max(0,2-len(v))
        g[1] = plus[g[1]][2 if q==3 else 1]
        u,w = f,trim(g)
        while w:
            u,w = w,mod(u,w)
        require(len(u)==1)


def verify():
    c = json.loads((data/'structure.json').read_text())
    t = json.loads((data/'core.json').read_text())
    for m in range(3):
        poly = json.loads((data/f'det{m}.json').read_text())
        require(poly == coefficients(t,m))
        require(len(poly)==[4542,4566,4689][m])
        a,b,point,h = c['lines3'][m]
        line(poly,3,a,b)
        line(poly,*c['lines2'][m])
        val = deriv = 0
        for key,z in poly.items():
            e = list(map(int,key))
            val += z*prod(x**d for x,d in zip(point,e))
            if e[h]:
                deriv += z*e[h]*prod(x**(d-int(i==h)) for i,(x,d) in enumerate(zip(point,e)))
        require(val%3==0 and deriv%3!=0)
    print('All octics, irreducible restrictions and smooth points passed')


if __name__=='__main__':
    verify()
