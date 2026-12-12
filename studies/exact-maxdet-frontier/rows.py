"""Separate the high rational Grams using quadratic scores on sign rows."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, lcm
from pathlib import Path
import sys


def matrix(n, parts, changes):
    labels = [i for i,t in enumerate(parts.split(',')) for j in range(int(t))]
    g = [[n if i==j else 3 if labels[i]==labels[j] else -1 for j in range(n)]
         for i in range(n)]
    if changes != '-':
        for triple in changes.split(','):
            i,j,val = map(int,triple.split(':'))
            g[i][j] = g[j][i] = val
    return g


def inverse_correction(g):
    n = len(g)
    a = [[Fraction(x) for x in row] + [Fraction(i==j) for j in range(n)]
         for i,row in enumerate(g)]
    for i in range(n):
        pivot = a[i][i]
        a[i] = [t/pivot for t in a[i]]
        for j in range(n):
            if i != j:
                c = a[j][i]
                a[j] = [x-c*y for x,y in zip(a[j],a[i])]
    e = [[t*(n-3) - (i==j) for j,t in enumerate(row[n:])] for i,row in enumerate(a)]
    d = lcm(*(t.denominator for row in e for t in row))
    return d,[tuple(int(t*d) for t in row) for row in e]


def profiles(e,d):
    # Equal columns of E can be replaced by a single sum coordinate.
    n = len(e)
    bank = list(dict.fromkeys(e))
    index = [bank.index(row) for row in e]
    r = [e.count(row) for row in bank]
    a = [[row[e.index(col)] for col in bank] for row in bank]
    accepted = []
    for v in product(*(range(-m,m+1,2) for m in r)):
        if v[0] < 0:
            continue
        if sum(x*sum(y*t for y,t in zip(v,row)) for row,x in zip(a,v)) == -3*d:
            accepted.append(v)
    return index,r,accepted


def separate(g,index,r,accepted):
    # Scores are products of two linear forms in the cell sums.
    k = len(r)
    b = [[0]*k for _ in r]
    for i,x in enumerate(index):
        for j,y in enumerate(index):
            b[x][y] += g[i][j]
    forms = []
    for weight in range(1,min(4,k)+1):
        for ind in combinations(range(k),weight):
            for signs in product((-1,1), repeat=weight-1):
                u = [0]*k
                for i,c in zip(ind,(1,)+signs):
                    u[i] = c
                vals = [sum(c*t for c,t in zip(u,s)) for s in accepted]
                forms.append((u,vals))
                for v,other in reversed(forms):
                    goal = sum(u[i]*b[i][j]*v[j] for i in ind for j in range(k))
                    scores = [len(g)*x*y for x,y in zip(vals,other)]
                    lo,hi = (min(scores),max(scores)) if scores else (1,-1)
                    if not lo <= goal <= hi:
                        return [u[x] for x in index],[v[x] for x in index],lo,hi,goal
    raise ArithmeticError("no separating score")


CUT = {11:320,15:25515,19:3411968,23:698900000,27:202300000000}


def prove(input_file,out):
    count = dict.fromkeys(CUT,0)
    for line in Path(input_file).read_text('ascii').splitlines():
        order,parts,changes,det,_,_,status = line.split()
        n = int(order)
        if n not in CUT or status!='P':
            continue
        scaled = isqrt(int(det)) >> (n-1)
        if scaled <= CUT[n]:
            continue
        g = matrix(n,parts,changes)
        d,e = inverse_correction(g)
        index,r,accepted = profiles(e,d)
        u,v,lo,hi,goal = separate(g,index,r,accepted)
        print(n,d,lo,hi,goal)
        print(n,d,*[x for row in g for x in row],*[t for row in e for t in row],*u,*v,file=out)
        count[n] += 1
    if not count[19] or not count[23]:
        raise ArithmeticError("missing row exclusions")


if __name__=='__main__':
    if len(sys.argv)!=3:
        sys.exit('usage: rows.py VERIFIED_GRAMS OUTPUT')
    with open(sys.argv[2],'w',encoding='ascii') as stream:
        prove(sys.argv[1],stream)
