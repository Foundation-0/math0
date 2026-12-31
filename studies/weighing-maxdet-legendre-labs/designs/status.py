"""BH literature screen, n=1..36. Codes and sources are in NOTES.md."""
import csv
from pathlib import Path
from math import isqrt

base=Path(__file__).resolve().parent
with (base/'aalto.csv').open() as f:
    A={int(r['n']):r for r in csv.DictReader(f)}
qs=(3,4,5,6,7,8,9,10,12)

def obstruction(n,q):
    if n<=1:
        return ''
    for p in (2,3,5,7):
        t=q
        while t%p==0:
            t//=p
        if t==1 and n%p:
            return 'P'
    if n%2:
        for p in range(2,n+1):
            if q%p==0 or n%p or any(p%d==0 for d in range(2,isqrt(p)+1)):
                continue
            v,t=0,n
            while t%p==0:
                t//=p
                v+=1
            if v%2 and any(pow(p,j,q)==q-1 for j in range(1,q+1)):
                return 'D'
    return ''

def code(n,q):
    if n==1: return 'E'
    test=obstruction(n,q)
    if n<=21:
        a=A[n][str(q)]
        if test:
            if a not in ('','0'): raise ValueError((n,q,a,test))
            return test
        if not a: raise ValueError((n,q))
        return {'0':'X','U':'U'}.get(a,'E')
    if test:return test
    if q in (4,8):return 'E'  # quaternary table
    if q in (6,12) and (n%2==0 or n in (25,27,31)):return 'E'
    if q in (3,9) and n in (24,27,30,36):return 'E'
    if q==5 and n==30:return 'U'
    if q==5 and n==25:return 'E'
    if q==7 and n==28:return 'E'
    if q==10 and (n%4==0 or n in (25,34)):return 'E'
    return '?'

def table():
    return [['n',*qs]]+[[n,*(code(n,q) for q in qs)] for n in range(1,37)]

if __name__=='__main__':
    with (base/'bh_status.csv').open('w',newline='') as f:
        csv.writer(f,lineterminator='\n').writerows(table())
