"""Recompute the December Table 3 snapshot from the two generator inventories."""
from pathlib import Path
from math import isqrt

def pp(x):
    if x<2: return False
    p=next((k for k in range(2,isqrt(x)+1) if not x%k),x)
    while not x%p: x//=p
    return x==1

def base(n):
    if n%4==0 and n<=160:
        return set(range(1,n+1))
    if n==2: return {1,2}
    if n%4==2 and pp(n-1): return {1,n-1}
    return {1}

def frontier():
    src=Path(__file__).with_name('published_gs.txt').read_text().splitlines()
    found={n:set(l) for n,*l in (list(map(int,t.split())) for t in src)}
    result={}
    for n in range(164,201,4):
        covered={0,n-1}
        if n==192: covered.update(range(n+1))
        if n%8==4: covered.update(range(n//4,n+1,n//4))
        for i in range(1,n//2+1):
            covered.update(base(i)&base(n-i))
            if i>=2 and not n%i:
                covered.update(a*b for a in base(i) for b in base(n//i))
        result[n]=set(range(n+1))-covered-found.get(n,set())
    return result

if __name__=='__main__':
    for n,ws in frontier().items(): print(n,*sorted(ws))
