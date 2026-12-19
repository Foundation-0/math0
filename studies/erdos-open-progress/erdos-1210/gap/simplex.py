"""Certificate discovery with exact rational simplex. Run under timeout -k 5 120 python3 -IB simplex.py."""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path

def relax(n, mode='', branch=0):
    primes = []
    for p in range(2,n):
        if all(p % q for q in primes):
            primes.append(p)
    if mode=='in':
        primes=[p for p in primes if branch % p]
    nums=[a for a in reversed(range(2,n))
          if not (mode=='out' and a==branch) and (mode!='in' or gcd(a,branch)==1)]
    supports={a:[p for p in primes if a%p==0] for a in nums}
    # Initialize the basis with largest surviving prime powers.
    single={p:next(a for a in nums if supports[a]==[p]) for p in primes}
    basis=single.copy()
    weight={a:Q(1,n-a) for a in nums}
    price={p:weight[a] for p,a in single.items()}
    rc={a:weight[a]-sum(price[p] for p in supports[a]) for a in nums}
    # Multi-support columns dominated by prime powers are redundant.
    active=[a for a in nums if rc[a]>0]+list(single.values())
    costs={a:rc[a] for a in active}
    rows={p:{a:Q(int(p in supports[a])) for a in active} for p in primes}
    rhs={p:Q(1) for p in primes}
    while any(c>0 for c in costs.values()):
        ent=next(a for a,c in costs.items() if c>0)
        _,_,leave=min((rhs[p]/row[ent],-basis[p],p) for p,row in rows.items() if row[ent]>0)
        basis[leave]=ent
        scale=rows[leave][ent]
        rows[leave]={a:x/scale for a,x in rows[leave].items()}
        rhs[leave]/=scale
        for p,row in rows.items():
            if p==leave or not row[ent]:
                continue
            factor=row[ent]
            rows[p]={a:x-factor*rows[leave][a] for a,x in row.items()}
            rhs[p]-=factor*rhs[leave]
        costs={a:c-costs[ent]*rows[leave][a] for a,c in costs.items()}
    dual={p:price[p]-costs[single[p]] for p in primes}
    primal={basis[p]:rhs[p] for p in primes if rhs[p]}
    if mode=='in':
        primal[branch]=Q(1)
    primal[1]=Q(1)
    tot=sum(q/(n-a) for a,q in primal.items())
    if any(x<0 for x in dual.values()) or not all(sum(dual[p] for p in supports[a])>=weight[a] for a in nums):
        raise ValueError('dual')
    if any(x<0 for x in primal.values()) or not all(sum(q for a,q in primal.items() if a%p==0)<=1 for p in primes):
        raise ValueError('primal')
    if sum(dual.values())+Q(1,n-1)+(Q(1,n-branch) if mode=='in' else 0)!=tot:
        raise ValueError('objective')
    return tot,primal,dual

if __name__=="__main__":
    n,b=1328,1326
    r,e,i=relax(n),relax(n,"out",b),relax(n,"in",b)
    def line(key,w):
        return key+' '+' '.join(f'{a}={q.numerator}/{q.denominator}' for a,q in sorted(w.items()))
    data=[f'N {n}',f'BRANCH {b}']
    for name,(value,primal,dual) in zip(('FREE','OUT','IN'),(r,e,i)):
        data.extend([f'{name} {value}',line('X',primal),line('Y',dual)])
    print(*data,sep='\n')
    print('gap', r[0]-max(e[0],i[0]))
    Path('gap.txt').write_text('\n'.join(data)+'\n')
