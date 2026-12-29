"""Finite search for the small building block over 12 binary variables."""
from itertools import combinations


def mul(a,b):
    value = 0
    while b:
        if b&1:
            value ^= a
        b >>= 1
        a <<= 1
        if a&16:
            a ^= 19
    return value


def tr(x):
    return x>>3


def search():
    monomials = [sum(1<<i for i in body)
                 for j in [1,2,3] for body in combinations(range(12),j)]
    sig = [sum((x&m==m)<<k for k,m in enumerate(monomials)) for x in range(4096)]
    target = sum(tr(mul(mul(1<<i,1<<j),1<<k)) << monomials.index((1<<i)+(16<<j)+(256<<k))
                 for i in range(4) for j in range(4) for k in range(4))
    dual = [sum(tr(mul(a,1<<i))<<i for i in range(4)) for a in range(16)]
    def qm(a,b):
        # u^3 = 2
        z = 0
        for i in range(3):
            for j in range(3):
                c = mul((a>>(4*i))&15,(b>>(4*j))&15)
                z ^= (mul(2,c) if i+j>=3 else c) << (4*((i+j)%3))
        return z
    def qp(a,n):
        v = 1
        for _ in range(n):
            v = qm(v,a)
        return v
    def column(a):
        return dual[a&15] | dual[(a>>4)&15]<<4 | dual[a>>8]<<8
    for r in [13]:
        z = next((qp(a,4095//r) for a in range(16,65)
                  if all(qp(a,4095//p)!=1 for p in (3,5,7,13))),None)
        if z is None:
            continue
        seen,sols = set(), {}
        for a in range(1,4096):
            if a in seen:
                continue
            orbit,s = [],0
            while a not in seen:
                seen.add(a)
                orbit.append(column(a))
                s ^= sig[orbit[-1]]
                a = qm(z,a)
            if s:
                sols[s] = orbit
        print(r,z,len(sols),flush=True)
        sums = {0:[]}
        for k in range(1,1+20//r):
            for part in combinations(sols,k):
                s,chosen = 0,[]
                for v in part:
                    s ^= v
                    chosen +=sols[v]
                sums.setdefault(s,chosen)
        for s in [0]+list(sols):
            for u,c in sums.items():
                if target^s^u in sums:
                    ans = sorted(set(sols.get(s,[])) ^ set(c) ^ set(sums[target^s^u]))
                    print('found',len(ans),ans,flush=True)
                    return ans


if __name__=='__main__':
    search()
