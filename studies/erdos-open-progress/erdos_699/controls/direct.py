"""Direct integer gcds in the first 197 rows."""
from math import gcd, comb
from hashlib import sha256

def factors(x):
    d=2
    out={}
    while d*d<=x:
        while x%d==0:
            out[d]=out.get(d,0)+1
            x//=d
        d+=1
    if x>1:
        out[x]=1
    return out

def count():
    digest=sha256()
    count=0
    strict=[]
    for n in range(4,201):
        B=[comb(n,t) for t in range(n//2+1)]
        ps=[p for p in range(2,n+1) if factors(p)=={p:1}]
        for j in range(2,len(B)):
            for i in range(1,j):
                h=gcd(B[i],B[j])
                m=sum(1<<p for p in ps if p>=i and h%p==0)
                if not m:
                    raise ArithmeticError((n,i,j))
                if m==1<<i:
                    strict.append((n,i,j))
                digest.update(m.to_bytes(26,'little'))
                count+=1
    print(count, digest.hexdigest(), strict)
    if factors(gcd(comb(28,5),comb(28,14)))!={2:3,3:3,5:1}:
        raise ArithmeticError('threshold control')
if __name__=='__main__':
    count()
