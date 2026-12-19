import sys, json, math
from collections import Counter
N=int(sys.argv[1]); LIM=int(sys.argv[2])
def primes(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,math.isqrt(n)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
def divisors(n): return [d for d in range(1,n+1) if n%d==0]
DV=divisors(N)
def fibpair(n,m):
    if n==0: return (0,1%m)
    a,b=fibpair(n>>1,m)
    c=(a*((2*b-a)%m))%m; d=(a*a+b*b)%m
    return (d,(c+d)%m) if n&1 else (c,d)
res={}
for p in primes(LIM):
    if p%4==3: continue
    if fibpair(N,p)[0]==0:
        res[p]=next(d for d in DV if fibpair(d,p)[0]==0)
w={p:(z if z%2 else z//2) for p,z in res.items()}
print(len(res)); print(sorted(Counter(w.values()).items()))
json.dump({str(p):z for p,z in res.items()},open(f'ranks_{N}.json','w'))
