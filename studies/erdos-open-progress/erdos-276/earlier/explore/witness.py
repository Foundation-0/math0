import json, math, sys, time
D=json.load(open('../verify/seed276.json')); q=int(D['q'])
P=[c['prime'] for c in D['cover']]; M=math.prod(P)
x=[1+q*q,2*q+q*q]
for n in range(2,6000): x.append(x[-1]+x[-2])
bad=[n for n in range(0,5040,2) if math.gcd(x[n],M)==1]
print('even uncovered in [0,5040):',len(bad))
B=int(sys.argv[1]); Z=int(sys.argv[2])
s=bytearray([1])*(B+1); s[0]=s[1]=0
for i in range(2,math.isqrt(B)+1):
    if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
small=[i for i in range(2,10**5) if s[i]]
primes=[i for i in range(B+1) if s[i]]
F=[0,1]
for k in range(Z+2): F.append(F[-1]+F[-2])
t0=time.time(); found=[]
for n in range(1,4000,2):
    v=x[n]
    if any(v%p==0 for p in small): continue
    if any(v%p==0 for p in primes): continue
    if all(math.gcd(v,F[k])==1 for k in range(1,Z+1)):
        found.append(n); print('witness',n,len(str(v)),time.time()-t0,flush=True)
        if len(found)>=3: break
