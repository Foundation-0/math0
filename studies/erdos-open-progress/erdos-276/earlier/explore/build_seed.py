# Build a square-seed (Ismailescu–Son type) sequence from the SA cover: G0=1, G1=q,
# x0=1+q^2, x1=2q+q^2, even terms x_{2j}=G_j^2+G_{j+1}^2 covered by primes.
import json, math
rows=[l.split() for l in open('sa_out_4.txt').read().split('\n')[1:] if l.strip()]
SHIFT=2
cov=[(int(p),int(w),(int(c)+SHIFT)%int(w)) for p,w,c in rows]
def fib(n):
    a,b=0,1
    for _ in range(n): a,b=b,a+b
    return a
def sqrtm1(r):
    for a in range(2,r):
        if pow(a,(r-1)//2,r)==r-1: return pow(a,(r-1)//4,r)
res=[]
for r,w,c in cov:
    Fm,F0,F1=fib(c-1) if c>0 else 1,fib(c),fib(c+1)   # F_{-1}=1
    if r in (2,5):
        sol=[q for q in range(r) if ((Fm+q*F0)**2+(F0+q*F1)**2)%r==0]
        q=sol[0]
    else:
        i=sqrtm1(r)
        den=(F1-i*F0)%r; num=(i*Fm-F0)%r
        q=num*pow(den,-1,r)%r
        if ((Fm+q*F0)**2+(F0+q*F1)**2)%r: raise SystemExit('bad')
    res.append((r,q))
M=math.prod(r for r,_ in res)
q=0
for r,qr in res:
    Mr=M//r; q=(q+qr*Mr*pow(Mr,-1,r))%M
x0=1+q*q; x1=2*q+q*q
print('q digits',len(str(q)),'q mod 5',q%5,'gcd',math.gcd(x0,x1))
json.dump({"description":"Square-seed Lucas sequence x0=1+q^2, x1=q^2+2q (G0=1,G1=q). Even-index terms covered by primes P with classes j==c (mod w), w=rank or rank/2; odd-index terms factor as G_{n+1}(G_n+G_{n+2}).",
 "q":str(q),"period_N":5040,"cover":[{"prime":r,"w":w,"class_j":c} for r,w,c in cov]},open('../verify/seed276.json','w'),indent=1)
