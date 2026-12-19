import sys
def lam(N,k,S):
    # largest A with A^k <= N*2^(Sk) ; then A_lo=A (strict if not exact), A_hi=A+1
    lo,hi=0,1
    while hi**k<=N<<(S*k): hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k<=N<<(S*k): lo=mid
        else: hi=mid
    return lo,lo+1
def isprime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x in(1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
if __name__=="__main__":
    N,k,S=map(int,sys.argv[1:4]); a,b=lam(N,k,S); print(a,b)
