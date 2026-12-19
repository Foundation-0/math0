"""Exact checks from binomial coefficients and independent integer interval products."""
import hashlib
from math import comb, factorial, gcd, isqrt, prod

def verify(ok):
    if not ok:
        raise ArithmeticError('invalid record')

def sieve(top):
    live = bytearray([1])*(top+1)
    live[:2] = bytes(2)
    for i in range(2,isqrt(top)+1):
        if live[i]:
            for j in range(i*i,top+1,i):
                live[j] = 0
    return [i for i in range(top+1) if live[i]]

def numerator(h):
    return factorial(h)*comb(2*h,h)//(1<<h) - (1<<h)

def verify_center(h, p, cuts, residue):
    verify(h>=6 and h%12==6 and p%4==3 and p>=2*h+7)
    verify(all(p%k for k in range(2,isqrt(p)+1)))
    verify(numerator(h)%p==0 and residue in (1,-1))
    m=p//2
    middle=[m-h,m,m+h]
    expected=([1]+middle+[p-2]) if residue==1 else (middle+[p-1])
    verify(cuts==expected and all(0<x<p for x in cuts))
    verify(factorial(cuts[0])%p==residue%p)
    for a,b in zip(cuts,cuts[1:]):
        verify(b-a>=2 and prod(range(a+1,b+1))%p==1)

def coefficient(p,d,i,s):
    # In the expansion only exponent p-1 can survive summation.
    m=(p-1)//d
    k=(i*s%d)*m
    return (-1)**k*comb((d-s)*m,k)%p

def verify_coeff(p,d,i,s,c):
    verify(1<=i<d and 1<=s<d and gcd(s,d)==1 and (p-1)%d==0)
    verify(coefficient(p,d,i,s)==c)
    verify((c==0)==(i*s%d+s>d))
    if s==1:
        m=(p-1)//d
        verify(c==comb((i+1)*m,m)%p)

def reject(fn, args):
    try:
        fn(*args)
    except ArithmeticError:
        return 1
    raise RuntimeError('missed mutation')

def common():
    distances = [1014,1718,2564,2584]
    p = gcd(*(numerator(h) for h in distances))
    verify(p==5171 and all(p%i for i in range(2,72)))
    v = p//2
    grid = sorted({v+s*h for h in distances for s in [-1,1]} | {v})
    verify(grid[0]==1 and grid[-1]==p-2 and len(grid)==9)
    verify(all(prod(range(i+1,j+1))%p==1 for i,j in zip(grid,grid[1:])))
    print("common_gcd="+str(p)+" cuts="+",".join(map(str,grid)))

def main():
    common()
    primes=sieve(100000)
    signature = hashlib.sha256()
    total=fields=checks=bad=0
    for h in range(6,91,12):
        A=numerator(h)
        verify(A>0 and A%4==3 and gcd(A,factorial(2*h))==1)
        for p in primes:
            if p%4!=3 or A%p:
                continue
            m=p//2
            sign=1 if factorial(m)%p==1 else -1
            cuts=[m-h,m,m+h]
            cuts=([1]+cuts+[p-2]) if sign==1 else (cuts+[p-1])
            verify_center(h,p,cuts,sign)
            signature.update(f"{h},{p},{sign}\n".encode())
            total+=1
            for args in [(h+2,p,cuts,sign),(h,p,cuts,-sign),(h,p,cuts[:-1],sign),
                         (h,p,[0]+cuts,sign),(h,p*p,cuts,sign),(h,p,list(reversed(cuts)),sign)]:
                bad+=reject(verify_center,args)
    for p in primes:
        if not 5<=p<=251:
            continue
        for d in range(3,17):
            if (p-1)%d:
                continue
            m=(p-1)//d
            fields+=1
            D=[1,1]
            for i in range(1,d):
                D.append(D[-1]*coefficient(p,d,i,1)%p)
                for s in range(1,d):
                    if gcd(s,d)==1:
                        c=coefficient(p,d,i,s)
                        verify_coeff(p,d,i,s,c)
                        signature.update(f"{p},{d},{i},{s},{c}\n".encode())
                        if checks<8:
                            bad+=reject(verify_coeff,(p,d,i,s,(c+1)%p))
                        checks+=1
            for j in range(d+1):
                verify((factorial(j*m)**d*(-D[d])**j-D[j]**d)%p==0)
                for s in range(1,d):
                    if gcd(s,d)!=1:
                        continue
                    a=sum(coefficient(p,d,i,s)==0 for i in range(1,j))
                    b=sum(coefficient(p,d,i,s)==0 for i in range(1,d))
                    verify(d*a-j*b==(j-j*s%d if 0<j<d else 0))
    verify(bad==32)
    print("sha256="+signature.hexdigest())
    print(f'central={total}\nsplit={fields}\nchecks={checks}\nnegative_controls={bad}/{bad}')

if __name__=='__main__':
    main()
