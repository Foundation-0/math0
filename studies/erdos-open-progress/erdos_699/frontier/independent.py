"""Prime proofs with Python integers. Lift j from the n condition first."""
import gzip
import math
import sys
from functools import lru_cache
from itertools import groupby

@lru_cache(maxsize=50000)
def isprime(p):
    if not 2 <= p < 3317044064679887385961981:
        return False
    for base in (2,3,5,7,11,13,17,19,23,29,31,37,41):
        if p%base == 0:
            return base == p
    if p < 43**2:
        return True
    k = (p-1) & (1-p)
    d = (p-1)//k
    for base in (41,37,31,29,23,19,17,13,11,7,5,3,2):
        r = pow(base,d,p)
        if r == 1:
            continue
        for _ in range(k.bit_length()-1):
            if r == p-1:
                break
            r = r*r%p
        else:
            return False
    return True

def solve(n, u, line):
    num, *tail = line.split()
    factors=list(map(int,tail))
    if num != b'%d:'%(n-1) or math.prod(factors)!=n-1 or factors!=sorted(factors):
        raise ValueError('input mismatch')
    if not all(isprime(p) for p in factors):
        raise ValueError('composite')
    mod = u//3 if u%9 in (3,6) else u
    values=[0]
    for _,group in groupby(reversed(factors)):
        z=math.prod(group)
        if z==3:
            continue
        b=pow(mod,-1,z)
        prev=values
        values=[]
        for a in prev:
            for rem in (0,1):
                y=a+mod*((rem-a)*b%z)
                if y<=n//2:
                    values.append(y)
        if not values:
            return 0
        mod*=z
    count=0
    for x in values:
        for j in range(x,n//2+1,mod):
            if j<4:
                continue
            count+=1
            if math.comb(j,3) % (math.comb(n,3)//(n//u)) == 0:
                raise ArithmeticError(('initial residue candidate',n,j))
    return count

def main():
    total = possible = 0
    with gzip.open(sys.argv[1],'rb') as stream:
        power=4
        while power<=10**24:
            count=survived=0
            for u in range(1,1+math.isqrt(math.isqrt(10**24)),2):
                n=power*u
                if n>10**24 and power>2**60:
                    break
                if n<=3*u**4:
                    break
                survived+=solve(n,u,stream.readline())
                count+=1
            else:
                raise RuntimeError('odd part beyond loop limit')
            print(power.bit_length()-1,count,survived,flush=True)
            possible+=survived
            total+=count
            power*=2
        if stream.read(1):
            raise ValueError('trailing input')
    print('TOTAL',total,possible,'survivors=0')

if __name__=='__main__':
    main()
