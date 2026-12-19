"""Row-independent lower bounds. Scaled logarithms from integer bit lengths."""
from itertools import accumulate

def groups():
    N=10**9
    scale=1024
    floorlog=lambda a:(a**scale).bit_length()-1
    L=floorlog(N)
    F=list(accumulate(map(floorlog,range(1,1001)),initial=0))
    primes=[p for p in range(2,1000) if all(p%d for d in range(2,p))]
    for i in range(7,1000):
        if i==8:
            continue
        k=2*i//3
        m=3*k-i+1
        a=k*(k+1)//2
        t=sum(p<i for p in primes)
        # (n)_i/n^i >= 1-i(i-1)/(2n) > 1-1/2000, so log2 >= -1/256.
        value=2*a*scale+3*sum(F[:k+1])-m*(F[i]+i+4)
        slope=m*i-3*a
        if value>=0:
            raise ArithmeticError('sign')
        frac=(1000*(slope*L+value))//(t*m*L)
        yield i,t,frac

if __name__=='__main__':
    rows=list(groups())
    for lo,hi,bound in [(7,9,600),(10,24,640),(25,49,750),(50,119,870),(120,999,1000)]:
        values=[v for i,_,v in rows if lo<=i<=hi]
        if min(values)<bound or len(values)!=hi-lo+1-int(lo<=8<=hi):
            raise ArithmeticError((lo,hi))
        print(lo,hi,len(values),min(values),bound)
