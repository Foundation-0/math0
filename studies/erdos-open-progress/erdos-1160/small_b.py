"""Independent depth-first verifier. Intervals for S3 and slope integration for the polar bound."""
import hashlib
from functools import lru_cache
from math import comb
from bisect import bisect_left

memo = lru_cache(None)
A = [comb(i+1,2) for i in range(301)]
B = [comb(i,2) for i in range(301)]
GL = [1]
for i in range(1,65):
    GL.append((GL[-1] << (i-1))*((1<<i)-1))

def logup(x):
    return x.bit_length()-int(x & (x-1)==0)

def planes2(n,k):
    if n<k:
        return 0
    z=1
    for i in range(k):
        z=(z*((1<<(n-i))-1))//((2<<i)-1)
    return z

@memo
def limit(k):
    return max(l*(A[k-l]-l)-(k-l)**2 for l in range(k) if A[k-l]>=l)+1

@memo
def children(r,w):
    if w==0 or r==1:
        return 1
    adjacent=children(r,w-1)
    adjacent=(adjacent << (A[r]+min(B[w-1],(w-1)*r)))-adjacent
    total=0
    for i in range(min(A[r],w),0,-1):
        s=min(i,r)
        term=planes2(A[r]-1,i-1)
        for j in range(w-i):
            term <<= A[r]+min(B[i],(2*i*s)//3)+j*s
        total+=term
    return min(2*r*total,adjacent)

width = {5:3,7:3,9:4,11:4,13:4,15:4}
degree = {5:4,7:6,11:10,13:12}
height = {5:2,7:1,11:1,13:2}

def actions(q,n):
    val=1
    remaining=0
    for r in range(1,n+1):
        tmp=(1<<r)-1
        while tmp%q==0:
            tmp//=q
            val*=q
        bill=val-1+(1<<min(n,height[q]*r))
        c=width[q]
        if (bill*GL[r]*planes2(n-r+c,c) << 8)>planes2(A[r]+r-n,c):
            remaining+=children(r,n-r)*bill
    return remaining

# source polynomial in 2^w for the types with given quotient, rank, Sylow rank
@memo
def summands(base,h,size):
    row=1
    total=1
    slots=base*h//size
    for i in range(h//size):
        row=row*(slots-i)//(i+1)
        total+=row
    return total

@memo
def poly(q,r,kind):
    simple=kind==3
    t=min(2,kind)
    step=degree.get(q,1)
    mod=4 if simple else degree.get(q,2)
    sums={}
    for fixed in range(r,-1,-1):
        moving=r-fixed
        if (moving==0 and not simple) or (0<moving<mod) or moving%step:
            continue
        slope=r if simple else t*max(fixed,moving//mod)
        def bits(x):
            return [0,min(B[x],x),B[x]+min(x,B[x])][t]
        value=summands(q,moving,mod) << (bits(fixed)+bits(moving))
        sums[slope]=sums.get(slope,0)+value
    return [(s+A[t],c << (A[t]*r)) for s,c in sums.items()]

def inventory(q):
    if q==9:
        return [(0,0,2),(1,1,3),(2,1,1),(2,2,1),(3,1,1),(3,2,2),(4,2,1)]
    if q==15:
        return [(0,0,1),(1,1,3),(2,1,2),(2,2,1),(2,3,1),(3,2,1),(3,3,1)]
    return [(i,1,1) for i in range(1,height[q]+1)]

@memo
def sources(q,depth,r):
    coefs={}
    for j,t,m in inventory(q):
        if j==depth:
            for i,b in poly(q,r,t):
                coefs[i]=coefs.get(i,0)+m*b
    if depth==0:
        coefs[0]=coefs.get(0,0)+((2**r+2**(4*r)) if q==9 else 2**(3*r))
    return coefs.items()

def strata(n,q):
    for j in sorted(set(x[0] for x in inventory(q))):
        for r in range(n-j,0,-1):
            w=n-r-j
            price=sum(y << (w*x) for x,y in sources(q,j,r))
            if price:
                yield r,w,j+width[q],price

def exact(n,q):
    f=n+width[q]
    budget=0
    for j in range(1,f+1):
        i,rem=divmod(planes2(A[j],f-j),GL[j])
        budget+=i+bool(rem)
    absolute=actions(q,n) if q in degree else 0
    for r,w,c,price in strata(n,q):
        boundary=256*price*planes2(w+c,c)*GL[r]
        for i in range(min(w,A[r]),int(w!=0)-1,-1):
            if planes2(A[r]-i,c)>=boundary:
                break
            effective=min(i,r)
            z=planes2(A[r],i)*price
            for j in range(w-i):
                z<<=A[r]+min(B[i],effective*2*i//3)+j*effective
            absolute+=z
    denom=256*budget
    numer=absolute*256+(height.get(q,4 if q==9 else 3)+1)*budget
    if numer*25>denom:
        raise ArithmeticError((n,q))
    h=hashlib.sha256(f"{numer:#x}{denom:#x}".encode()).hexdigest()
    print(q,n,(numer*1_000_000_000+denom-1)//denom,h)

def polar(r,w,i):
    cut=bisect_left(A,i+2)
    loss=max(0,B[max(0,r-2*(cut-1))]-i-2)
    stop=4*min(r,i)
    u=w-i
    slope=2*u*i+3*B[u]
    s=area=0
    for k,drop in sorted(((3*i-3,2*u*i),(4*cut,3*loss))):
        area+=max(0,slope)*(min(stop,k)-s)
        if k>=stop:
            s=stop
            break
        slope-=drop
        s=k
    area+=(stop-s)*max(0,slope)
    return w*A[r]+2-i*i+area//12

@memo
def bulk(r,w):
    if w==0:
        return 0
    split=min(w,2*r+2)
    by_tower=w*A[r]+comb(split,3)+r*(B[w]-B[split])
    if by_tower<=w*A[r]:
        return by_tower
    return min(by_tower,logup(w*min(w,r))+max(polar(r,w,i) for i in range(min(w,A[r]),0,-1)))

def audit(data):
    worst=-10**7
    for r,w,v,bill in data:
        carbon=v*(A[r]-2*w)-v*v-2-r*r
        if carbon<bill+8:
            worst=max(worst,bulk(r,w)+bill+logup(r+w+1)+8-limit(r+w+v))
    if worst>0:
        raise ArithmeticError(worst)
    return worst

def coarse(n,v):
    for r in range(n,0,-1):
        w=n-r
        b=4*r+logup(4*(n+1))
        additive=[r*w+n,2*r*w+B[r]+3*n][v//2-2]
        yield r,w,v,b+additive

def symmetric(n):
    budget=limit(n+3)-logup(n+1)*3-6
    for w in range(n-1):
        r=n-w
        raw=n+(n*n//4)+int(n%2==1)+(r*11+4)//5
        marked=logup((1<<logup(r+1))**2)+n+w*(r-1)
        if not w:
            if raw>budget:
                raise ArithmeticError(n)
            continue
        for i in range(min(A[r],w),0,-1):
            k=w-i
            potential=3*A[r]-r*r-3*w-3*i-11
            if potential>=marked+6 or potential>raw+6:
                break
            s=min(i,r)
            cap=2+raw+k*A[r]+s*B[k]+k*min(B[i],s*2*i//3)
            if cap+i*(A[r]-i)<=budget:
                continue
            bound=min(raw+6-potential,r**2)
            if cap+i*logup(2*r+1)+bound*(i-1)<=budget:
                continue
            if polar(r,w,i)+marked-k*max(0,2*r-i-3)>budget:
                raise ArithmeticError((n,r,i))

def tails():
    for p,h in [(3,2),(5,4),(7,3),(11,10),(13,12)]:
        if (2**h-1)%p or not (2**h-1)%(p*p) or any((2**i-1)%p==0 for i in range(1,h)):
            raise ArithmeticError(p)
        if (p**p)**5>=(64**(p-1))**h:
            raise ArithmeticError(h)
    from fractions import Fraction as Q
    for a,b,c in [(Q(9,50),Q(4,5),16),(Q(5,72),Q(22,5),12+Q(64,27)),(Q(49,450),Q(56,15),12),
                  (Q(3,25),Q(113,20),28),(Q(3,50),Q(167,20),48),(Q(1,45),4,12),(Q(1,36),5,0)]:
        if 256*(256*a-b)<=c or a<=0 or c<0:
            raise ArithmeticError("slope")

def report(name,q,start,values):
    largest=max(values)
    print(name,q,len(values),largest,start+values.index(largest),flush=True)

if __name__=="__main__":
    tails()
    for prime in sorted(width):
        for k in range(13,36+width[prime]):
            exact(k-width[prime],prime)
        band=[]
        for a in range(36,140):
            if prime in degree and a<64 and actions(prime,a)>1<<(limit(a+width[prime])-8):
                raise ArithmeticError("odd actions")
            band.append(audit((r,w,c,logup(b)) for r,w,c,b in strata(a,prime)))
        report("middle",prime,36,band)
    for v in (4,6):
        report("coarse",v,136,[audit(coarse(k,v)) for k in range(136,260)])
    for n in reversed(range(63,259)):
        symmetric(n)
    print("S3",63,258,6)
