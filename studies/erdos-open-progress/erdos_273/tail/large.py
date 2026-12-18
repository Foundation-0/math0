"""Upper bounds for continuation above 251. Run with python3 -I -B."""
from fractions import Fraction as F
from math import isqrt
S=10**25
R=1<<20
LOW=256
def up(x,y):
    return -(-x//y)
def sieve(limit):
    arr=bytearray([1])*(limit+1)
    for i in range(2,isqrt(limit)+1):
        if arr[i]:
            arr[i*i::i]=bytes(1+limit//i-i)
    return [p for p in range(LOW+1,limit+1) if arr[p]]

P=sieve(R)
# c=5/4. Upper propagation of the tilted product and its first 40 coefficients.
moment=S
pmf=[S]+[0]*39
for p in P:
    x,y=5*(7*p*p-2*p+1),4*(p-1)**3
    moment+=up(moment*x,y)
    denom=(x+y)*4*p*p
    a=y*(4*p-5)*p
    b=y*40*(p-1)
    pmf=[(a*v+b*(pmf[j-1] if j else 0))//denom for j,v in enumerate(pmf)]
tilt=min(S,S-sum(pmf)+up(max(pmf)*49,27))
tail=F(125,27)*F(moment,S)*F(tilt,S)*F(1,10*R**2)*F(5,2)*F(8,3)
print('block size',len(P),'product / S',moment,'tilt / S',tilt,'S',S,flush=True)
print('r > 2^20 cubic coefficient',tail,flush=True)
grid=list(range(1,16))+[j<<k for k in range(15) for j in range(16,32)]+[1<<19]
L=grid[-1]
index={y:i for i,y in enumerate(grid)}
def pos(y):
    if y>=L:return -1,0,1
    step=1<<max(0,y.bit_length()-5)
    return index[y-y%step],y%step,step
def calc():
    arr=[0]*len(grid)
    coeff=0
    lookup=[[pos(y*d) for y in grid] for d in range(2,9)]
    for p in reversed(P):
        K=3 if p>=10000 else 5 if p>=2000 else 7
        pk=p**K
        rest=up(coeff*((K+1)*p-K),pk*(p-1))
        coeff_next=coeff+up(5*(S+coeff),4*(p-1))
        new=[]
        for i,y in enumerate(grid):
            if y>=L:
                new.append(y*coeff_next)
                continue
            value=arr[i]*(4*p-5)
            for d in range(2,K+1):
                j,u,v=lookup[d-2][i]
                z=coeff*y*d if j<0 else arr[j]+up((arr[j+1]-arr[j])*u,v)
                value+=up(5*(p-1)*z,p**(d-1))
            new.append(up(value,4*p)+up(5*y*rest,4)+up(S*max(0,5*y-p+1),4*(p-1)))
        arr=new
        coeff=coeff_next
    with open('large.dat','w') as out:
        print(S,L,coeff,up(tail.numerator*S,tail.denominator),file=out)
        for y,z in zip(grid,arr):
            print(y,z,file=out)
    for y,z in zip(grid,arr):
        if y & (y-1)==0:
            print('Y',y,'middle / S',z,'infinite / S',up(S*tail.numerator*y**3,tail.denominator))
if __name__=='__main__':
    calc()
