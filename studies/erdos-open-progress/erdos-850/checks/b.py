"""Check a preorder proof by eliminating congruences on the dual module."""
import sys
import math
import functools
from array import array

BASE=(64,27,5,7,11,13,17)
CAPS=BASE
LIMIT=1000002

def build(limit):
    arr=array('I',range(limit+1))
    for i in range(2,math.isqrt(limit)+1):
        if arr[i]==i:
            for j in range(i*i,limit+1,i):
                arr[j]=i
    return arr

fac=build(LIMIT)
@functools.lru_cache(maxsize=512)
def support(m):
    ans=set()
    while m>1:
        ans.add(fac[m])
        m//=fac[m]
    return sorted(ans,reverse=True)

@functools.lru_cache(maxsize=16384)
def character(r,order):
    power=(r-1)//order
    ell=fac[order]
    for candidate in range(r-1,0,-1):
        h=pow(candidate,power,r)
        if pow(h,order//ell,r)!=1:
            break
    roots={pow(h,k,r):k for k in range(order)}
    if len(roots)!=order: raise ArithmeticError('bad character')
    return power,roots

def logrow(r,order,primes):
    power,roots=character(r,order)
    return [roots[pow(p,power,r)] for p in primes]

def echelon(eq,n,cap):
    # Howell elimination. The last entry of each row is its right hand side.
    triangular=[]
    for j in range(n):
        if not eq:break
        d,k=min((math.gcd(line[j],cap),k) for k,line in enumerate(eq))
        if d==cap:continue
        lead=eq.pop(k)
        mult=pow(lead[j]//d,-1,cap)
        lead=[(u*mult)%cap for u in lead]
        triangular.append((j,d,lead))
        if d>1: eq.append([(u*(cap//d))%cap for u in lead])
        for k,line in enumerate(eq):
            if line[j]:
                m=line[j]//d
                eq[k]=[(u-m*v)%cap for u,v in zip(line,lead)]
    if any(line[-1] for line in eq):raise ValueError('impossible branch')
    return triangular

def fixed(lin,tri,cap):
    """Return the certified value of the form or None if undetermined."""
    rhs=0
    for j,d,lead in tri:
        t,rem=divmod(lin[j],d)
        if rem:return None
        if t:
            lin=[(u-t*v)%cap for u,v in zip(lin,lead)]
            rhs+=t*lead[-1]
    return None if any(lin) else rhs%cap

def system(n,history,cap):
    primes=support(n)
    eq=[]
    for r,gap in history:
        order=math.gcd(cap,r-1)
        if order==1 or n%r==0: continue
        values=logrow(r,order,primes)
        if gap:
            a=(n+gap)*pow(n,-1,r)%r
            values.extend(logrow(r,order,[a]))
        else:values.append(0)
        eq.append([v*(cap//order) for v in values])
    return echelon(eq,len(primes),cap)

def square(n,history):
    tri=system(n,history,64)
    rank=len(support(n))
    if len(tri)<rank:return False
    for pos in range(rank):
        v=[0]*rank
        v[pos]=32
        if fixed(v,tri,64)!=0:return False
    return True

def filter_gaps(n,r,history,gaps):
    for cap in CAPS:
        order=math.gcd(r-1,cap)
        if order==1:continue
        tri=system(n,history,cap)
        coeff=logrow(r,order,support(n))
        while order>1:
            rhs=fixed([x*(cap//order)%cap for x in coeff],tri,cap)
            if rhs is not None:
                e,roots=character(r,math.gcd(r-1,cap))
                inv=pow(n,-1,r)
                gaps=[z for z in gaps if roots[pow((n+z)*inv,e,r)]%order==rhs//(cap//order)]
                break
            order//=fac[order]
        if not gaps:break
    return gaps

def validate(x,record):
    global CAPS
    if not 1<=x<=LIMIT-2 or not record:raise ValueError('range or record')
    if any(type(t) is not int or t>100000 for t in record):raise ValueError('modulus')
    if record[0]>0:
        CAPS=BASE+tuple(sorted({p for q in record if q>1 for p in support(q-1) if p>17}))
    else:CAPS=BASE
    starts=range(x,x+3)
    if any(len(support(n))<=1 for n in starts):
        if record!=[-1]:raise ValueError('prime power')
        return 0
    known=[(r,0) for r in sorted({p for n in starts for p in support(n)})]
    work=record[::-1]
    def visit(history):
        if not work:raise ValueError('missing child')
        r=work.pop()
        if r==0:
            if sum(square(n,history) for n in starts)<2:raise ValueError('square leaf')
            return
        if (r<3 or r>100000 or fac[r]!=r or math.prod(CAPS)%(r-1)
                or any(r==p for p,_ in history)):raise ValueError('illegal modulus')
        gaps=[j for j in range(r) if all((n+j)%r for n in starts)]
        for n in starts:
            gaps=filter_gaps(n,r,history,gaps)
        for z in gaps:
            visit(history+[(r,z)])
    visit(known)
    if work:raise ValueError('trailing token')
    return 1 if record==[0] else 2

def controls():
    bad=0
    def reject(x,proof):
        try: validate(x,proof)
        except ValueError:return 1
        raise RuntimeError(('accepted',x,proof))
    for n in [2,8,75,1215,4,5,6,16,81,11,13,17,23]:
        bad+=reject(n,[0] if n!=75 else [-1])
    for t in [[],[0],[-1],[5],[61],[61,5],[61,5,0,0],[61,5,5,0],
              [3],[2],[4],[8],[9],[25],[61,61],[7],[1],[-2],[100001]]:
        bad+=reject(56,t)
    for x,y in [(2,8),(75,1215),(6,48),(14,224),(30,960)]:
        if [support(x+j)==support(y+j) for j in range(3)]!=[True,True,False]:
            raise ArithmeticError('adjacent pair')
    for x,y in [(12,54),(96,54),(48,18),(160,10),(484,22)]:
        if (support(x)!=support(y) or support(x+2)!=support(y+2)
            or math.gcd(x+1,y+1)!=1):raise ArithmeticError('edge pair')
    if validate(56,[61,5,0])!=2:raise ArithmeticError('positive control')
    return bad

if __name__=='__main__':
    lo,hi=map(int,sys.argv[2:4])
    if not 1<=lo<=hi<=LIMIT-2: raise ValueError('domain')
    total=[0]*3
    bad=controls()
    with open(sys.argv[1]) as f:
        for x in range(lo,hi+1):
            try:
                code=validate(x,[int(v) for v in f.readline().split()])
            except Exception as e:
                raise ValueError(x) from e
            total[code]+=1
        if f.read():raise ValueError('long input')
    print('range',lo,hi,'small_support direct_square branched',*total,'rejected',bad)
