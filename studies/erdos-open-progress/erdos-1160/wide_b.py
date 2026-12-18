"""Independent wide check. Forward extensions, triangular sums and integer intervals."""
from math import comb,isqrt
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

BITS=10
STOP=262144
least_factor=list(range(STOP))
for first in range(2,512):
    if least_factor[first]==first:
        for multiple in range(first*first,STOP,first):
            if least_factor[multiple]==multiple:
                least_factor[multiple]=first

def least_bit(x):
    return (x&-x).bit_length()-1

def rounded(x):
    n=x.bit_length()-1
    return n + (x>1<<n)

def odd_info(n):
    odd=1
    types=0
    order=1
    atoms=0
    while n>1:
        p=least_factor[n]
        e=0
        while n%p==0:
            n//=p
            e+=1
        order*=comb(atoms+e,e)
        atoms+=e
        types+=1
        odd*=p**(e*(e//2)*((e+1)//2)//2)
    return odd,types,order

def small_odds():
    high=1
    for c in (5,6,7,8):
        best=1
        for q in range(2**c-1,2**(c-1),-2):
            rem=q
            val,_,words=odd_info(q)
            val*=words
            bits=0
            while rem>1:
                p=least_factor[rem]
                h=p
                while rem%p==0:
                    rem//=p
                    bits+=least_bit(h-1)
                    h*=p
                z=rem
                while z!=1:
                    val*=h//p
                    z//=least_factor[z]
            best=max(best,val)
            high=max(high,1<<bits)
        if (c in (5,6) and rounded(high)>c) or rounded(best**20)>c*c*c:
            raise ValueError('small odd cofactor')
        print('odd',c,best,high)

@lru_cache(None)
def gauss(p,n,k):
    if k==0 or n==k:
        return 1
    if n<k or k<0:
        return 0
    return gauss(p,n-1,k-1)+p**k*gauss(p,n-1,k)

@lru_cache(None)
def supply(k):
    rank=1
    group=1
    total=0
    while rank<=k:
        group*=2**(rank-1)*((1<<rank)-1)
        spaces=gauss(2,comb(rank+1,2),k-rank)
        total-=(-spaces)//group
        rank+=1
    return total

def refine(amax,bmax):
    # Push costs forward through the exponent lattice, allowing every layer.
    entry={(a,b):defaultdict(int) for a in range(amax+1) for b in range(bmax+1)}
    entry[0,0][0,0]=1
    for a,b in entry:
        for (i,j),value in entry[a,b].items():
            for index in (0,1):
                p=2+index
                r=(i,j)[index]
                depth=(a,b)[index]-r
                room=(amax-a,bmax-b)[index]
                price=comb(r+1,2)+min(r*depth,comb(depth,2) if p==2 else r*depth)
                dest=(3**b,2**a)[index]
                for length in range(1,room+1):
                    choices=1 if (index,length)==(0,1) else dest//length
                    for unchanged in range(1+(length if r else 0)):
                        jump=length-unchanged
                        mult=gauss(p,length,unchanged)*p**(unchanged*price)
                        u,v=(a,b+length) if index else (a+length,b)
                        key=(i,j+jump) if index else (i+jump,j)
                        entry[u,v][key]+=value*mult*choices
    return sum(entry[amax,bmax].values())

@lru_cache(None)
def width_list(c):
    def times(x):
        a=1
        while x**a<1<<c:
            a+=1
        return a-1
    return times(3),times(15)

@lru_cache(None)
def radical(a,c):
    u,r=width_list(c)
    r=min(r,a>>1)
    if r<1:
        return 0
    h=r*(1+rounded(c))
    return (1+u)*r.bit_length()+h-(-(h+1)**2//4)+2

def tower_price(a,d):
    w=a-d
    # Sum J(i) then subtract J(i)-di for i>=2d+2.
    tail=2*d+2
    charge=w*comb(d+1,2)+comb(w,3)
    if w>tail:
        charge-=comb(w,3)-comb(tail,3)-d*(comb(w,2)-comb(tail,2))
    return charge

table=[[tower_price(a,d) for d in range(a+1)] for a in range(256)]
all_ranks=[max(row) for row in table]

def first_band():
    moves=[]
    for n in range(2,STOP):
        if least_factor[n]==n:
            x=n
            e=1
            while x<STOP:
                moves.append((x,n,e))
                x*=n
                e+=1
    moves.sort()
    counts=[0]*STOP
    counts[1]=1
    for h in range(1,STOP):
        a=least_bit(h)
        q=h>>a
        cost,types,_=odd_info(q)
        if types>=2 and a>=2:
            counts[h]+=2**radical(a,max(5,rounded(q)))
        # All rank jumps are compulsory at the first occurrence of p.
        for power,p,e in moves:
            k=h*power
            if k>=STOP:
                break
            other=h
            while other%p==0:
                other//=p
            mods=1 if power==2 else other//e
            counts[k]+=counts[h]*mods*(1 if other==h else 1+e)
        counts[h]*=cost<<all_ranks[a]
    for k in (13,14,15,16,17,18):
        top=(-1,0)
        length=0
        for a in range(1,k-4):
            c=k-a
            for q in range((1<<c)-1,1<<(c-1),-2):
                n=q<<a
                length+=1
                cost=counts[n]
                if n in {6912,13122}:
                    cost=refine(a,8 if a==1 else 3)
                    print('refined',n,cost)
                top=max(top,(cost,-n))
        gain=0
        while (top[0]<<(gain+1))<=supply(k):
            gain+=1
        if gain<BITS:
            raise ArithmeticError(k)
        print('early',k,length,-top[1],gain,top[0])

def chief(a,c):
    u=width_list(c)[0]
    return (a+2)*(u+2)-4-((-c**3)//20)+rounded(comb(u+a,u))+radical(a,c)

def inventory(c,t):
    return rounded(t+1)+max(all_ranks[i]+chief(i,c) for i in range(t+1))

@lru_cache(None)
def floor_target(m):
    if m==19:
        return supply(19).bit_length()-1
    return max(h*(comb(m-h+1,2)-h)-(m-h)**2 for h in range(m))

def fixed_rank(c,a,d):
    last=min(a, c if c<7 else 2*c-1)
    peak=0
    for j in range(last,-1,-1):
        k=a-j
        gap=comb(j,2)
        if c==5 and j>=4:
            gap=4
        g=min(k,d+gap)
        price=(c+k+2)*g-g//2+j*d
        if j>0:
            T=min(d,j,3 if c==5 else j)
            step=max(0,k-1)
            if 2*T<=d+step:
                price+=T*(d+step-T)-step
            else:
                price+=max(u*(d-u)+(u-1)*step for u in range(1,T+1))
        peak=max(peak,price)
    return peak

def absolute_ok(a,d,left):
    # Scan all integer s that could fail after a first, coarser bound.
    w=a-d
    l=comb(d+1,2)
    upper=min(w,l)
    room=left+d*d-w*l-4-rounded((1+min(d,upper))*(upper+1))
    if room<0:
        return False
    for t in range(upper,0,-1):
        e=w-t
        j=comb(e,2)
        m=min(d,t)
        wanted=room+t*t
        if e*comb(t,2)+m*j<=wanted:
            continue
        r=0
        while comb(r+1,2)<t+2:
            r+=1
        discount=max(0,comb(d-2*(r-1),2)-t-2) if 2*r-2<=d else 0
        for s in range(m,0,-1):
            price=e*min(comb(t,2),2*s*t//3)+s*j
            if price<=wanted:
                break
            if price-discount*max(0,s-r)>wanted:
                return False
    return True

def partition():
    result=[0,0,0,0]
    bills={}
    for c in range(63,4,-1):
        if 2*inventory(c,2*c-1)>3*c**3:
            raise ArithmeticError(c)
        bills[c]=inventory(c,2*c-1 if c>=7 else c)
    for a in range(1,256):
        extra=BITS+rounded(a)
        for c in range(max(19-a,5),64):
            goal=floor_target(a+c)
            budget=goal-chief(a,c)
            if budget>=all_ranks[a]+BITS:
                result[0]+=1
                continue
            for d in range(1,a+1):
                if table[a][d]+extra<=budget:
                    result[1]+=1
                    continue
                aim=extra+fixed_rank(c,a,d)+bills[c]
                if aim+2+2*c*(a-d)+c*c<=c*comb(d+1,2):
                    result[2]+=1
                elif absolute_ok(a,d,goal-aim):
                    result[3]+=1
                else:
                    raise ArithmeticError((a,c,d))
    print('middle',*result)

def verify_geometry():
    # Scale x,y by D, B by D^2, the envelope terms by 3D^3.
    D=5<<18
    dz=D//256
    unit=27*D**3
    def run(x,dx,y,dy,level):
        if x+y>D:
            return (0,-1,unit)
        peak=min(D-x,y+dy)
        floor_rad=isqrt(2*peak*dz+9*dz**2//4-1)
        r=5*(floor_rad//5+1)+dz//2
        X=x+dx
        B=3*max(0,max(x+2*dz-2*r,0)**2-dz*(X+2*peak)-4*dz**2)
        m=min(X,peak)
        b=D-x-y
        def at(p):
            if m<=r or p<=B:
                return min(m,r)*p
            return r*p+(m-r)*(p-B)
        cost=min(at(3*b*b+4*b*y),3*b*peak**2+at(3*b*b))
        slack=4*D**3-27*X*X*(D-X)-9*cost
        if slack>0:
            return (1,level,slack)
        if level==32:
            raise ArithmeticError('geometry')
        nx,ny=(dx//2,dy) if level&1 else (dx,dy//2)
        first=run(x,nx,y,ny,level+1)
        second=run(X-nx,nx,y+dy-ny,ny,level+1)
        return first[0]+second[0],max(first[1],second[1]),min(first[2],second[2])
    pieces,depth,minimum=run(0,3*D//5,0,D,0)
    print('polar',pieces,depth,Fraction(minimum,unit))

class Polynomial(dict):
    # Sparse bivariate power basis. All arithmetic is in Z.
    def __add__(self,x):
        ans=Polynomial(self)
        terms=x if isinstance(x,dict) else {(0,0):x}
        for mon,val in terms.items():
            ans[mon]=ans.get(mon,0)+val
        return ans
    __radd__=__add__
    def __mul__(self,x):
        ans=Polynomial()
        terms=x if isinstance(x,dict) else {(0,0):x}
        for (a,b),c in self.items():
            for (h,i),k in terms.items():
                mon=a+h,b+i
                ans[mon]=ans.get(mon,0)+c*k
        return ans
    __rmul__=__mul__
    def __sub__(self,x):
        return self+(-1)*x

def cones():
    # Use denominators 10, 50, 5400 for slope, high, low respectively.
    for sweep,starts in enumerate((range(5,64),(64,))):
        rows=[]
        for base in starts:
            c=Polynomial({(0,0):base,(1,0):sweep})
            a=Polynomial({(0,0):256,(1,0):4*sweep,(0,1):1})
            m=a+c
            inventory50=75*c*c*c
            if base<=8:
                r=5 if base==5 else 2*base-1
                h=comb(r,2)
                overhead50=50*((r+h-1)*a+(c+2)*h)+30*(r+c+2)*a+inventory50
                high50=overhead50+30*a*a
                low5400=108*overhead50+2025*a*a
                slope10=(6*a+25)*c-10*(a+r+c+2)
            else:
                high50=inventory50+50*a*(c+2)
                # (101/100) a^2 is half-integral at scale 50. Double for this case.
                low5400=108*high50+(5454+225)*a*a
                slope10=(6*a+25)*c-2*a
            high=9*c*a*a-25*a*c-50*c*c-50*(3+BITS)-high50
            if base>8:
                high=2*high-101*a*a
            low=400*(m*m*(m-6)-a*a*a)-5400*(a+5+BITS)-low5400
            if any(min(expr.values())<0 or expr[0,0]<=0 for expr in (slope10,high,low)):
                raise ArithmeticError((base,slope10,high,low))
            rows.append((Fraction(slope10[0,0],10),
                         Fraction(high[0,0],50 if base<=8 else 100),
                         Fraction(low[0,0],5400)))
        print('cone',sweep,*map(min,zip(*rows)))

if __name__=='__main__':
    small_odds()
    first_band()
    partition()
    verify_geometry()
    cones()
