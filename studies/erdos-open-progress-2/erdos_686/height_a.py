"""Independent integer search A. Scaled Gauss reduction in dyadic boxes."""
from hashlib import sha256

BITS = 1024
D = 1 << (2*BITS+128)

def demand(ok, info):
    if not ok:
        raise ArithmeticError(info)

def root(k):
    # Lift a strict upper bound from successively shorter dyadic scales.
    def lift(bits):
        if bits <= 10:
            a, b = 1 << bits, 1 << (bits+1)
            while b-a>1:
                w=(a+b)//2
                if w**k <= 4 << (bits*k):
                    a=w
                else:
                    b=w
            return a
        half=(bits+1)//2
        a=(lift(half)+1) << (bits-half)
        M=4 << (bits*k)
        while True:
            b=((k-1)*a + M//(a**(k-1)))//k
            if b>=a:
                return a
            a=b
    L=lift(D.bit_length()-1)
    demand(L**k <= 4*D**k < (L+1)**k, 'root isolation')
    return L

def paired(t,k):
    # Doubled centered product: opposite terms paired before multiplication.
    x=2*t+k+1
    acc=x if k%2 else 1
    for h in range(k-1,0,-2):
        acc *= x*x-h*h
    return acc

def witness(N,k,m,n):
    return (all(type(i) is int for i in (N,k,m,n)) and N>=2 and k>=2 and
            n>=0 and m>=n+k and paired(m,k)==N*paired(n,k))

def controls():
    bad=[(4,3,1,0),(4,12,4,3),(4,6,2,-8),(4,1,3,0),(4,0,4,1),
         (1,2,8,8),(9,3,11,25),(16,3,4,13),(4,3,2,-1),(9,3,25,True)]
    for N,k,m,n in [(9,3,25,11),(16,3,13,4),(36,2,7,0),(2378**2,4,1679,32)]:
        demand(witness(N,k,m,n),'lost good control')
        for step in (-1,1):
            bad.extend([(N+step,k,m,n),(N,k+step,m,n),(N,k,m+step,n),(N,k,m,n+step)])
    for case in bad:
        demand(not witness(*case),case)
    return len(bad)

def reduce_basis(a,b,c,d,shift):
    while True:
        A=(a*a << shift)+b*b
        B=(c*c << shift)+d*d
        if B<A:
            a,b,c,d=c,d,-a,-b
            A=B
        dot=(a*c << shift)+b*d
        if 2*abs(dot)<=A:
            break
        t=(2*dot+A)//(2*A)
        c-=t*a
        d-=t*b
    if a<0:
        return -a,-b,-c,-d
    return a,b,c,d

def search(k):
    L=root(k)
    # C=(k^2-1)(alpha-1/alpha)/6.  J=floor(D*C(L/D)).
    J=(k*k-1)*(L*L-D*D)//(6*L)
    low=J-1-(1<<(2*BITS))
    demand(low>0,'lower bound')
    a,b,c,d=1,L-D,0,D
    total=near=hits=0
    for i in range((k*k+1).bit_length()-1,BITS+1):
        H=1<<i
        start=max(k*k+1,H)
        end=min(2*H-1,1<<BITS)
        high=J+k*k+2+((2*k**3*D)>>(2*i))
        bot=low>>(i+1)
        top=high>>i
        shift=2*(D.bit_length()-1+k.bit_length()-2*i)
        a,b,c,d=reduce_basis(a,b,c,d,shift)
        demand(a>0 and a*d-b*c==D,'det')
        # For lattice point (y,z)=u(a,b)+v(c,d), vD=az-by.
        vl=(a*bot-b*(end if b>=0 else start)+D-1)//D
        vh=(a*top-b*(start if b>=0 else end))//D
        for v in range(vl,vh+1):
            vc,vd=v*c,v*d
            ul=(start-vc+a-1)//a
            uh=(end-vc)//a
            if b>0:
                ul=max(ul,(bot-vd+b-1)//b)
                uh=min(uh,(top-vd)//b)
            elif b<0:
                ul=max(ul,(top-vd+b+1)//b)
                uh=min(uh,(bot-vd)//b)
            elif not bot<=vd<=top:
                continue
            for u in range(ul,uh+1):
                y=u*a+vc
                if (y-k)%2==0:
                    continue
                total+=1
                z=u*b+vd
                if low<=y*z<=high:
                    near+=1
                    x,r=divmod(L*y-z,D)
                    demand(r==0,'lattice')
                    if (x-y)%2==0 and x-y>=2*k:
                        hits+=1
                        m,n=(x-k-1)//2,(y-k-1)//2
                        print("full test",k,m,n)
                        demand(not witness(4,k,m,n),('solution',k,m,n))
    return total,near,hits

if __name__=='__main__':
    print('negative controls',controls())
    digest=sha256()
    for k in range(2,201):
        res=search(k)
        digest.update(str((k,*res)).encode())
        print(k,*res,flush=True)
    print('PASS A',digest.hexdigest())
