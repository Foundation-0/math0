"""Wide odd parts. Dynamic programming on divisors and supporting lines for rank costs."""
from math import comb, isqrt, prod, ceil
from functools import cache
from fractions import Fraction as R

GAIN = 10

def lg(n):
    return (n - 1).bit_length()

def triangle(n):
    return n * (n+1) // 2

def pair(n):
    return n * (n-1) // 2

def count_cap(c, p):
    h = 0
    while p**(h+1) < 1 << c:
        h += 1
    return h

@cache
def seed(a,c):
    s = min(a//2, count_cap(c,15))
    if s == 0:
        return 0
    outer = s * lg(2*c)
    return ((count_cap(c,3)+1)*lg(1+s) + outer + ((1+outer)**2+3)//4 + 2)

@cache
def tower(a,d):
    return sum(triangle(d)+min(d*i,pair(i)) for i in range(a-d))

@cache
def cap(a):
    return max(tower(a,d) for d in range(a+1))

@cache
def overhead(a,c):
    u = count_cap(c,3)
    return ((c**3+19)//20 + a*u + 2*(a+u) + lg(comb(a+u,a)) + seed(a,c))

def inv(c,jmax):
    return max(cap(j)+overhead(j,c) for j in range(jmax+1)) + lg(jmax+1)

@cache
def prec(m):
    if m==19:
        return endpoint(19).bit_length()-1
    return max((m-i)*(triangle(i)-(m-i))-i*i for i in range(1,m+1))

@cache
def marked(a,d):
    w = a-d
    maximum = min(w,triangle(d))
    labels = (maximum+1)*(min(d,maximum)+1)
    mx = 0
    for t in range(maximum+1):
        e = w - t
        m = min(d,t)
        u = pair(t)
        j = pair(e)
        if -t*t + e*u + m*j <= mx:
            continue
        r = (1+isqrt(9+8*t))//2
        k = r-1
        saving = max(0, pair(d)-t-k*(2*d-2*k-1)-2) if 2*k<=d else 0
        # Concave broken line without rounding kappa at each s.
        # Evaluate its endpoints and its two possible corners times 12.
        h = 12*m
        v = min(h,12*r)
        l = min(h,9*(t-1)) if t else 0
        top = max((min(12*u,2*y*t//3)*e + y*j - max(0,y-v)*saving)
                  for y in (h,v,l))
        mx = max(mx, top//12-t*t)
    return w*triangle(d) - d*d + 4 + lg(labels) + mx

def charge(a,c,d,jmax):
    best = 0
    for j in range(min(jmax,a)+1):
        k = a-j
        t = min((d+max(0,k-1)+1)//2, d, j, 3 if c==5 else j)
        g = min(k,d+min(pair(j),4 if c==5 else pair(j)))
        best = max(best, k*g+j*d+t*(d-t)+max(t-1,0)*max(k-1,0)+c*g+(3*g+1)//2)
    return best

def middle():
    whole = chief = rel = low = 0
    for c in range(5,64):
        jmax = c if c<=6 else 2*c-1
        N = inv(c,jmax)
        if 2*inv(c,2*c-1)>3*c**3:
            raise ValueError(c)
        for a in range(max(1,19-c),256):
            goal = prec(a+c)-GAIN
            head = overhead(a,c)
            if cap(a)+head<=goal:
                whole += 1
                continue
            reserve = lg(a)
            for d in range(a,0,-1):
                if tower(a,d)+head+reserve<=goal:
                    chief += 1
                    continue
                bits = charge(a,c,d,jmax)+N
                cash = c*(triangle(d)-2*(a-d)-c)-2
                if cash >= bits+reserve+GAIN:
                    rel += 1
                    continue
                diff = goal-reserve-bits-marked(a,d)
                if diff<0:
                    raise ValueError((a,c,d,diff, goal, bits, cash, N))
                low += 1
    print("middle",whole,chief,rel,low)

@cache
def powers(n):
    ans=[]
    for p in range(2,isqrt(n)+1):
        if p*p>n:
            break
        if n%p==0:
            e=0
            while not n%p:
                n//=p
                e+=1
            ans.append((p,e))
    if n>1:
        ans.append((n,1))
    return ans

@cache
def labels(n):
    if n==1:
        return 1
    q=n//(n&-n)
    cost=0
    if n%4==0 and len(powers(q))>=2:
        cost = 1 << seed((n&-n).bit_length()-1,max(5,q.bit_length()))
    for p,v in powers(n):
        for i in range(1,v+1):
            cost += labels(n//p**i)*(1 if i==v else i+1)*(1 if (p,i)==(2,1) else n//p**v//i)
    return cost

def endpoint(m):
    # Orbit-sum lower bound from ordered independent columns.
    s=0
    for d in range(1,m+1):
        k=m-d
        if k<=triangle(d):
            top=prod(2**triangle(d)-2**i for i in range(k))
            base=prod(2**h-2**i for h in (d,k) for i in range(h))
            s+=(top+base-1)//base
    return s

def early():
    for m in range(13,19):
        peak=0
        seen=0
        for n in range((1<<(m-1))+2,1<<m,2):
            if n//(n&-n)<17:
                continue
            bound = labels(n)*prod((1<<cap(e)) if p==2 else p**(e*(e*e//4)//2) for p,e in powers(n))
            if n in (6912,13122):
                bound=sum(smooth(3,powers(n)[0][1],powers(n)[1][1]).values())
                print("refined",n,bound)
            if peak<bound:
                peak, arg=bound,n
            seen+=1
        print("early",m,seen,arg,(endpoint(m)//peak).bit_length()-1,peak)
        if peak<<GAIN>endpoint(m):
            raise ArithmeticError(m)

@cache
def smooth(p,a,b):
    if not a+b:
        return {(0,0):1}
    out={}
    for prime,v,other in ((2,a,p**b),(p,b,1<<a)):
        for e in range(1,v+1):
            M=1 if (prime,e)==(2,1) else other//e
            prev=smooth(p,a-e,b) if prime==2 else smooth(p,a,b-e)
            if not M: continue
            for (i,j),count in prev.items():
                r=i if prime==2 else j
                z=v-e-r
                h=triangle(r)+ (min(r*z,pair(z)) if prime==2 else r*z)
                gauss=1
                for x in range(0 if r else e,e+1):
                    if r and x:
                        gauss=gauss*(prime**(e-x+1)-1)//(prime**x-1)
                    key=(i+x,j) if prime==2 else (i,j+x)
                    out[key]=out.get(key,0)+M*count*gauss*prime**((e-x)*h)
    return out

def odd():
    from math import factorial
    for c in range(5,9):
        biggest=0
        syl=1
        for q in range(1,2**c,2):
            f=powers(q)
            h=prod(p**i-1 for p,v in f for i in range(1,v+1))
            syl=max(syl,h&-h)
            if q.bit_length()!=c:
                continue
            price=factorial(sum(v for p,v in f))//prod(factorial(v) for p,v in f)
            for p,v in f:
                price*=p**(v*(v*v//4)//2)
                for r,w in f:
                    if r>p:
                        price*=p**(v*w)
            biggest=max(biggest,price)
        if biggest**20>2**(c**3) or (c<=6 and syl>1<<c):
            raise ArithmeticError(c)
        print('odd',c,biggest,syl)

def polar():
    # Bound the two cubic envelopes separately on alternating half-boxes.
    z=R(1,256)
    todo=[(R(0),R(3,5),R(0),R(1),0)]
    good=depth=0
    margin=1
    while todo:
        x,X,y,Y,h=todo.pop()
        if x+y>1:
            continue
        yhi=min(Y,1-x)
        radius2=2*yhi*z+9*z*z/4
        den=1<<18
        root=isqrt(ceil(radius2*den**2))
        if root**2 < radius2*den**2:
            root+=1
        radius=R(root,den)+z/2
        charge=max(0,max(0,x-2*(radius-z))**2-z*(X+2*yhi)-4*z*z)
        b=1-x-y
        m=min(X,yhi)
        def envelope(g):
            return max(g*min(m,radius),g*m-max(m-radius,0)*charge)
        f1=envelope(b*(b+4*y/3))
        f2=b*yhi**2+envelope(b*b)
        gap=R(4,27)-X**2*(1-X)-min(f1,f2)
        if gap>0:
            good+=1
            depth=max(depth,h)
            margin=min(margin,gap)
        elif h==32:
            raise ArithmeticError((x,X,y,Y))
        elif h%2:
            mid=(x+X)/2
            todo.extend([(x,mid,y,Y,h+1),(mid,X,y,Y,h+1)])
        else:
            mid=(y+Y)/2
            todo.extend([(x,X,y,mid,h+1),(x,X,mid,Y,h+1)])
    print('polar',good,depth,margin)

def margins(a,c):
    r=R(3*a,5)
    n=R(3*c**3,2)
    if c>=9:
        source=a*a+(r-R(a,2))**2+(c+2)*a+n
        deriv=2*r-a
        below=source+R(a*a,24)
    else:
        T=5 if c==5 else 2*c-1
        E=pair(T)
        extra=(E+T-1)*a+(T+c+2)*r+(c+2)*E+n
        source=a*r+extra
        deriv=a+T+c+2
        below=R(3*a*a,8)+extra
    rise=c*(r+R(5,2))-deriv
    high=c*r*(r+1)/2-2*c*(a-r)-c*c-2-source-1-GAIN
    low=R(2*(a+c-6)*(a+c)**2-2*a**3,27)-a-5-below-GAIN
    return (rise,high,low)

def tail():
    # On each integer cone expand in binomial coefficients.
    def newton(M):
        return [sum((-1)**(i-j)*comb(i,j)*M[j] for j in range(i+1)) for i in range(4)]
    for wide in (False,True):
        least=[]
        for b in ([64] if wide else range(5,64)):
            cubes=[ [margins(256+v+4*u,b+u) for v in range(4)]
                     for u in range(4 if wide else 1) ]
            for i in range(3):
                cols=[newton([t[i] for t in row]) for row in cubes]
                for col in zip(*cols):
                    if min(newton(col) if wide else col)<0:
                        raise ArithmeticError((b,i,col))
            if min(cubes[0][0])<=0:
                raise ArithmeticError(b)
            least.append(cubes[0][0])
        print('cone',int(wide),*(min(col) for col in zip(*least)))

if __name__=='__main__':
    odd()
    early()
    middle()
    polar()
    tail()
