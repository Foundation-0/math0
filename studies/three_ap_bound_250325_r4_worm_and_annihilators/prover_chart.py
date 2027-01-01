# Primary chart verifier. The independent verifier uses no code from this file.
from fractions import Fraction as F
from bisect import bisect_right
from math import lcm
from functools import cache

def check(ok):
    if not ok:
        raise RuntimeError("certificate failure")

q,c,lo = F(1,2),F(2,3),F(-1,2)
b,g,l,j,H = map(F,('1.3','-.204','-.027','.131','.2821'))
hs = [F(15*i-165,10000) for i in range(21)]
ps = [(q+2*h)/b for h in hs]
p,top = ps[0],ps[-1]
A,B,J,D = -g/6,q-b/6,q/(b-g),q/b
L0,c0 = 1-2*(B-A),3*q-2*B
x0 = c-2*(A+j)-L0
kap = c-x0-c0
beta = (q-kap)/2
m = lambda t:max(g*t/2,min(b*t/2-q/2,0))
C = lambda t:min(q+b*t/2,3*q/2)
low,high = F(581036,10**6),F(5810363,10**7)
rate = (low+high)/2
N,V = 6000,10**12
x = sorted({F(i,N) for i in range(-N//2,int(p*N)+1)}
           | {J,p} | {(z-c)/b for z in ps} | {(c-z)/(2*b) for z in ps})
heights = [993936202320,994396169833,994859777904,995325802017,995781310090,
996218626039,996636020621,997032889175,997411752851,997770606831,
998108734616,998425256321,998719229469,998989672110,999235403665,
999450493599,999631736350,999778245588,999889099137,999963343576,
1000000000000]
nodes = x+ps[1:]+[F(1)]

def propose():
    a = [c+b*t if t<0 else c-2*b*t for t in x]
    d = [2*m(t)-c/2 for t in x]
    scale = lcm(*(t.denominator for t in nodes+a+d))
    X,Y,Z = [[int(scale*t) for t in row] for row in (nodes,a,d)]
    def integ(t):
        i = bisect_right(X,t)-1
        u = t-X[i]
        return S[i]+2*u*v[i]+u*u*(w[i]-v[i])//(X[i+1]-X[i])
    v = [V]*len(x)
    for _ in range(145):
        w = v[1:]+heights
        v = v[:-1]+heights
        S = [0]
        for i in range(len(v)):
            S.append(S[-1]+(X[i+1]-X[i])*(v[i]+w[i]))
        z = 3*integ(int(scale*c))
        v = [((2*integ(y) if t<0 else z-integ(y))-2*integ(d0))
             *rate.denominator//(8*scale*rate.numerator) for t,y,d0 in zip(x,Y,Z)]
    return [F(t,V) for t in v]

for variant in (1,):
    if variant:
        H = B
        low,high = F(5810415,10**7),F(5810417,10**7)
        rate = F('.58104156')
        heights = [993977540844, 994451391652, 994928491983, 995401128496, 995856189242, 996291736524, 996705943003, 997103102440, 997480543679, 997837583765, 998173387254, 998487021882, 998777515092, 999043855041, 999284592111, 999493349119, 999667546271, 999806269662, 999908572572, 999973480994, 1000000000000]
    v = propose()
    from pathlib import Path
    data = Path(__file__).with_name("chart_ordinates.txt").read_text(encoding="ascii")
    check([F(t,V) for t in map(int,data.split())] == v+[F(t,V) for t in heights])
    left = v[:-1]+[F(t,V) for t in heights]
    right = v[1:]+left[len(x)-1:]
    def advance(I,h,a,d):
        f,G,K = I
        return (f+h*(a+d)/2,G+h*f+h*h*(2*a+d)/6,
                K+h*G+h*h*f/2+h**3*(3*a+d)/24)
    S = [(0,0,0)]
    for u,z,a,d in zip(nodes,nodes[1:],left,right):
        S.append(advance(S[-1],z-u,a,d))
    @cache
    def P(t):
        check(lo<=t<=1)
        i = min(len(left)-1,bisect_right(nodes,t)-1)
        h = t-nodes[i]
        return advance(S[i],h,left[i],left[i]+h*(right[i]-left[i])/(nodes[i+1]-nodes[i]))
    def R(t):
        return P(c+b*t)[0]/2 if t<0 else (3*P(c)[0]-P(max(-c/2,c-2*b*t))[0])/4
    def W(t):
        return P(2*m(t)-c/2)[0]/2
    check(lo==x[0] and x[-1]==p and 0<J<p<D<top<1)
    check(len(left)==len(right)==len(nodes)-1 and 0<v[0] and right[-1]==1)
    for t,z,w,y in zip(nodes,nodes[1:],left,right):
        check(t<z and 0<=y-w<=F(6,5)*(z-t))
    check(all(a<=d for a,d in zip(right,left[1:])))
    check(0 in x and J in x and all(z in x for t in ps for z in ((t-c)/b,(c-t)/(2*b))))
    slack = []
    for t,y in zip(x,v):
        val = R(t)-W(t)
        slack.append(min(val-low*y,high*y-val))
    ordinary = min(min(slack[i:i+2])-F(6,5)*(b*b+g*g if t<0 else 3*b*b)*(z-t)**2/16
                   for i,(t,z) in enumerate(zip(x,x[1:])))
    check(ordinary*V//1==3278)
    @cache
    def prim(kind,t):
        check(lo<=t<=1)
        if kind=='P':
            return P(t)[:2]
        rows = ([(lo,0,0,q,b,c),(0,D,3*P(c)[0]/4,-q/2,-2*b,c),(D,1,R(D),0,1,0)]
                if kind=='R' else [(lo,J,0,q,g,-c/2),(J,D,0,q,b,-F(5,6)),(D,1,W(D),0,1,0)])
        I = G = F(0)
        for u,z,f,h,s,y in rows:
            if t<=u:
                break
            e = min(z,t)-u
            G += I*e+f*e*e/2
            I += f*e
            if h:
                a,d = P(s*u+y),P(s*(u+e)+y)
                G += h*((d[2]-a[2])/s**2-e*a[1]/s)
                I += h*(d[1]-a[1])/s
        return I,G

    def edges(poly):
        return zip(poly,poly[1:]+poly[:1])
    def clip(poly,f):
        out = []
        for a,d in edges(poly):
            u,z = f(*a),f(*d)
            if u>=0:
                out.append(a)
            if u*z<0:
                out.append(tuple(i+(k-i)*u/(u-z) for i,k in zip(a,d)))
        return out
    def split(poly,f):
        return clip(poly,f),clip(poly,lambda t,u:-f(t,u))
    def area(poly,kind,f):
        total = 0
        slope = f(0,1)-f(0,0)
        for a,d in edges(poly):
            u,z = f(*a),f(*d)
            I,G = prim(kind,u)
            total += (a[0]-d[0])*(I if u==z else (prim(kind,z)[1]-G)/(z-u))
        # Cross-check by triangle divided differences.
        def dd(u,z):
            I,G = prim(kind,u)
            return I if u==z else (prim(kind,z)[1]-G)/(z-u)
        tri = 0
        for a,d in zip(poly[1:],poly[2:]):
            o = poly[0]
            det = (a[0]-o[0])*(d[1]-o[1])-(a[1]-o[1])*(d[0]-o[0])
            check(det>=0)
            if det:
                i,j0,k = sorted(f(*t) for t in (o,a,d))
                tri += det*(dd(j0,k)-dd(i,j0))/(k-i)
        check(total/slope==tri and tri>=0)
        return total/slope

    bend = (L0-q)/(2*(b-g))
    joint = F('.012')
    def chart(t0):
        delta = lambda t:L0-2*(b-g)*t-q if t0<bend else F(0)
        L = lambda t:L0-2*(b-g)*t-delta(t)
        U = lambda t:(1+L(t))/2
        cut = lambda t:2*(L0-H+j)-delta(t)
        X = lambda t,u:x0+2*b*t+delta(t)+u
        Y = lambda t,u:2*(c0-2*b*t-delta(t)-u)-c/2
        if t0<joint:
            a,e,k = lambda t:F('-.335')-F('.45')*t,lambda t:F('-.19')-F('1.7')*t,F('1.63')
        else:
            a,e,k = lambda t:F('-.36')+F('2.8')*t,lambda t:F('-.235')+F('1.6')*t,F('1.74')
        D0 = lambda t,u:a(t)+k*u
        E = lambda t,u:e(t)+k*u
        Z = lambda t,u:-a(t)-e(t)-k*(2*u-1)
        return L,U,cut,X,Y,D0,E,Z

    # Ranges for signed and ordinary rows, including possible common floors.
    w = F(1,10)
    for t in (lo,0,J,D,F(1)):
        check(g*t/2<=m(t)<=m(lo) and C(t)<=min(q+b*t/2,m(t)+3*q/2))
        check(C(t)-m(lo)>w and m(t)>=m(J)>-F(1,8))
        check(min(c+2*m(t),c-4*m(t))>top)
        check(lo<=2*m(t)-c/2 and max(c+2*m(t),c-4*m(t))<=1)
    check(2*m(lo)-c/2<0 and lo<=-c/2 and q+b*lo/2>0)
    check(g<0<b and l>-F(1,8) and C(lo)-m(lo)==F('.124'))
    check(l<bend<joint<2*hs[-1]-l and B==F(17,60))
    check(all(i<k for i,k in zip(ps,ps[1:])))
    for h,t in zip(hs,ps):
        r = 2*h-l
        check(w<3*q/2+h-l and c+2*l>lo and -c/2-4*l<=1)
        for s0 in (l,2*r-l):
            check(lo<2*s0-c/2<0 and A+g*s0<B+b*s0<q)
            check(m(2*s0-c/2)==A+g*s0 and C(2*s0-c/2)==B+b*s0)
        check(g*t/2<=l and q+b*t/2==3*q/2+h and l<h)
        check(l<q+l<q+r<3*q/2+l<3*q/2+h<1+l)
        check(lo<=2*l-c/2 and lo<=-c/2-4*h<c-4*r<=1 and c+2*l<=1)
        check(2*r-l<F(1,6)<q+l and 2*(3*q/2+l)-1-l==q+l)
        check(2*(3*q/2+h)-1-l==q+r and 2*(q+l)>q+2*h)
        for y in (l,h):
            check(lo<=-c/2-4*y<0 and A-2*g*y<j-2*g*y<H-2*b*y<=B-2*b*y<q)
            check(H-j-2*(b-g)*y>w)
            check(lo<2*(j-2*g*y)-c/2<2*(H-2*b*y)-c/2<1)
    check(0<F('.08')<F('.12') and 3*F('.12')<q and 2*F('.04')<1)
    for n in (1,2,3):
        check(F('.04')*w**(n-1)>=low**n/5000 and 1<=100*high**n*v[0])
    check(F('.1')+q==F('.6')<C(1) and m(1)<F('.1'))

    def fold(t0,t1):
        L,U,cut,X,Y,D0,E,Z = chart(t0)
        bot = [(t0,0),(t1,0),(t1,L(t1)),(t0,L(t0))]
        up = [(t0,L(t0)),(t1,L(t1)),(t1,U(t1)),(t0,U(t0))]
        for t in (t0,t1):
            d = L0-2*(b-g)*t-L(t)
            cr,T = c0-2*b*t-d,(X(t,0)+c/2)/2
            check(d>=0 and 0<L(t)<=q<cut(t) and L(t)==2*U(t)-1<=q)
            check(cr-q+2*(A+g*t)==L(t) and cr-q+2*(B+b*t)<=1)
            check(2*T==q+2*beta-cr and 0<T<T+U(t)/2<F('.65'))
            check(-F('.15')<q-B-H+b*t<q-A-j+g*t<F('.4'))
            check(T+L(t)/2==q-A-j+g*t and T+cut(t)/2-q==q-B-H+b*t)
            check(2*X(t,0)+Y(t,q)==-2*kap and D0(t,0)+E(t,0)+Z(t,q)==0)
        for t,u in bot:
            check(lo<=D0(t,u)<E(t,u)<=1 and lo<=X(t,u)<=1)
        for t,u in up:
            check(lo<=Y(t,u)<=1 and lo<=Z(t,u)<=1)
        s = area(bot,'R',E)
        for poly,F0 in zip(split(bot,lambda t,u:X(t,u)-D0(t,u)),(D0,X)):
            s += area(poly,'R',F0)
            separate,common = split(poly,lambda t,u:-F0(t,u)-F('.04'))
            for t,u in separate:
                check(b*F0(t,u)<=g*E(t,u) and E(t,u)<J)
            for t,u in clip(poly,lambda t,u:E(t,u)-D):
                check(F0(t,u)>=0)
            s -= area(separate,'W',F0)+area(separate,'W',E)
            below,above = split(common,lambda t,u:D-E(t,u))
            u0,u1 = split(below,lambda t,u:g*F0(t,u)-b*E(t,u)+q)
            s -= 2*(area(u0,'W',F0)+area(u1,'W',E)+area(above,'W',E))
        z = 0
        for poly,f in zip(split(up,lambda t,u:Y(t,u)-Z(t,u)),(Z,Y)):
            z += area(poly,'P',f)+area(clip(poly,lambda t,u:cut(t)-u),'P',f)
        return s,z
    def rest(h,t,s):
        a,d = 2*t-4*s*l-c/2,2*t-4*s*h-c/2
        return (h-l)*(P(d)[1]-P(a)[1])/(2*(d-a))
    def enlarged():
        t0,s,z = l,0,0
        for h in hs:
            r = 2*h-l
            for t1 in [t for t in (bend,joint,r) if t0<t<=r]:
                ds,dz = fold(t0,t1)
                s,z,t0 = s+ds,z+dz,t1
            check(t0==r)
            a = (P(c+2*l)[0]-P(2*l-c/2)[0])/2+(P(c-4*r)[0]-P(-c/2-4*l)[0])/4
            yield a,rest(h,H,b)-rest(h,j,g)+z/2,s/2
    # Upper test for every scalar degree >= 3 replacement of the angular rule.
    check(R(D) < F(103,100)*high)
    margins = []
    for h,y in zip(hs,heights):
        r = 2*h-l
        direct = (P(c+2*l)[0]-P(2*l-c/2)[0])/2+(P(c-4*r)[0]-P(-c/2-4*l)[0])/4
        restricted = rest(h,H,b)-rest(h,j,g)
        margins.append(high*y/V-direct-(restricted+F(103,200)*(r-l))/high)
    check(len(margins)==21 and min(margins)>F(1,1250))
    delta = 1/(1250*high)
    loss = delta*F(4,1000)/high**2
    check(0<loss<delta and (high/F('.5810408'))**9*(1-loss)<1)
    aa,bb,cc,dd = map(F,('.09','.17','.35','.4'))
    check(m(lo)<aa<bb<C(lo) and bb<m(J)+q)
    check(lo<2*aa-c/2<2*bb-c/2<p<2*cc-c/2<2*dd-c/2<1)
    check(m(lo)<cc<dd<min(C(2*aa-c/2),m(J)+q))
    check((bb-aa)*(dd-cc)==F(4,1000))
    print("higher-degree exclusion levels",len(margins),"gap times 10^12 floored",
          min(margins)*V//1,"rate < .5810408")
    gaps = []
    for (a,d,f),y in zip(enlarged(),heights):
        check(min(a,d,f)>0)
        gaps.extend([a+d/low+f/low**2-low*y/V,high*y/V-a-d/high-f/high**2])
    print("cells, levels, min slacks times 10^12 floored",len(x)-1,len(hs),
          ordinary*V//1,min(gaps)*V//1)
    check(len(gaps)==2*len(hs) and min(gaps)*V//1==97185)

    # Five-coordinate paths. Invert each chosen phase to get rational inputs,
    # then evaluate the direct affine tail and the compressed recursion.
    def test(first,u,e):
        mul,add,mem = 1,0,F(0)
        direct = [(1,F(0))]*5
        def read(target,k):
            a,d = direct[k]
            raw = ((target-d)/a)%1
            check((a*raw+d)%1==target%1)
            val = (mul*raw+add+beta*kap**k*mem)%1
            check(val==target%1)
            return val
        def update(sig,parent,child=None):
            nonlocal mul,add,mem,direct
            off = q if sig<0 else 0
            direct = [(sig*a,sig*d+off+beta*kap**i*parent)
                      for i,(a,d) in enumerate(direct[1:])]
            if child is None:
                mem = sig*kap*mem+parent
            else:
                check(mem!=0 and beta*kap!=0)
                direct = [(a,d+beta*kap**i*child) for i,(a,d) in enumerate(direct[1:])]
                mem = sig*kap**2*mem+kap*parent+child
            mul,add = sig*mul,sig*add+off
            for i,(a,d) in enumerate(direct):
                check(a==mul and d==add+beta*kap**i*mem)
        y = read(first,0)
        r = 2*hs[-1]-l
        if l<y<q+l:
            update(1,2*y-c/2)
        else:
            check(q+r<y<3*q/2+l)
            update(-2,4*c-4*y)
        check(mem>top)
        t = read(q+(F('-.02') if first<q else F('.02')),0)-q
        L,U,cut,X,Y,D0,E,Z = chart(t)
        check(l<t<r)
        angular = (X(t,u)+c/2)/2+q*e
        w0 = read(angular-beta*(c+2*t),1)
        cr = (Y(t,0)+c/2)/2
        z = (cr+2*w0-q-beta*(c-4*t))%1
        sheet = (2*(w0+beta*(c+2*t))-X(t,z)-c/2)%2
        check(z==u and sheet==e and 0<z<U(t) and (not sheet or z<cut(t)))
        if z<L(t):
            a,d = min(X(t,z),D0(t,z)),E(t,z)
            state = (a,d)[e]
            floor = m(state) if a<=F('-.04') else max(m(a),m(d))
            update(1,c+2*t,X(t,z))
        else:
            check(z>L(t))
            state = min(Y(t,z),Z(t,z))
            floor = m(state)
            update(-2,c-4*t,Y(t,z))
        y = read(w,0)
        check(floor<y<min(C(state),floor+q))
        update(1,2*y-c/2)
        check(len(direct)==1 and F('.08')<read(w,0)<F('.12'))
    for first in (F('.4'),F('.56')):
        for u in (w,F('.55')):
            for e in (0,1):
                test(first,u,e)
    print("5-coordinate memory paths passed",8)

def logbounds(x):
    z = (x-1)/(x+1)
    a = sum(2*z**i/i for i in range(1,40,2))
    return a,a+2*z**41/(41*(1-z*z))
def certify(t,d):
    a,b0 = logbounds(1/t)
    u,z = logbounds(F(2))
    check(d*d*z<8*a*10**22 and 8*b0*10**22<(d+1)**2*u)
    print(t,"coefficient times 10^11 floored",d)
check(low>F(5810363,10**7)>F(581036,10**6)>F(580733,10**6)>F(3629,6250))
certify(F(581036,10**6),250327871650)

for t in [low,high]:
    a,b0=logbounds(1/t)
    u,z=logbounds(F(2))
    from math import isqrt
    certify(t,isqrt(8*a*10**22//z))
print("PASS")
