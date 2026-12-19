"""Find all four minimum discounted path costs by exact polynomial DP."""
from fractions import Fraction as R
from math import comb
from functools import cache


def norm(p):
    p=list(p)
    while p and not p[-1]: p.pop()
    return tuple(p)
def add(p,t):
    return norm([a+b for a,b in zip(p+(0,)*len(t),t+(0,)*len(p))])
def neg(p): return tuple(-a for a in p)
def sub(p,t): return add(p,neg(t))
def mul(p,t):
    z=()
    for i,a in enumerate(t): z=add(z,(0,)*i+tuple(x*a for x in p))
    return z
def peval(p,t):
    z=0
    for a in p[::-1]: z=z*t+a
    return z

q=(0,1)
q0=R("1.07607351984")
l=R("1.075"); u=R("1.077")
@cache
def check(p):
    if not p: return True
    # power basis at q=1
    c=[sum(comb(i,j)*a for i,a in enumerate(p) if i>=j) for j in range(len(p))]
    m=sum(v*((l if v>=0 else u)-1)**j for j,v in enumerate(c))
    if m>0: return True
    # refined
    c=[sum(comb(i,j)*a*q0**(i-j) for i,a in enumerate(p) if i>=j) for j in range(len(p))]
    m=c[0]-sum(abs(v)*max(q0-l,u-q0)**j for j,v in enumerate(c[1:],1))
    if m<=0: print("CHECK FAILED",p,m)
    return m>0
def pmin(a,b):
    if a==b: return a
    if peval(sub(a,b),q0)>0: a,b=b,a
    if not check(sub(b,a)): raise ValueError((a,b))
    return a
A=(4,3,6,6,6,3)
B=(0,4,3,3,7,3)
D=(0,0,2,0,2,2)
E=(0,0,2,-2,2)
C=add(D,E)
W=[A,B,C,D,E,D]
def score(x,y,z):
    v=()
    for t,w in zip([x,x-y,x-z,x-y-z,x-y+z,x+y-z],W):
        if not t: v=add(v,w)
    return v
def path(i,j):
    dp={(0,0):()}
    for k in range(j):
        nd={}
        for (y,z),s in dp.items():
            for x in ([0,2] if k<i else range(4)):
                p=add(mul(q,s),score(x,y,z))
                nd[x,y]=pmin(nd.get((x,y),p),p)
        dp=nd
    ans=next(iter(dp.values()))
    for s in dp.values(): ans=pmin(ans,s)
    return ans

if __name__=='__main__':
    P={(i,j):path(i,j) for i,j in [(9,14),(9,15),(10,15),(10,16)]}
    for ij,p in P.items(): print(ij,p)
    X,Y,Z,T=P.values()
    # P_ij=q^(j-1) S_ij, (q-1)S_ij=H+G q^(-1-i)+F q^(-j).
    print("affine",sub(mul(q,X),Y),sub(mul(q,Z),T))
    F=neg(mul(q,D)); G=sub(Y,Z)[3:]; H=add(sub(mul(q,Z),Y),D)[14:]
    print("G",G,"H",H,"F",F)
    for (i,j),v in P.items():
        expected=add(add(mul(H,(0,)*j+(1,)),mul(G,(0,)*(j-i-1)+(1,))),F)
        if mul((0,-1,1),v)!=expected: raise ValueError((i,j))
    # avg savings = (H+G/(2q)+F/3)/q
    tot=()
    for w in W: tot=add(tot,w)
    # c q A + c B + c(C+2D+E)/q ≤ tot − (H+G/(2q)+F/3)/q
    Num=sub(mul((0,0,6),tot),add(add(mul((0,6),H),mul((3,),G)),mul((0,2),F)))
    Den=mul((0,6),add(add(mul(q,mul(q,A)),mul(q,B)),add(add(C,D),add(E,D))))
    print("tot",tot,"Num",Num,"Den",Den)
    Interval=sub(mul((2,),mul((2,1),Num)),mul((5,),Den))
    print("Cross",Interval)
    def derivative(poly):
        return tuple(k*y for k,y in enumerate(poly) if k)
    if not check(sub(mul(derivative(Num),Den),mul(derivative(Den),Num))):
        raise ValueError("derivative")
    if not peval(Interval,l)<0<peval(Interval,u): raise ValueError("crossing bracket")
    lo,hi=l,u
    for _ in range(120):
        mid=(lo+hi)/2
        if peval(Interval,mid)<0: lo=mid
        else: hi=mid
    if not R(5,2)/(lo+2)<R("0.81272134509199892"): raise ValueError("endpoint")
    print("q lower",int(lo*10**30),"c upper",int(R(5,2)/(lo+2)*10**30)+1)
    print("c0",int(peval(Num,q0)/peval(Den,q0)*10**30))
