"""Exact checks and outward-rounded interval certificates. No third-party imports."""
from fractions import Fraction as Q
from pathlib import Path
import json, hashlib
from itertools import combinations
root=Path(__file__).resolve().parent
count=0
def check(ok,msg):
    global count
    if not ok: raise ArithmeticError(msg)
    count+=1

D=10**85
class I:
    def __init__(self,x,y=None):
        if y is None:
            x=Q(x)*D
            self.l,self.h=x//1,-((-x)//1)
        else:self.l,self.h=x,y
    def __add__(self,b):
        if not isinstance(b,I):b=I(b)
        return I(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        if not isinstance(b,I):b=I(b)
        p=[x*y for x in (self.l,self.h) for y in (b.l,b.h)]
        return I(min(p)//D,-((-max(p))//D))
    __rmul__=__mul__
    def __truediv__(self,b):
        if not isinstance(b,I):b=I(b)
        check(b.l>0,'denominator')
        return self*I(D*D//b.h,-((-D*D)//b.l))
    def size(self):return max(-self.l,self.h)

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def flat(case):
    u=list(map(I,case['u']))
    check(len(u)==4 and all(x.l>0 for x in u),'frame')
    a=[x*x/dot(u,u) for x in u]
    t=[x/(1-x) for x in a]
    b=[x*x*x/(1-x) for x in a]
    def eval_at(l):
        L=l+[1-sum(l)]
        m=[x*((1+x)*y-dot(t,L)) for x,y in zip(t,L)]
        R=[x-2*v+dot(m,L) for x,v in zip(t,m)]
        F=[y*y*r*r*r/h for y,r,h in zip(L,R,b)]
        J=[]
        for i,(y,r,h) in enumerate(zip(L,R,b)):
            row=[]
            for j in range(3):
                v=(i==j)-(i==3)
                dr=2*(m[j]-m[3]-t[i]*((1+t[i])*v-t[j]+t[3]))
                row.append((2*y*v*r+3*y*y*dr)*r*r/h)
            J.append(row)
        return L,R,[z-F[3] for z in F[:3]],[[x-y for x,y in zip(row,J[3])] for row in J[:3]]
    points=[([(1-x)/3 for x in a],t)]
    rad=D//10**32
    for box in case['boxes']:
        c=list(map(I,box['center']))
        M=list(map(I,box['inverse']))
        F=eval_at(c)[2]
        L,R,_,J=eval_at([x+I(-rad,rad) for x in c])
        check(min(x.l for x in L+R)>0,'interior')
        for i in range(3):
            row=M[3*i:3*i+3]
            err=sum((dot(row,col)-int(i==j)).size() for j,col in enumerate(zip(*J)))
            check(dot(row,F).size()*D+err*rad<rad*D,'contraction')
        points.append((L,R))
    def end(L,R,U):
        j=dot(L,R)
        A=dot(U,R)/j
        return A,(sum(x*x*r/y for x,r,y in zip(U,R,L))/j-A*A)
    margins=[]
    for (L,R),(U,T) in combinations(points,2):
        A,V=end(L,R,U)
        B,W=end(U,T,L)
        g=A*B-1
        bound=2*g*g/((1+A)*(1+B))
        gap=2*(V+W)/3-2*g/(1+A)-2*g/(1+B)-bound
        check(g.l>0 and gap.l>0,'5.13')
        margins.append([bound.l,gap.l])
    return margins

def algebra():
    # Polynomial interpolation on rational grids. All expressions after
    # clearing denominators have degree <= 10 in each variable.
    for i in range(12):
        d=2+Q(i,3)
        check(d*d-(2*d-1)==(d-1)**2,'gap')
        for j in range(1,13):
            z=Q(j,14)
            H=d*d*(1-z)+2*d-1
            P=(2*d-1)*(1-z)**2*(2+z)/(27*H)
            dp=P*(-2/(1-z)+1/(2+z)+d*d/H)
            check(27*d*d*P*(1-z)==(2*d-1)*((1-z)**2*(2+z)-27*P),'level')
            # Ascending coefficients modulo f=x^3-e1*x^2+e2*x-P
            e=(1-z)/3
            k=1/(z-1)
            for K in (k,Q(0)):
                g=[Q(0)]*5
                for a,b in [([2+z,-3*(1+d)],[dp,Q(1,3)]),([0,d-K*(2+z),3*K],[e,-2,3])]:
                    for n,x in enumerate(a):
                        for m,y in enumerate(b):g[n+m]+=x*y
                for n in (4,3):
                    for m,x in enumerate([P,-e,1]):g[n-3+m]+=x*g[n]
                check(g[2]==K*(z-1)-1,'quadratic remainder')
                if K==k:check(g[0]*H==P*d*(3*d-1)*(3+d*(1-z)),'no off-axis cusp')
            s=z
            check(d*s*(s+2)-(d-1)*(1+s+s*s)==s*s+(d+1)*s+1-d,'pitch')
            check(1-3*s*s+2*s**3==(1-s)**2*(1+2*s),'median product')
            check((1-s**3)==(1-s)*(1+s+s*s),'median distances')
            check((1+s+s*s)**2-(s*(s+2))**2==(1+2*s)*(1-s*s),'anisotropy')
            # Angular derivative of the cleared level with respect to cos(3 theta).
            check(d*d*(1-s*s)+2*d-1>0,'angular coefficient')
            check((2*s+2)*(1+s+s*s)-s*(s+2)*(1+2*s)==2+2*s-s*s,'median derivative')
            check((d+1)**2+4*(d-1)==d*d+6*d-3,'discriminant')
            check((1-s)**2*(1+s+s*s)**2==(1-s**3)**2,'distance product')
    # Gram determinant formula by Cauchy-Binet and triangle subareas.
    for i in range(1,13):
        for j in range(1,13):
            x,y=Q(i,30),Q(j,30)
            l=[x,y,1-x-y]
            for h in range(1,13):
                X=[(0,0),(1,0),(2,h)]
                v=[[a-sum(c*w[k] for c,w in zip(l,X)) for k,a in enumerate(u)] for u in X]
                R=[dot(w,w) for w in v]
                A,B,C=[sum(t*w[m]*w[n]/r for t,w,r in zip(l,v,R)) for m,n in [(0,0),(1,1),(0,1)]]
                check((A*B-C*C)*R[0]*R[1]*R[2]==h*h*x*y*l[2]*dot(l,R),'det S')
    # Tangent lengths u,v,w parameterize every strict triangle.
    for u,v,w in ((i,j,k) for i in range(1,13) for j in range(1,13) for k in range(1,13)):
        a,b,c=v+w,u+w,u+v
        # side lengths; cosine at vertex A
        cos=Q(b*b+c*c-a*a,2*b*c)
        area4=b*b*c*c*(1-cos*cos)
        per=a+b+c
        R=[Q(y*z*(per-2*x),per) for x,y,z in [(a,b,c),(b,c,a),(c,a,b)]]
        check(4*area4*a*b*c*dot([a,b,c],R)==per**4*R[0]*R[1]*R[2],'incenter')
    return {str(d-1):str((d+1)**2+4*(d-1)) for d in [Q(3,2),2,3,5]}

def planar():
    results={}
    for name,x,h in [('square',0,1),('kite',0,2),('dart',0,Q(-1,2)),('perturbed',Q(1,10),1),('rhombus',0,3)]:
        X=[(-1,0),(1,0),(0,-1),(x,h)]
        v=[(x-h-1)*Q(1,2),(-x-h-1)*Q(1,2),h,1]
        check(sum(v)==0 and all(dot(v,t)==0 for t in zip(*X)),'fiber')
        R=[sum((s-Q(sum(t),4))**2 for s,t in zip(w,zip(*X))) for w in X]
        J=sum(R)/4
        val=-Q(2,3)*(4*dot(R,[z*z for z in v])-dot(v,R)**2/J)/J
        check(val<0 and (name!='square' or val==-Q(32,3)),'deficit')
        results[name]=str(val)
    wells=[]
    y=Q(5,12)
    for d in [Q(3,2),2,3,5]:
        for h in (1,2):
            # horizontal weights (1+y²)^d and vertical weight q
            q=2*y/((h-y)**int(1-2*d)-(h+y)**int(1-2*d))
            T=q*((h-y)**int(-2*d)+(h+y)**int(-2*d))
            xx=4*d/(1+y*y)-2-T
            yy=2*(d-1)*(2+T)-xx
            check(min(xx,yy)>0 and 2*y+q*((h+y)**int(1-2*d)-(h-y)**int(1-2*d))==0,'wells')
            w=Q(13,12)**int(2*d)
            check((2*d-1)*q<h**int(2*d)*w,'center saddle')
            wells.append(list(map(str,[d-1,h,w,q,xx,yy])))
    # Inf branch at (-1/3,0). Common 3^(-1/3) removed from G.
    check(2**3<16 and 2**3>2,'endpoint comparison')
    check(Q(1,1)/Q(2,3)**2==4/Q(4,3)**2,'diagonal balance')
    return results,wells

def main():
    disc=algebra()
    fiber,wells=planar()
    raw=(root/'flat_boxes.json').read_bytes()
    margins=[flat(c) for c in json.loads(raw)]
    cert=dict(discriminants=disc,fiber=fiber,wells=wells,scale=D,lower_bounds=margins,
              input_sha256=hashlib.sha256(raw).hexdigest(),checks=count)
    data=(json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n').encode()
    (root/'OPENQ3_Q5_CERT.json').write_bytes(data)
    print('PASS',count,hashlib.sha256(data).hexdigest(),sum(map(len,margins)),min(y for m in margins for _,y in m))
if __name__=='__main__':main()
