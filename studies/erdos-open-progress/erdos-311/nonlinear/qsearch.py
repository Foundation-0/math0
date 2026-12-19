"""Translation-invariant trial LP, using integers throughout.
Scale record heights as q^i and expose primes p∈(q^-1,1].
Treat each successive record's row with weight q^-i.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd,lcm
def lp(A,b,c):
    """max c.x s.t. A.x <= b, x>=0. b >= 0. Append constraints
    via generator using dictionary substitution."""
    h=len(c)
    row=[list(-v for v in a)+[k] for a,k in zip(A,b)]
    row.append(list(c)+[0])
    div=1
    X=list(range(h))
    Y=list(range(h,h+len(A)))
    n=0
    while True:
        while max(row[-1][:-1])>0:
            n+=1
            col=max(range(h),key=lambda x: (row[-1][x],-X[x]))
            r=min((r for r in range(len(Y)) if row[r][col]<0),key=lambda r:(Q(-row[r][-1],row[r][col]),Y[r]))
            X[col],Y[r]=Y[r],X[col]
            P=row[r]
            num=-P[col]
            for i,R in enumerate(row):
                if i!=r:
                    z=R[col]
                    row[i]=[(num*u+z*v)//div for u,v in zip(R,P)]
                    row[i][col]=-z
            P[col]=-div
            div=num
        sol=[0]*h
        for k,y in enumerate(Y):
            if y<h: sol[y]=row[k][-1]
        add=yield sol,div,n,dict(zip(X,row[-1]))
        if not add: return
        # x: linear combination of original vars
        for a in add:
            new=[-div*a[y] if y<h else 0 for y in X]+[0]
            for k,y in enumerate(Y):
                if y<h and a[y]:
                    new=[u-a[y]*v for u,v in zip(new,row[k])]
            row.insert(-1,new)
            Y.append(h+len(Y))
        # Restore feasibility via dual simplex
        while min(r[-1] for r in row[:-1])<0:
            n+=1
            r=min(range(len(Y)),key=lambda k:(row[k][-1],Y[k]))
            P=row[r]
            col=min((col for col in range(h) if P[col]>0),key=lambda col:(Q(-row[-1][col],P[col]),X[col]))
            X[col],Y[r]=Y[r],X[col]
            num=P[col]
            for i,R in enumerate(row):
                if i!=r:
                    z=R[col]
                    row[i]=[(num*u-z*v)//div for u,v in zip(R,P)]
                    row[i][col]=z
            row[r]=[-x for x in P]
            row[r][col]=div
            div=num

def quad(t):
    a,b,c,d,e,f=t
    h=min(v for u,v in zip(t,(2*q,q+1,q+1/q,Q(2),1+1/q,2/q)) if u)
    return t,2,h,{(x,y,z):int(a*x*x+b*x*y+c*x*z+d*y*y+e*y*z+f*z*z==0)+int(x==y==z==0) for x,y,z in terms}
def form(a,b,c):
    h=1/q if c else (Q(1) if b else q)
    return ((a,b,c),1,h,{(x,y,z):int(a*x+b*y+c*z==0) for x,y,z in terms})
def extra():
    for a,b,c in product(range(1,5),range(-6,7),range(-6,7)):
        if gcd(a,b,c)==1:yield form(a,b,c)
    for t in product(range(-2,3),repeat=6):
        a,b,c,d,e,f=t
        if next((v for v in t if v),0)<1 or gcd(*t)>1:continue
        if 4*a*d*f+b*c*e==a*e*e+d*c*c+f*b*b: continue
        yield quad(t)
def worst(gain,b,a):
    S={(0,0):(0,())}
    for j in range(a):
        N={}
        for (y,z),(t,p) in S.items():
            for x in ((0,2) if j<b else range(4)):
                m=t+gain[x,y,z]*T[j]
                if (x,y) not in N or N[x,y][0]>m:
                    N[x,y]=m,p+((x,y,z),)
        S=N
    return min(S.values())
q=Q(1076085,10**6)
M=6*q.numerator**15*q.denominator**14
T=[int(M/q**j) for j in range(16)]
W=[int(M*(q**14/3-1/q)),int(M*(q**9/2-q**14/3)),int(M*(1-q**9/2))]
terms=list(product(range(4),repeat=3))
def paths(L):
    cons=[]
    s=len(L)
    H=[int(M*u) for _,d,u,f in L]
    row=[[0]*3+H]
    obj=W+[2*M*a-M*M*d for a,(_,d,u,f) in zip(H,L)]
    weights=[0]*s
    for j in range(1000):
        gain={p:sum(w*f[p] for w,(_,d,u,f) in zip(weights,L)) for p in terms}
        new=[]
        for k,(b,a) in enumerate([(9,14),(9,15),(10,15)]):
            val,p=worst(gain,b,a)
            if j and val>=sol[k]: continue
            cons.append((k,p))
            new.append([int(k==i) for i in range(3)]+[-sum(T[j]*f[z] for j,z in enumerate(p)) for _,_,_,f in L])
        if not new:
            print('paths',len(cons),'rounds',j,'value',2*10**14+(-sum(a*b for a,b in zip(sol,obj))*10**14)//(D*M*M),[(x[0],w*10**6//weights[0]) for x,w in zip(L,weights) if w],flush=True)
            mass=dict.fromkeys(terms,0)
            for i,(_,p) in enumerate(cons):
                v=-du.get(s+4+i,0)
                if v:
                    for j,z in enumerate(p): mass[z]+=v*T[j]
            def red(t):
                _,d,u,f=t
                return sum(mass[z]*v for z,v in f.items())-M*M*d*D+int(u*M)*(2*M*D+du[s+3])
            if any(red(t)>0 for t in L):raise RuntimeError('dual')
            return red
        if j:
            sol,D,it,du=gen.send(new)
        else:
            gen=lp(row+new,[M,0,0,0],obj)
            sol,D,it,du=next(gen)
        weights=sol[3:]
    raise RuntimeError('too many cuts')
if __name__=='__main__':
    L=[form(1,*x) for x in ((0,0),(-1,0),(0,-1),(-1,-1),(-1,1),(1,-1))]
    E=list(extra())
    for k in range(40):
        red=paths(L)
        choice=max(E,key=red)
        if red(choice)<=0:
            print("no positive reduced cost",sum(u[1]==1 for u in E),"linear",sum(u[1]==2 for u in E),"quadratic",q)
            break
        print('add',choice[0],flush=True)
        L.append(choice)
