"""Translation-invariant trial LP, using integers throughout.
Scale record heights as q^i and expose primes p∈(q^-1,1].
Treat each successive record's row with weight q^-i.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, ceil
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
        add=yield sol,div,n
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

def optimize(forms, q=Q(269,250), levels=3, trace=True):
    if q <= 1:
        raise ValueError("q must exceed one")
    W=max(map(len,forms))-1
    def gate(j):
        h=0
        while q**(h+1)<=j: h+=1
        return q**h/j,h
    phases=sorted((gate(j)[0],j,gate(j)[1]) for j in range(1,levels+1))
    costs=[v-(phases[i-1][0] if i else 1/q) for i,(v,j,h) in enumerate(phases)]
    n=phases[next(i for i,(v,j,h) in enumerate(phases) if j==levels)][2]+1
    weights=[q**-i for i in range(n)]
    tail=q**(1-n)/(q-1)
    arch=[q**(2-len(f)) for f in forms]
    total=[tail+sum(weights)]*len(forms)
    T=ceil((sum(weights)+tail)/min(arch)) + 1
    base=[T*a for a in arch]
    denom=lcm(*(x.denominator for x in base+weights+arch+total+[tail]+costs))
    base,arch,weights,costs,total=[[int(x*denom) for x in line] for line in [base,arch,weights,costs,total]]
    L=lcm(*range(1,levels+1))
    labels=[[0]]
    for i in range(1,levels):
        labels.append(sorted(set(labels[-1]+[x+L//i for x in labels[-1]])))
    stages=[[sum(j*p<=q**i for j in range(1,levels+1)) for i in range(n)] for p,j,h in phases]
    alphabet=labels[-1]
    blocks=[]
    for vals in product(alphabet, repeat=W+1):
        if vals[0]!=0 or any(vals[1:]):
            zero=tuple(i for i,f in enumerate(forms) if sum(x*y for x,y in zip(vals,f))==0)
        else: zero=tuple(range(len(forms)))
        blocks.append((vals,zero))
    zeros=dict(blocks)
    def payoff(x):
        zmap={v:sum(x[i] for i in z) for v,z in blocks}
        res=[]
        for stage in stages:
            states={(0,)*W:(0,())}
            for i,h in enumerate(stage):
                if h==levels: break
                new={}
                for y,(value,seq) in states.items():
                    for a in labels[h]:
                        t=(a,)+y
                        cost=value+weights[i]*zmap[t]
                        if t[:-1] not in new or new[t[:-1]][0]>cost:
                            new[t[:-1]]=(cost,seq+(t,))
                states=new
            seq=min(states.values())[1]
            val=[u-v for u,v in zip(base,total)]
            for i,t in enumerate(seq):
                for k in zeros[t]: val[k]+=weights[i]
            res.append(val)
        return res
    nf=len(forms)
    def constr(i,pa):
        v=[-x for x in pa]+[int(i==j)*denom for j in range(levels)]
        d=gcd(*v)
        return [z//d for z in v]
    init=payoff([1]*nf)
    A=[arch+[0]*levels]+[constr(i,pa) for i,pa in enumerate(init)]
    b=[denom]+[0]*levels
    c=[0]*nf+costs
    gen=lp(A,b,c)
    x,d,nit=next(gen)
    for it in range(10000):
        x0=x[:nf]
        g=gcd(*x0)
        if g==0: raise ValueError('empty')
        v=[k//g for k in x0]
        pa=payoff(v)
        score=Q(T*(q-1)/q)-Q(sum(rate*sum(k*l for k,l in zip(val,v)) for rate,val in zip(costs,pa)),denom*sum(k*l for k,l in zip(arch,v)))
        estimate=Q(T*(q-1)/q)-Q(sum(k*l for k,l in zip(costs,x[nf:])),denom*d)
        if trace and (it<10 or it%10==0): print(it,nit,int(estimate*10**12),int(score*10**12),d.bit_length(),flush=True)
        new=[]
        for i,r in enumerate(pa):
            a=constr(i,r)
            if sum(k*l for k,l in zip(a,x))>0: new.append(a)
        if not new: break
        x,d,nit=gen.send(new)
    else:
        raise ValueError("Cutting planes did not converge")
    if score != estimate:
        raise ValueError("Dual/primal mismatch")
    print(it,nit,int(estimate*10**16),int(score*10**16),d.bit_length(),flush=True)
    for i,e in enumerate(v):
        if e:print(forms[i],e*1000000//v[0])
    return v,score

def family(w):
    return [(1,)]+[(1,)+s+(-1,) for i in range(2,w+1) for s in product([-1,0,1],repeat=i-2)]+[(1,)+s+(1,) for i in range(3,w+1) for s in product([-1,0,1],repeat=i-2) if -1 in s]

def recover(value, length=6):
    """Try degree <=5 in 250/269, clearing 269^5."""
    coeffs=[]
    for j in range(length):
        c=(value*pow(269, j+1-length, 250)+125)%250-125
        value=(value-c*269**(length-1-j))//250
        coeffs.append(c)
    if value:
        raise ValueError('Not a short polynomial')
    return coeffs


if __name__=='__main__':
    import sys
    width=int(sys.argv[1]) if len(sys.argv)>1 else 3
    q=Q(sys.argv[2]) if len(sys.argv)>2 else Q(269,250)
    levels=int(sys.argv[3]) if len(sys.argv)>3 else 3
    forms=family(width)
    v,score=optimize(forms,q,levels)
    if q==Q(269,250) and width==levels==3:
        print('Columns in order',forms)
        print('Rows of coefficients by increasing power of t=1/q')
        for row in zip(*(recover(k) for k in v)):
            print(row)
