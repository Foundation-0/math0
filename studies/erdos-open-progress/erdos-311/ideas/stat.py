"""Exact finite search by constraint generation at a rational test point.

A column is the payoff vector for a set of shortest paths and an extreme
choice of the duration masses. An integer simplex on the generated columns
returns the next pricing weights. Displayed numbers are floored at 10^-9.
"""
from math import lcm
from fractions import Fraction as R
from itertools import product
from functools import cache
import sys

def rnd(q,d=10**9): return (q*d).__floor__()
def fm(q): return str(rnd(q)).zfill(9)

def solve(forms,q,c,minq,maxq,steps=1000):
    rat=[q**(-k) for k in range(18)]
    p9=(R(1,2)-rat[10])/(rat[9]-rat[10])
    m14=(R(1,3)-rat[15])/(rat[14]-rat[15])
    a16=max(0,-q*m14); b16=min(1-p9,q*(p9-m14), (1-minq**15/3)/(1-1/q),q*((maxq**14/3-1/maxq)/(1-1/q)-m14))
    if b16<a16: raise ValueError((a16,b16))
    def generate(p16):
        p14=m14+p16/q
        return ((9,14,p14),(9,15,p9-p14),(10,15,1-p9-p16),(10,16,p16))
    types=[generate(x) for x in [a16,b16]]
    print("Types",[[fm(f) for d,r,f in t] for t in types])
    size=len(forms)
    D=max(map(len,forms))-1
    costs=[1-c*q**(2-len(f)) for f in forms]
    # This common scale is exact for all the discounts and matrix entries.
    rd=lcm(*(x.denominator for x in costs+rat),
           *((r*w*(1-1/q)).denominator for r in rat for t in types for _,_,w in t))
    @cache
    def zeros(row):
        return tuple(j for j,f in enumerate(forms) if sum(x*a for x,a in zip(row,f))==0)
    @cache
    def arrows(state,level):
        return tuple(((x,*state[:D-1]),zeros((x,*state))) for x in ([0,2] if level==1 else range(4)))
    def price(weights):
        @cache
        def wt(zs): return sum(weights[j] for j in zs)
        allpaths={}
        for i,j,_ in types[0]:
            dp={(0,)*D:(0,())}
            for k in range(j):
                nd={}
                for state,(score,path) in dp.items():
                    for ns,zs in arrows(state,1+(k>=i)):
                        v=score+wt(zs)*rnd(rat[k],rd)
                        if ns not in nd or nd[ns][0]>v: nd[ns]=(v,path+(zs,))
                dp=nd
            best,path=min(dp.values())
            vs=[0]*size
            for k,zs in enumerate(path):
                for z in zs: vs[z]+=rat[k]
            allpaths[i,j]=vs
        cols=[[rnd(1-costs[s]+(1-1/q)*sum(w*allpaths[i,j][s] for i,j,w in typ),rd) for s in range(size)] for typ in types]
        return min((sum(x*y for x,y in zip(col,weights)),col,k) for k,col in enumerate(cols))
    vals=[[int(i==j) for i in range(size)] for j in range(size)]
    denom=1
    rows=[[int(i==j) for i in range(size)] for j in range(size)]
    basic=[0]*size
    for step in range(steps):
        ps=[sum(t*u for t,u in zip(basic,col)) for col in zip(*rows)]
        ps0=ps if sum(ps) else [1]*size
        r1,col,k=price(ps0)
        rc=denom-sum(a*b for a,b in zip(ps,col))
        if step>0 and step%50==0: print("step",step,"est",fm(R(r1,sum(ps0)*rd)-1),"ceil",fm(R(denom,rd*sum(ps0))-1),flush=True)
        if rc<=0:
            print("final",step,fm(R(r1,sum(ps)*rd)-1),fm(R(denom,rd*sum(ps))-1),k)
            print([(f,fm(R(x,sum(ps)))) for x,f in zip(ps,forms) if x])
            break
        vals.append(col)
        while True:
            rc,index=max((denom*int(i>=size)-sum(a*b for a,b in zip(ps,x)),i) for i,x in enumerate(vals))
            if rc<=0: break
            col=vals[index]
            factor=[sum(x*y for x,y in zip(row,col)) for row in rows]
            leaving=min((R(sum(row),x),r) for r,(row,x) in enumerate(zip(rows,factor)) if x>0)[1]
            sr=rows[leaving]
            pivot=factor[leaving]
            basic[leaving]=int(index>=size)
            rows=[sr if i==leaving else [(x*pivot-y*factor[i])//denom for x,y in zip(row,sr)] for i,row in enumerate(rows)]
            denom=pivot
            ps=[sum(t*u for t,u in zip(basic,col)) for col in zip(*rows)]
    else: raise RuntimeError("iteration limit")
    return ps,forms

if __name__=='__main__':
    forms0=[(1,),(1,-1),(1,0,-1),(1,-1,-1),(1,-1,1),(1,1,-1)]
    forms=forms0[:]
    if len(sys.argv)>1:
        forms.extend((1,)+v for d in range(1,int(sys.argv[1])+1) for v in product([0,1,-1],repeat=d) if v[-1] and (1,)+v not in forms and -1 in v)
    q=R(sys.argv[2] if len(sys.argv)>2 else "1.07607351984");c=R(sys.argv[3] if len(sys.argv)>3 else "0.81272439812448")
    solve(forms,q,c,R("1.075"),R("1.077"))
