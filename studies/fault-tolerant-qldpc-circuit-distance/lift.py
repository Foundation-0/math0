"""Lift minimal projected logicals by solving their readout constraints."""
import sys
from distance import read,sector,run,bits
def options(c,ticks,side,cols,pair,T):
    n=c['n'];x=c['hx'];z=c['hz']
    S,H=(x,z) if side=='X' else (z,x)
    off=0 if side=='X' else len(x)
    opp=len(x)-off
    D=len(ticks)
    ans={0:{}}
    for _,s,l,a in cols:ans[s]={}
    before=[[sum(1<<i for i,h in enumerate(H) if q in h and T[opp+i][q]>t) for q in range(n)] for t in range(D+2)]
    for q in range(n):
        for t in range(D+1,-1,-1):
            f=[t,[q],side]
            if t and t<=D:
                for a,b in ticks[t-1]:
                    if q in (a,b):
                        f=[t,[a,b],side+'I' if q==a else 'I'+side]
            ans[pair(1<<q)[0]].setdefault(before[t][q],f)
    for i,h in enumerate(S,off):
        r=m=0
        for q in sorted(h,key=T[i].get,reverse=True):
            t=T[i][q]
            a,b=(n+i,q) if side=='X' else (q,n+i)
            ans[pair(m)[0]].setdefault(r,[t,[a,b],side+'I' if a>q else 'I'+side])
            m^=1<<q;r^=before[t][q]
    for i in range(len(H)): ans[0][1<<i]=[D+1,[n+opp+i],side]
    return [ans[s] for _,s,l,a in cols],ans[0]
def lift(F,opts,zero,budget):
    A={0:[]};B={0:[]}
    for j in sorted(F,key=lambda j:-len(opts[j])):
        if len(A)>len(B):A,B=B,A
        A={a^b:v+[w] for a,v in A.items() for b,w in opts[j].items()}
    for k in range(budget+1):
        for a,x in A.items():
            for b,y in B.items():
                r=a^b
                if r.bit_count()==k:
                    return x+y+[zero[1<<i] for i in bits(r)]
    return None
def evaluate(slug,f,side,cap,verbose=True):
    c,t,p=read(slug,f)
    cols,pair,T=sector(c,t,p,side)
    opts,zero=options(c,t,side,cols,pair,T)
    paths,stat=run(cols,cap,0)
    best=None
    hist={}
    for F in paths:
        k=len(F);hist[k]=hist.get(k,0)+1
        if best and k>=len(best):continue
        v=lift(F,opts,zero,(len(best)-1 if best else cap)-k)
        if v:best=v
    if verbose:print(slug,f,side,stat,hist,len(best) if best else '-',best,flush=True)
    return hist,best
if __name__=='__main__':
    for side in 'XZ':
        evaluate(sys.argv[1],None if sys.argv[2]=='-' else sys.argv[2],side,int(sys.argv[3]))
