"""Pulled-back depth gap already over Z2 with 8 base edges: H_X=[1|1], H_Z=[[1+x|1+x],[1|1]]."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from holo import *
from params import codepar_rows
B=(((0,),(0,0,1)),((0,),(0,0,1))); E=edges(B); P=paths(E)
import itertools
for volt in itertools.product(range(2),repeat=len(E)):
    if len({(e,a) for e,a in zip(E,volt)})<len(E): continue
    F=fibs(E,P,volt,lambda a,b:a^b,lambda a:a)
    if any(len(f)%2 for f in F): continue
    L=[(k,(c,g),(q,g^v)) for (k,c,q),v in zip(E,volt) for g in range(2)]
    qs=sorted({q for _,_,q in L}); row=lambda K:[sum(1<<qs.index(q) for k,c,q in L if k==K and c==d) for d in sorted({c for k,c,q in L if k==K})]
    print(volt,'base T=4',solve(E,4,list(P.values()),getmodel=False)[0],'pulled-back T=4,5',[solve(E,T,F,getmodel=False)[0] for T in(4,5)],
      'any T=4',solve(L,4,list(paths(L).values()),getmodel=False)[0],codepar_rows(len(qs),row('X'),row('Z'))); break
