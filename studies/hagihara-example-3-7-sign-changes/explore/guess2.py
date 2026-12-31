import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
from math import comb
import sys
def f(N):  # list of int coeffs in t
    c=[0]*(N//2+1)
    for k in range(N//2+1): c[k]=comb(2*N-k,N+k)*comb(N,k)
    return c
NMAX=90
F=[f(N) for N in range(NMAX+4)]
def trial(d,e,order=3):
    unk=[(j,i,l) for j in range(order+1) for i in range(d+1) for l in range(e+1)]
    rows=[]
    for N in range(0,NMAX):
        coeffs={}
        for idx,(j,i,l) in enumerate(unk):
            for deg,c in enumerate(F[N+j]):
                if c: 
                    r=coeffs.setdefault(deg+l,{})
                    r[idx]=r.get(idx,0)+c*N**i
        for deg,row in coeffs.items():
            rows.append([QQ(row.get(k,0)) for k in range(len(unk))])
    M=DomainMatrix(rows,(len(rows),len(unk)),QQ)
    ns=M.nullspace()
    return unk,ns
for order in (3,4):
 for tot in range(2,16):
  for d in range(1,tot):
    e=tot-d
    if (order+1)*(d+1)*(e+1)>300: continue
    unk,ns=trial(d,e,order)
    k=ns.shape[0]
    print(order,d,e,len(unk),k,flush=True)
    if k:
        v=ns.to_Matrix().row(0)
        t,n=sp.symbols('t n')
        den=sp.ilcm(*[sp.fraction(x)[1] for x in v]); v=[x*den for x in v]
        for j in range(order+1):
            a=sum(v[unk.index((j,i,l))]*n**i*t**l for i in range(d+1) for l in range(e+1))
            print('a%d ='%j,sp.factor(a))
        sys.exit()
