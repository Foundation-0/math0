import sympy as sp
t,n=sp.symbols('t n')
def f(N):
    return sp.Poly(sum(t**k*sp.binomial(2*N-k,N+k)*sp.binomial(N,k) for k in range(N//2+1)),t)
F=[f(N) for N in range(60)]
for d in range(1,4):
  for e in range(1,6):
    unk=[(j,i,l) for j in range(4) for i in range(d+1) for l in range(e+1)]
    rows=[]
    for N in range(0,55):
        # sum_j sum_{i,l} c n^i t^l f(N+j)
        coeffs={}
        for idx,(j,i,l) in enumerate(unk):
            p=F[N+j]*sp.Poly(t**l,t)*(N**i)
            for (deg,),c in p.terms():
                coeffs.setdefault(deg,{})[idx]=coeffs.setdefault(deg,{}).get(idx,0)+c
        for deg,row in coeffs.items():
            rows.append([row.get(k,0) for k in range(len(unk))])
    M=sp.Matrix(rows)
    ns=M.nullspace()
    print(d,e,len(unk),len(ns),flush=True)
    if ns:
        v=ns[0]; den=sp.ilcm(*[sp.fraction(x)[1] for x in v]); v=[x*den for x in v]
        g=sp.igcd(*[int(x) for x in v if x!=0]); v=[x/g for x in v]
        for j in range(4):
            a=sum(v[unk.index((j,i,l))]*n**i*t**l for i in range(d+1) for l in range(e+1))
            print('a%d ='%j,sp.factor(a))
        raise SystemExit
