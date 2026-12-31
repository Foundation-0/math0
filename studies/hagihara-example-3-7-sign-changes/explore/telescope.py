import sympy as sp
t,y,n=sp.symbols('t y n')
phi=sp.expand((1+y)*(1+y+t*y**2)); dphi=sp.diff(phi,y)
for m in range(0,8):
    a=sp.symbols('a0:4'); q=sp.symbols('q0:%d'%(m+1))
    Q=sum(q[i]*y**i for i in range(m+1))
    expr=sp.expand(sum(a[j]*phi**j*y**(3-j) for j in range(4)) - (y*sp.diff(Q,y)*phi+(n+1)*Q*dphi*y-(n+3)*Q*phi))
    eqs=sp.Poly(expr,y).all_coeffs()
    unk=list(a)+list(q)
    M=sp.Matrix([[sp.expand(e).coeff(u) for u in unk] for e in eqs])
    ns=M.nullspace()
    print(m,len(ns))
    if ns:
        v=ns[0]
        den=sp.lcm([sp.denom(sp.together(x)) for x in v])
        v=[sp.factor(sp.together(x*den)) for x in v]
        g=sp.gcd_list([sp.expand(x) for x in v if x!=0])
        v=[sp.factor(sp.cancel(x/g)) for x in v]
        for u,x in zip(unk,v): print(u,'=',x)
        break
