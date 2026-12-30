import sympy as sp
t,y,lam=sp.symbols('t y lam')
phi=sp.expand((1+y)*(1+y+t*y**2)); g=sp.expand(y*sp.diff(phi,y)-phi)
chi=4*t*lam**3+(t**2-22*t+1)*lam**2-(22*t**2-22*t+4)*lam-4*t**3+t**2
E=sp.expand(y**3*chi.subs(lam,phi/y))
q,r=sp.div(sp.Poly(E,y),sp.Poly(g,y))
print("rem",r); print("K",sp.factor(q.as_expr()))
print(sp.Poly(q.as_expr(),y,t).coeffs()[:5])
