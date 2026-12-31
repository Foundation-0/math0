import sympy as sp
t,y,n=sp.symbols('t y n')
phi=sp.expand((1+y)*(1+y+t*y**2)); dphi=sp.diff(phi,y)
a0 = -t**2*(n + 1)*(n + 2)*(4*t - 1)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 6*t**3 - 123*t**2 + 12*t + 6)
a1 = -2*(n + 2)*(22*n**2*t**5 - 550*n**2*t**4 + 598*n**2*t**3 - 140*n**2*t**2 - 10*n**2*t + 4*n**2 + 99*n*t**5 - 2244*n*t**4 + 2394*n*t**3 - 522*n*t**2 - 57*n*t + 18*n + 105*t**5 - 2124*t**4 + 2244*t**3 - 468*t**2 - 63*t + 18)
a2 = 2*n**3*t**5 - 92*n**3*t**4 + 1064*n**3*t**3 - 178*n**3*t**2 - 38*n**3*t + 2*n**3 + 14*n**2*t**5 - 623*n**2*t**4 + 6980*n**2*t**3 - 1093*n**2*t**2 - 272*n**2*t + 14*n**2 + 32*n*t**5 - 1403*n*t**4 + 14996*n*t**3 - 2167*n*t**2 - 638*n*t + 32*n + 24*t**5 - 1050*t**4 + 10500*t**3 - 1362*t**2 - 492*t + 24
a3 = 2*t*(n + 3)*(2*n + 5)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 4*t**3 - 75*t**2 + 6*t + 4)
A=[a0,a1,a2,a3]
# Laurent ansatz: Q = sum_{i=-s}^{m} q_i y^i ; multiply identity by y^s
for s in range(0,3):
  m=6
  q=sp.symbols('q0:%d'%(m+s+1))
  Q=sum(q[i]*y**(i-s) for i in range(m+s+1))
  expr=sp.expand((sum(A[j]*phi**j*y**(3-j) for j in range(4)) - (y*sp.diff(Q,y)*phi+(n+1)*Q*dphi*y-(n+3)*Q*phi))*y**s)
  eqs=sp.Poly(expr,y).all_coeffs()
  sol=sp.solve(eqs,q,dict=True)
  print(s,"solutions:",len(sol))
  if sol:
    for k,v in sol[0].items(): print(k,'=',sp.factor(v))
    break
