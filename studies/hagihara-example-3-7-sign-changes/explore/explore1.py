import sympy as sp
t,y,z,w,n,lam=sp.symbols('t y z w n lam')
phi=sp.expand((1+y)*(1+y+t*y**2))
# check f(n)=[y^n]phi^n
def f(N):
    return sp.expand(sum(t**k*sp.binomial(2*N-k,N+k)*sp.binomial(N,k) for k in range(N//2+1)))
for N in range(12):
    c=sp.expand(phi**N).coeff(y,N)
    assert sp.expand(c-f(N))==0
print("coef ok")
g=sp.expand(y*sp.diff(phi,y)-phi); print("g=",g)
print("disc_y g=",sp.factor(sp.discriminant(g,y)))
# char poly of recurrence from limits
p2=-(t**2-22*t+1)/(4*t); p1=(11*t**2-11*t+2)/(2*t); p0=(4*t-1)*t/4
cp=sp.together(lam**3-p2*lam**2-p1*lam-p0)
print("charpoly num:",sp.factor(sp.numer(cp)))
# polynomial whose roots are phi(tau)/tau over roots tau of g
res=sp.resultant(g, lam*y-phi, y)
print("res:",sp.factor(res))
print("disc charpoly:",sp.factor(sp.discriminant(sp.numer(cp),lam)))
