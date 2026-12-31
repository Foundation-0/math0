import sympy as sp
t,z,w,lam=sp.symbols('t z w lam')
P=sp.expand(t*z*w**3+(1+t)*z*w**2+(2*z-1)*w+z)
D=sp.factor(sp.discriminant(P,w)); print("disc_w P =",D)
cp=4*lam**3*t + lam**2*t**2 - 22*lam**2*t + lam**2 - 22*lam*t**2 + 22*lam*t - 4*lam - 4*t**3 + t**2
print("charpoly reversed z:",sp.factor(sp.expand(z**3*cp.subs(lam,1/z))))
