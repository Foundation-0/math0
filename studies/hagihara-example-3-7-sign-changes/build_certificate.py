"""UNTRUSTED builder (sympy). Emits cert/hagihara_certificate.json in canonical JSON.
The trusted check is verify_conjectures_exact.py (stdlib only)."""
import json, sys, sympy as sp
sys.set_int_max_str_digits(0)
from fractions import Fraction
from math import comb
n,t,y,z,w,lam=sp.symbols('n t y z w lam')
def P(expr, vars_):
    p=sp.Poly(sp.expand(expr),*vars_)
    terms=sorted([[list(m),str(int(c))] for m,c in p.terms()])
    return {"vars":[str(v) for v in vars_],"terms":terms}
phi=(1+y)*(1+y+t*y**2)
g=2*t*y**3+(1+t)*y**2-1
p=t**3-24*t**2+3*t+1
L=3*t*w+1+t; M=1+t-6*t*w
chi=4*t*lam**3+(t**2-22*t+1)*lam**2-(22*t**2-22*t+4)*lam-4*t**3+t**2
Pw=t*z*w**3+(1+t)*z*w**2+(2*z-1)*w+z
a0 = -t**2*(n + 1)*(n + 2)*(4*t - 1)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 6*t**3 - 123*t**2 + 12*t + 6)
a1 = -2*(n + 2)*(22*n**2*t**5 - 550*n**2*t**4 + 598*n**2*t**3 - 140*n**2*t**2 - 10*n**2*t + 4*n**2 + 99*n*t**5 - 2244*n*t**4 + 2394*n*t**3 - 522*n*t**2 - 57*n*t + 18*n + 105*t**5 - 2124*t**4 + 2244*t**3 - 468*t**2 - 63*t + 18)
a2 = 2*n**3*t**5 - 92*n**3*t**4 + 1064*n**3*t**3 - 178*n**3*t**2 - 38*n**3*t + 2*n**3 + 14*n**2*t**5 - 623*n**2*t**4 + 6980*n**2*t**3 - 1093*n**2*t**2 - 272*n**2*t + 14*n**2 + 32*n*t**5 - 1403*n*t**4 + 14996*n*t**3 - 2167*n*t**2 - 638*n*t + 32*n + 24*t**5 - 1050*t**4 + 10500*t**3 - 1362*t**2 - 492*t + 24
a3 = 2*t*(n + 3)*(2*n + 5)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 4*t**3 - 75*t**2 + 6*t + 4)
q = [
 -2*t*(2*n + 5)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 4*t**3 - 75*t**2 + 6*t + 4),
 -2*n**2*t**5 + 44*n**2*t**4 + 88*n**2*t**3 + 34*n**2*t**2 - 10*n**2*t - 2*n**2 - 10*n*t**5 + 207*n*t**4 + 212*n*t**3 + 185*n*t**2 - 36*n*t - 10*n - 12*t**5 + 245*t**4 + 261*t**2 - 34*t - 12,
 2*t*(t + 1)*(2*n**2*t**3 - 48*n**2*t**2 + 6*n**2*t + 2*n**2 + 11*n*t**3 - 243*n*t**2 + 27*n*t + 11*n + 14*t**3 - 287*t**2 + 35*t + 12),
 2*n**2*t**6 - 28*n**2*t**5 - 468*n**2*t**4 - 80*n**2*t**3 - 10*n**2*t**2 + 12*n**2*t + 2*n**2 + 10*n*t**6 - 121*n*t**5 - 2092*n*t**4 - 307*n*t**3 - 61*n*t**2 + 50*n*t + 10*n + 12*t**6 - 123*t**5 - 2230*t**4 - 213*t**3 - 105*t**2 + 50*t + 12,
 t*(8*n**2*t**5 - 176*n**2*t**4 - 352*n**2*t**3 - 136*n**2*t**2 + 40*n**2*t + 8*n**2 + 38*n*t**5 - 756*n*t**4 - 1432*n*t**3 - 622*n*t**2 + 162*n*t + 38*n + 44*t**5 - 759*t**4 - 1330*t**3 - 691*t**2 + 150*t + 44),
 t**2*(5*n + 13)*(t + 1)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 4*t**3 - 75*t**2 + 6*t + 4),
 t**3*(2*n + 5)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 4*t**3 - 75*t**2 + 6*t + 4)]
Qy=sum(q[i]*y**i for i in range(7))
Kcof=sp.expand(g*(t**2*y**3 + 2*t**2*y**2 + t**2*y + 2*t*y**2 + 2*t*y + 4*t + y))
# alpha bracket: bisection with exact rationals on p
def pv(x): return x**3-24*x**2+3*x+1
lo,hi=Fraction(-1),Fraction(0)
for _ in range(64):
    mid=(lo+hi)/2
    if pv(mid)<0: lo=mid
    else: hi=mid
def fdef(N,tq): return sum(tq**k*comb(2*N-k,N+k)*comb(N,k) for k in range(N//2+1))
wit=[]
for (num,den,N) in [(-1,2,8),(-4,25,682),(-17,100,237),(-33,200,365),(-31,200,2114),(-153,1000,5290)]:
    v=fdef(N,Fraction(num,den))
    wit.append({"t":"%d/%d"%(num,den),"n_first_negative":N,"f_value":"%d/%d"%(v.numerator,v.denominator)})
cert={
 "schema":"hagihara-ex37-pringsheim-v1",
 "phi":P(phi,(y,t)), "g":P(g,(y,t)), "p":P(p,(t,)),
 "L":P(L,(w,t)), "M":P(M,(w,t)),
 "chi":P(chi,(lam,t)), "Pw":P(Pw,(z,w,t)),
 "recurrence":[P(a,(n,t)) for a in (a0,a1,a2,a3)],
 "telescoper_Q":[P(qq,(n,t)) for qq in q],
 "resultant_cofactor":P(Kcof,(y,t)),
 "alpha_bracket":["%d/%d"%(lo.numerator,lo.denominator),"%d/%d"%(hi.numerator,hi.denominator)],
 "beta_issue":"-200065405507/1099511627776",
 "hagihara_alpha_decimal_6":"-30129/200000",
 "witnesses":wit,
 "sanity_N":36,
}
s=json.dumps(cert,sort_keys=True,separators=(',',':'),ensure_ascii=True)
open('cert/hagihara_certificate.json','w').write(s+"\n")
print(len(s),"bytes", lo, hi)
