import mpmath as mp, sys
mp.mp.dps=60
from fractions import Fraction
from math import comb
def a(n,t):
    a0 = -t**2*(n + 1)*(n + 2)*(4*t - 1)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 6*t**3 - 123*t**2 + 12*t + 6)
    a1 = -2*(n + 2)*(22*n**2*t**5 - 550*n**2*t**4 + 598*n**2*t**3 - 140*n**2*t**2 - 10*n**2*t + 4*n**2 + 99*n*t**5 - 2244*n*t**4 + 2394*n*t**3 - 522*n*t**2 - 57*n*t + 18*n + 105*t**5 - 2124*t**4 + 2244*t**3 - 468*t**2 - 63*t + 18)
    a2 = 2*n**3*t**5 - 92*n**3*t**4 + 1064*n**3*t**3 - 178*n**3*t**2 - 38*n**3*t + 2*n**3 + 14*n**2*t**5 - 623*n**2*t**4 + 6980*n**2*t**3 - 1093*n**2*t**2 - 272*n**2*t + 14*n**2 + 32*n*t**5 - 1403*n*t**4 + 14996*n*t**3 - 2167*n*t**2 - 638*n*t + 32*n + 24*t**5 - 1050*t**4 + 10500*t**3 - 1362*t**2 - 492*t + 24
    a3 = 2*t*(n + 3)*(2*n + 5)*(2*n*t**3 - 48*n*t**2 + 6*n*t + 2*n + 4*t**3 - 75*t**2 + 6*t + 4)
    return a0,a1,a2,a3
def fdef(N,t): return sum(t**k*comb(2*N-k,N+k)*comb(N,k) for k in range(N//2+1))
def firstneg(tq,limit):
    t=mp.mpf(tq.numerator)/tq.denominator
    f=[mp.mpf(fdef(N,tq).numerator)/fdef(N,tq).denominator for N in range(3)]
    for N in range(3): 
        if f[N]<=0: return N
    # rescale to avoid overflow: store g_n = f_n * s^n
    for n in range(0,limit):
        a0,a1,a2,a3=a(n,t)
        nxt=-(a0*f[-3]+a1*f[-2]+a2*f[-1])/a3
        f.append(nxt); 
        if nxt<=0: return n+3
        if len(f)>4: f.pop(0)
    return None
for tq in [Fraction(-1,2),Fraction(-1,4),Fraction(-4,25),Fraction(-17,100),Fraction(-33,200),Fraction(-31,200),Fraction(-153,1000),Fraction(-152,1000),Fraction(-151,1000)]:
    print(tq, float(tq), firstneg(tq,200000),flush=True)
