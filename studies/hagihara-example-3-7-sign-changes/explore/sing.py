import mpmath as mp
mp.mp.dps=40
alpha=[r for r in mp.polyroots([1,-24,3,1]) if mp.re(r)<0][0]
print("alpha",alpha)
for t in [mp.mpf(-1)/2, mp.mpf(-1)/4, mp.mpf(-4)/25, mp.mpf(-151)/1000, alpha-mp.mpf('1e-4'), alpha+mp.mpf('1e-3')]:
    taus=mp.polyroots([2*t,1+t,0,-1])
    phi=lambda y:(1+y)*(1+y+t*y*y)
    print("t=",mp.nstr(t,10))
    for tau in taus:
        rho=tau/phi(tau)
        print("   tau",mp.nstr(tau,12),"rho",mp.nstr(rho,12),"|rho|",mp.nstr(abs(rho),12),"arg/pi",mp.nstr(mp.arg(rho)/mp.pi,8))
