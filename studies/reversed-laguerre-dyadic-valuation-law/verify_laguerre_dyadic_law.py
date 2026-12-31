from functools import cache
from itertools import product
from math import comb, prod
def fall(b,j): return prod(b-i for i in range(j))
def v(x): return (x & -x).bit_length()-1 if x else None
def test(a,b,H):
    def check(ok):
        if not ok: raise ArithmeticError((a,b,H))
    r = len(H)
    n = r+1+v(fall(a,r+1)*fall(b,r+1)*prod(H))
    U = (a-r-1)*(b-r-1)
    c = [comb(a,j)*fall(b,j) for j in range(a+1)]
    shifts = [(sum(i*h for i,h in zip(I,H)), (-1)**(r-sum(I)))
              for I in product((0,1), repeat=r)]
    @cache
    def f(x):
        return sum(s*sum(t*(2*(x+d))**j for j,t in enumerate(c)) for d,s in shifts)
    for x,d in product(range(-2,3), (1,2,-3,4,6,8,64)):
        z, k = f(x+d)-f(x), n+v(d)
        check(z%(1<<k)==0 and (v(z)==k)==(U*(d+sum(H))%2==0))
    if U%2:
        d = 1+sum(H)%2
        check((f(d)-f(0))%(2*d*(1<<n))==0)
        if sum(H)%2: return
    for i in range(1+U%2):
        def g(x): return f(i+(1+U%2)*x)
        for t in (-17,0,9):
            m, x = 1<<(n+U%2), 0
            y = g(0)+m*t
            for k in range(12):
                x += ((y-g(x))//m%2)<<k
                m *= 2
                check((y-g(x))%m==0)
                if k<5: check([z for z in range(2<<k) if (y-g(z))%m==0]==[x])
for a,b in product(range(1,13), range(-4,13)):
    for H in ((),(1,),(2,),(-3,2),(1,3),(1,-2,4),(1,2,3,4),(-3,1,2,4,5)):
        if len(H)<a and (b<0 or len(H)<b): test(a,b,H)
print("OK")
