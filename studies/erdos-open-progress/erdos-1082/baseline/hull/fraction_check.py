"""Prove forced tail bounds by rational interval estimates."""
from fractions import Fraction as R


def incompatible(level, lower, upper, mass, q, b):
    if lower < 0 or upper < lower or not 0 <= level <= R(1,4) or mass < 0:
        raise ValueError("bad interval")
    f = 1-upper
    if f <= 0:
        return False
    j = (b-lower*level-mass)/f
    if j < 0:
        return True
    e = b/f
    T = upper/f
    L = max(f/4-level, ((1-level)/(1+level))**2/4-upper/4-2*j/(1+level))-q-upper
    if T >= R(2,9) or L <= 0:
        return False
    loss = max(0, q+upper+3*e+2*j-(1-R(9,2)*T)*L)
    return 1-3*T-R(3,4)*T*T > (6*e+j)/L + (level*j+loss**2)/(L*L)


def exact_n(n):
    k = n*1009//3000
    if 3*k<=n:
        return []
    q = R(3*k-n+1,n)
    b = q-R(3*(n-2*k-1),n*n)
    bound = 0
    mass = R(0)
    out = []
    for i in range(n//4,-1,-1):
        level = R(i,n)
        lo = R(bound,n)
        if lo*level+mass>b:
            return out
        while bound*6<n and incompatible(level,lo,R(bound,n),mass,q,b):
            bound += 1
        out.append(bound)
        if R(bound,n)*level+mass>b:
            return out
        mass += R(bound,n*n)
    raise ArithmeticError(n)


def asymptotic():
    q,b = R(11,1000),R(9050,10**6)
    bounds = []
    mass = R(0)
    bound = 0
    for i in range(19,0,-1):
        level = R(i,100)
        lo = R(bound,1000)
        while bound<150 and incompatible(level,lo,R(bound+1,1000),mass,q,b):
            bound += 1
        bounds.append(bound)
        if mass+level*R(bound,1000)>b:
            return bounds
        mass += R(bound,100000)
    raise ArithmeticError("infinite range")


if __name__ == '__main__':
    for n in range(4,500):
        print(n,*exact_n(n))
    print('large',*asymptotic())
