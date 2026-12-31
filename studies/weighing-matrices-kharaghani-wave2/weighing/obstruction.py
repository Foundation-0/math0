"""Exact small support and row-sum tests at prime block orders."""
from itertools import combinations


def require(t):
    if not t:
        raise ArithmeticError('support obstruction failed')


def subgroup(m,p):
    h = {x for x in range(1,m) if pow(x,p,m)==1}
    require(len(h)==p)
    return h


def odd_action(m,p,d):
    h = subgroup(m,p)
    # Each noncentral zero orbit has p members. At most one can occur.
    for orbits in range(d//p+1):
        require(orbits<=1)
        centers = d-orbits*p
        if centers>4:
            continue
        if not orbits:
            require(centers==4 and (4*m-d)%(p*p)!=0)
            continue
        # Move the unique long zero orbit to H by common decimation.
        for include in range(2):
            if not 0<=centers-include<=3:
                continue
            z = h|({0} if include else set())
            require(any(sum((i+s)%m in z for i in z)%2
                        for s in range(1,m)))


def reflection(m):
    # Exactly one zero center and one opposite pair missing in two rows.
    # Enumerate the choices, normalizing the radius to 1.
    count = 0
    for center in range(4):
        for holes in combinations(range(4),2):
            for odd in (False,True):
                a = [[1]*m for _ in range(4)]
                a[center][0] = 0
                if odd:
                    for s in range(1,m//2+1):
                        a[center][-s] = -1
                for i in holes:
                    a[i][1] = a[i][-1] = 0
                require(any(sum(x[j]*x[(j+s)%m] for x in a for j in range(m))%4
                            for s in range(1,m)))
                count += 1
    require(count==48)


for m,primes in [(41,[5]),(43,[3,7]),(47,[23])]:
    reflection(m)
    for p in primes:
        for d in (4,5):
            odd_action(m,p,d)
print('Common signed multipliers excluded at 164/159, 172/167 and 188/183')
print('Odd prime factors of common multiplier order excluded at 164/160, 172/168 and 188/184')
