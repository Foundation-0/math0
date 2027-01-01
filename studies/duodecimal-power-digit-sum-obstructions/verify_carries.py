"""Radix multiplicities, local lifting and the first Witt addition coordinate."""
from itertools import product
from math import gcd

BASES = (6, 10, 12, 15, 18, 20, 24, 30, 36, 48)


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def weight(n, b):
    s = 0
    while n:
        n, d = divmod(n, b)
        s += d
    return s


def possible(b, n):
    if n == 0:
        return {0}
    # Ascending sums of powers allow repeated terms, including units.
    ways = [{0}] + [set() for _ in range(n)]
    coin = 1
    while coin <= n:
        for i in range(coin, n+1):
            ways[i].update(1+x for x in ways[i-coin])
        coin *= b
    for i, row in enumerate(ways):
        require(row == set(range(weight(i,b), i+1, b-1)), (b,i))
    return sum(map(len, ways))


def local(b):
    fac = {}
    for p in (2, 3, 5):
        if b % p:
            continue
        a, rem = 0, b
        while rem % p == 0:
            a, rem = a+1, rem//p
        fac[p] = a
    count = 0
    for k in range(2, 14):
        for values in product(range(k), repeat=len(fac)):
            solutions = set(range(k))
            congruences = []
            feasible = True
            for a, v in zip(fac.values(), values):
                solutions = {t for t in solutions if (a*t+v) % k == 0}
                g = gcd(a,k)
                if v % g:
                    feasible = False
                    continue
                m = k//g
                r = -(v//g)*pow(a//g,-1,m) % m
                congruences.append((r,m))
            for r,m in congruences:
                for s,n in congruences:
                    feasible &= (r-s) % gcd(m,n) == 0
            require(bool(solutions) == feasible, (b,k,values))
            count += 1
    return count


def carries(b):
    for mass in range(2*b+2):
        for i in range(mass+1):
            for j in range(mass-i+1):
                c = (i,j,mass-i-j)
                n = sum(z*b**a for a,z in enumerate(c))
                outgoing = total = 0
                for z in c:
                    outgoing = (outgoing+z)//b
                    total += outgoing
                while outgoing:
                    outgoing //= b
                    total += outgoing
                require(mass-weight(n,b) == (b-1)*total, (b,c))
                require(bool(total) == (max(c) >= b), (b,c))
    require(b+b**2 == (b+1)*b and weight(b+b**2,b) == 2, b)
    require(weight(b**3,b) == 1 and weight((b**2+1)**2,b) == 4, b)


def witt():
    for p in (2,3,5):
        for r in range(4*p**2):
            d = r % p
            second = (r-r**p)//p
            correction = (d-d**p)//p
            require((second-correction-r//p) % p == 0, (p,r))
        for x,y in product(range(p), repeat=2):
            correction = (x**p+y**p-(x+y)**p)//p
            require((x+y)**p+p*correction == x**p+y**p, (p,x,y))
        for k in range(2,14):
            for a in range(p):
                actual = {pow(a+p*t,k,p*p) for t in range(p)}
                predicted = {(a**k+p*k*a**(k-1)*t) % (p*p) for t in range(p)}
                require(actual == predicted, (p,k,a))
                if k % p == 0:
                    require(len(actual)==1, (p,k,a))
    print("Witt correction and local power lifts passed")


if __name__ == "__main__":
    for base in BASES:
        carries(base)
        print("base",base,"length pairs",possible(base,3*base),"local systems",local(base))
    witt()
