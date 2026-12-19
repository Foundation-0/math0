"""Unitary divisor parametrization, bitset intersections, strong composite witnesses."""
import hashlib
import math


def primes(b):
    ok = [True]*(b+1)
    for j in range(2, b+1):
        if ok[j]:
            yield j
            for v in range(j*j,b+1,j):
                ok[v] = False


def primality_objection(z):
    if z % 2 == 0:
        return z != 2
    if z % 3 == 0:
        return z != 3
    e = z-1
    a = 0
    while not e & 1:
        e >>= 1
        a += 1
    w = pow(3, e, z)
    if w == 1 or w == z-1:
        return False
    for i in range(1, a):
        w = w*w % z
        if w == z-1:
            return False
    return True


def certifies(n, j):
    if n <= j or j <= 0 or n % j:
        return False
    # Strip only primes occurring in the shift. Exact valuation by powers.
    v = n-j
    mul = 1
    for p in (2,3,5):
        if j % p:
            continue
        exponent = 1
        power = p
        while v % (power*p) == 0:
            power *= p
            exponent += 1
        mul *= exponent+1
        v //= power
    if v == 1:
        return mul > j+2
    if 2*mul > j+2:
        return True
    if primality_objection(v):
        mul *= 4 - int(math.isqrt(v)**2 == v)
        return mul > j+2
    return False


def checks():
    bad = [(p*d+d, d) for d in [1,2,3,4,5,6,8,9,10,12,18,20,24]
           for p in [7,11,19,41]]
    bad.extend((5*(a*a+1),5) for a in [7,11,13,17,23,37,73,127])
    for n,j in bad:
        if certifies(n,j):
            raise ArithmeticError((n,j))
    for n,j in [(40,1),(13*19*4+4,4),(1000,8)]:
        if not certifies(n,j):
            raise ArithmeticError('positive test failed')
    return len(bad)


def scan():
    print("negative",checks(),flush=True)
    low, high = 10000001000000000000000, 10**30
    parts = [1]
    for p in primes(61):
        if p>13:
            parts += [p*d for d in parts]
    base = math.lcm(*range(1,16))
    big = parts[-1]*base
    total_j = high//big + 2
    offsets = (1,2,3,4,5,6,8,9,10,12,18,20,24)
    for j in offsets:
        if base % j or 4*sum(j % x == 0 for x in range(1,j+1)) < j+3:
            raise ArithmeticError('invalid crossing')
    if low-24 <= (24*2003)**2:
        raise ArithmeticError('cannot use complements')
    filters = []
    for p in primes(2003):
        if p<67:
            continue
        s = pow(big,p-2,p)
        row = sum(1 << (j*s % p) for j in offsets)
        height = 2 + total_j//p
        cycle = ((1 << (height*p))-1)//((1<<p)-1)
        filters.append((p,s,row*cycle))
    size = 0
    pool = []
    for a in parts:
        c = big//a
        start = c*((-2*pow(c,-1,a)) % a)
        lower = (low-start)//big + 1
        upper = (high-start)//big
        size += upper-lower+1
        alive = (1 << (upper+1)) - (1 << lower)
        for p,s,pattern in filters:
            alive &= ~(pattern >> (start*s % p))
        # Visit surviving indices from greatest to least.
        while alive:
            i = alive.bit_length()-1
            pool.append(start+i*big)
            alive ^= 1<<i
    print('modulus',big,'classes',len(parts),'integers',size,flush=True)
    pool.sort()
    sha = hashlib.sha256()
    freq = [0]*25
    last = []
    for n in pool:
        sha.update(b'%d\n' % n)
        for j in offsets:
            if certifies(n,j):
                freq[j] += 1
                if j>5:
                    last.append((n,j))
                break
        else:
            raise ArithmeticError(('open',n))
    print('remaining',len(pool),sha.hexdigest())
    print('first_refutations_on_list',freq)
    print('late',sorted(last,key=lambda pair: -pair[-1])[:20])


if __name__ == "__main__":
    scan()
