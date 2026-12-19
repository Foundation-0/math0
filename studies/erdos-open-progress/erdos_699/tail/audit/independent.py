"""Independent integer audit of the proposed tail reduction for #699."""
from itertools import combinations
from math import prod

N = 10**9
X = 10**24
GROUPS = ((7,9,3,5), (10,24,16,25), (25,49,3,4), (50,119,87,100), (120,999,1,1))
S = 10**9


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def sieve():
    flags = [False, False] + 998*[True]
    for i in range(2, 32):
        if flags[i]:
            for j in range(i*i, 1000, i):
                flags[j] = False
    return tuple(i for i in range(2,1000) if flags[i])


def series(a, b):
    # 1 <= a/b <= 2. Return lower, upper for S*ln(a/b).
    check(b <= a <= 2*b, "normalization")
    u, v = a-b, a+b
    y = sum(2*S*u**k//(k*v**k) for k in range(1,22,2))
    # Eleven term floors and a scaled geometric tail strictly below one.
    check(18*S < 8*23*3**23, "series error")
    return y, y+12


def ln(x):
    e = 0
    while 2**(e+1) <= x:
        e += 1
    a, b = series(x, 2**e)
    c, d = series(2, 1)
    return a+e*c, b+e*d


def thresholds(primes):
    logs = [None] + [ln(x) for x in range(1,1000)]
    lower = ln(N)[0]
    loss = series(1000000,999999)[1]
    for start, stop, a, b in GROUPS:
        bounds = []
        for i in range(start, stop+1):
            if i == 8:
                continue
            k = 2*i//3
            m = 3*k-i+1
            A = k*(k+1)//2
            t = sum(p < i for p in primes)
            D = b*(i*m - 3*A) - a*t*m
            check(D>0, ("nonpositive exponent", i))
            G = sum((k+1-h)*logs[h][0] for h in range(1,k+1))
            F = sum(logs[h][1] for h in range(1,i+1))
            LB = D*lower + b*(3*G + A*logs[4][0] - m*(F + i*loss))
            check(LB>0, ("threshold insufficient", i, LB))
            # Scaled lower bound on excess log ratio at n=N.
            bounds.append((LB//(S*b),i))
        print("bounds",start,stop,"indices",len(bounds),"target",a,b,
              "minimum_log_margin_floor_and_index",*min(bounds))


def prime_powers(p, a, b):
    q = p
    while q <= X:
        yield (q,q**b,q**(2*a-b))
        q *= p


def collect(primes, H, a, b):
    # Enumerate actual prime powers globally without splitting n into windows.
    table = {p:list(prime_powers(p,a,b)) for p in primes}
    threshold = N**(2*a)
    found = set()
    pairs = 0
    for p,q in combinations(primes,2):
        for x,sx,tx in table[p]:
            for y,sy,ty in table[q]:
                if sx < ty or sy < tx or sx*sy < threshold:
                    continue
                pairs += 1
                M = x*y
                # Since n^(2a) <= M^b, n < 2^ceil(b*bitlength(M)/(2a)).
                low = max(x,y,N)
                high = min(X, (1 << ((M.bit_length()*b+2*a-1)//(2*a)))-1)
                check(high<M, "modulus")
                # If n-r is divisible by x and n-s by y, then
                # n-r = x * ((s-r) / x mod y), as 0 < n-r < M.
                inv = pow(x,-1,y)
                for delta in range(1-H, H):
                    if delta == 0:
                        continue
                    z = x*((delta*inv)%y)
                    if z > high or z+H <= low:
                        continue
                    first = max(low, z, z-delta)
                    last = min(high, z+H-1, z+H-1-delta)
                    found.update(range(first,last+1))
    return pairs, sorted(found)


def verify_row(n, start, stop, a, b, primes):
    best = [1]*len(primes)
    for i in range(1, stop+1):
        x = n+1-i
        for j, p in enumerate(primes):
            if x%p == 0:
                part = 1
                while x%p == 0:
                    part *= p
                    x //= p
                best[j] = max(part,best[j])
        if i < start or i == 8:
            continue
        use = [v for v,p in zip(best,primes) if p < i]
        check(prod(use)**b <= n**(a*len(use)), ("possible large product", n, i))


def cover(primes):
    for start,stop,a,b in GROUPS[:-1]:
        ps = [p for p in primes if p<stop]
        count, rows = collect(ps,stop,a,b)
        for n in rows:
            verify_row(n,start,stop,a,b,ps)
        print("cover",start,stop,"pairs",count,"rows",len(rows),"survivors",0)


if __name__ == "__main__":
    primes = sieve()
    thresholds(primes)
    cover(primes)
