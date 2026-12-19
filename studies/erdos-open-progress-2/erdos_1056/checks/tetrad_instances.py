"""Enumerate instances of the k=4 (tetrad+0) family: odd q>=3, prime p | q!-1,
p not in {q+2, 2q+1}, p <= LIMIT. Exact integer arithmetic only (Pollard rho)."""
import math, random, sys
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 30_000_000
def is_prime(n):
    if n < 2: return False
    for s in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % s == 0: return n == s
    d, r = n-1, 0
    while d % 2 == 0: d//=2; r+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(r-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def rho(n):
    if n % 2 == 0: return 2
    rng = random.Random(n)
    while True:
        c = rng.randrange(1,n); x = y = rng.randrange(2,n); d = 1
        while d == 1:
            x = (x*x+c) % n; y = (y*y+c) % n; y = (y*y+c) % n; d = math.gcd(abs(x-y), n)
        if d != n: return d
def factor(n, out):
    if n == 1: return
    if is_prime(n): out.append(n); return
    d = rho(n); factor(d, out); factor(n//d, out)
for q in range(3, 32, 2):
    fs = []; factor(math.factorial(q)-1, fs)
    for p in sorted(set(fs)):
        if q+2 < p <= LIMIT and p != 2*q+1:
            print("F", q, p)
