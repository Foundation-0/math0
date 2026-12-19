"""Independent upward-rounded smooth-period exclusion using check.py."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

engine = run_path(str(Path(__file__).with_name("check.py")))
loss = engine["loss"]
scale = engine["SCALE"]
rate = engine["rate"]
n = 10**7
prime = bytearray([1]) * (n+2)
for d in range(2, 4000):
    if prime[d]:
        prime[d*d::d] = bytes(len(prime[d*d::d]))

# Compute the exact weighted sum separately for the even smooth numbers
# at most n and for the entire infinite set.
items = {2: Fraction(1, 2), 4: Fraction(1, 4)}
m = 8
while m <= n:
    items[m] = Fraction(4, 3*m)
    m *= 2
full = Fraction(3, 4) + Fraction(1, 3)
for q in (3, 5, 7, 11, 13, 17):
    a, b = rate(q) if q > 3 else (0, 1)
    rho = Fraction(b, b-a)
    full *= 1 + rho / (q-1)
    for m, weight in list(items.items()):
        power = q
        while m * power <= n:
            items[m * power] = weight * rho / power
            power *= q
tail = full - sum(items.values())

# The only possible odd primes after 3 are these five axes.
pool = {}
for m in items:
    if m < 4 or not prime[m+1]:
        continue
    for q in (17, 13, 11, 7, 5, 4, 3, 2, 1):
        if q >= 5 and m % q == 0:
            d = m
            while d % q == 0:
                d //= q
            break
        if q == 4 and m % 9 == 0:
            d = m
            while d % 9 == 0:
                d //= 3
            break
        if q == 3 and m % 8 == 0:
            d = 12 if m % 3 == 0 else 4
            break
        if q == 2 and m % 3 == 0:
            d = m // 3
            break
        if q == 1:
            d = 1
    pool.setdefault(q, []).append((d, m // d))
base = 0
for q in sorted(pool):
    base += loss(q, pool[q])
    print(q, len(pool[q]), base, flush=True)
print("tail", tail)
if tail <= 0 or 10**6 * (Fraction(base, scale) + tail) >= 998967:
    raise ArithmeticError("Insufficient bound")
print("PASS")
