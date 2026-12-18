"""Direct enumeration of the paired progression moments."""
from math import gcd


def rows(j):
    A = (1 + 210*j) * (-1 if j % 2 else 1)
    a = 1 + j % 5
    primes = [p for p in (2,3,5,7,11,13,17,19,23,29,31) if gcd(p, a*A) == 1][:4]
    if len(primes) != 4:
        raise ValueError("primes")
    moduli = primes if j % 2 == 0 else [x*y for x in primes for y in primes if x < y]
    for i in range(83 + 17*j):
        d = 11 + j + a*i
        counts = [sum((A + d*(-9-j+a*l)) % r == 0 for r in moduli)
                  for l in range(12 + j % 13)]
        yield sum(counts), sum(h*h for h in counts)


def check(j, certificate):
    values = list(rows(j))
    total = len(values)
    for i in range(2):
        col = [pair[i] for pair in values]
        s = certificate[i]
        if sum(col) != s:
            raise ValueError("sum")
        if sum((total*x-s)**2 for x in col) != total*(total*certificate[i+2]-s*s):
            raise ValueError("centered sum")


for j in range(32):
    totals = [0]*4
    for x, y in rows(j):
        if y < x or y > 6*x:
            raise ValueError("hit moment bounds")
        for place, value in enumerate((x, y, x*x, y*y)):
            totals[place] += value
    check(j, totals)
    corrupted = totals.copy()
    corrupted[j//8] += (-1)**j * (1 + j % 4)
    try:
        check(j, corrupted)
    except ValueError:
        pass
    else:
        raise RuntimeError("accepted altered evidence")
    print(j, *totals)
