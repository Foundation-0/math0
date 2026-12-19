"""Disallow arbitrary powers supported on the primes through 17."""
from collections import defaultdict
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import runpy

engine = runpy.run_path(str(Path(__file__).with_name("exact.py")))
keep = engine["keep"]
integral = engine["integral"]
BOUND = 10**7
PRIMES = (2, 3, 5, 7, 11, 13, 17)
trial = [p for p in range(3, isqrt(BOUND+1)+1, 2)
         if all(p % d for d in range(3, isqrt(p)+1, 2))]
groups = defaultdict(list)
prefix = Fraction()


def visit(i, m, fields, factor):
    global prefix
    if i == len(PRIMES):
        prefix += factor / m
        if m >= 4 and all((m+1) % p for p in trial if p*p <= m+1):
            axis = max(fields)
            old = tuple(sorted((s, h) for s, h in fields.items() if s != axis))
            groups[axis].append((fields[axis], old))
        return
    p = PRIMES[i]
    power = 2 if p == 2 else 1
    while m*power <= BOUND:
        extra = fields.copy()
        multiplier = Fraction(1)
        if p == 2:
            extra[-4] = min(power, 4)
            if power > 4:
                extra[-2] = power // 4
                multiplier = keep(-2)
        elif p == 3 and power > 1:
            extra[-3] = 3
            if power > 3:
                extra[-1] = power // 3
        elif power > 1:
            extra[p] = power
            multiplier = keep(p)
        visit(i+1, m*power, extra, factor / multiplier)
        power *= p


visit(0, 1, {}, Fraction(1))
whole = Fraction(13, 8) * prod(1 + 1 / (keep(q)*(q-1)) for q in PRIMES[2:])
base = sum(integral(q, pool) for q, pool in groups.items())
total = base + whole - prefix
print("terms", sum(map(len, groups.values())))
print("distortion", base)
print("tail", whole - prefix)
if not 0 < whole - prefix or total >= Fraction(998967, 10**6):
    raise ArithmeticError("Insufficient bound")
print("PASS", total, "< 998967/1000000")
