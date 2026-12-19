"""Reproduce the three finite tables in backward.md using integer arithmetic."""
from itertools import product
from math import isqrt

def admitted(a,b,c):
    return any(d >= 0 and isqrt(d)**2 == d
               for d in (b**4 + 4*b*c*(a*a+b*b), b**4 - 4*b*c*(a*a+b*b)))

def prune(table):
    ends = {z[1:] for z in table}
    starts = {z[:2] for z in table}
    return {z for z in table if z[:2] in ends and z[1:] in starts}

values = range(1,9)
diag = {(i,i,i) for i in values}
table = {z for z in product(values,repeat=3) if admitted(*z)}
for count in (31,13,12):
    print(len(table),sorted(table - diag))
    if len(table) != count or not diag <= table:
        raise ArithmeticError('table mismatch')
    if count != 12:
        table = prune(table)
if table - diag != {(1,1,3),(1,3,3),(2,2,6),(2,6,6)}:
    raise ArithmeticError('unexpected surviving transition')
