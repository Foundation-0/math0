"""Recursive certificate verification with a separate modular arithmetic routine."""
from json import loads
from pathlib import Path
from math import gcd


def residue(b, e, m):
    a = 1
    for bit in bin(e)[2:]:
        a = a*a % m
        if bit == '1':
            a = a*b % m
    return a


def validate(obj):
    rows, nodes = obj
    seen = set()

    def lucas(p):
        if type(p) is not int or p < 2:
            return False
        if p == 2 or p in seen:
            return True
        if str(p) not in nodes:
            return False
        g, divs = nodes[str(p)]
        if type(g) is not int or residue(g,p,p) != g or gcd(g,p) != 1:
            return False
        rest = p-1
        for d in divs:
            if type(d) is not int or d >= p or not lucas(d) or rest % d:
                return False
            rest //= d
            if gcd(p, residue(g,(p-1)//d,p)-1) != 1:
                return False
        if rest != 1:
            return False
        seen.add(p)
        return True

    expected = 176131537700074724313493267320
    out = []
    for fs in rows:
        expected -= 1
        current, divisors = 1, {1}
        for p in fs:
            if not lucas(p):
                return False
            divisors |= {p*z for z in divisors}
            current *= p
        if current != expected:
            return False
        out.append(len(divisors))
    if len(nodes) != len(seen) or len(out) != 12 or out[10] <= 13:
        return False
    if any(out[j] > j+3 for j in range(10)):
        return False
    return out


raw = (Path(__file__).resolve().parent.joinpath('prime_proofs.json')).read_text(encoding='ascii')
checked = validate(loads(raw))
if not checked:
    raise ArithmeticError('invalid')
rejected = 0
for key in loads(raw)[1]:
    copy = loads(raw)
    copy[1][key][1].append(2)
    if validate(copy):
        raise ArithmeticError('bad predecessor factorization')
    rejected += 1
for i in range(12):
    copy = loads(raw)
    copy[0][i] = [176131537700074724313493267319-i,1]
    if validate(copy):
        raise ArithmeticError('nonprime')
    rejected += 1
print('negative',rejected)
print('tau',checked)
