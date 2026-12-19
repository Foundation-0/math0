"""First local checker. Recover local feasibility directly from the integral tail updates."""
from fractions import Fraction
from pathlib import Path
from math import gcd
import sys

def extend_zero(start, sizes, modulus):
    height = start % modulus
    feasible = range(modulus)
    for increment in sizes:
        target = (height + increment) % modulus
        after = set()
        for den in feasible:
            for multiplier in range(modulus):
                if (height * multiplier - den) % modulus == target:
                    after.add((den * multiplier) % modulus)
        feasible = after
        height = target
    return int(bool(feasible))

def verdict(row):
    kind, *fields = row.split()
    if kind == 'local':
        old, new, prime, at_change, following = map(int, fields)
        steps = old, new, new
        result = (extend_zero(-old, steps, prime),
                  extend_zero(-old-new, steps, prime))
        return result == (at_change, following), '%d,%d' % result
    if kind == 'height':
        u, v, w, z, numerator, denominator = map(int, fields)
        r0, r1, r2 = Fraction(v, u), Fraction(w, v), Fraction(z, w)
        beta0 = r1 / 2 - r0 / 4
        beta1 = r2 / 2 - r1 / 4
        delta = beta1 * r1 / (4 * beta0**2)
        if gcd(u,v) != 1 or not delta or delta.numerator % (u*u):
            raise ArithmeticError('height obstruction failed')
        return delta == Fraction(numerator, denominator), str(delta)
    raise ValueError('unknown row')

def main():
    negatives = 0
    rows = Path(__file__).with_name('cases.txt').read_text(encoding='ascii').splitlines()
    for number, line in enumerate(rows, 1):
        category, payload = line.split(maxsplit=1)
        acceptance, value = verdict(payload)
        if category not in ('+', '-') or acceptance != (category == '+'):
            sys.exit('unexpected result %d' % number)
        negatives += int(not acceptance)
        print(number, category, value)
    if negatives < 25 or negatives * 2 != len(rows):
        sys.exit('incomplete tests')
    print('PASS', len(rows), negatives)

if __name__ == '__main__':
    main()
