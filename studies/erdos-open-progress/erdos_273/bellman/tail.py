"""Verify the additional 19-smooth contribution after check.cpp smooth."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from sys import argv

rates = ((2, F(147, 200)), (3, F(1)), (5, F(171, 200)), (7, F(1377, 2000)),
         (11, F(62, 121)), (13, F(85, 169)), (17, F(9, 20)), (19, F(7, 20)))
limit = 10**7


def prefix(i, m):
    if i == len(rates):
        return F(1, m)
    p, r = rates[i]
    x = p if p == 2 else 1
    val = F()
    while x * m <= limit:
        cost = prefix(i + 1, x * m)
        if x > (4 if p == 2 else 1):
            cost /= r
        val += cost
        x *= p
    return val


def main():
    full = (F(3, 4) + F(1, 4) / rates[0][1]) * prod(
        1 + 1 / (r * (p - 1)) for p, r in rates[1:])
    tail = full - prefix(0, 1)
    path = Path(argv[1] if len(argv) > 1 else 'smooth.log')
    fields = path.read_text().splitlines()[-1].split()
    if fields[::2] != ['COUNT', 'LOSS', 'DEN']:
        raise ValueError('bad smooth log')
    rows, n, d = map(int, fields[1::2])
    if (rows, n, d) != (3745, 11893284753001, 12 * 10**12):
        raise ValueError('unexpected smooth calculation')
    total = F(n, d) + tail
    print('BASE', F(n, d))
    print('TAIL', tail)
    print('TOTAL', total)
    if tail <= 0 or total >= F(998, 1000):
        raise ArithmeticError('inconclusive')
    print('PASS < 998/1000')


if __name__ == '__main__':
    main()
