"""Generate an independent little-endian oracle for the four native kernels."""

from pathlib import Path
from struct import Struct

LIMIT = 65536
BASES = (2, 3, 5, 7, 11, 13, 17, 31, 97, 257)
ROW = Struct('<24I')


def valuations(p):
    # v_p(j!) from the multiplicities of successive individual factors.
    values = [0]
    for j in range(1, 2 * LIMIT + 1):
        exponent = values[-1]
        while j % p == 0:
            j //= p
            exponent += 1
        values.append(exponent)
    return values


def write(path):
    tables = [valuations(p) for p in BASES]
    products = [1] * (LIMIT + 1)
    one = three = 0
    with path.open('wb') as output:
        for n in range(1, LIMIT + 1):
            # Proper divisors have already contributed their weights at n.
            factor, remainder = divmod(n, products[n])
            if remainder:
                raise ValueError(f'inexact divisor inversion at {n}')
            if factor > 1:
                for multiple in range(n, LIMIT + 1, n):
                    products[multiple] *= factor
            if factor == n and n > 2:
                one += n % 4 == 1
                three += n % 4 == 3
            values = []
            for table in tables:
                values.extend((table[n], table[2 * n] - 2 * table[n]))
            output.write(ROW.pack(*values, factor, products[n], one, three))


if __name__ == '__main__':
    write(Path(__file__).resolve().parent.joinpath('build', 'oracle.dat'))
