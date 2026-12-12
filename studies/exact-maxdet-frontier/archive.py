"""Pack or verify both search streams, including every scaled factorization."""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys


STREAMS = {
    'default': '420841d7428e705ae4e4dc010c6c8edc7ddaafffa5bddb684cf6a0137d78352f',
    'deep': '315866138f40f02f06c3ffcbe3a6696c2f4be14febf4c890eb85e6dddbb3d9e6',
}
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def need(ok):
    if not ok:
        raise ValueError('invalid search archive')


def prime(x):
    # Deterministic in this range by the first twelve prime bases.
    need(1 < x < 1 << 64)
    if x in BASES:
        return True
    odd = x - 1
    while not odd % 2:
        odd //= 2
    for base in BASES:
        y = pow(base, odd, x)
        if y == 1:
            continue
        j = odd
        while j < x-1 and y != x-1:
            y = y*y % x
            j *= 2
        if j == x-1:
            return False
    return True


def divisors(n):
    if n == 1:
        return
    for p in BASES:
        if n % p == 0:
            yield p
            yield from divisors(n//p)
            return
    if prime(n):
        yield n
        return
    # Pollard rho supplies splits. Each terminal divisor is checked.
    for constant in range(1, 65):
        x = y = 2
        for _ in range(100000):
            x = (x*x + constant) % n
            y = (y*y + constant) % n
            y = (y*y + constant) % n
            g = gcd(x-y, n)
            if g == n:
                break
            if g > 1:
                yield from divisors(g)
                yield from divisors(n//g)
                return
    raise ArithmeticError('factorization budget exceeded')


@cache
def factor(n):
    need(0 < n < 1 << 64)
    factors = Counter(divisors(n))
    product = 1
    for p, k in factors.items():
        need(prime(p))
        product *= p**k
    need(product == n)
    return '*'.join(f'{p}^{factors[p]}' for p in sorted(factors)) or '1'


def pack(name, path):
    raw = Path(path).read_bytes()
    need(sha256(raw).hexdigest() == STREAMS[name])
    for line in raw.decode('ascii').splitlines():
        order, scaled, signs = line.split(' ')
        bits = signs.replace('+', '1').replace('-', '0')
        print(name, order, scaled, factor(int(scaled)), format(int(bits, 2), 'x'))


def verify():
    counts = Counter()
    hashes = {name: sha256() for name in STREAMS}
    peaks = Counter()
    with Path('data/samples.txt').open('rb') as f:
        for line in f:
            need(line.endswith(b'\n'))
            name, order, scaled, factors, code = line[:-1].decode('ascii').split(' ')
            n, value, bits = int(order), int(scaled), int(code, 16)
            need(n in (15, 19, 22, 23, 27, 34) and 0 <= bits < 1 << (n*n))
            need(code == format(bits, 'x') and factors == factor(value))
            row = format(bits, f'0{n*n}b').replace('1', '+').replace('0', '-')
            hashes[name].update(f'{order} {scaled} {row}\n'.encode())
            counts[name] += 1
            peaks[name, n] = max(peaks[name, n], value)
    winners = Path('hunt.txt').read_text('ascii').splitlines()
    for name in STREAMS:
        need(hashes[name].hexdigest() == STREAMS[name])
        for line in winners:
            order, value, _ = line.split(' ')
            need(peaks[name, int(order)] == int(value))
        print(name, counts[name], 'factored witnesses')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        verify()
    elif len(sys.argv) == 4 and sys.argv[1] == '--pack':
        for key, filename in zip(STREAMS, sys.argv[2:], strict=True):
            pack(key, filename)
    else:
        sys.exit('usage: archive.py [--pack DEFAULT_FILE DEEP_FILE]')
