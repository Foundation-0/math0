"""Finite base for the two-square result, plus a direct check of residue arithmetic."""
from math import comb, gcd
from collections import Counter


def legendre(n, k, p):
    a, b, c = n, k, n-k
    v = 0
    while a:
        a //= p
        b //= p
        c //= p
        v += a - b - c
    return v


def lucas_divides(n, k, p):
    while k:
        if k % p > n % p:
            return True
        k //= p
        n //= p
    return False


def main():
    counts = Counter()
    for L in range(2, 10):
        n = 2 * L**2
        primes = [p for p in range(3, n+1, 2)
                  if all(p % d for d in range(2, p))]
        for j in range(4, n//2 + 1):
            common = gcd(comb(n, 3), comb(n, j))
            explicit = [p for p in primes if common % p == 0]
            digits = [p for p in primes if lucas_divides(n, 3, p) and lucas_divides(n, j, p)]
            powers = [p for p in primes if min(legendre(n, 3, p), legendre(n, j, p)) > 0]
            if not explicit or explicit != digits or digits != powers:
                raise ArithmeticError((L, n, j, common, explicit, digits, powers))
            counts[L] += 1
        if counts[L] != L*L - 3:
            raise ArithmeticError((L, counts[L]))
    print('n=2L^2, i=3, all admissible j, 2<=L<=9')
    print('L,columns:', sorted(counts.items()))
    print('direct gcd / Lucas / Legendre agree on the complete odd common prime sets')
    print('triples:', sum(counts.values()), 'failures: 0')


if __name__ == '__main__':
    main()
