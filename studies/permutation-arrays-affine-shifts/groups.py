"""Compare whole semilinear cosets and projective groups for gaps 1, 2 and 3."""
from itertools import combinations
from math import gcd


def prime_power(n):
    p = next(i for i in range(2, n+1) if n % i == 0)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return (p, e) if n == 1 else None


def frobenius(q, gap):
    t = prime_power(q)
    if not t:
        return 0
    p, k = t
    for size in range(k, 0, -1):
        for powers in combinations(range(k), size):
            if all(p**gcd(k, j-i) <= gap for i, j in combinations(powers, 2)):
                return q*(q-1)*size
    raise ArithmeticError("empty affine group")


def projective(q, gap):
    if not prime_power(q) or gap < 2:
        return 0, 0
    size = (q+1)*q*(q-1)
    return size//gcd(2, q-1), size


def contract(q, gap, steps):
    if not prime_power(q):
        return 0
    if steps == 1 and gap >= 2 and q % 3 == 2:
        return q*(q-1)
    if steps == 2 and gap >= 3 and q % 3 == 2 and q % 5 not in (0, 1):
        return q*(q-1)
    return 0


if __name__ == "__main__":
    with open("screen.txt", encoding="ascii") as source:
        for line in source:
            n, *columns = map(int, line.split())
            for gap in ([1, 2, 3] if 10 <= n <= 30 else [1]):
                affine = frobenius(n, gap)
                special, general = projective(n-1, gap)
                one = contract(n+1, gap, 1)
                two = contract(n+2, gap, 2)
                if gap == 1 and max(affine, special, general, one, two) > columns[5]:
                    raise ValueError("stronger group bound")
                print(n, n-gap, affine, special, general, one, two)
