"""Enumerate prime divisors without a size assumption and form their characters."""

from functools import cache
from math import gcd, isqrt


@cache
def factors(n):
    """Return the prime powers in ascending order of the underlying prime."""
    out = []
    t = 2
    while t * t <= n:
        if n % t == 0:
            power = 1
            while n % t == 0:
                n //= t
                power *= t
            out.append((t, power))
        t += 1
    if n > 1:
        out.append((n, n))
    return tuple(out)


def prime_sieve(limit):
    alive = bytearray([1]) * (limit + 1)
    for j in range(2, isqrt(limit) + 1):
        if alive[j]:
            alive[j*j::j] = bytes((limit - j*j) // j + 1)
    return [i for i in range(5, limit + 1) if alive[i]]


def index(p):
    d = p - 1
    for q, _ in factors(d):
        while d % q == 0 and pow(2, d // q, p) == pow(3, d // q, p) == 1:
            d //= q
    return d


def periods():
    # A sixth distinct factor already makes the weight too small.
    cap = 14000 * 5**5 // 3**5
    if 5*7*11*13*17*19 * 3**6 <= 14000 * 5**6:
        raise AssertionError("invalid cutoff")
    omega = bytearray(cap + 1)
    for q in prime_sieve(cap):
        for d in range(q, cap + 1, q):
            omega[d] += 1
    return [d for d in range(1, cap + 1)
            if d <= 20000 or d * 3**omega[d] < 14000 * 5**omega[d]] + [1441440]


def census():
    inventory = {p: index(p) for p in prime_sieve(1000000)}
    known = 1
    for d in periods():
        g = gcd((1 << d) - 1, 3**d - 1)
        while (common := gcd(g, known)) > 1:
            g //= common
        if g == 1:
            continue
        known *= g
        for p, _ in factors(g):
            n = inventory.setdefault(p, index(p))
            if p < 5 or d % n:
                raise AssertionError("invalid prime divisor")
    return sorted(inventory.items())


def character(p, d, h):
    """Normalise the first unit coefficient to one in each primary component."""
    a = b = 0
    if d % h:
        raise ValueError("incompatible projection")
    for q, s in factors(h):
        x, y = pow(2, d // s, p), pow(3, d // s, p)
        swap = pow(x, s // q, p) == 1
        if swap:
            x, y = y, x
        if pow(x, s, p) != 1 or pow(x, s // q, p) == 1:
            raise AssertionError("nonprimitive component")
        power = 1
        for j in range(s):
            if power == y:
                break
            power = power * x % p
        else:
            raise AssertionError("coordinate outside image")
        unit = h // s * pow(h // s, -1, s)
        a += unit * (j if swap else 1)
        b += unit * (1 if swap else j)
    return a % h, b % h


def rows(inventory):
    """Keep all coefficients required by either of the two estimates."""
    out = []
    for p, d in inventory:
        q, s = factors(d)[-1]
        h = d if q <= 500 else d // s
        out.append((p, d, *character(p, d, h)))
    return out
