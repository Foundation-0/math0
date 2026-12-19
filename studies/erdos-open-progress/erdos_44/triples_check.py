"""Exact checks for TRIPLES.md. Run with python3 -I -B triples_check.py."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from functools import cache


def check(ok, what):
    if not ok:
        raise ValueError(what)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def triples(n):
    for a, b, c in combinations(range(1, n + 1), 3):
        if b - a != c - b:
            yield a, b, c


def degree(a, b, c):
    x = min(b - a, c - b)
    y = c - a
    return x + y - 3 * gcd(x, y)


def exact_bound():
    q = 10000019
    n = 16
    m = q * q + q + 1
    factors = [13, 349, 22041082213]
    check(prime(q), "prime field")
    check(q > n, "characteristic")
    rem = m
    phi = m
    for p in factors:
        check(prime(p) and rem % p == 0, "modulus factor")
        rem //= p
        phi -= phi // p
    check(rem == 1 and len(set(factors)) == len(factors), "factorization")
    d = max(degree(*a) for a in triples(n))
    check(d == 19, "max degree")
    s = isqrt(q) + 1
    check((s - 1) ** 2 < q <= s ** 2, "root upper bound")
    lower = (Fraction((q + 1) * phi, m)
             - (1 << len(factors)) * (d * d + 2) * s - 2 * d * n * n)
    check(9258 < lower < 9259, "sieve margin")
    print(f"q={q} m={m} N={n} D_max={d} lower={lower}")


def singer(q):
    """Try X^3 = X^2 + c and test projective order exactly."""
    check(prime(q), "prime field")
    m = q * q + q + 1
    for c in range(1, q):
        if any((t**3 - t*t - c) % q == 0 for t in range(q)):
            continue
        r, s, t = 1, 0, 0
        marks = []
        for i in range(m):
            if t == 0:
                marks.append(i)
            r, s, t = c*t % q, r, (s + t) % q
            if s == t == 0:
                break
        if i == m - 1 and s == t == 0:
            check(len(marks) == q + 1, "Singer size")
            return m, marks
    raise ValueError("No generator among trial polynomials")


def sample(q, n):
    m, marks = singer(q)
    start = {(y - x) % m: x for x in marks for y in marks if x != y}
    check(len(start) == m - 1, "perfect differences")
    mark_set = set(marks)
    units = [u for u in range(1, m) if gcd(u, m) == 1]

    @cache
    def parameters(gap):
        return [(u, start[gap * u % m]) for u in units]

    sizes = []
    for a, b, c in triples(n):
        count = 0
        for u, x in parameters(b - a):
            if (x + u * (c - a)) % m not in mark_set:
                continue
            pre = [j for j in range(1, n + 1) if (x + u * (j - a)) % m in mark_set]
            if pre == [a, b, c]:
                count += 1
        sizes.append(count)
    return len(sizes), sizes.count(0), min(sizes), max(sizes)


if __name__ == "__main__":
    exact_bound()
    expected = {19: (504, 26, 0, 18), 29: (504, 0, 3, 33),
                43: (504, 0, 9, 39), 61: (504, 0, 9, 54),
                101: (504, 0, 69, 135)}
    for q, reference in expected.items():
        actual = sample(q, 16)
        check(actual == reference, "sample statistics")
        print(q, actual)
    print("TRIPLES_CHECK=PASS")
