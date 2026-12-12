"""Jacobi certificates for odd positive denominators, including prime powers."""

from math import gcd, prod

from records import fields


def factor(n):
    """Trial division. Intended for small or smooth certificate denominators."""
    if n < 1:
        raise ValueError("positive factorization input required")
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n != 1:
        factors[n] = 1
    return factors


def jacobi(a, n):
    if n <= 0 or n % 2 == 0:
        raise ValueError("odd positive denominator required")
    a %= n
    sign = 1
    while a:
        twos = (a & -a).bit_length() - 1
        a >>= twos
        if twos % 2 and n % 8 in (3, 5):
            sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def _local(a, p):
    residue = pow(a, (p - 1) // 2, p)
    if residue == p - 1:
        return -1
    if residue in (0, 1):
        return residue
    raise ValueError("bad prime factor")


def _symbol(a, n):
    value = jacobi(a, n)
    direct = prod(_local(a, p) ** e for p, e in factor(n).items())
    if value != direct or (value == 0) != (gcd(a, n) != 1):
        raise ValueError("factor product disagrees with binary Jacobi")
    return value


def _certificate(a, b, m, n):
    if gcd(m, n) != 1:
        raise ValueError("reciprocity requires coprime denominators")
    left, right = _symbol(a, n), _symbol(b, n)
    ab = _symbol(a * b, n)
    am, amn, ann = _symbol(a, m), _symbol(a, m * n), _symbol(a, n * n)
    mn, nm = _symbol(m, n), _symbol(n, m)
    if ab != left * right or amn != am * left or ann != left * left:
        raise ValueError("Jacobi multiplicativity")
    if mn * nm != (-1) ** ((m // 2) * (n // 2)):
        raise ValueError("Jacobi reciprocity")
    return dict(a=a, b=b, m=m, n=n, factors=[[p, e] for p, e in factor(n).items()],
                a_n=left, b_n=right, ab_n=ab, a_m=am, a_mn=amn, a_nn=ann,
                m_n=mn, n_m=nm)


def jacobi_rows():
    for n in range(9, 128, 2):
        if factor(n) == {n: 1}:
            continue
        for a in range(n):
            m = 9 + 2 * (a % 37)
            while gcd(m, n) != 1:
                m += 2
            yield _certificate(a, a * a - 17, m, n)
    for n in range(1, 64, 2):
        for m in range(1, 64, 2):
            if gcd(m, n) == 1:
                yield _certificate(-m - 3, 5 * n + 2, m, n)
    for a in (-(2**521 + 19), 2**255 - 1, 0, 3**99, -1, 2):
        yield _certificate(a, 11**71, 5**97 * 7**11, 3**127 * 13**19)


def check_jacobi(row):
    if row != _certificate(*fields(row, "a", "b", "m", "n")):
        raise ValueError("bad Jacobi certificate")


def _obstruction(a, p, q):
    n = p * q
    if not (2 < p < q and factor(n) == {p: 1, q: 1} and gcd(a, n) == 1):
        raise ValueError("need two distinct odd primes and a unit")
    signs = [_local(a, r) for r in (p, q)]
    local_roots = [sum(x * x % r == a % r for x in range(r)) for r in (p, q)]
    direct = sum(x * x % n == a % n for x in range(n))
    if signs != [-1, -1] or jacobi(a, n) != 1:
        raise ValueError("bad local signs")
    if local_roots != [0, 0] or prod(local_roots) != direct:
        raise ValueError("CRT obstruction failed")
    return dict(a=a, p=p, q=q, n=n, signs=signs, jacobi=1,
                local_roots=local_roots, crt_roots=prod(local_roots), direct_roots=direct)


def obstruction_rows():
    for p, q in ((3, 5), (3, 7), (5, 7), (7, 11), (11, 19), (13, 17), (19, 23)):
        for a in range(1, p * q):
            if _local(a, p) == _local(a, q) == -1:
                yield _obstruction(a, p, q)


def check_obstruction(row):
    if row != _obstruction(*fields(row, "a", "p", "q")):
        raise ValueError("bad non-square certificate")
