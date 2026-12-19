"""Exact counts, squaring chains and binary64 counterexamples."""

from math import gcd, prod
from sys import float_info

from primes import square_root
from records import fields
from symbols import factor, jacobi


def _split(k):
    s = (k & -k).bit_length() - 1
    return s, k >> s


def _composite(n):
    if type(n) is not int or n < 9 or n % 2 == 0:
        raise ValueError("odd composite required")
    factors = factor(n)
    if factors == {n: 1}:
        raise ValueError("prime in composite certificates")
    return factors


def _outside(n, factors):
    """Exhibit a unit outside the kernel of a -> a^h / Jacobi(a,n)."""
    for p, e in factors.items():
        if e > 1:
            # The square of n/p vanishes mod n, but h*(n/p) does not.
            return 1 + n // p
    # Force Jacobi -1 at one prime and retain residue 1 at all the others.
    p = min(factors)
    q = n // p
    r = next(x for x in range(2, p) if pow(x, p // 2, p) == p - 1)
    return 1 + q * ((r - 1) * pow(q, -1, p) % p)


def _counts(n):
    factors = _composite(n)
    powers = list(factors.values())
    orders = [(p - 1) * p**(e - 1) for p, e in factors.items()]
    phi = prod(orders)
    h = (n - 1) // 2
    sizes = [gcd(h, m) for m in orders]
    steps = [m // g for m, g in zip(orders, sizes)]
    # In each cyclic group, positive solutions have exponent k*step.
    # The local contribution to Jacobi is (-1)^(e * exponent).
    total = prod(sizes)
    parity = [e * v for e, v in zip(powers, steps)]
    plus = total // 2 if any(k % 2 for k in parity) else total
    # Negative solutions have exponent step/2 mod step in every group.
    minus = 0
    if all(v % 2 == 0 for v in steps) and sum(parity) // 2 % 2:
        minus = total
    liars = plus + minus

    # The strong classes a^d = 1 and a^(2^j d) = -1 are disjoint.
    s, d = _split(n - 1)
    t = min(s, min(_split(m)[0] for m in orders))
    base = prod(gcd(d, m) for m in orders)
    strong = base * (1 + sum(2**(j * len(orders)) for j in range(t)))

    outside = _outside(n, factors)
    if gcd(outside, n) != 1 or pow(outside, h, n) == jacobi(outside, n) % n:
        raise ValueError("missing witness outside the Euler subgroup")
    if not 0 < strong <= liars <= phi // 2 or phi % liars:
        raise ValueError("invalid subgroup sizes")
    return dict(n=n, factors=[[p, e] for p, e in factors.items()], phi=phi,
                positive=plus, negative=minus, liars=liars, index=phi // liars,
                strong_liars=strong, outside=outside,
                carmichael=int(all((n - 1) % m == 0 for m in orders)))


def liar_rows():
    for n in range(9, 512, 2):
        if factor(n) != {n: 1}:
            yield _counts(n)
    for n in (561, 1105, 1729, 2047, 2465):
        yield _counts(n)


def check_liar(row):
    n, = fields(row, "n")
    if row != _counts(n):
        raise ValueError("incorrect liar counts or certificate")
    s, d = _split(n - 1)
    units = plus = minus = strong = fermat = 0
    for a in range(1, n):
        if gcd(a, n) != 1:
            continue
        units += 1
        sign = jacobi(a, n)
        passes = pow(a, n // 2, n) == sign % n
        if passes and sign == 1:
            plus += 1
        if passes and sign == -1:
            minus += 1
        x = pow(a, d, n)
        accepted = x == 1
        for _ in range(s):
            accepted |= x == n - 1
            x = x * x % n
        if accepted and not passes:
            raise ValueError("strong liar outside Euler subgroup")
        strong += accepted
        fermat += x == 1
    if (units, plus, minus, strong, int(fermat == units)) != (
            row["phi"], row["positive"], row["negative"],
            row["strong_liars"], row["carmichael"]):
        raise ValueError("enumeration disagrees with cyclic group counts")


def _witness(n, a):
    factors = _composite(n)
    if type(a) is not int or not 1 < a < n - 1 or gcd(a, n) != 1:
        raise ValueError("nontrivial unit required")
    s, d = _split(n - 1)
    chain = [pow(a, d, n)]
    for _ in range(s):
        chain.append(chain[-1] * chain[-1] % n)
    sign = jacobi(a, n)
    liar = chain[-2] == sign % n
    strong = chain[0] == 1 or n - 1 in chain[:-1]
    root = next((x for x, y in zip(chain, chain[1:])
                 if y == 1 and x not in (1, n - 1)), None)
    return dict(n=n, a=a, factors=[[p, e] for p, e in factors.items()],
                s=s, d=d, chain=chain, jacobi=sign, euler=chain[-2],
                euler_liar=int(liar), strong_liar=int(strong), root=root,
                factor=None if root is None else gcd(root - 1, n))


def witness_rows():
    # Pin both outcomes. In particular, base 2 fails Euler-Jacobi at 341.
    for n, a, euler, strong in (
        (45, 19, 1, 0), (65, 14, 1, 0), (85, 13, 1, 1),
        (91, 9, 1, 1), (91, 10, 1, 1), (341, 2, 0, 0), (341, 4, 1, 1),
        (561, 2, 1, 0), (1105, 2, 1, 0), (1729, 2, 1, 0),
        (2047, 2, 1, 1), (2047, 3, 0, 0), (2465, 2, 1, 0),
    ):
        row = _witness(n, a)
        if (row["euler_liar"], row["strong_liar"]) != (euler, strong):
            raise ValueError("wrong witness classification")
        yield row


def check_witness(row):
    n, a = fields(row, "n", "a")
    if row != _witness(n, a):
        raise ValueError("incorrect pseudoprime certificate")
    direct = [pow(a, row["d"] << i, n) for i in range(row["s"] + 1)]
    if direct != row["chain"] or row["euler"] != pow(a, n // 2, n):
        raise ValueError("invalid chain of powers")
    if row["strong_liar"] and not row["euler_liar"]:
        raise ValueError("strong liar outside Euler subgroup")
    if direct[-1] == 1 and not row["strong_liar"]:
        x, g = row["root"], row["factor"]
        if x is None or x * x % n != 1 or x in (1, n - 1):
            raise ValueError("missing nontrivial square root of unity")
        if g != gcd(x - 1, n) or not 1 < g < n or n % g:
            raise ValueError("invalid extracted factor")


def _binary64_power(a, h, n):
    """Deliberately inexact square-and-multiply, rounding before each reduction."""
    x, result, modulus = float(a), 1.0, float(n)
    while h:
        if h % 2:
            result = (result * x) % modulus
        x = (x * x) % modulus
        h //= 2
    return int(result)


def _drift(n, a):
    if (float_info.radix, float_info.mant_dig) != (2, 53):
        raise ValueError("binary64 required")
    if (type(n) is not int or type(a) is not int or not 1 < a < n < 2**53
            or n % 4 != 1 or factor(n) != {n: 1}):
        raise ValueError("expected a unit and a prime congruent to 1 mod 4")
    # h is even, so the first operation in the power is this square.
    b = a
    exact = a * b
    rounded = int(float(a) * float(b))
    residue = int((float(a) * float(b)) % float(n))
    if (exact <= 2**53 or exact == rounded or exact % n == residue
            or rounded % n != residue):
        raise ValueError("failed to isolate product rounding")
    euler = pow(a, n // 2, n)
    floating = _binary64_power(a, n // 2, n)
    sign = jacobi(a, n)
    if euler != sign % n or floating != -sign % n:
        raise ValueError("expected opposite Euler verdicts")
    # Even exact arithmetic after the rounded first square gives the wrong sign.
    if pow(residue, (n - 1) // 4, n) != floating:
        raise ValueError("first product alone did not reproduce the error")
    return dict(n=n, a=a, b=b, product=exact, float_product=rounded,
                residue=exact % n, float_residue=residue, jacobi=sign,
                euler=euler, float_euler=floating,
                root=square_root(a, n) if sign == 1 else None)


def drift_rows():
    for n, a in ((94906297, 94906295), (94906381, 94906379),
                 (4294967513, 4294967480), (8589948121, 8589948088),
                 (17179873937, 17179873808), (34359783013, 34359782780)):
        yield _drift(n, a)


def check_drift(row):
    n, a = fields(row, "n", "a")
    if row != _drift(n, a):
        raise ValueError("bad binary64 counterexample")
    if row["jacobi"] == 1 and row["root"] ** 2 % n != a:
        raise ValueError("incorrect square root for exact verdict")
