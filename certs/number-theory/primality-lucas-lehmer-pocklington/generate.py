"""Build exact integer certificates with no input files or external packages."""

import argparse
import hashlib
import json
from functools import cache
from itertools import count, groupby
from math import gcd, isqrt, prod
from pathlib import Path

BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def split(n):
    """Find a proper divisor by Brent's variant of Pollard's rho.

    Double the length of each run and batch the gcds. A batch returning
    n indicates a collision, so restart with a new polynomial.
    """
    for c in count(1):
        y, length = 2, 1
        divisor = 1
        while divisor == 1:
            x = y
            for _ in range(length):
                y = (y * y + c) % n
            for offset in range(0, length, 64):
                differences = 1
                for _ in range(min(64, length - offset)):
                    y = (y * y + c) % n
                    differences = differences * (x - y) % n
                divisor = gcd(n, differences)
                if divisor != 1:
                    break
            length *= 2
        if divisor < n:
            return divisor


def candidates(n):
    """Yield possible prime factors. Pratt certificates prove each leaf."""
    for q in BASES:
        while n % q == 0:
            yield q
            n //= q
    if n == 1:
        return
    if all(strong_test(n, a)[0] for a in BASES):
        yield n
        return
    d = split(n)
    yield from candidates(d)
    yield from candidates(n // d)


def trial_factors(n):
    """Complete small factorizations for records without recursive trees."""
    d = 2
    while d * d <= n:
        while n % d == 0:
            n //= d
            yield d
        d += 1
    if n > 1:
        yield n


def factor_trees(n):
    roots = [[len(list(group)), pratt(q)]
             for q, group in groupby(sorted(candidates(n)))]
    if prod(tree["n"] ** e for e, tree in roots) != n:
        raise ArithmeticError("incomplete factorization")
    return roots


@cache
def pratt(n):
    if n == 2:
        return dict(n=n, a=0, factors=[])
    factors = factor_trees(n - 1)
    for a in range(2, min(1000, n)):
        if pow(a, n - 1, n) == 1 and all(
            pow(a, (n - 1) // tree["n"], n) != 1 for _, tree in factors
        ):
            return dict(n=n, a=a, factors=factors)
    raise ArithmeticError(f"failed to certify {n}")


def pratt_examples():
    for n in (2, 3, 5, 17, 257, 65537, 2**31 - 1, 2**32 - 5, 2**61 - 1,
              2**64 - 59, 2**127 - 1, 2**128 - 159):
        yield pratt(n)


def pocklington():
    # Each R is composite. The proof only uses its product with F and gcd.
    for f, r in ((2**6, 33), (2**12 * 3**5, 2159),
                 (2**24 * 3**10, 9310249), (2**48 * 3**15 * 5**3, 337008475869263)):
        n = f * r + 1
        if f * f <= n or gcd(f, r) != 1:
            raise ArithmeticError("invalid partial factorization")
        factors = factor_trees(f)
        for a in range(2, 1000):
            if pow(a, n - 1, n) == 1 and all(
                gcd(pow(a, (n - 1) // tree["n"], n) - 1, n) == 1
                for _, tree in factors
            ):
                yield dict(n=n, f=f, r=r, a=a, factors=factors)
                break
        else:
            raise ArithmeticError(f"failed to certify {n}")


def pepin():
    for k in range(1, 6):
        n = 2 ** (2**k) + 1
        residue = pow(3, (n - 1) // 2, n)
        factors = [] if residue == n - 1 else list(trial_factors(n))
        yield dict(k=k, n=n, residue=residue, factors=factors)


def smallest_factors(limit):
    table = list(range(limit))
    for p in range(2, isqrt(limit - 1) + 1):
        if table[p] == p:
            for j in range(p * p, limit, p):
                if table[j] == j:
                    table[j] = p
    return table


def mersenne():
    for p, smallest in enumerate(smallest_factors(128)):
        if p < 3 or smallest != p:
            continue
        n = 2**p - 1
        residues = [4]
        for _ in range(p - 2):
            residues.append((residues[-1] ** 2 - 2) % n)
        factors = []
        perfect = sigma = 0
        if residues[-1] == 0:
            perfect = (2 ** (p - 1)) * n
            sigma = sum(2**j for j in range(p)) * (1 + n)
        else:
            factors = [pratt(d) for d in sorted(candidates(n))]
        yield dict(p=p, n=n, residues=residues, factors=factors,
                   perfect=perfect, sigma=sigma)


def strong_test(n, a):
    """Return (pass, nontrivial square root of one or zero)."""
    d = n - 1
    while d % 2 == 0:
        d //= 2
    x = pow(a, d, n)
    if x == 1:
        return True, 0
    while d < n - 1:
        if x == n - 1:
            return True, 0
        y = x * x % n
        if y == 1:
            return False, x
        x, d = y, 2 * d
    return False, 0


def carmichael():
    smallest = smallest_factors(100000)
    for n in range(3, len(smallest), 2):
        m, factors = n, []
        while m > 1:
            q = smallest[m]
            if q in factors or (n - 1) % (q - 1):
                break
            factors.append(q)
            m //= q
        if m != 1 or len(factors) < 3:
            continue
        phi = prod(q - 1 for q in factors)
        for a in BASES:
            _, x = strong_test(n, a)
            if x:
                yield dict(n=n, factors=factors, phi=phi, a=a, x=x)
                break
        else:
            raise ArithmeticError(f"no nontrivial root for {n}")


def pseudoprime():
    for n in (2047, 1373653, 25326001, 3215031751):
        passes = []
        for a in BASES:
            if not strong_test(n, a)[0]:
                factors = list(trial_factors(n))
                yield dict(n=n, factors=factors, passes=passes, reject=a)
                break
            passes.append(a)
        else:
            raise ArithmeticError(f"no rejecting base for {n}")


def exponents():
    for b, a in enumerate(smallest_factors(128)):
        if a < b:
            yield dict(b=b, a=a, quotient=sum(2**i for i in range(0, b, a)))


def generate(dest):
    dest.mkdir(parents=True, exist_ok=True)
    sums = []
    for name, rows in (
        ("carmichael", carmichael()), ("exponents", exponents()),
        ("mersenne", mersenne()), ("pepin", pepin()),
        ("pocklington", pocklington()), ("pratt", pratt_examples()),
        ("pseudoprime", pseudoprime()),
    ):
        filename = f"{name}.jsonl"
        payload = "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                          for row in rows).encode("ascii")
        (dest / filename).write_bytes(payload)
        sums.append(f"{hashlib.sha256(payload).hexdigest()}  {filename}\n")
    (dest / "SHA256SUMS").write_bytes("".join(sums).encode("ascii"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", nargs="?", type=Path, default=Path(__file__).with_name("data"))
    generate(parser.parse_args().dest)
