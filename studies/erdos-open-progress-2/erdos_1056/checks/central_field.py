"""Check a finite central-factorial family and congruences at split primes.

Factorials are reduced incrementally in the prime field. Each character
sum is evaluated directly, including both endpoints. No outside inputs.
"""

from functools import cache
from hashlib import sha256
from math import gcd, isqrt, prod


class Fault(ValueError):
    """A condition of the proposed certificate failed."""


def require(test, condition):
    if not test:
        raise Fault(condition)


# All primes in either test are odd.
PRIMES = tuple(x for x in range(3, 100001, 2)
               if all(x % y for y in range(3, isqrt(x) + 1, 2)))


def factorials(p, step):
    value = 1
    yield value
    for k in range(1, p):
        value = value * k % p
        if k % step == 0:
            yield value


def difference(d):
    return prod(range(1, 2 * d, 2)) - (1 << d)


def central_record(p, d):
    center = p // 2
    block = 1
    for i in range(center - d + 1, center + 1):
        block = block * i % p
    # Use the actual central factorial, independent of this short product.
    require(block == 1, "left block")
    value = 1
    for i in range(1, center + 1):
        value = value * i % p
    middle = (center - d, center, center + d)
    if value == 1:
        return p, d, 1, (1,) + middle + (p - 2,)
    return p, d, -1, middle + (p - 1,)


def verify_central(p, d, sign, indices):
    require(type(p) is int and p in PRIMES and p % 4 == 3, "central prime")
    require(type(d) is int and d in range(6, 91, 12), "central offset")
    require(difference(d) % p == 0, "central divisibility")
    require(p > 2 * d + 3, "central separation")
    require(type(sign) is int and sign in (-1, 1), "bad sign")
    m = (p - 1) // 2
    q = m - d
    inner = (q, m, p - 1 - q)
    expected = (1, *inner, p - 2) if sign == 1 else (*inner, p - 1)
    require(indices == expected and all(type(i) is int for i in indices), "wrong indices")
    require(all(0 < i < p for i in indices)
            and all(a < b for a, b in zip(indices, indices[1:])), "endpoints")
    marks = tuple(factorials(p, 1))
    require(all(marks[i] == sign % p for i in indices), "wrong factorial")
    for u, v in zip(indices, indices[1:]):
        z = 1
        for i in range(u + 1, v + 1):
            z = (z * i) % p
        require(z == 1, "nonunit block")


@cache
def powers(p, exponent):
    return tuple(pow(x, exponent, p) for x in range(p))


def character_sum(p, d, i, s):
    m = (p - 1) // d
    left = powers(p, (d - (s * i) % d) * m)
    right = powers(p, (d - s) * m)
    return -sum(a * right[(1 - x) % p] for x, a in enumerate(left)) % p


def split_record(p, d):
    units = [s for s in range(1, d) if gcd(s, d) == 1]
    sums = {(i, s): character_sum(p, d, i, s)
            for s in units for i in range(1, d)}
    return p, d, sums


def verify_split(p, d, sums):
    require(type(p) is int and 5 <= p <= 251 and p in PRIMES, "split prime")
    require(type(d) is int and 3 <= d <= 16 and (p - 1) % d == 0, "denominator")
    m = (p - 1) // d
    checked = 0
    for i in range(1, d):
        for s in range(1, d):
            if gcd(d, s) != 1:
                continue
            require((i, s) in sums, "missing sum")
            c = sums[i, s]
            require(type(c) is int and 0 <= c < p, "noncanonical sum")
            require((c == 0) == ((s * i) % d + s > d), "zero test")
            checked += 1
    require(checked == len(sums), "extra sum")
    f = tuple(factorials(p, m))
    require(len(f) == d + 1 and f[0] == 1 and f[d] == p - 1, "factorial endpoints")
    partial = [1, 1]
    for i in range(1, d):
        c = sums[i, 1]
        require(c * f[1] * f[i] % p == f[i + 1], "factorial ratio")
        partial.append(partial[-1] * c % p)
    require(partial[d] != 0, "denominator zero")
    for j in range(d + 1):
        formula = pow(partial[j], d, p) * pow(-partial[d], -j, p) % p
        require(pow(f[j], d, p) == formula, "factorial power")
    return checked


def mutations(families, split):
    rejected = 0

    def deny(test, expected, *args):
        nonlocal rejected
        try:
            test(*args)
        except Fault as error:
            if str(error) != expected:
                raise
            rejected += 1
        else:
            raise RuntimeError("missed mutation for " + expected)

    for p, d, sign, indices in families:
        deny(verify_central, "central prime", p * p, d, sign, indices)
        deny(verify_central, "central offset", p, d + 2, sign, indices)
        deny(verify_central, "central divisibility", 7, d, sign, indices)
        deny(verify_central, "bad sign", p, d, 0, indices)
        deny(verify_central, "wrong indices", p, d, sign, indices[:-1])
        m = p // 2
        middle = (m - d, m, m + d)
        wrong = (1, *middle, p - 2) if sign < 0 else (*middle, p - 1)
        deny(verify_central, "wrong factorial", p, d, -sign, wrong)

    p, d, sums = split
    deny(verify_split, "split prime", 25, d, sums)
    deny(verify_split, "denominator", p, d + 1, sums)
    subset = sums.copy()
    del subset[1, 1]
    deny(verify_split, "missing sum", p, d, subset)
    deny(verify_split, "extra sum", p, d, sums | {(1, 0): 1})
    deny(verify_split, "noncanonical sum", p, d, sums | {(1, 1): p + sums[1, 1]})
    deny(verify_split, "zero test", p, d, sums | {(1, 1): 0})
    deny(verify_split, "zero test", p, d, sums | {(1, d - 1): 1})
    deny(verify_split, "factorial ratio", p, d, sums | {(1, 1): p - sums[1, 1]})
    require(rejected == 32, "control count")
    return rejected


def symmetric_example():
    # Reduce by Euclid directly and check the nine marks by recurrence.
    indices = [1,21,867,1571,2585,3599,4303,5149,5169]
    divisor = 0
    for x in indices[:4]:
        t = difference(indices[4]-x)
        while t:
            divisor,t = t,divisor%t
    require(divisor in PRIMES and divisor == 5171, "Euclidean reduction")
    table = list(factorials(divisor,1))
    require(all(table[x]==1 for x in indices), "symmetric factorials")
    print(f"common_gcd={divisor} cuts=" + ",".join(str(x) for x in indices))

def main():
    symmetric_example()
    require(len(PRIMES) == 9591, "prime count")
    actual = []
    digest = sha256()
    for d in range(6, 91, 12):
        a = difference(d)
        for p in PRIMES:
            if p % 4 == 3 and a % p == 0:
                entry = central_record(p, d)
                verify_central(*entry)
                actual.append(entry)
                digest.update(("%d,%d,%d\n" % (d,p,entry[2])).encode("ascii"))
    require(len(actual) == 4 and {entry[2] for entry in actual} == {-1, 1},
            "central coverage")
    split_count = 0
    checks = 0
    for p in PRIMES:
        if p > 251:
            break
        for d in range(3, 17):
            if (p - 1) % d == 0:
                record = split_record(p,d)
                checks += verify_split(*record)
                for (i,s),r in sorted(record[2].items()):
                    digest.update(("%d,%d,%d,%d,%d\n" % (p,d,i,s,r)).encode("ascii"))
                split_count += 1
    count = mutations(actual, split_record(13, 6))
    print(f"sha256={digest.hexdigest()}")
    print(f"central={len(actual)}")
    print(f"split={split_count}")
    print(f"checks={checks}")
    print(f"negative_controls={count}/{count}")


if __name__ == "__main__":
    main()
