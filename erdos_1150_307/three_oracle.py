"""Exact independent verifier for the three-prime case of Problem 307."""

from fractions import Fraction
from itertools import accumulate
from json import dumps
from math import isqrt, prod


TAIL = 10**7
SLACK = Fraction(1, 10**20)


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def primes_through(limit):
    composite = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not composite[p]:
            for multiple in range(p * p, limit + 1, p):
                composite[multiple] = 1
    return [p for p in range(2, limit + 1) if not composite[p]]


def preliminary():
    primes = primes_through(4000)
    sums = list(accumulate((Fraction(1, p) for p in primes), initial=0))
    require(sums[58] < 2 and sums[212] < 3, "initial mass")
    require(prod(primes[:59]) > 3 * 10**110, "size of products")
    require((10**12)**3 < 10**55, "largest prime")
    small = Fraction(1, 10**12)
    # If the triple is odd, its mass x satisfies x + 1/x > sums[212].
    x = Fraction(1, 3) + Fraction(1, 5) + small
    require(x < 1 and x + 1 / x > sums[212], "odd triple")
    x = sums[1] + Fraction(1, 17) + small
    require(x * (sums[209] - sums[1]) < 1, "second prime at least 17")
    require((2 * 13)**2 < 10**55 * SLACK, "mass tolerance")

    pools = {}
    for p in primes[1:]:
        if p >= 17:
            break
        # B=(p+2)g+2p is coprime to 2p(p+2).
        pool = [q for q in primes if (2 * p * (p + 2)) % q]
        require(len(pool) >= 413, "insufficient allowed primes")
        prefix = list(accumulate((Fraction(1, q) for q in pool), initial=0))
        if prefix[208] >= Fraction(2 * p, p + 2) - SLACK:
            pools[p] = (pool, prefix)
    require(set(pools) == {3}, "unexpected triple")
    return pools[3]


def gaps(numerator, modulus):
    """For increasing limits z, return min |y*numerator - x*modulus| for 1 <= y <= z.

    Consecutive convergents minimise absolute linear-form error. Their
    denominators increase, apart from a possible tie at denominator one.
    The Euclidean remainders give the errors without dividing by modulus.
    """
    old_q, q = 0, 1
    old_err, err = modulus, numerator % modulus

    def evaluate(z):
        nonlocal old_q, q, old_err, err
        require(q <= z, "nonmonotone denominator bound")
        while err:
            step, next_err = divmod(old_err, err)
            next_q = old_q + step * q
            if next_q > z:
                break
            old_q, q = q, next_q
            old_err, err = err, next_err
        return err

    return evaluate


def certificate(D, units, H, X, j, inverse):
    """R has product D and mass units/D. H and X bound the remaining products."""
    W = 5 * D
    distance = gaps(6 * D - 5 * units, W)
    z = H * X
    for count in range(j, 0, -1):
        error = distance(z)
        if error == 0:
            return False
        bound = (count + 1) * W * z // error
        z *= bound
    # A nonzero residue y*A of absolute size at most B is equivalent
    # to a nonzero residue e*inverse of absolute size at most z, where
    # 1 <= y <= z and 1 <= e <= B. The two signs are interchangeable.
    B = 36 * H**2
    if z >= W or B >= W:
        return False
    require((6 * D - 5 * units) * inverse % W == 1, "modular inverse")
    return gaps(inverse, W)(B) > z


def verify(pool, prefix, n, k, j):
    threshold = Fraction(6, 5) - SLACK - Fraction(j, TAIL)
    # A single additional prime above TAIL would leave too little mass.
    require(prefix[n - 1] + Fraction(k - n + 1, TAIL) < Fraction(6, 5) - SLACK,
            "excessive number of large primes")

    descending = pool[:n][::-1]
    M = prod(descending)
    charges = [M // x for x in descending]
    costs = list(accumulate(charges, initial=0))
    products = list(accumulate(descending, lambda a, b: a * b, initial=1))
    # Let F=M/D. Removing primes contributes multiples of 5D,
    # so 6M - 5*costs[n] is congruent to F*(6D - 5*units) modulo 5D.
    base_inverse = pow(6 * M - 5 * costs[n], -1, 5 * M)
    largest = -1
    for h in range(n + 1):
        e = k - n + h - j
        extra_mass = [prefix[n + i] - prefix[n] for i in range(e + 1)]
        budget = (prefix[n] + extra_mass[e] - threshold) * M // 1
        if costs[h] > budget:
            continue
        largest = h
        X = 1
        for i in range(e):
            deficit = threshold - prefix[n - h] - extra_mass[i]
            cap = min(TAIL, (e - i) // deficit) if deficit > 0 else TAIL
            require(cap >= pool[n + i], ("extra too small", k, j, h, i))
            X *= cap

        def visit(index, left, removed, paid):
            # Omitted primes are selected in descending order. The next
            # 'left' eligible primes maximise H and minimise the mass cost.
            H = products[index + left] // products[index]
            D = M // removed
            units = (costs[n] - paid) // removed
            require((costs[n] - paid) % removed == 0, "retained mass")
            if certificate(D, units, H, X, j, base_inverse * removed):
                return
            require(left > 0, ("unresolved omissions", k, j, h, removed))
            while (index + left <= n
                   and paid + costs[index + left] - costs[index] <= budget):
                visit(index + 1, left - 1,
                      removed * descending[index], paid + charges[index])
                index += 1

        visit(0, h, 1, 0)
    require(largest >= 0, ("no admissible core", k, j))
    return [k, j, largest]


def main():
    pool, prefix = preliminary()
    n = next(i for i, s in enumerate(prefix) if s >= Fraction(6, 5) - SLACK)
    require(n == 205 and prefix[n] > Fraction(6, 5), "crossing")
    # B is odd and B' even, so k is even.
    cases = [verify(pool, prefix, n, k, j)
             for k in range(n + n % 2, 209, 2)
             for j in range(k - n + 1)]
    print(dumps({"minimum": 213, "cases": cases}, sort_keys=True))


if __name__ == "__main__":
    main()
