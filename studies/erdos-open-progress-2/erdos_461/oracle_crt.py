"""Exact first and second moments by intersections of residue classes."""

from collections import Counter
from itertools import combinations
from math import comb, gcd, prod


def expansion(j):
    step = j % 5 + 1
    shift = (1 + 210 * j) * (-1) ** j
    pool = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    primes = tuple(p for p in pool if gcd(p, step * shift) == 1)[:4]
    degree = j % 2 + 1
    if len(primes) != 4:
        raise ValueError("insufficient prime support")

    # A term of H^2 is an ordered pair of degree-element sets. For a
    # prescribed union of size s, the first set is arbitrary. The second
    # must include every remaining element and 2*degree-s of the first.
    terms = []
    for size in range(degree, 2 * degree + 1):
        single = int(size == degree)
        pairs = comb(size, degree) * comb(degree, 2 * degree - size)
        for subset in combinations(primes, size):
            modulus = prod(subset)
            frequencies = Counter()
            for ell in range(12 + j % 13):
                m = -9 - j + step * ell
                # A common prime factor of m and the modulus cannot
                # divide the shift, so this congruence has no solutions.
                if gcd(m, modulus) != 1:
                    continue
                rhs = -shift - (11 + j) * m
                index = rhs * pow(step * m, -1, modulus) % modulus
                frequencies[index] += 1
            for index, count in frequencies.items():
                terms.append((index, modulus, single * count, pairs * count))
    return terms


def intersection(u, r, v, s):
    common = gcd(r, s)
    if (v - u) % common:
        return None
    reduced = s // common
    if reduced == 1:
        return u, r
    diff = (v - u) // common
    multiplier = (diff * pow(r // common, -1, reduced)) % reduced
    return u + r * multiplier, r * reduced


def moments(terms, start, stop):
    """Sum over integer indices in [start, stop) without sampling d."""
    def hits(u, r):
        return (stop - 1 - u) // r - (start - 1 - u) // r

    x = y = xx = yy = 0
    for i, (u, r, b, c) in enumerate(terms):
        rows = hits(u, r)
        x += rows * b
        y += rows * c
        xx += rows * b * b
        yy += rows * c * c
        for h in range(i):
            v, s, e, f = terms[h]
            joint = intersection(u, r, v, s)
            if joint is not None:
                both = 2 * hits(*joint)
                xx += both * b * e
                yy += both * c * f
    return x, y, xx, yy


def verify(candidate, left, right):
    if len(candidate) != 4:
        raise ValueError("wrong number of moments")
    for value, a, b in zip(candidate, left, right, strict=True):
        if type(value) is not int or value != a + b:
            raise ValueError("moment disagrees with partition")


def main():
    for j in range(32):
        terms = expansion(j)
        length = 83 + 17 * j
        split = 1 + (j * j + 31) % (length - 1)
        answer = moments(terms, 0, length)
        left = moments(terms, 0, split)
        right = moments(terms, split, length)
        verify(answer, left, right)
        altered = list(answer)
        altered[j % 4] += (-1) ** (j // 4) * (1 + j)
        try:
            verify(tuple(altered), left, right)
        except ValueError:
            pass
        else:
            raise RuntimeError(f"accepted a corrupted moment for case {j}")
        print(j, *answer)


if __name__ == "__main__":
    main()
