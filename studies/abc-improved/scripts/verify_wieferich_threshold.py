"""Exact checks of the log coefficients and small multiplicity examples."""
from fractions import Fraction as Q
from math import isqrt, prod


def check(condition, label):
    if not condition:
        raise ValueError(label)


def qualifies(a, p):
    return a % p != 0 and pow(a, p - 1, p * p) != 1


def main():
    # Work in the basis log(a), D. D is too large to expand.
    r = 1 + Q(1, 1 + 1)
    slope = (2 / r - 1) / 2
    loss = (2, 2 / r)
    target = slope / 2
    check(2 ** (12 * 1 + 89) == 2535301200456458802993406410752, "log2 D")
    check(slope == Q(1, 6) and target == Q(1, 12), "slope")
    check(tuple(c / (slope - target) for c in loss) == (24, 16), "log X0")
    check(not qualifies(2, 2) and qualifies(3, 2) and not qualifies(5, 2), "two")
    check(not qualifies(2, 1093), "Wieferich exclusion")
    check([k for k in range(1, 9) if (2**k - 1) % 3 == 0] == [2, 4, 6, 8], "repeat")
    rows = columns = 0
    for a, m in [(2, 12), (3, 7), (4, 6), (5, 5), (7, 4), (10, 3)]:
        x = a**m
        primes = [p for p in range(2, x + 1)
                  if all(p % i for i in range(2, isqrt(p) + 1))]
        good = [p for p in primes if qualifies(a, p)]
        hits = {p: 0 for p in good}
        for k in range(1, m + 1):
            v = a**k - 1
            rad = prod(p for p in primes if v % p == 0)
            row = [p for p in good if v % p == 0]
            check(v * prod(row) % (rad**2) == 0, (a, k, "cover"))
            for p in row:
                hits[p] += 1
            rows += 1
        for p, count in hits.items():
            d = next(i for i in range(1, p) if pow(a, i, p) == 1)
            check(count == m // d and p**count <= x, (a, p, "multiplicity"))
            columns += 1
    print(f"PASS log X0 = 24 log a + 16 D, slope 1/12, {rows} rows, {columns} columns")


if __name__ == "__main__":
    main()
