"""Exact duodecimal square classification by digit span and root digit sum."""
from itertools import product
from math import isqrt


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def weight(value):
    total = 0
    while value:
        value, digit = divmod(value, 12)
        total += digit
    return total


def short_spans(powers):
    total = [0, 0]
    hits = set()
    for c in range(122):
        for b in range(c + 1):
            partial = 1 + powers[b] + powers[c]
            for a in range(b + 1):
                core = partial + powers[a]
                for t in (0, 1):
                    total[t] += 1
                    square = core * powers[t]
                    n = isqrt(square)
                    if n * n == square:
                        hits.add((t, a, b, c, n))
    expected = {(0, 0, 0, 0, 2), (1, 0, 0, 2, 42)}
    expected.update((0, m, m, 2 * m, 1 + powers[m]) for m in range(1, 61))
    check(hits == expected, sorted(hits ^ expected))
    check(total == [122 * 123 * 124 // 6] * 2, total)
    print("span through 121, triples by shift", total, "solutions", len(hits))


def long_spans(powers):
    # Sentinel -1 covers omitted terms after division by a square power.
    terms = dict(enumerate(powers))
    terms[-1] = 0
    for parity in (0, 1):
        top = 360 + parity
        least = -1 if parity else top - 40
        exceptions = set()
        count = 0
        best = None
        for b in range(least, top + 1):
            for a in range(-1, b + 1):
                count += 1
                block = terms[top] + terms[b] + terms[a]
                root = isqrt(block)
                if root * root == block:
                    exceptions.add((b, a))
                    continue
                score = weight(root)
                if best is None or score < best:
                    best = score
        allowed = {(361, 360), (361, 361)} if parity else {(360, 358)}
        check(exceptions == allowed, (parity, exceptions))
        check(best == (810 if parity else 421), (parity, best))
        print("top", top, "blocks", count, "square blocks", sorted(exceptions),
              "minimum remaining weight", best)



def modular_spans():
    # All new primes below three million whose orders divide the period.
    levels = (
        (24, 64, (5, 7, 13, 19, 29, 89, 157, 193, 233, 20593, 2227777)),
        (120, 174, (31, 41, 61, 241, 421, 521, 661, 9781, 19141, 22621, 35671, 127921)),
        (240, 432, (17, 97, 7681, 40609, 260753)),
        (720, 1091, (37, 73, 181, 577, 1657, 1801, 15121, 30781, 80749, 2231857, 2752993)),
        (1440, 2282, (2081, 7489, 20161, 153953)),
        (2880, 3975, (769, 1153, 1601, 2689, 4993, 15361, 22273)),
        (8640, 11277, (109, 271, 433, 487, 541, 2161, 2593, 3457, 3889, 8641, 39097, 43201, 69661, 306829)),
        (17280, 26463, (641, 36097, 81281)),
        (34560, 47413, (257, 23041, 184321, 235009, 2460673)),
    )
    old = 1
    rows = {(0, 0, 0)}
    for m, count, primes in levels:
        check(m % old == 0, m)
        rows = {tuple(sorted(triple)) for row in rows
                for triple in product(*(range(x, m, old) for x in row))}
        for p in primes:
            check(p > 3 and all(p % i for i in range(2, isqrt(p)+1)), p)
            check(pow(12, m, p) == 1, (p, m))
            table = [1]
            for _ in range(1, m):
                table.append(12*table[-1] % p)
            rows = {(a,b,c) for a,b,c in rows
                    if pow(1+table[a]+table[b]+table[c], (p-1)//2, p) <= 1}
        check(len(rows) == count, (m, len(rows)))
        print("period", m, "square triples", count)
        old = m
    # For span < 34560, positive positions are now exact.
    rows = {(a,b,c) for a,b,c in rows if a > 0 and (a != b or c != 2*a)}
    check(len(rows) == 21181, len(rows))
    for p in range(5, 108):
        if all(p % i for i in range(2, isqrt(p)+1)):
            rows = {(a,b,c) for a,b,c in rows
                    if pow(1+pow(12,a,p)+pow(12,b,p)+pow(12,c,p), (p-1)//2, p) <= 1}
    check(not rows, ("unexpected triples", len(rows)))
    print("remaining positive triples outside the family", len(rows))


def main():
    powers = [12 ** i for i in range(362)]
    short_spans(powers)
    modular_spans()
    long_spans(powers)
    print("PASS: complete for span <= 34559 or root digit sum <= 418")


if __name__ == "__main__":
    main()
