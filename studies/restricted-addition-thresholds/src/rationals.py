"""Independent interval enumeration, shortest-payment DP and normalized weights."""
import sys
from fractions import Fraction
from math import comb, prod
from pathlib import Path


def check(proposition):
    if not proposition:
        raise ValueError('inconsistent certificate')


def exhaustive():
    # Fix multiplicities of the four large stamps. The remaining stamps,
    # chosen from 0..5, cover precisely one closed interval.
    forms = [(i, j, k, l, 20 - 5*(i+j+k+l))
             for i in range(5) for j in range(5-i)
             for k in range(5-i-j) for l in range(5-i-j-k)]
    visited = 0
    record = -10000
    for d in range(9, 53):
        for c in range(8, d):
            for b in range(7, c):
                for a in range(6, b):
                    visited += 1
                    spans = sorted((a*i+b*j+c*k+d*l, extra)
                                   for i, j, k, l, extra in forms)
                    right = -1
                    for left, size in spans:
                        if left > right + 1:
                            break
                        if left + size > right:
                            right = left + size
                    score = right + 1 - (a+b+c+d+sum(range(6)))
                    if score > record:
                        record = score
                        solutions = []
                    if score == record:
                        solutions.append((right+1, a, b, c, d))
    check(visited == comb(47, 4) and len(solutions) == 1)
    width, *extra = solutions[0]
    base = list(range(1, 6)) + extra
    print(visited, record, len(solutions))
    print(width, *base)
    return base, width


def validate_tiles(filename, base, end):
    # Reconstruct all attainable small remainders by successive set sums.
    small = [{0}]
    for _ in range(4):
        small.append({s+i for s in small[-1] for i in [0]+base[:5]})
    pending = set(range(end))
    for line in filename.read_text().splitlines():
        lo, hi, *used = map(int, line.split())
        check(lo <= hi and len(used) <= 4 and set(used) <= set(base))
        for amount in range(lo, hi+1):
            pending.remove(amount)
            check(amount-sum(used) in small[4-len(used)])
    check(not pending)


def forecast(base, end, destination):
    # Compute exact coin distances, including the first failing target.
    costs = [0]
    for amount in range(1, end+1):
        costs.append(1 + min(costs[amount-v] for v in base if amount >= v))
    check(max(costs[:-1]) == costs[end-1] == 4 and costs[end] > 4)
    # Normalize by the product of radices. Every completed digit contributes
    # (r-1)/(2 * previous product) to the total normalized weight.
    moduli = []
    expected_order = 35
    for order in (5, 6, 7, 8):
        product = prod(moduli)
        normalized = Fraction(sum(base))
        count = len(base)
        place = 1
        for mod in moduli:
            normalized += Fraction(mod-1, 2*place)
            place *= mod
            count += mod-1
        weight = normalized * product
        excess = (end - normalized)*product
        check(weight.denominator == excess.denominator == 1)
        slack = int(excess)
        check(slack + count == expected_order)
        # Direct-sum decomposition: each lower digit is 0..r-1, and every
        # quotient is from the verified seed. The last target needs each digit.
        last, cost = end*product-1, 0
        for r in reversed(moduli):
            check(last % r == r-1)
            cost += 1
            last //= r
        check(last == end-1 and costs[last]+cost == order-1)
        # Reconstruct in the opposite direction, highest place first.
        remaining = int(weight)
        upper = end*product
        for coin in reversed(base):
            check(2*coin*product < upper)
            upper -= coin*product
            remaining -= coin*product
        step = product
        for r in moduli:
            step //= r
            for digit in range(r-1, 0, -1):
                value = digit * step
                check(2*value < upper)
                upper -= value
                remaining -= value
        check(upper == slack and remaining == 0)
        old = 2**(2**(order-5))*2**(order-5)+1
        check(expected_order > old and slack >= 2*pow(13, 1 << (order-5)))
        print(order, end*product, int(weight), count, slack, expected_order, old, file=destination)
        moduli.append(slack+1)
        expected_order += comb(slack+1, 2)


if __name__ == '__main__':
    denominations, length = exhaustive()
    validate_tiles(Path(sys.argv[1]), denominations, length)
    with open(sys.argv[2], 'w', encoding='ascii') as output:
        forecast(denominations, length, output)
