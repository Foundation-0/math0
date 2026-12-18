"""A continuous peak minimax problem for all order-16 real Hadamard matrices."""
from functools import cache
from math import comb, factorial
import json

LOW, HIGH, SCALE = 31591075, 31591076, 10**6
SPECIAL = (-1, 0, 3, 0, -1, 0, 3, 0, 1, 0, -3, 0, -3, 0, 1)


def ac(mask):
    return tuple(16-j-2*((mask ^ (mask >> j)) & ((1 << (16-j))-1)).bit_count()
                 for j in range(1, 16))


def power_basis():
    # T_j(2t-1)
    a, b = [1]+[0]*15, [-1, 2]+[0]*14
    result = [a, b]
    for _ in range(2, 16):
        a, b = b, [4*(b[i-1] if i else 0)-2*b[i]-a[i] for i in range(16)]
        result.append(b)
    return result


def basis():
    fac = factorial(15)
    return [[sum(poly[i] * comb(k, i) * (fac//comb(15, i))
                 for i in range(k+1)) for k in range(16)]
            for poly in power_basis()]


BERN = basis()


def below(row, bound):
    """Strict positivity test on [0,1] by de Casteljau subdivision."""
    coeff = [(bound-16*SCALE)*factorial(15) -
             2*SCALE*sum(x*poly[k] for x, poly in zip(row, BERN[1:]))
             for k in range(16)]
    stack = [(coeff, 0)]
    while stack:
        a, level = stack.pop()
        if min(a) > 0:
            continue
        if a[0] <= 0 or a[-1] <= 0:
            return False
        if level == 48:
            raise AssertionError('undecided interval')
        l, r = [], []
        for shift in range(15, -1, -1):
            l.append(a[0] << shift)
            r.append(a[-1] << shift)
            a = [x+y for x, y in zip(a, a[1:])]
        stack.extend([(l, level+1), (r[::-1], level+1)])
    return True


@cache
def classify(row):
    if sum(row) >= 8 or sum(row[1::2])-sum(row[::2]) >= 8:
        return 2
    if below(row, LOW):
        return 0
    if not below(row, HIGH):
        return 2
    if row != SPECIAL and row != tuple(-x for x in SPECIAL):
        raise AssertionError(('ambiguous', row))
    return 1


def frames(pool):
    edges = [sum(1 << i for i, y in enumerate(pool[:j])
                 if (x ^ y).bit_count() == 8) for j, x in enumerate(pool)]

    def extend(bits, rowset):
        if len(rowset) == 16:
            yield sorted(rowset)
            return
        while bits.bit_count() + len(rowset) >= 16:
            i = bits.bit_length() - 1
            bits ^= 1 << i
            yield from extend(bits & edges[i], rowset + [pool[i]])

    yield from extend((1 << len(pool))-1, [])


def solve():
    kinds = {x: classify(ac(x)) for x in range(0, 65536, 2)}
    pool = [x for x in kinds if kinds[x] != 2]
    required = [x for x in pool if kinds[x] == 1]
    winners = list(frames(pool))
    if not winners or not all(set(required).intersection(frame) for frame in winners):
        raise AssertionError('minimax')
    return {'threshold': [LOW, HIGH, SCALE], 'edge_rows': required, 'pool': len(pool),
            'frames': sorted(winners)}


if __name__ == '__main__':
    print(json.dumps(solve(), sort_keys=True))
