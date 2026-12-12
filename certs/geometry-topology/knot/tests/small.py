"""Exhaust the joint Jones and Alexander spectra of all knot projections through eight crossings."""

from itertools import permutations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from knotcert.catalog import catalog, dowker
from knotcert.diagram import bracket, clean, cycles, inspect, jones, require
from knotcert.seifert import seifert


def indecomposable(n):
    """One odd-even matching per dihedral orbit, excluding two-edge cuts."""
    m = 2 * n
    for even in permutations(range(1, m, 2)):
        partner = [0] * m
        for i, j in enumerate(even):
            partner[2*i] = j
            partner[j] = 2*i
        if any((partner[i] - i) % m in (1, m - 1) for i in range(0, m, 2)):
            continue
        if any(tuple((s * (partner[(b + 2*s*i) % m] - b)) % m for i in range(n)) < even
               for b in range(m) for s in (-1, 1)):
            continue
        if any(all((partner[(i+k) % m]-i) % m < size for k in range(size))
               for size in range(4, n+1, 2) for i in range(m)):
            continue
        yield ''.join(str((x+1)//2) for x in even)


def shadows(n):
    """Odd visits are under. One crossing sign fixes the plane reflection."""
    for code in indecomposable(n):
        for tail in product('+-', repeat=n-1):
            signs = '+' + ''.join(tail)
            pd = dowker(code, signs, 0)
            try:
                r = inspect(pd)
            except ValueError as exc:
                if str(exc) != 'positive genus rotation system':
                    raise
                continue
            require(len(r['gauss']) == r['reduced'] == r['alternating'] == 1,
                    'prime shadow')
            yield code, signs


def representation(pd):
    """Normalize a catalog PD by base point, direction and both reflections."""
    word, = inspect(pd)['gauss']
    choices = []
    for visits in word, word[::-1]:
        for i in range(len(word)):
            w = visits[i:] + visits[:i]
            odd = w[::2]
            code = ''.join(str((w.index(-x)+1)//2) for x in odd)
            signs = [pd[abs(x)-1][0] * (1 if x < 0 else -1) for x in odd]
            row = ''.join('+' if s == signs[0] else '-' for s in signs)
            mask = sum(1 << j for j, x in enumerate(odd) if x*w[0] < 0)
            choices.append((code, row, mask))
    return min(choices)


def mirror(poly):
    return tuple(sorted((-k, v) for k, v in poly))


def all_brackets(pd):
    """Apply the two-smoothing matrix simultaneously to all switch patterns."""
    n = len(pd)
    mate, seen = {}, {}
    for i, row in enumerate(pd):
        for j, label in enumerate(row[1:]):
            d = 4*i+j
            if label in seen:
                mate[d], mate[seen[label]] = seen[label], d
            seen[label] = d
    table = []
    for state in range(1 << n):
        # Pair ports by XOR with 3 or 1. Each circle admits two directions.
        turn = {a: b ^ (1 if (state >> (b//4)) & 1 else 3) for a, b in mate.items()}
        k = len(cycles(turn))//2 - 1
        table.append({2*k-4*j: (-1)**k * comb(k, j) for j in range(k+1)})

    def blend(x, y):
        z = {e+1: c for e, c in x.items()}
        for e, c in y.items():
            z[e-1] = z.get(e-1, 0) + c
        return clean(z)

    for i in range(n):
        bit = 1 << i
        for s in range(1 << n):
            if not s & bit:
                x, y = table[s], table[s+bit]
                table[s], table[s+bit] = blend(x, y), blend(y, x)
    require(table[0] == bracket(pd), 'smoothing transform')
    return table


def value(pd, br=None):
    if br is None:
        br = bracket(pd, int(not pd))
    p = tuple(sorted(jones(br, sum(r[0] for r in pd)).items()))
    a = tuple(sorted(seifert(pd)[1].items()))
    return min(p, mirror(p)), a


def multiply(x, y):
    poly = {}
    for i, a in x:
        for j, b in y:
            poly[i+j] = poly.get(i+j, 0) + a*b
    return tuple(sorted((k, v) for k, v in poly.items() if v))


def connected_sums(x, y):
    a = multiply(x[1], y[1])
    for z in y[0], mirror(y[0]):
        j = multiply(x[0], z)
        yield min(j, mirror(j)), a


def main():
    cases = catalog()
    one = {value(())}
    by_size = [one]
    composite = set()
    count = 0
    for n, expected in enumerate((0, 0, 0, 1, 1, 2, 3, 7, 21)):
        if not n:
            continue
        inputs = [cases[f'{n}_{i}'][0] for i in range(1, expected+1)]
        diagrams_left = {representation(pd) for pd in inputs}
        prime = {value(pd) for pd in inputs}
        alt = {value(pd) for pd in inputs[:18]}
        total = set(by_size[-1])
        for j in range(1, n//2+1):
            for a in by_size[j] - one:
                for b in by_size[n-j] - one:
                    composite.update(connected_sums(a, b))
        total.update(composite)
        require(len(prime) == expected and not prime & total, 'unexpected collision')
        alternating = set()
        masks = 0
        diagrams = 0
        for code, signs in shadows(n):
            diagrams += 1
            table = all_brackets(dowker(code, signs, 0))
            for mask in range(0, 1 << n, 2):
                diagrams_left.discard((code, signs, mask))
                x = value(dowker(code, signs, mask), table[mask])
                masks += 1
                total.add(x)
                if not mask:
                    alternating.add(x)
        require(not diagrams_left, 'missing projection')
        require(alt == alternating, 'alternating spectrum')
        require(total == by_size[-1] | prime | composite, 'Jones spectrum')
        by_size.append(total)
        count += masks
        print(f'n={n} shadows={diagrams} assignments={masks} '
              f'alternating={len(alt)} new_catalog_values={len(prime)} '
              f'cumulative_values={len(total)} jones={len({j for j, _ in total})}')
    figure = value(cases['4_1'][0])
    double = next(connected_sums(figure, figure))
    other = value(cases['8_9'][0])
    require(double[0] == other[0] and double[1] != other[1], 'Jones collision')
    require(len({j for j, _ in total}) == len(total) - 1, 'further Jones collisions')
    print(f'assignments={count} composite_values={len(composite)}')


if __name__ == '__main__':
    main()
