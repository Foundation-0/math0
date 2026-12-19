"""Finite exact checks for LOWER.md. Run with python3 -I -B lower_check.py."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sidon(values):
    sums = [a + b for a, b in combinations_with_replacement(values, 2)]
    return len(sums) == len(set(sums))


def verify_cost(r):
    # Evaluate the marking polynomial by Newton interpolation and integrate.
    degree = r * r
    stop = Q(1, 4 * r)
    nodes = [i * stop / degree for i in range(degree + 1)]
    samples = [1 - (1 - u - (1 - (1 - u)**r) / r)**r for u in nodes]
    cost = Q(0)
    basis = [Q(1)]
    for i in range(degree + 1):
        cost += samples[0] * sum(b * stop**(j+1) / (j+1)
                                 for j, b in enumerate(basis))
        samples = [(b - a) / (nodes[i+1] - nodes[0])
                   for a, b in zip(samples, samples[1:])]
        basis = [b - nodes[i] * c for b, c in
                 zip([Q(0)] + basis, basis + [Q(0)])]
    # Independent integration after writing 1-u-(1-(1-u)^r)/r
    # as v-1/r+v^r/r, where v=1-u.
    other = stop
    for i in range(r + 1):
        for j in range(r - i + 1):
            coef = comb(r, i) * comb(r - i, j) * Q(-1, r)**(r-i-j) * Q(1, r)**j
            power = i + r * j + 1
            other -= coef * (1 - (1 - stop)**power) / power
    check(0 < cost == other <= Q(1, 16*r), 'cost formula mismatch')
    check(2*(1-cost)**2 >= (1+Q(1, 16*r))**2*(2-2*stop), 'lower bound')
    return cost


def diagonal(p, old):
    a0, length = old[0], old[-1] - old[0]
    inside = [a - a0 for a in old[1:-1]]
    for g in range(2, p):
        logs = {pow(g, i, p): i for i in range(p-1)}
        if len(logs) != p-1:
            continue
        const = length * pow(pow(g, length, p)-1, -1, p) % p
        c = {i: const * pow(g, i, p) % p for i in inside}
        b = {i: (const + i) % p for i in inside}
        if any(c[i] == b[i] for i in inside):
            continue

        def partner(i, t):
            if t == c[i]:
                return None
            return c[i] * (t-b[i]) * pow(t-c[i], -1, p) % p

        poles = [None] + list(c.values())
        poles += [partner(i, c[j]) for i in inside for j in inside if i != j]
        if len(poles) != len(set(poles)):
            continue
        n = {}
        for t in range(1, p):
            u = logs[t*pow(const, -1, p) % p]
            n[t] = a0 + u + (p-1)*((u+const-t) % p)
        return partner, n
    raise ValueError('no admissible generator at test prime')


def verify_two_steps(old, p, delta):
    check(sidon(old), 'invalid test prefix')
    m = p*(p-1)
    shift = int((1-delta)*m)
    check(shift > 2*old[-1], 'shift too small')
    partner, residues = diagonal(p, old)
    block = {t: shift + (n-shift) % m for t, n in residues.items()}
    values = set(block.values())
    check(len(values) == p-1 and sidon(values), 'invalid block')
    check(values.intersection({shift+(a-shift) % m for a in old}) ==
          {shift+(a-shift) % m for a in (old[0], old[-1])}, 'wrong anchors')
    edges = set()
    for a in old[1:-1]:
        for t, x in block.items():
            v = partner(a-old[0], t)
            if v in block and x <= block[v]:
                # x, block[v] are actual values, so the integer output
                # must be below shift+m.
                if x + block[v] - a < shift+m:
                    edges.add((a, x, block[v]))
    brute = {(a, x, y) for x, y in combinations_with_replacement(sorted(values), 2)
             for a in old[1:-1] if x+y-a in values}
    check(edges == brute, 'edge formula')
    twice_cut = shift + m + old[-1]
    first = {x for _, x, y in edges if 2*y >= twice_cut}
    second = {x for _, x, y in edges if x not in first and y not in first}
    check(all(x in first | second or y in first | second for _, x, y in edges),
          'uncovered edge')
    values -= first | second
    values -= {shift + (a-shift) % m for a in old}
    for a, b in combinations_with_replacement(old, 2):
        if b > a:
            values -= {v for v in values if v+b-a in values}
    check(sidon(values | set(old)), 'extension fails Sidon condition')
    return len(edges), len(values)


def verify_averaging(p):
    m, shift = p*(p-1), p*(p-1)//2
    g = next(x for x in range(2, p) if len({pow(x,i,p) for i in range(p-1)}) == p-1)
    seed = [n for n in range(m) if n % p == pow(g,n,p)]
    check(len(seed) == p-1, 'seed cardinality')
    for a in (1, 2, 4):
        actual = 0
        for c in range(m):
            block = {shift+(x+c) % m for x in seed}
            actual += sum(x+y-a in block for x, y in product(block, repeat=2))
        expected = sum((a-shift+v-t) % m + (a-shift+v-s) % m < m-shift+a
                       for s, t, v in product(seed, repeat=3))
        check(actual == expected, 'averaged modular-to-integer transfer')


def main():
    costs = [verify_cost(r) for r in range(1, 7)]
    print('exact integrated costs for r=1..6 at delta=1/(2r)', *costs)
    for p in (7, 11, 13, 17):
        verify_averaging(p)
    totals = []
    for old in ((1, 2, 4), (1, 2, 4, 8, 13), (1, 2, 4, 8, 16, 32, 64)):
        for p in (257, 509, 1021):
            for delta in (Q(1, 2*(len(old)-2)), Q(2, 3)):
                totals.append(verify_two_steps(old, p, delta))
    print('PASS averaged cases', 12, 'two-stage cases', len(totals),
          'conflicts', sum(e for e, _ in totals),
          'survivors', sum(n for _, n in totals))


if __name__ == '__main__':
    main()
