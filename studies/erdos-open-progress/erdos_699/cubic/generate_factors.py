"""Untrusted hint producer. Every result is checked arithmetically by powers.py."""
import json
from math import prod
import subprocess
from concurrent.futures import ThreadPoolExecutor
import sys


# The four divisor hints come from the PlanetMath small Mersenne table cited in README.md.
seeds = {(1 << e) - 1: q for e, q in (
    (137, 32032215596496435569), (149, 86656268566282183151),
    (173, 70084436712553223), (193, 61654440233248340616559))}


def discover(m):
    if m in seeds:
        q = seeds[m]
        return sorted([q] + discover(m//q))
    data = subprocess.check_output(['factor', str(m)])
    factors = list(map(int, data.split()[1:]))
    if prod(factors) != m:
        raise ArithmeticError('bad discovery')
    return factors


def cyclotomic(r, previous):
    return ((1 << r) - 1) // prod(previous[d] for d in previous if r%d == 0)


def main():
    bound = int(sys.argv[1])
    hints = {}
    pieces = {}
    with ThreadPoolExecutor(max_workers=3) as workers:
        for r in range(1, bound+1):
            pieces[r] = cyclotomic(r, pieces)
        todo = set(pieces.values()) - {1}
        while todo:
            print('factoring', len(todo), 'inputs, max bits', max(todo).bit_length(), flush=True)
            pending = set()
            for n, factors in zip(sorted(todo), workers.map(discover, sorted(todo))):
                hints[n] = factors
                pending.update(p-1 for p in factors if p>2)
            todo = pending.difference(hints)
    with open('hints.json', 'w') as out:
        json.dump(hints, out, sort_keys=True)
    print('total calls', len(hints))


if __name__ == '__main__':
    main()
