"""Bounded repairs of Zhao–Bi's deleted 22 mod 48 class are impossible."""
import math
import runpy
import sys
from collections import Counter
from functools import cache
from pathlib import Path

spec = runpy.run_path(str(Path(__file__).with_name("audit48.py")))
graph, require = spec['graph'], spec['require']
LIMIT = 249000
SCALE = 10**9


def missed_boxes(tree, support, starts, points):
    """Free choices for large primes, with small primes set by the point."""
    all_bits = (1 << len(points)) - 1
    require(all(0 <= x < 2**36 and x % 48 == 22 for x in points), "bad seed")

    @cache
    def tests(p, depth, ray):
        hits = [0]*p
        for k, x in enumerate(points):
            y = x // p**depth
            if ray:
                while y % p == p-1:
                    y //= p
            hits[y % p] |= 1 << k
        return hits

    @cache
    def possible(i, pos):
        # Forget every test on a large prime, permitting false positives.
        if i == 1:
            return all_bits
        p, ray, edges = tree[i]
        tested = 0 < p < 13
        if tested:
            cursor = dict(pos)
            u = cursor.get(p, 0)
            masks = tests(p, u, ray)
            cursor[p] = u+1
            pos = tuple(sorted(cursor.items()))
        result = 0
        for d, j in edges:
            reduced = tuple(t for t in pos if support[j] >> t[0] & 1)
            result |= possible(j, reduced) & (masks[d] if tested else all_bits)
            if result == all_bits:
                break
        return result

    def only48(i, x, m, used):
        if i == 1:
            require(m == 48, "retained small class hit")
            return 1
        p, ray, edges = tree[i]
        if p == 0:
            return sum(only48(j, x, m, used) for _, j in edges)
        y = x // used.get(p, 1)
        factor = p
        if ray:
            while y % p == p-1:
                y //= p
                factor *= p
        new = {**used, p: used.get(p, 1)*factor}
        return sum(only48(j, x, m*factor, new) for d, j in edges if y % p == d)

    # A large prime with no matching root would still have to avoid all
    # closing prefixes. Check these directly at its first digit.
    masks = {}
    for p, words in starts.items():
        if p >= 13:
            masks[p] = [all_bits] * (p-1)
            for word in words:
                if word and word[0] < p-1:
                    masks[p][word[0]] = 0
        else:
            require(all(p**len(w) < 2**36 for w in words), "long prefix")
    low = []
    for _, i in tree[-1][2]:
        p, ray, edges = tree[i]
        if p < 13:
            require(support[i].bit_length() <= 12, "large factor in low table")
            low.append(i)
        else:
            for d, j in edges:
                if d < p-1:
                    masks[p][d] &= ~possible(j, ())
    require(set(masks) == {p for p in range(13,491) if spec['prime'](p)}, "alphabet")
    for x in points:
        require(sum(only48(i, x, 1, {}) for i in low) == 1, "missing least class")
    sizes = {}
    for p, choices in masks.items():
        counts = [sum(b >> j & 1 for b in choices) for j in range(len(points))]
        require(min(counts) > 0, "empty box")
        sizes[p] = counts
    # Restrict d mod 491 to 40..490 so no short small-axis tail can hit.
    sizes[491] = [451]*len(points)
    return sizes


def occupied_moduli(tree, starts):
    occupied = set()

    def visit(i, m):
        if i == 1:
            occupied.add(m)
            return
        p, ray, edges = tree[i]
        m *= p or 1
        # All these depths are below 491, hence present for each arrow.
        while m <= LIMIT:
            for _, j in edges:
                visit(j, m)
            if not ray:
                break
            m *= p

    require(LIMIT < 2**491 and LIMIT < 499**2, "cutoff too large")
    visit(len(tree)-1, 1)
    for p, words in starts.items():
        for rank, w in enumerate(sorted(words, key=lambda w: (len(w), w))):
            for d in range(491):
                m = 491 * p**(len(w)+491*rank+d+1)
                if m > LIMIT:
                    break
                occupied.add(m)
    return occupied


def capacities(occupied, sizes, points, weights):
    # Strip every prime up to 491. A residual factor >1 can be avoided
    # by choosing the fresh prime coordinate after the others.
    primes = sorted(sizes)
    residual = list(range(LIMIT+1))
    for p in [2, 3, 5, 7, 11] + primes:
        for m in range(p, LIMIT+1, p):
            while residual[m] % p == 0:
                residual[m] //= p
    for m in range(49, LIMIT+1):
        if m in occupied or residual[m] != 1:
            continue
        u = m
        base = 1
        factors = []
        for p in primes:
            if u % p == 0:
                factors.append(sizes[p])
                u //= p
                while u % p == 0:
                    u //= p
                    base *= p
        masses = Counter()
        for j, x in enumerate(points):
            divisor = base
            for counts in factors:
                divisor *= counts[j]
            masses[x % u] += (SCALE*weights[j] + divisor - 1) // divisor
        yield m, max(masses.values())


def check(folder):
    with (folder / 'tree.dat').open('rb') as f:
        tree, support, starts = graph(f)
    rows = Path(__file__).with_name('points48.txt').read_text().splitlines()
    points, weights = zip(*(map(int, line.split()) for line in rows))
    require(all(w > 0 for w in weights), "nonpositive weight")
    sizes = missed_boxes(tree, support, starts, points)
    occupied = occupied_moduli(tree, starts)
    caps = list(capacities(occupied, sizes, points, weights))
    total = sum(c for _, c in caps)
    denominator = sum(weights)*SCALE
    print(f"limit={LIMIT} boxes={len(points)} occupied={len(occupied)} candidates={len(caps)}")
    print(f"mass_at_most={total}/{denominator}")
    require(total < denominator, "insufficient mass margin")


if __name__ == '__main__':
    check(Path(sys.argv[1]))
