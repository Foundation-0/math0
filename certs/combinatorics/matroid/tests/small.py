"""Exhaust small rank functions and matrices against direct definitions."""

from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from matroid_certs.axioms import certify_axioms, check_ranks, minor
from matroid_certs.matrix import camion, column_ranks
from matroid_certs.tutte import polynomial


def accepts(procedure, data):
    try:
        procedure(data)
    except ValueError:
        return False
    return True


def candidates(n):
    """All bounded tables through order three, then all unit-increment tables."""
    if n < 4:
        yield from product(*(range(s.bit_count() + 1) for s in range(1 << n)))
        return
    parents = [[s ^ (1 << i) for i in range(n) if s >> i & 1] for s in range(1 << n)]

    def extend(values):
        s = len(values)
        if s == 1 << n:
            yield values
            return
        previous = [values[t] for t in parents[s]]
        for value in range(max(previous), min(previous) + 2):
            yield from extend(values + (value,))

    yield from extend((0,))


def global_axioms(r):
    for a, ra in enumerate(r):
        if not 0 <= ra <= a.bit_count():
            return False
        for b, rb in enumerate(r):
            if a & b == a and ra > rb:
                return False
            if ra + rb < r[a | b] + r[a & b]:
                return False
    return True


def rank_expansion(ranks):
    """Expand sum (x-1)^(r(E)-r(S)) (y-1)^(|S|-r(S)) by the binomial theorem."""
    result = Counter()
    for s, r in enumerate(ranks):
        a, b = ranks[-1] - r, s.bit_count() - r
        for i in range(a + 1):
            for j in range(b + 1):
                result[i, j] += (-1) ** (a + b - i - j) * comb(a, i) * comb(b, j)
    return {term: c for term, c in result.items() if c}


def all_minors(n, ranks):
    # Restrict original masks in numeric order. Their order is preserved
    # by compression onto the surviving elements.
    for state in product(range(3), repeat=n):
        c = sum(1 << i for i in range(n) if state[i] == 1)
        d = sum(1 << i for i in range(n) if state[i] == 2)
        expected = tuple(r - ranks[c] for s, r in enumerate(ranks)
                         if s & c == c and s & d == 0)
        if expected != minor(ranks, c, d):
            raise ValueError(f"minor disagreement for {ranks}, {c}, {d}")


def check_tables():
    counts = []
    for n in range(5):
        valid = total = 0
        for ranks in candidates(n):
            total += 1
            legal = global_axioms(ranks)
            if accepts(check_ranks, ranks) != legal:
                raise ValueError(f"rank disagreement for {ranks}")
            if legal:
                valid += 1
                certify_axioms(ranks)
                all_minors(n, ranks)
                if polynomial(ranks) != rank_expansion(ranks):
                    raise ValueError(f"Tutte disagreement for {ranks}")
        counts.append((valid, total))
    if counts != [(1, 1), (2, 2), (5, 12), (16, 864), (68, 990)]:
        raise ValueError(f"unexpected labeled counts {counts}")
    return sum(k for k, _ in counts)


def check_matrices():
    """For two rows, nonzero entries and oriented areas decide every rank."""
    count = 0
    for values in product((-1, 0, 1), repeat=6):
        x, y = values[:3], values[3:]
        areas = {(1 << i) | (1 << j): x[i] * y[j] - x[j] * y[i]
                 for i, j in combinations(range(3), 2)}
        if accepts(camion, (x, y)) != all(abs(a) <= 1 for a in areas.values()):
            raise ValueError(f"signing disagreement for {values}")
        for p in (0, 2, 3, 5, 7):
            for s, r in enumerate(column_ranks((x, y), p)):
                nonzero = any(x[i] or y[i] for i in range(3) if s >> i & 1)
                pair = any((a % p if p else a) for mask, a in areas.items()
                           if s & mask == mask)
                if r != int(nonzero) + int(pair):
                    raise ValueError(f"matrix disagreement for {values}, {p}, {s}")
        count += 1
    return count


if __name__ == "__main__":
    print(f"small cases passed for {check_tables()} matroids and {check_matrices()} matrices")
