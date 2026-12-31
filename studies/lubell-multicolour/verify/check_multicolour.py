"""Exact check of the k-colour Lubell maxima, independent of the Lean files.

Sets are bit masks and weights are fractions. The program
  1. finds the maximum weight of k disjoint legal families for n = 4, 5 and every k, by branch and
     bound over all legal families;
  2. builds the extremal families for n up to 8 and tests legality class by class;
  3. tests the gap statement for families with sizes in [2, n-2], for n = 4 and 5 completely.

Usage: python3 -I -B verify/check_multicolour.py
"""

import sys
from fractions import Fraction
from math import comb


class CheckError(Exception):
    """A claim did not match the recomputed value."""


def need(ok, text):
    if not ok:
        raise CheckError(text)


def size(x):
    return bin(x).count("1")


def comparable(a, b):
    return a & b == a or a & b == b


def claimed(n, k):
    """The maximum stated in the README."""
    if k >= n - 1:
        return Fraction(n - 1)
    if k == 1:
        return 1 + Fraction(1, comb(n, 2))
    if k == 2 or k <= n - 3:
        return k + Fraction(2, comb(n, 2))
    if n == 6:
        return 4 + Fraction(2, comb(6, 3))
    return k + Fraction(1, comb(n, 2))


def legal_families(n, ground):
    """Yield (members, weight) for every family in `ground` without a forbidden triple."""
    w = {x: Fraction(1, comb(n, size(x))) for x in ground}
    comp = {(a, b): comparable(a, b) for a in ground for b in ground}

    def grow(candidates, family, total):
        yield family, total
        for i, x in enumerate(candidates):
            rest = [y for y in candidates[i + 1:]
                    if all(comp[a, x] + comp[a, y] + comp[x, y] != 1 for a in family)]
            yield from grow(rest, family + (x,), total + w[x])

    yield from grow(ground, (), Fraction(0))


def is_legal(n, family):
    """No empty or full set, and incomparability is transitive on the family."""
    if 0 in family or 2 ** n - 1 in family:
        return False
    fam = list(family)
    for i, a in enumerate(fam):
        for b in fam[i + 1:]:
            if comparable(a, b) and any(
                    not comparable(a, c) and not comparable(b, c) for c in fam if c not in (a, b)):
                return False
    return True


def maxima(n):
    """Exact maximum for k = 1, ..., n - 1, over all k-tuples of disjoint legal families."""
    unit = 1
    for j in range(1, n):
        unit = unit * comb(n, j)
    listed = [(sum(1 << x for x in f), int(t * unit))
              for f, t in legal_families(n, list(range(1, 2 ** n - 1)))]
    listed.sort(key=lambda p: -p[1])
    out = {}
    for k in range(1, n):
        best = [0]

        def go(cands, left, tot):
            for i, (mask, t) in enumerate(cands):
                if tot + left * t <= best[0]:
                    return
                best[0] = max(best[0], tot + t)
                if left == 1:
                    return
                go([p for p in cands[i + 1:] if not p[0] & mask], left - 1, tot + t)

        go(listed, k, 0)
        out[k] = Fraction(best[0], unit)
    return out, len(listed)


def special(n, m):
    full = 2 ** n - 1
    return [1 << i for i in range(n) if m >> i & 1] + [m] + \
        [full ^ (1 << i) for i in range(n) if not m >> i & 1]


def extremal(n, k):
    """The classes of a family that attains the maximum."""
    full = 2 ** n - 1
    layer = {j: [x for x in range(full + 1) if size(x) == j] for j in range(1, n)}
    if k >= n - 1:
        return [layer[j] for j in range(1, n)]
    if k == 1:
        return [special(n, 3)]
    if k == 2 or k <= n - 3:
        return [special(n, 3), special(n, full ^ 3)] + [layer[j] for j in range(3, k + 1)]
    if n == 6:
        return [special(6, 7), special(6, 56), layer[2], layer[4]]
    rest = [x for x in special(n, full ^ 3) if x != full ^ 3]
    return [special(n, 3), rest] + [layer[j] for j in range(3, n - 1)]


def weight(n, family):
    return sum((Fraction(1, comb(n, size(x))) for x in family), Fraction(0))


def gap(n):
    """Largest weight of a family with sizes in [2, n-2] that has some but not all pairs."""
    ground = [x for x in range(1, 2 ** n - 1) if 2 <= size(x) <= n - 2]
    pairs = {x for x in ground if size(x) == 2}
    best = Fraction(0)
    for f, t in legal_families(n, ground):
        s = pairs.intersection(f)
        if s and s != pairs:
            best = max(best, t)
    return best


def main():
    for n in (4, 5):
        got, count = maxima(n)
        for k, v in got.items():
            need(v == claimed(n, k), f"n={n} k={k}: found {v}, claimed {claimed(n, k)}")
        print(f"n={n}: {count} legal families, maxima",
              ", ".join(f"k={k}: {v}" for k, v in got.items()))
        need(gap(n) == 1 - Fraction(1, comb(n, 2)), f"gap at n={n}")
        print(f"n={n}: gap value {gap(n)}")
    built = 0
    for n in range(4, 9):
        for k in range(1, n + 2):
            classes = extremal(n, k)
            need(len(classes) <= k, f"too many classes n={n} k={k}")
            members = [x for c in classes for x in c]
            need(len(members) == len(set(members)), f"classes overlap n={n} k={k}")
            need(all(is_legal(n, c) for c in classes), f"illegal class n={n} k={k}")
            need(weight(n, members) == claimed(n, k), f"weight n={n} k={k}")
            built += 1
    print(f"extremal families checked for 4 <= n <= 8: {built}")
    # the check must be able to fail
    bad = extremal(7, 4)
    need(not is_legal(7, bad[0] + [bad[1][0]]), "a tampered class passed")
    need(weight(6, [x for c in extremal(6, 4) for x in c]) != 4 + Fraction(1, comb(6, 2)),
         "the exception n=6 disappeared")
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
