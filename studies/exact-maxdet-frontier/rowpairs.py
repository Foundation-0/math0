"""Necessary sign-row conditions on verified, unedited odd Gram partitions."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
import sys


@cache
def joint(width, left, right):
    """All (sum of products of cell sums, ordinary dot) for one size.

    Each tuple stores counts of plus signs. Match the next left cell
    against one distinct right count. The two plus sets can intersect in
    any size from max(0,x+y-width) through min(x,y).
    """
    if not left:
        return {(0, 0)}
    x = left[0]
    result = set()
    for j, y in enumerate(right):
        if j and y == right[j-1]:
            continue
        sub = joint(width, left[1:], right[:j]+right[j+1:])
        m = (2*x-width)*(2*y-width)
        for k in range(max(0, x+y-width), min(x, y)+1):
            dot = width - 2*(x+y-2*k)
            result.update((m+a, dot+b) for a, b in sub)
    return result


def solve(n, parts):
    groups = Counter(parts)
    widths = tuple(groups)
    d = n-3
    inverse = [Fraction(1, d+4*w) for w in widths]
    h = 1 - sum(w*groups[w]*q for w, q in zip(widths, inverse))
    if h <= 0:
        raise ValueError("nonpositive Schur complement")
    weight = d / h
    options = []
    for w, q in zip(widths, inverse):
        cells = []
        for counts in combinations_with_replacement(range(w+1), groups[w]):
            signed = [2*t-w for t in counts]
            total = sum(signed)
            square = sum(z*z for z in signed)
            cells.append((counts, total, square, q*total, 4*q*square))
        options.append(cells)
    profiles = []
    for row in product(*options):
        counts, total, squares, linear, quad = zip(*row)
        a = sum(linear)
        if sum(quad) - weight*a*a == 3:
            profiles.append((counts, a, squares+(sum(total)**2,)))

    def companion(left, right):
        states = {(0, 0)}
        for w, q, x, y in zip(widths, inverse, left[0], right[0]):
            block = [(4*m*q, v) for m, v in joint(w, x, y)]
            states = {(a+b, u+v) for a, u in states for b, v in block}
        shift = weight*left[1]*right[1]
        return any(v % 2 and abs(v) < n and v == b-shift for b, v in states)

    survivors = [x[2] for x in profiles if any(companion(x, y) for y in profiles)]
    joint.cache_clear()
    # Summing each cell-sum square over the n rows gives the sum of
    # entries in its principal Gram block. Include the entire matrix too.
    goals = [groups[w]*w*(d+3*w) for w in widths]
    goals.append(sum(w*(d+4*w) for w in parts) - n*n)
    passed = bool(survivors) and all(
        n*min(values) <= target <= n*max(values)
        for target, values in zip(goals, zip(*survivors), strict=True)
    )
    return len(profiles), len(survivors), "Y" if passed else "X"


def main(path):
    with open(path, encoding="ascii") as source:
        for line in source:
            order, shape, edits, _, _, _, status = line.split()
            n = int(order)
            if n % 2 and edits == "-" and status == "P":
                parts = tuple(map(int, shape.split(",")))
                if n not in (11, 15, 19, 23, 27) or min(parts) < 1 or sum(parts) != n:
                    raise ValueError("unexpected partition")
                print(n, shape, *solve(n, parts))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: rowpairs.py VERIFIED_GRAM_FILE")
    main(sys.argv[1])
