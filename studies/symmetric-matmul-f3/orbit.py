"""Independent finite check of the 46-gate exclusion and the support minimum."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

TRIANGLE = tuple(combinations_with_replacement(range(3), 2))


def read(name):
    lines = Path(__file__).with_name(name).read_text("ascii").splitlines()
    result = []
    for line in lines[1:]:
        row = tuple(int(a) % 3 for a in line.split())
        result.append((row[:6], row[6:12], row[12:]))
    return result


def transpose(x):
    return tuple(zip(*x))


def multiply(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(r, c)) % 3 for c in transpose(b)) for r in a)


def change(p, source):
    # Find each dual vector by testing all 27 possible triples.
    eye = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))
    images = {tuple(sum(x*y for x, y in zip(r, v)) % 3 for r in p): v
              for v in product(range(3), repeat=3)}
    if len(images) != 27:
        return None
    q = tuple(images[e] for e in eye)

    def substitute(g):
        cols = []
        for a, b in TRIANGLE:
            e = tuple(tuple(int({i, j} == {a, b}) for j in range(3)) for i in range(3))
            mat = multiply(multiply(g, e), transpose(g))
            cols.append(tuple(mat[i][j] for i, j in TRIANGLE))
        return transpose(cols)

    u, v, w = zip(*source)
    a, b = multiply(u, substitute(p)), multiply(v, substitute(q))
    c = []
    for col in w:
        mat = col[:3], col[3:6], col[6:]
        c.append(sum(multiply(multiply(transpose(q), mat), p), ()))
    return list(zip(a, b, c))


def normal(terms, reverse=False):
    rows = []
    for u, v, w in terms:
        if reverse:
            u, v, w = v, u, tuple(w[3*j+i] for i in range(3) for j in range(3))
        a, b = next(x for x in u if x), next(y for y in v if y)
        rows.append((tuple(a*x % 3 for x in u), tuple(b*x % 3 for x in v),
                     tuple(a*b*x % 3 for x in w)))
    return sorted(rows)


# Pack a field vector as signed trits. The sign of its first nonzero
# coordinate is irrelevant, so its positive encoding identifies a line.
def encode(v):
    x = 0
    for a in v:
        x = 3*x + (a if a != 2 else -1)
    return abs(x)


@lru_cache(maxsize=200000)
def adjacent(x, y):
    a = b = 0
    for _ in range(9):
        i, j = (x+1) % 3-1, (y+1) % 3-1
        x, y = (x-i)//3, (y-j)//3
        a = a//3 + 6561*((i+j+1) % 3-1)
        b = b//3 + 6561*((i-j+1) % 3-1)
    return abs(a), abs(b)


def problem(rows):
    base = frozenset(3**i for i in range(len(rows[0])))
    targets = frozenset(map(encode, rows)) - base

    def complete(known, sums):
        while True:
            extra = (sums & targets) - known
            if not extra:
                return known, sums
            for x in extra:
                for y in known:
                    sums.update(adjacent(x, y))
                known = known | {x}

    initial = set()
    for x, y in combinations(base, 2):
        initial.update(adjacent(x, y))
    root = complete(base, initial)

    def possible(known, sums, remaining):
        missing = targets - known
        if not missing:
            return True
        if remaining == 0:
            return False
        choices = sums - known
        if remaining == 1:
            # A final helper must immediately unlock some requested form.
            useful = set()
            for a in missing:
                for b in known:
                    useful.update(adjacent(a, b))
            choices &= useful
        for x in choices:
            new = sums.copy()
            for y in known:
                new.update(adjacent(x, y))
            if possible(*complete(known | {x}, new), remaining-1):
                return True
        return False

    return len(targets), lambda k: possible(*root, k)


def upper_bound(source, helpers):
    total = 5
    for part, additions in zip(zip(*source), helpers):
        dim = len(part[0])
        seen = {3**i for i in range(dim)}
        want = set(map(encode, part))
        available = want | {encode(tuple("0+-".index(c) for c in text)) for text in additions}
        if not all(len(x) == dim for x in additions):
            raise ValueError("helper dimension")
        total += len(available-seen)
        while not available <= seen:
            new = {v for x, y in combinations(seen, 2) for v in adjacent(x, y)}
            if not (new & available) - seen:
                raise ValueError("unreachable reference forms")
            seen.update(new & available)
    return total


def audit():
    source, other, winner = map(read, ("reference.txt", "comparison.txt", "factors.txt"))
    if upper_bound(source, [
        ["+-+0-0"],
        [],
        ["+-0000000", "+++++0000", "0+0+++000", "+-0--00-0", "+000000-0", "0+0+++-00", "+0+0000-0"],
    ]) != 52:
        raise ValueError("first upper bound")
    if upper_bound(other, [
        ["0++000"],
        ["+--+-+"],
        ["0+-000000", "0000000+-", "0000+-000", "00+00+000", "0+00000+0"],
    ]) != 51:
        raise ValueError("second upper bound")
    p = ((1, 1, 0), (0, 1, 0), (2, 2, 1))
    if change(p, source) != winner:
        raise ValueError("displayed basis")
    # The reference and comparison belong to the same family after swapping inputs.
    r = ((1, 2, 0), (2, 0, 0), (0, 1, 1))
    if normal(change(r, source), True) != normal(other):
        raise ValueError("comparison orbit")
    points = [p for p in product(range(3), repeat=3) if next((v for v in p if v), 0) == 1]
    hist = Counter()
    weights = []
    for cols in combinations(points, 3):
        factors = change(transpose(cols), source)
        if factors is None:
            continue
        weights.append(sum(bool(x) for row in factors for part in row for x in part))
        u, v, w = zip(*factors)
        total = 5
        for rows in (u, v):
            count, fits = problem(rows)
            total += count + (0 if fits(0) else 1 if fits(1) else 2)
        count, fits = problem(w)
        total += count
        hist[total] += 1
        if total <= 46 and fits(46-total):
            raise ValueError("orbit exclusion failed")
    if len(weights) != 234 or min(weights) != 119 or weights.count(119) != 1:
        raise ValueError("support minimum")
    print("Independent orbit exclusion passed", sorted(hist.items()))


if __name__ == "__main__":
    audit()
