"""Direct integer check of three order-180 arrays and the C5 reflection obstruction."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


def require(ok):
    if not ok:
        raise ArithmeticError("supplementary check failed")


def translate(i, j, sign=1):
    return ((i+sign*j) % 3 + 3*((i//3+sign*(j//3)) % 3)
            + 9*((i//9+sign*(j//9)) % 5))


def array_check(w):
    path = Path(__file__).resolve().parent / f"n{w}_hits"
    k, *words = path.read_text().split()
    require(int(k) == w and len(words) == 4)
    require(all(len(t) == 45 and set(t) <= set('+-0') for t in words))
    v = [[{'-': -1, '+': 1, '0': 0}[i] for i in t] for t in words]
    require(sum(sum(t)**2 for t in v) == w)
    for h in range(45):
        require(sum(x*t[translate(i, h)] for t in v for i, x in enumerate(t)) == w*(h == 0))
    # (block index, sign, input sign on the coordinate sum), with block 0 developed.
    rows = [
        [(0, 1, 0), (1, 1, -1), (2, 1, -1), (3, 1, -1)],
        [(1, -1, -1), (0, 1, 0), (3, -1, 1), (2, 1, 1)],
        [(2, -1, -1), (3, 1, 1), (0, 1, 0), (1, -1, 1)],
        [(3, -1, -1), (2, -1, 1), (1, 1, 1), (0, 1, 0)],
    ]
    gram_rows = []
    for row in rows:
        for i in range(45):
            def entry(t, s, r, j):
                a = translate(j, i, -1) if r == 0 else translate(0, translate(i, j), r)
                return s*v[t][a]
            gram_rows.append([entry(t, s, r, j) for t, s, r in row for j in range(45)])
    for i, a in enumerate(gram_rows):
        for j, b in enumerate(gram_rows):
            require(sum(x*y for x, y in zip(a, b)) == w*(i == j))


def reflection_exclusion():
    # Each nonempty zero fiber has a central indicator c and opposite-pair indicators u,v.
    profiles = []
    for c, u, v in product(range(2), repeat=3):
        if c+u+v:
            z = [c, u, v, v, u]
            profiles.append((sum(z), c, sum(x*z[i-1] for i, x in enumerate(z)),
                             sum(x*z[i-2] for i, x in enumerate(z))))
    keep = set()
    for size in range(1, 9):
        for shape in combinations_with_replacement(profiles, size):
            weight, central, h1, h2 = map(sum, zip(*shape))
            if weight == 8 and h1 % 4 == h2 % 4 == 2:
                keep.add((central, tuple(sorted(t for t, c, a, b in shape if c))))
    require(keep == {(0, ()), (4, (1, 1, 1, 3))})
    for f in combinations(range(9), 4):
        require(any(sum(translate(x, h) in f for x in f) % 2 for h in range(1, 9)))
    return True


if __name__ == '__main__':
    for weight in (148, 160, 164):
        array_check(weight)
    reflection_exclusion()
    print('PASS 3 full Grams and reflection exclusion at (90,82)')
