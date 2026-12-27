"""Undo insertions. Verify agreement bounds separately within and between blocks."""
from array import array
from itertools import combinations
from pathlib import Path
import sys

RUNS = {9: [4], 16: [3, 4, 5, 6], 19: [2, 3, 4, 5, 8, 9], 23: range(2, 12)}
PLAN = {p*p+r: (p, r) for p in RUNS for r in RUNS[p]}


def need(ok):
    if not ok:
        raise ValueError("invalid affine array")


def arithmetic(p):
    powers = {9: [1, 4, 6, 7, 2, 8, 3, 5],
              16: [1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15, 13, 9]}

    def add(x, y):
        if p == 16:
            return x ^ y
        if p == 9:
            return sum(((x//i + y//i) % 3)*i for i in (1, 3))
        return (x+y) % p

    def product(x, y):
        if p not in powers or not x or not y:
            return (x*y) % p
        cycle = powers[p]
        return cycle[(cycle.index(x)+cycle.index(y)) % len(cycle)]

    field = range(p)
    sums = [[add(x, y) for y in field] for x in field]
    diff = [[sums[y].index(x) for y in field] for x in field]
    times = [[product(x, y) for y in field] for x in field]
    # If two different linear parts agree after translations at two points,
    # their difference has the same value twice in some coordinate.
    for u, v in combinations(times, 2):
        need(len({diff[x][y] for x, y in zip(u, v)}) == p)
    for i in field:
        need(sorted(sums[i]) == list(field))
        for j in field:
            for k in field:
                need(diff[sums[i][k]][sums[j][k]] == diff[i][j])
    return sums, diff, times


def certify(file):
    length = int(file.stem)
    p, r = PLAN[length]
    q = p**2
    m = (p-1)*(q-1)+r
    data = array("H")
    data.frombytes(file.read_bytes())
    if sys.byteorder == "big":
        data.byteswap()
    need(list(data[:3]) == [length, length-1, m] and len(data) == 3+m*length)
    plus, minus, times = arithmetic(p)
    numbers = list(range(length))
    # Track each insertion's inputs and outputs across different scalars.
    occupied = [set() for _ in range(2*r)]
    cursor = 3
    attains = False
    for a in range(1, p):
        groups = [{} for _ in occupied]
        linear = times[a]
        # Separable coordinates allow a complete comparison with the restored grid.
        left = [[p*plus[linear[x]][b] for x in range(p)] for b in range(p)]
        right = [[plus[plus[linear[minus[y][a]]][c]][a] for y in range(p)]
                 for c in range(p)]
        need(len({tuple(row[x] for row in left) for x in range(p)}) == p)
        for k in range(p):
            need(len({row[k] for row in left}) == p)
            need(len({row[k] for row in right}) == p)
        for number in range(1, q+int(a <= r)):
            perm = data[cursor:cursor+length].tolist()
            cursor += length
            need(sorted(perm) == numbers)
            if number == q:
                need(perm[q:] == [q+(i+a-1) % r for i in range(r)])
            else:
                earlier = set()
                for j in range(r):
                    pos = perm.index(q+j)
                    val = perm[q+j]
                    need(pos < q and val < q)
                    need(pos % p == plus[a][times[j][pos//p]])
                    need(val % p == plus[a][times[r+j][val//p]])
                    perm[pos] = val
                    for idx, value in ((j, pos), (j+r, val)):
                        bucket = groups[idx].setdefault(value, set())
                        need(earlier.isdisjoint(bucket))
                        earlier.update(bucket)
                        bucket.add(number)
                if earlier:
                    attains = True
            b, c = divmod(number % q, p)
            need(perm[:q] == [high+low for high in left[b] for low in right[c]])
        for used, current in zip(occupied, groups):
            need(used.isdisjoint(current))
            used.update(current)
    need(cursor == len(data) and attains)
    for j in range(r):
        need(len({(j+i) % r for i in range(r)}) == r)
    print(length, length-1, m, sum(range(m)), flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for target in sys.argv[1:]:
            certify(Path(target))
    else:
        for n in sorted(PLAN):
            certify(Path("arrays") / (str(n)+".pa"))
