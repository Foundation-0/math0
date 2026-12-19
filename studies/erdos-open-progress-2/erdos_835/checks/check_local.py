"""Independently expand the *local* witnesses as tuples of points, not bit orbits."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path


HERE = Path(__file__).resolve().parent.parent.joinpath("data", "derived")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def add(table, key, colour):
    require(key not in table, "repeated block")
    table[key] = colour


def faces(table):
    masks = defaultdict(int)
    for block, colour in table.items():
        for i in range(len(block)):
            face = block[:i] + block[i + 1:]
            require(not masks[face] & (1 << colour), "adjacent blocks of one colour")
            masks[face] |= 1 << colour
    return masks


def outer_table(rows):
    require(len(rows) == 15, "one matching per fixed site")
    fixed = tuple(range(17, 32))
    table = {(c,) + fixed: c for c in range(17)}
    for i, row in enumerate(rows):
        require(len(row) == 8, "short matching")
        remaining = fixed[:i] + fixed[i + 1:]
        for x, y in row:
            require(1 <= x < y < 17, "bad base edge")
            for c in range(17):
                edge = tuple(sorted(((x + c) % 17, (y + c) % 17)))
                add(table, edge + remaining, c)
    for x, c in tuple(table.items()):
        add(table, tuple(i for i in range(32) if i not in x), c)
    expected = 2 * (17 + 15 * comb(17, 2))
    require(len(table) == expected, "missing outer blocks")
    return table


def stats(table):
    return len(table), sorted(Counter(mask.bit_count() for mask in faces(table).values()).items())


def derived(path):
    lines = path.read_text().splitlines()
    fields = dict(item.split("=") for item in lines[0].split())
    if lines[1].split()[0] != "status=FOUND":
        return None
    b = int(fields["b"])
    n = 16 + b
    table = {}
    for x in map(int, lines[2].split()):
        require(0 < x < 1 << n, "out-of-range bitmask")
        rep = tuple(i for i in range(n) if x & (1 << i))
        require(len(rep) == b, "incorrect weight")
        for c in range(17):
            block = tuple(sorted((i + c) % 17 if i < 17 else i for i in rep))
            add(table, block, c)
    require(len(table) == comb(n, b), "incomplete derived partition")
    full = faces(table)
    require(len(full) == comb(n, b - 1), "missing derived face")
    require(all(mask == (1 << 17) - 1 for mask in full.values()), "missing colour")
    return table, len(full)


def joined(rows, small):
    table = outer_table(rows)
    zero = [x for x, c in small.items() if c == 0]
    offsets = [x[0] for x in zero if x[1:] == (17, 18)]
    require(len(offsets) == 1, "the double-fixed pair has no unique completion")
    offset, = offsets
    rename = {}
    for omit in (17, 18):
        starter = {tuple(sorted((p - offset) % 17 for p in x if p < 17))
                   for x in zero if 35 - omit in x and omit not in x}
        labels = [17+i for i, row in enumerate(rows) if set(row) == starter]
        require(len(labels) == 1, "starter missing from outer cover")
        rename[omit], = labels
    require(rename[17] != rename[18], "two fixed sites identified")
    core = set(range(17, 32)) - set(rename.values())
    for triple, colour in small.items():
        block = tuple(sorted(core | {(p-offset) % 17 if p < 17 else rename[p]
                                     for p in triple}))
        for x in (block, tuple(p for p in range(32) if p not in block)):
            require(x not in table or table[x] == colour, "incompatible restrictions")
            table[x] = colour
    require(len(table) == 2*(17 + 15*comb(17, 2) + comb(17, 3)), "bad join domain")
    return stats(table)


def read_rows(path):
    return [[tuple(map(int, pair.split(","))) for pair in line.split()]
            for line in path.read_text().splitlines()[2:]]


if __name__ == "__main__":
    rows = read_rows(HERE.joinpath("outer.txt"))
    print("outer_vertices, star_size_histogram:", stats(outer_table(rows)))
    rejected = 0
    for row in range(15):
        for mutate in ("omit_edge", "duplicate_edge"):
            corrupt = [list(v) for v in rows]
            if mutate == "omit_edge":
                corrupt[row].pop()
            else:
                corrupt[row][0] = corrupt[row][1]
            try:
                stats(outer_table(corrupt))
            except ValueError:
                rejected += 1
            else:
                raise ValueError("corruption accepted")
    print("outer_certificate_negative_controls:", rejected, "/ 30")
    seed = None
    for file in sorted([*HERE.glob("derived*.txt"), *HERE.glob("a[345]_*.txt"), *HERE.glob("ext3_*.txt")]):
        result = derived(file)
        if result:
            table, nfaces = result
            print(file.name, "verified blocks, rainbow stars:", len(table), nfaces)
            if file.name == "a3_2_2.txt":
                seed = table
    require(seed is not None, "missing verified triple system")
    print("joined_vertices, star_size_histogram:", joined(read_rows(HERE.joinpath("join.txt")), seed))
