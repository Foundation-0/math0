"""Use sets of occupied columns, with the leftmost column numbered first."""
from collections import Counter
import os
import sys


def load_supports(filename, width, cardinality):
    result = []
    with open(filename, "r", encoding="ascii", newline="") as stream:
        for line in stream:
            if len(line) != width + 1 or line[-1] != "\n":
                raise RuntimeError("line format")
            support = set()
            for col, symbol in enumerate(line[:-1]):
                if symbol == "1":
                    support.add(col)
                elif symbol != "0":
                    raise RuntimeError("nonbinary symbol")
            result.append(frozenset(support))
    if len(result) != cardinality:
        raise RuntimeError("wrong cardinality")
    return result


class TooClose(Exception):
    pass


def audit(family):
    distances = Counter()
    for j, right in enumerate(family):
        for i in range(j):
            left = family[i]
            distance = len(left) + len(right) - 2 * len(left.intersection(right))
            if distance <= 9:
                raise TooClose(distance)
            distances[distance] += 1
    if {len(block) for block in family} != {8} or min(distances) != 10:
        raise RuntimeError("wrong weight or minimum")
    if len(set(family)) != len(family):
        raise RuntimeError("duplicate")
    return distances


def controls(family):
    first = family[0]
    match = next(block for block in family[1:] if len(block & first) == 3)
    enlarged = first.union({min(match - first)})
    changed = enlarged.difference({max(first - match)})
    for replacement, target in zip((enlarged, changed), (9, 8)):
        if len(replacement ^ match) != target:
            raise RuntimeError("test did not introduce the intended error")
        try:
            audit([replacement] + family[1:])
        except TooClose as cause:
            if cause.args != (target,):
                raise
            continue
        raise RuntimeError("missed corruption")


if __name__ == "__main__":
    directory, = sys.argv[1:] or [os.path.join(os.path.dirname(__file__), "data")]
    for length, count, total in [(57, 2916, 4250070), (60, 3149, 4956526)]:
        name = os.path.join(directory, "code%d.txt" % length)
        code = load_supports(name, length, count)
        table = audit(code)
        if sum(table.values()) != total:
            raise RuntimeError("incomplete traversal")
        controls(code)
        print(length, len(code), len(code[0]), min(table), total,
              table[10], table[12], table[14], table[16], "rejected", 9, 8)
