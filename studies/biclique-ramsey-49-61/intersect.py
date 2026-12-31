"""Read the two graphs and intersect ordinary neighbourhood sets."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def inspect(path, n, parameters):
    raw = Path(path).read_bytes()
    lines = raw.split(b'\n')
    if len(lines) != n + 1 or lines.pop() or any(len(row) != n for row in lines):
        raise ValueError('dimensions')
    for i, row in enumerate(lines):
        if row[i] != 120 or set(row[:i] + row[i+1:]) - {48, 49}:
            raise ValueError('edge alphabet')
        if row != bytes(column[i] for column in lines):
            raise ValueError('symmetry')
    for shade in (0, 1):
        neighbours = [{j for j, entry in enumerate(line) if entry == 48 + shade}
                      for line in lines]
        for left, forbidden in parameters:
            freq = Counter(len(set.intersection(*parts))
                           for parts in combinations(neighbours, left))
            if any(max(freq) >= t for t in forbidden):
                raise ValueError('forbidden biclique')
            print(n, shade, left, sum(freq.values()), max(freq),
                  *(freq[i] for i in range(max(freq) + 1)))


if __name__ == '__main__':
    _, small, large = sys.argv
    inspect(small, 49, [(3, (8,)), (4, (5, 6))])
    inspect(large, 61, [(4, (7,))])
