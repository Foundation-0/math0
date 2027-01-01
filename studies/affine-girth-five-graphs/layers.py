"""Verify by growing breadth-first layers to distance two at each root."""
from pathlib import Path
import sys


def verify(path):
    raw = Path(path).read_bytes()
    rows = raw.splitlines(keepends=True)
    def pair(line):
        a, b = map(int, line.split())
        if line != ("%d %d\n" % (a, b)).encode():
            raise ValueError
        return a, b

    size, count = pair(rows.pop(0))
    if not (5 <= size < 256 and len(rows) == count):
        raise ValueError
    adj = [[] for _ in range(size)]
    prev = (-1, -1)
    for line in rows:
        a, b = pair(line)
        if not 0 <= a < b < size or prev >= (a, b):
            raise ValueError
        prev = a, b
        adj[a].append(b)
        adj[b].append(a)
    total = 0
    for root, first in enumerate(adj):
        reached = set(first)
        reached.add(root)
        second = []
        for vertex in first:
            for child in adj[vertex]:
                if child == root:
                    continue
                if child in reached:
                    raise ValueError
                reached.add(child)
                second.append(child)
        layer = set(second)
        # Each edge joining two branches of this layer closes a 5-cycle.
        for child in second:
            total += sum(w in layer for w in adj[child])
    if total == 0 or total % 10:
        raise ValueError
    degrees = list(map(len, adj))
    return size, count, 5, min(degrees), max(degrees), total // 10


if __name__ == "__main__":
    status = 0 if len(sys.argv) > 1 else 2
    for file in sys.argv[1:]:
        try:
            print(*verify(file))
        except (OSError, ValueError, IndexError):
            print("REJECT")
            status = 1
    sys.exit(status)
