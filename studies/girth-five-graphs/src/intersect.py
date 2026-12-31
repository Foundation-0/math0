"""Check the edge stream by intersecting adjacency sets."""
import json
import sys
from itertools import combinations
from pathlib import Path


def demand(ok, reason):
    if not ok:
        raise ValueError(reason)


def numbers(line, count):
    values = tuple(map(int, line.split()))
    demand(len(values) == count and " ".join(map(str, values)) + "\n" == line,
           "noncanonical numbers")
    return values


def graph(n, rows):
    adjacency = [set() for _ in range(n)]
    last = (-1, -1)
    for u, v in rows:
        demand(0 <= u < v < n, "endpoint")
        demand((u, v) > last, "edge order or duplicate")
        adjacency[u].add(v)
        adjacency[v].add(u)
        last = u, v
    for a, b in combinations(range(n), 2):
        shared = adjacency[a].intersection(adjacency[b])
        demand(not (shared and b in adjacency[a]), "triangle")
        demand(len(shared) <= 1, "four-cycle")
    # Each missing edge must complete a short cycle.
    for start in range(n):
        reached = {start}
        for _ in range(3):
            reached = reached.union(*(adjacency[v] for v in reached))
        demand(len(reached) == n, "an edge can be added")
    return adjacency


def lean_match(text, n, m, previous, adj):
    code = bytearray()
    table = 0
    for i, neighbours in enumerate(adj):
        row = bytes([len(neighbours), *sorted(neighbours)])
        demand(len(row) <= 16, "row width")
        code.extend(row.ljust(16, b"\0"))
        table += sum(1 << (192*i + j) for j in neighbours)
    for fragment in (
        f"def code{n} : Nat := {hex(int.from_bytes(code, 'little'))}",
        f"def table{n} : Nat := {hex(table)}",
        f"theorem graph{n} : Witness (lists code{n}) {n} {m} :=",
        f"theorem bound{n} : Attainable {n} {m} ∧ {previous} < {m} :=",
    ):
        demand(fragment in text, "Lean and data disagree")


def run():
    summary = json.loads(Path("data/sources.json").read_text(encoding="utf-8"))
    lookup = {n: max(x, y) for n, x, y in summary["table"]}
    for paper in summary["sources"].values():
        for order, value in paper.get("entries", {}).items():
            k = int(order)
            lookup[k] = max(lookup.get(k, 0), value)
    lean = set(Path("lean/Girth.lean").read_text(encoding="utf-8").splitlines())
    path = sys.argv[1] if len(sys.argv) == 2 else "data/edges.txt"
    demand(len(sys.argv) <= 2, "argument count")
    orders = [i for i in range(137, 172) if i not in {145, 161, 162, 163}]
    total = 0
    with open(path, encoding="ascii", newline="") as stream, open(
        "data/claims.txt", encoding="ascii", newline=""
    ) as ledger:
        for i in orders:
            n, m = numbers(stream.readline(), 2)
            k, p, size = numbers(ledger.readline(), 3)
            demand(n == i == k and size == m and lookup[n] == p < m, "claim")
            adj = graph(n, (numbers(stream.readline(), 2) for _ in range(m)))
            demand(sum(map(len, adj)) == 2*m, "edge count")
            lean_match(lean, n, m, p, adj)
            total += m
        demand(stream.read() == ledger.read() == "", "trailing records")
    demand(total == 26571, "edge total")
    print(f"Accepted {len(orders)} graphs and {total} edges by set intersection.")


if __name__ == "__main__":
    try:
        run()
    except (OSError, ValueError, KeyError, TypeError) as err:
        sys.exit(f"Rejected input ({err})")
