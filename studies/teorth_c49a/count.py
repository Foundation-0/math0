"""Count compatible triples, including all repetitions, then reconstruct reachability."""

from collections import defaultdict
from hashlib import sha256
from itertools import product, permutations
from pathlib import Path


def read(path):
    it = iter(map(int, path.read_bytes().split()))
    n, size = next(it), next(it)
    relation = {(next(it), next(it), next(it)) for _ in range(size)}
    if len(relation) != size or not relation <= set(product(range(n), repeat=3)):
        raise ValueError("invalid relation")
    for t in relation:
        if not set(permutations(t)) <= relation:
            raise ValueError("asymmetric relation")
    if any((i, i, i) not in relation for i in range(n)):
        raise ValueError("missing diagonal")
    edges = {}
    for _ in range(next(it)):
        i, j, count = next(it), next(it), next(it)
        words = [next(it) for _ in range(count)]
        if not (0 <= i < n and 0 <= j < n and (i, j) not in edges):
            raise ValueError("bad edge")
        if count <= 0 or len(set(words)) != count or min(words) < 0 or max(words) >= 32768:
            raise ValueError("bad words")
        edges[i, j] = words
    if next(it, None) is not None:
        raise ValueError("trailing input")
    return relation, edges


def counts(lists):
    # For fixed x,y the third label is (x & y) plus any subset
    # of the positions on which both are zero.
    m = len(lists)
    occurrences = [[] for _ in range(32768)]
    for i, words in enumerate(lists):
        for w in words:
            occurrences[w].append(i)
    table = {}
    for i, first in enumerate(lists):
        for j in range(i, m):
            row = [0] * m
            for x in first:
                for y in lists[j]:
                    common = x & y
                    free = 32767 ^ (x | y)
                    sub = free
                    while True:
                        for k in occurrences[common | sub]:
                            row[k] += 1
                        if sub == 0:
                            break
                        sub = (sub - 1) & free
            table[i, j] = table[j, i] = row
    return table


def replay(path):
    relation, edges = read(path)
    pairs = list(edges)
    indices = range(len(pairs))
    table = counts(list(edges.values()))
    arcs = defaultdict(set)
    digest = sha256()
    allowed = live = total = 0
    for i, j, k in product(indices, repeat=3):
        count = table[i, j][k]
        digest.update(f"{i} {j} {k} {count}\n".encode("ascii"))
        if count != table[k, i][j]:
            raise ValueError("count symmetry")
        src, dst = zip(pairs[i], pairs[j], pairs[k])
        if src in relation:
            allowed += 1
            if count:
                live += 1
                total += count
        if count:
            if len(set(dst)) == 1 and src in relation:
                # Each word accounts for one constant triple on this edge.
                if i != j or i != k or count != len(edges[pairs[i]]):
                    raise ValueError("nonidentical transitions merge")
            arcs[src].add(dst)

    starts = {t for t in product((0, 1), repeat=3) if sum(t) != 2}
    ends = {t for t in product((0, 1), repeat=3) if sum(t) != 1}
    # Restricting the vertex set retains exactly the arcs with both ends inside.
    n = 1 + max(map(max, relation))
    first = 8 if path.name == "automaton.txt" else n
    for size in range(first, n + 1):
        seen = set(starts)
        stack = list(seen)
        while stack:
            for u in arcs[stack.pop()] - seen:
                if max(u) < size:
                    seen.add(u)
                    stack.append(u)
        if seen != {s for s in relation if max(s) < size}:
            raise ValueError("reachability mismatch")
        if seen & ends != {(0, 0, 0), (1, 1, 1)}:
            raise ValueError("endpoint mismatch")
        if size < n:
            print(size, "states,", len(seen), "reachable triples")
    print(path.name, len(pairs)**3, "ordered edge triples,", allowed, "allowed,", live, "live")
    print(len(seen), "reachable state triples,", total, "compatible ordered label triples on allowed sources")
    print("Counts SHA-256", digest.hexdigest())


def compare_core():
    vertices = [0, 1, 2, 3, 4, 6, 7, 8]
    renumber = {v: i for i, v in enumerate(vertices)}
    old, source = read(Path(__file__).with_name("gupta.txt"))
    new, target = read(Path(__file__).with_name("automaton.txt"))
    restricted = {tuple(renumber[i] for i in t) for t in old if set(t) <= renumber.keys()}
    if restricted != {t for t in new if max(t) < 8}:
        raise ValueError("core relation")
    before = {(renumber[i], renumber[j], w) for (i, j), words in source.items()
              if i in renumber and j in renumber for w in words}
    after = {(i, j, w) for (i, j), words in target.items() if max(i, j) < 8 for w in words}
    print("Core entries kept", len(before & after), "removed", len(before - after),
          "added", len(after - before))


if __name__ == "__main__":
    compare_core()
    for name in ("gupta.txt", "automaton.txt"):
        replay(Path(__file__).with_name(name))
