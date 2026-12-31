"""Recover the nine classes and test the obstruction to adding a vertex."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def check(ok, message):
    if not ok:
        raise SystemExit(message)


a = Path(__file__).with_name("colouring.txt").read_text(encoding="ascii").splitlines()
vertices = range(36)
black = [frozenset(j for j in vertices if a[i][j] == "3") for i in vertices]
classes = list(dict.fromkeys(black))
names = "".join(chr(65 + classes.index(mask)) for mask in black)
check(names == "AAAAAABBBCCCCCCDDDEEEFFFGGGHHHIIIACD", "unexpected partition")
parts = [set(i for i, row in enumerate(black) if row == mask) for mask in classes]
for i, group in enumerate(parts):
    for j, other in enumerate(parts):
        block = {a[u][v] == "3" for u in group for v in other}
        check(len(block) == 1 and (i != j or block == {False}), "mixed block")


def rotate(x):
    return x if x >= 33 else x // 3 * 3 + (x + 1) % 3


orbits = set()
for i, j in combinations(vertices, 2):
    c = a[i][j]
    check(a[rotate(i)][rotate(j)] == "1203"[int(c)], "rotation failed")
    if c == "3":
        continue
    x, y = i, j
    orbit = []
    for _ in range(3):
        orbit.append(tuple(sorted((x, y))))
        x, y = rotate(x), rotate(y)
    check(len(set(orbit)) == 3, "short orbit")
    orbits.add(min(orbit))
check(len(orbits) == 84, "unexpected number of orbits")

indices = range(9)
triangles = [q for q in combinations(indices, 3)
             if all(parts[u] <= classes[v] for u, v in combinations(q, 2))]
expanded = sum(len(parts[i]) * len(parts[j]) * len(parts[k]) for i, j, k in triangles)
check((len(triangles), expanded) == (15, 1153), "triangle counts")
new_cliques = []
for i, j in combinations(vertices, 2):
    common = black[i] & black[j]
    edges = sum(v in black[u] for u, v in combinations(common, 2))
    if j in black[i]:
        check(edges == 0, "black clique")
    else:
        new_cliques.append(edges)
check(min(new_cliques) == 9, "black saturation")
print("class sizes", *(len(g) for g in parts))
print("black triangles", expanded, "minimum cliques from adding a black edge", min(new_cliques))

# A new vertex must avoid sending black to every class of a black triangle.
# List the minimal sets of classes receiving no black edge from it.
covers = []
for size in range(10):
    for selected in combinations(indices, size):
        hit = set(selected)
        if all(hit.intersection(q) for q in triangles) and not any(c <= hit for c in covers):
            covers.append(hit)
check(len(covers) == 16, "minimal cover count")


def allowed(chosen, remaining, neighbours):
    yield chosen
    while remaining:
        x, *remaining = remaining
        compatible = [y for y in remaining if neighbours[x].isdisjoint(neighbours[y])]
        yield from allowed(chosen | {x}, compatible, neighbours)


possibilities = []
for k in "012":
    neighbours = [{j for j in vertices if a[i][j] == k} for i in vertices]
    histogram = Counter(len(neighbours[i] & neighbours[j]) for i, j in combinations(vertices, 2))
    check(histogram == {0: 312, 1: 318}, "unexpected common-neighbour counts")
    choices = list(allowed(set(), list(vertices), neighbours))
    check(Counter(map(len, choices)) == {0: 1, 1: 36, 2: 312, 3: 764, 4: 472, 5: 59},
          "unexpected neighbourhood counts")
    possibilities.append(choices)

print("omitted classes, vertices to cover, individual colour capacities")
for cover in covers:
    required = set.union(*(parts[i] for i in cover))
    cap = [max(len(s & required) for s in choices) for choices in possibilities]
    check(sum(cap) < len(required), "inconclusive extension test")
    print("".join(chr(65 + i) for i in sorted(cover)), len(required), *cap)

# This part uses just the graph of black classes. Every triangle cover
# contains a union of ten old vertices with no black edge.
independent = []
all_hits = 0
for mask in range(512):
    picked = {i for i in indices if mask >> i & 1}
    if all(parts[i].isdisjoint(classes[j]) for i, j in combinations(picked, 2)):
        independent.append(picked)
    if all(picked.intersection(q) for q in triangles):
        all_hits += 1
        check(any(c <= picked for c in covers), "missing minimal cover")
ten = [s for s in independent if sum(len(parts[i]) for i in s) == 10]
check(all_hits == 201 and len(ten) == 6, "cover or independent set count")
check(all(any(s <= c for s in ten) for c in covers), "cover with no independent ten")
print("triangle covers", all_hits, "independent tens",
      *("".join(chr(65 + i) for i in sorted(s)) for s in ten))

# Rank positive class sizes for the prescribed symmetry. Each size is
# 3 times the number of rotating triples plus its number of fixed points.
maximal = [s for s in independent if not any(s < t for t in independent)]
adjacent = [[parts[i] <= classes[j] for j in indices] for i in indices]


def candidates(prefix, left, fixed):
    p = len(prefix)
    if fixed > 3 or left < 9 - p or left < 3 * (9 - p) - 2 * (3 - fixed):
        return
    if any(sum(prefix[i] if i < p else 1 for i in s) > 10 for s in maximal):
        return
    if p == 9:
        if left == 0:
            yield prefix
        return
    for weight in range(1, min(10, left) + 1):
        yield from candidates(prefix + (weight,), left - weight, fixed + weight % 3)


def pairs(k):
    return k * (k - 1) // 2


def available_cycles(sizes):
    count = 0
    for i in indices:
        for j in range(i + 1):
            diagonals = pairs(sizes[i]) if i == j else sizes[i] * sizes[j]
            both = sum(sizes[k] for k in indices if not adjacent[i][k] and not adjacent[j][k])
            if not adjacent[i][j]:
                both -= 2
            count += diagonals * pairs(both)
    check(count % 2 == 0, "unpaired cycles")
    return count // 2


ranking = sorted((available_cycles(w), w) for w in candidates((), 36, 0))
check(len(ranking) == 156 and ranking[0][0] == 5733, "size search")
best = [w for score, w in ranking if score == 5733]
check(len(best) == 2 and tuple(map(len, parts)) in best, "unexpected optimal sizes")
print("size vectors", len(ranking), "minimum candidate cycles", ranking[0][0], "ties", len(best))
