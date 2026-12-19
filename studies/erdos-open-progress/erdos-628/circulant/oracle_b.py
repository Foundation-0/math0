"""Independent replay: gap compositions, sparse subset DFS, independent-set covers."""

from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys


def colourable(order, jumps, vertices, limit):
    stable = [0]
    for i, v in enumerate(vertices):
        forbidden = sum(1 << h for h in range(i)
                        if (v - vertices[h]) % order in jumps)
        stable += [x | (1 << i) for x in stable if not x & forbidden]
    full = (1 << len(vertices))-1
    alpha = max(map(int.bit_count, stable))
    contain = [sorted((x for x in stable if x >> h & 1),
                      key=int.bit_count, reverse=True) for h in range(len(vertices))]
    stable_lookup = set(stable)

    @lru_cache(None)
    def cover(left, k):
        if left in stable_lookup:
            return True
        if k <= 1 or left.bit_count() > k*alpha:
            return False
        pivot = (left & -left).bit_length()-1
        need = left.bit_count() - (k-1)*alpha
        for part in contain[pivot]:
            if part.bit_count() < need:
                break
            if left & part == part and cover(left ^ part, k-1):
                return True
        return False

    return cover(full, limit)


def inspect(order, payload):
    if order % 2 == 0 or not 11 <= order <= 43:
        raise ValueError("bad order")
    h = order // 2
    top = 1 << h
    def jumps(m):
        return {v for v in range(1, order) if m >> (min(v, order-v)-1) & 1}
    certificates = payload.decode("ascii").split("\n")
    if certificates.pop() != "" or not certificates or len(set(certificates)) != len(certificates):
        raise ValueError("bad file")
    palettes, splits = [], []
    for text in certificates:
        nn, label, digits, token = text.split(" ")
        mask = int(digits)
        if nn != str(order) or str(mask) != digits or not 0 <= mask < top:
            raise ValueError("bad header")
        if label == "C":
            if len(token) != order or set(token) - set("012345"):
                raise ValueError("bad colour")
            allowed = {step for step in range(1, order) if all(
                token[i] != token[(i+step) % order] for i in range(order))}
            if allowed != jumps(mask):
                raise ValueError("distance mismatch")
            palettes.append(mask)
        elif label == "W":
            vertices = tuple(map(int, token.split(",")))
            if (",".join(map(str, sorted(set(vertices)))) != token or
                    not all(0 < v < order for v in vertices) or
                    any((-v) % order in vertices for v in vertices)):
                raise ValueError("not a reflection packing")
            if colourable(order, jumps(mask), vertices, 3):
                raise ValueError("failed chromatic lower bound")
            splits.append(mask)
        else:
            raise ValueError("bad label")

    # A clique's four clockwise gaps sum to the order. Its diagonals have
    # lengths a+b and b+c, up to reversing direction.
    supports = set()
    for a, ab, abc in combinations(range(1, order), 3):
        b, c, d = ab-a, abc-ab, order-abc
        lengths = {min(i, order-i) for i in (a, b, c, d, ab, b+c)}
        supports.add(sum(1 << (i-1) for i in lengths))
    guard = [[] for _ in range(h)]
    for t in sorted(supports, key=lambda x: (x.bit_count(), x)):
        j = t.bit_length()-1
        rest = t ^ (1 << j)
        if not any((w & rest) == w for w in guard[j]):
            guard[j].append(rest)
    retain = [sum(1 << i for i, m in enumerate(palettes) if m >> j & 1)
              for j in range(h)]

    def walk(start, chosen, witnesses):
        if witnesses == 0 and not any((w & chosen) == w for w in splits):
            raise ValueError(f"uncovered {order}:{chosen}")
        total = 1
        for j in range(start, h):
            if not any((chosen & w) == w for w in guard[j]):
                total += walk(j+1, chosen | (1 << j), witnesses & retain[j])
        return total

    return walk(0, 0, (1 << len(palettes)) - 1)


def small_stable():
    count = 0
    for r in (2, 3, 4, 5):
        for a in range(2, 7):
            for b in range(a, 7):
                # Cycle: common path, a-private path, common singleton, b-private path.
                c = 2*r-2
                left = list(range(c+a))
                right = [*range(c), *range(c+a-1, c+a+b-1)]
                host = list(range(c+a+b-1))
                def stable(order, points):
                    flags = [x in points for x in order]
                    return not any(x and flags[(i+1) % len(order)]
                                   for i, x in enumerate(flags))
                if len(left) != 2*r+a-2 or len(right) != 2*r+b-2:
                    raise ValueError("wrong cycle size")
                for points in combinations(host, r):
                    l = set(points) <= set(left) and stable(left, points)
                    z = set(points) <= set(right) and stable(right, points)
                    if (l and z) or ((l or z) and not stable(host, points)):
                        raise ValueError("invalid packing")
                count += 1
    return count


def example():
    edges = {3, 6, 7, 11, 13, 14, 15, 16, 18, 22, 23, 26}
    vertices = tuple(range(29))
    for sides, k, answer in ((vertices, 6, False), (vertices, 7, True),
                              (vertices[1::2], 3, False), (vertices[2::2], 3, False)):
        if colourable(29, edges, sides, k) != answer:
            raise ValueError("wrong example")
    if not (edges & {(x+y) % 29 for x in edges for y in edges}):
        raise ValueError("missing triangle")
    for a, b, c in combinations(sorted(edges), 3):
        if {b-a, c-a, c-b} <= edges:
            raise ValueError("clique too large")


if __name__ == "__main__":
    folder = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).parent
    for n in range(11, 44, 2):
        print(n, inspect(n, folder.joinpath("n%d.cert" % n).read_bytes()))
    example()
    print("demo 29 7 3 split; Schrijver packings", small_stable())
