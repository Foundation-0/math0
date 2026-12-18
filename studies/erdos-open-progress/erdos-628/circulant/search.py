"""Construct finite covers of the labelled odd circulants; no solver dependencies."""

from itertools import combinations
from math import gcd
from pathlib import Path
import sys


def planes(d):
    total = 1 << d
    rows = []
    for j in range(d):
        w = 1 << j
        p = ((1 << w) - 1) << w
        span = w + w
        while span < total:
            p |= p << span
            span *= 2
        rows.append(p)
    return rows


def cone(bits, rows, universe, upwards):
    out = universe
    for j, p in enumerate(rows):
        if upwards and bits >> j & 1:
            out &= p
        elif not upwards and not bits >> j & 1:
            out &= ~p
    return out


def distance(n, i, j):
    x = abs(i - j)
    return 1 << (min(x, n - x) - 1)


def span(n, vertices):
    mask = 0
    for i, j in combinations(vertices, 2):
        mask |= distance(n, i, j)
    return mask


def palette(n, mask, vertices, k, budget=None):
    adj = [sum(1 << j for j, y in enumerate(vertices)
               if x != y and mask & distance(n, x, y)) for x in vertices]
    colors = [-1] * len(adj)
    classes = [0] * k
    visits = 0

    def go(left):
        nonlocal visits
        if not left:
            return True
        visits += 1
        if budget is not None and visits > budget:
            raise TimeoutError
        best = (-1, -1)
        for i, a in enumerate(adj):
            if not left >> i & 1:
                continue
            sat = sum(bool(c & a) for c in classes)
            if sat == k:
                return False
            key = (sat, (a & left).bit_count())
            if key > best:
                best, v = key, i
        bit = 1 << v
        for col, c in enumerate(classes):
            if c & adj[v]:
                continue
            classes[col] |= bit
            colors[v] = col
            if go(left ^ bit):
                return True
            classes[col] ^= bit
            if not c:
                break
        return False

    return colors if go((1 << len(adj)) - 1) else None


def build(n):
    d = n // 2
    all_d = (1 << d) - 1
    planes_d = planes(d)
    universe = (1 << (1 << d)) - 1
    remaining = universe
    cliques = {span(n, (0, *tri)) for tri in combinations(range(1, n), 3)}
    minimal = []
    for mask in sorted(cliques, key=lambda m: (m.bit_count(), m)):
        if not any(x & mask == x for x in minimal):
            minimal.append(mask)
            remaining &= ~cone(mask, planes_d, universe, True)
    kfree = remaining.bit_count()
    rows = []
    while remaining:
        mask = remaining.bit_length() - 1
        try:
            col = palette(n, mask, range(n), 6, 500)
        except TimeoutError:
            col = None
        half = list(range(1, d + 1))
        found = False
        if col is None:
            for unit in range(1, d + 1):
                if gcd(n, unit) == 1:
                    half = sorted(i * unit % n for i in range(1, d + 1))
                    if palette(n, mask, half, 3) is None:
                        found = True
                        break
        if found:
            for x in tuple(half):
                shorter = [i for i in half if i != x]
                if palette(n, mask, shorter, 3) is None:
                    half = shorter
            support = mask & span(n, half)
            row = f"{n} W {support} " + ",".join(map(str, half))
            remaining &= ~cone(support, planes_d, universe, True)
        else:
            if col is None:
                col = palette(n, mask, range(n), 6)
            if col is None:
                raise RuntimeError(f"uncovered: n={n} mask={mask}; not a disproof")
            forbidden = 0
            for i, j in combinations(range(n), 2):
                if col[i] == col[j]:
                    forbidden |= distance(n, i, j)
            support = all_d ^ forbidden
            row = f"{n} C {support} " + "".join(map(str, col))
            remaining &= ~cone(support, planes_d, universe, False)
        rows.append(row)
    return kfree, rows


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        order = int(arg)
        if not (11 <= order <= 43 and order % 2):
            raise ValueError("outside search domain")
        count, records = build(order)
        path = Path(__file__).with_name(f"n{order}.cert")
        data = ("\n".join(records) + "\n").encode("ascii")
        if path.exists() and path.read_bytes() != data:
            raise ValueError(f"existing certificate differs: {path.name}")
        if not path.exists():
            path.write_bytes(data)
        print(order, count, len(records), sum(" W " in r for r in records), flush=True)
