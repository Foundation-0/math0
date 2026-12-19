"""Verify a distance-set cover by Boolean-lattice closure. Standalone."""

from itertools import combinations
from pathlib import Path
import re
import sys


def proper(n, d, points, k):
    edges = [set() for _ in points]
    for i, j in combinations(range(len(points)), 2):
        g = abs(points[j] - points[i])
        if d & (1 << (min(g, n-g) - 1)):
            edges[i].add(j)
            edges[j].add(i)
    color = [-1] * len(points)

    def visit(left, used):
        if not left:
            return True
        options = {}
        for v in left:
            bad = {color[u] for u in edges[v]}
            options[v] = [a for a in range(min(k, used + 1)) if a not in bad]
            if not options[v]:
                return False
        v = min(left, key=lambda u: (len(options[u]), -len(edges[u]), u))
        for a in options[v]:
            color[v] = a
            if visit(left - {v}, max(used, a + 1)):
                return True
        color[v] = -1
        return False

    return visit(set(range(len(points))), 0)


def check(n, raw):
    d = n // 2
    if n not in range(11, 44, 2) or not raw or not raw.endswith(b"\n"):
        raise ValueError("domain or framing")
    size = 1 << d
    cuts, down, up = (bytearray((size + 7) // 8) for _ in range(3))
    for tri in combinations(range(1, n), 3):
        m = 0
        for i, j in combinations((0, *tri), 2):
            m |= 1 << (min(j-i, n+i-j) - 1)
        cuts[m >> 3] |= 1 << (m & 7)
    lines = raw[:-1].split(b"\n")
    if len(set(lines)) != len(lines):
        raise ValueError("duplicate")
    for line in lines:
        fields = re.fullmatch(rb"([1-9][0-9]*) ([CW]) (0|[1-9][0-9]*) ([0-9,]+)", line)
        if fields is None:
            raise ValueError("row")
        nn, kind, mask, word = fields.groups()
        m = int(mask)
        if int(nn) != n or m >= size:
            raise ValueError("index")
        if kind == b"C":
            if len(word) != n or not re.fullmatch(b"[0-5]+", word):
                raise ValueError("palette")
            forbidden = 0
            for i, j in combinations(range(n), 2):
                if word[i] == word[j]:
                    forbidden |= 1 << (min(j-i, n+i-j)-1)
            if m != size - 1 - forbidden:
                raise ValueError("color support")
            dest = down
        else:
            if not re.fullmatch(rb"[1-9][0-9]*(,[1-9][0-9]*)*", word):
                raise ValueError("vertex format")
            pts = list(map(int, word.split(b",")))
            if pts != sorted(set(pts)) or max(pts) >= n or set(pts) & {n-x for x in pts}:
                raise ValueError("reflected copies intersect or invalid point")
            if proper(n, m, pts, 3):
                raise ValueError("3-colorable witness")
            dest = up
        dest[m >> 3] |= 1 << (m & 7)

    c, low, high = (int.from_bytes(a, "little") for a in (cuts, down, up))
    table = (1 << size) - 1
    for i in range(d):
        w = 1 << i
        band = ((1 << w) - 1) << w
        for j in range(i+1, d):
            band |= band << (1 << j)
        c |= (c << w) & band
        high |= (high << w) & band
        low |= (low & band) >> w
    if c | low | high != table:
        raise ValueError("uncovered distance set")
    return size - c.bit_count()


def schrijver():
    checked = 0
    for r in range(2, 6):
        for s, t in combinations(range(2, 8), 2):
            # Use b=t-1: combinations encode 2 <= s <= b <= 6.
            b = t-1
            n = 2*r+s+b-3
            p = set(range(1, s))
            q = set(range(n-b+1, n))
            def family(cycle):
                cycle = sorted(cycle)
                edges = {frozenset((x, cycle[i-1])) for i, x in enumerate(cycle)}
                return {a for a in combinations(cycle, r)
                        if not any(e.issubset(a) for e in edges)}
            whole = set(range(n))
            a, z, host = family(whole-q), family(whole-p), family(whole)
            if (len(whole-q) != 2*r+s-2 or len(whole-p) != 2*r+b-2 or
                    not a or not z or not (a | z) <= host or a & z):
                raise ValueError("Schrijver packing")
            checked += 1
    return checked


def demo():
    n, m = 29, 13412
    pts = list(range(n))
    if proper(n, m, pts, 6) or not proper(n, m, pts, 7):
        raise ValueError("order-29 chromatic number")
    def complete(seq):
        return all(m & (1 << (min(j-i, n+i-j)-1)) for i, j in combinations(seq, 2))
    if not any(complete((0, *p)) for p in combinations(range(1, n), 2)) or any(
            complete((0, *p)) for p in combinations(range(1, n), 3)):
        raise ValueError("order-29 clique number")
    if any(proper(n, m, list(range(i, n, 2)), 3) for i in (1, 2)):
        raise ValueError("order-29 split")


if __name__ == "__main__":
    directory = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).parent
    for order in range(11, 44, 2):
        print(order, check(order, directory.joinpath(f"n{order}.cert").read_bytes()))
    demo()
    print("demo 29 7 3 split; Schrijver packings", schrijver())
