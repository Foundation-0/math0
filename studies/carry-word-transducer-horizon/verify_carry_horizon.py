"""Exact integer checks for the carry-word horizon. Use --obdd for large images."""

from argparse import ArgumentParser
from functools import cache


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def step(n, x):
    r = (x >> 1) | ((x & 1) << (n - 1))
    carries = (x ^ r ^ (x + r + 1)) >> 1
    return (x + (r ^ carries)) % (1 << n)


def ripple(n, x):
    h, g, result = 1, 0, 0
    for i in range(n):
        b = (x >> i) & 1
        y = (x >> ((i + 1) % n)) & 1
        h = (b + y + h) // 2
        g, digit = divmod(b + (y ^ h) + g, 2)
        result |= digit << i
    return result


def scan(n, x):
    start = 1 - (x & 1)
    state = 2 * ((x >> start) & 1)
    result = 0
    for i in range(start, n):
        y = (x >> ((i + 1) % n)) & 1
        result |= (y | (state == 1)) << i
        state = min(2, max(0, state + 2 * y - 1))
    return result


def times(n):
    return 2 * (n // 2), n - 3 + max(0, (n - 3).bit_length() - 1)


def cycle(n):
    words = []
    for a in range(2 * ((n - 1) // 2) + 1):
        run = (1 << (a + 1)) - 2
        words.append(run + sum(1 << i for i in range(a + 2, n, 2)))
    require(len(set(words)) == len(words), "period", n)
    for i, x in enumerate(words):
        require(0 < x < (1 << n) - 1 and step(n, x) == words[i - 1], "cycle", n, x)
    return set(words)


def on_cycle(n, x):
    tail = x >> 1
    a = (tail ^ (tail + 1)).bit_length() - 1
    if x & 1 or a > 2 * ((n - 1) // 2):
        return False
    pairs = (n - 1 - a) // 2
    return tail >> a == 2 * ((1 << (2 * pairs)) - 1) // 3


def census(n):
    orbit = cycle(n)
    mask = (1 << n) - 1
    depth = {x: 0 for x in orbit}
    for x in range(mask + 1):
        y = step(n, x)
        require(y == ripple(n, x) == scan(n, x), "column", n, x)
        require(on_cycle(n, x) == (x in orbit), "membership", n, x)
        if x in (0, mask):
            require(y == x, "constant", n, x)
            continue
        path = []
        v = x
        while v not in depth:
            depth[v] = -1
            path.append(v)
            v = step(n, v)
        require(depth[v] >= 0, "unexpected cycle", n, x)
        distance = depth[v]
        for v in reversed(path):
            distance += 1
            depth[v] = distance
    require(len(depth) == mask - 1 and max(depth.values()) == max(times(n)), "depth", n)
    require((depth[mask >> 1], depth[2]) == times(n), "witnesses", n)


def witnesses(n):
    odd, even = times(n)
    require((even > odd) == ((n >= 11 and n % 2 == 1) or n >= 19), "threshold", n)
    checks = {(1 << j) + j - 1: (1 << ((1 << j) + 1)) - 2
              for j in range((n - 1).bit_length())}
    for seed, entry in (((1 << (n - 1)) - 1, odd), (2, even)):
        x = seed
        for t in range(max(entry, max(checks)) + 1):
            if seed == 2 and t in checks:
                require(x == checks[t], "checkpoint", n, t)
            require(on_cycle(n, x) == (t >= entry), "entry", n, seed, t)
            x = step(n, x)


class Diagram:
    """A node is the pair of suffix sets after reading a zero or a one.

    Node 0 accepts nothing. Node 1 accepts just the empty suffix. All other
    nodes use one bit, even when the two branches have the same child.
    """

    def __init__(self):
        self.nodes = [(0, 0), (0, 0)]
        self.table = {(0, 0): 0}

    def node(self, lo, hi):
        key = lo, hi
        i = self.table.setdefault(key, len(self.nodes))
        if i == len(self.nodes):
            self.nodes.append(key)
        return i

    def seeds(self, n):
        full, need_one, need_zero = 1, 0, 0
        for _ in range(n - 1):
            full, need_one, need_zero = (
                self.node(full, full),
                self.node(need_one, full),
                self.node(full, need_zero),
            )
        return self.node(need_one, need_zero)

    def count(self, root):
        sizes = [0, 1]
        for lo, hi in self.nodes[2:]:
            sizes.append(sizes[lo] + sizes[hi])
        return sizes[root]

    def image(self, root):
        result = Diagram()
        node = result.node
        edges = result.nodes

        @cache
        def union(i, j):
            if i == j or not j:
                return i
            if not i:
                return j
            a, b = edges[i]
            c, d = edges[j]
            return node(union(a, c), union(b, d))

        @cache
        def visit(i, state, sentinel):
            if not i:
                return 0
            if i == 1:
                return node(0, 1) if sentinel or state == 1 else node(1, 0)
            lo, hi = self.nodes[i]
            left = visit(lo, max(0, state - 1), sentinel)
            right = visit(hi, min(2, state + 1), sentinel)
            if state == 1:
                return node(0, union(left, right))
            return node(left, right)

        even, odd = self.nodes[root]
        lo, hi = self.nodes[even]
        tail = union(visit(lo, 0, 0), visit(hi, 2, 0))
        output = union(node(tail, 0), visit(odd, 2, 1))
        visit.cache_clear()
        union.cache_clear()
        del visit, union
        return result, output


def symbolic(n):
    orbit = cycle(n)
    diagram = Diagram()
    root = diagram.seeds(n)
    size = diagram.count(root)
    require(size == (1 << n) - 2, "initial set", n)
    last = [size]
    for t in range(max(times(n))):
        require(size > len(orbit), "early entry", n, t)
        diagram, root = diagram.image(root)
        size = diagram.count(root)
        last.append(size)
    require(size == len(orbit), "image size", n, size)
    if n in (130, 131):
        expected = [133, 131, 130, 129] if n == 130 else [134, 133, 132, 131]
        require(last[-4:] == expected, "final sizes", n, last[-4:])
    for x in orbit:
        i = root
        for k in range(n):
            i = diagram.nodes[i][(x >> k) & 1]
        require(i == 1, "missing cycle word", n, x)
    print(f"OBDD n={n} H={len(last)-1} final sizes={last[-4:]}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--obdd", action="store_true",
                        help="include symbolic images through 131 bits")
    args = parser.parse_args()
    for n in range(3, 17):
        census(n)
    print("All words at widths 3 to 16 agree")
    widths = sorted(set(range(3, 130)) |
                    {(1 << j) + gap for j in range(7, 13) for gap in (1, 2, 3)})
    for n in widths:
        witnesses(n)
    print(f"Both witnesses and checkpoints at {len(widths)} widths through {max(widths)}")
    for n, expected in ((3, 2), (11, 11), (18, 18), (19, 20), (34, 35), (35, 37),
                        (66, 68), (67, 70), (130, 133), (131, 135), (258, 262),
                        (259, 264), (4099, 4108)):
        require(max(times(n)) == expected, "horizon", n)
    print("H(131) = 135")
    images = (3, 11, 18, 19, 34, 35, 66, 67, 130, 131) if args.obdd else (3, 11, 19)
    for n in images:
        symbolic(n)
    print("PASS")


if __name__ == "__main__":
    main()
