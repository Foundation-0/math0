"""Differential checks of every native path against integer-only Python oracles."""

import ctypes as ct
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import sys
import unittest

U32 = ct.c_uint32
I32 = ct.c_int32
NAMES = ("scalar", "AVX2", "AVX-512F")
LIBRARY = Path(__file__).resolve().parents[1] / "build" / "libmatroid.so"
SENTINEL = 0xA5A5A5A5
SIZES = (0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32)
BATCHES = (1, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 65)


def load_native():
    if not LIBRARY.exists():
        subprocess.run(["make", "-s", "build/libmatroid.so"], cwd=LIBRARY.parents[1], check=True)
    lib = ct.CDLL(str(LIBRARY))
    head = [ct.c_int, ct.c_size_t, U32]
    ptr = ct.POINTER(U32)
    tail = [ct.POINTER(I32), ptr, ptr]
    lib.mg_supported.argtypes = [ct.c_int]
    lib.mg_best.argtypes = []
    lib.mg_linear.argtypes = [*head, ptr, *tail]
    lib.mg_graphic.argtypes = [*head, U32, ptr, ptr, *tail]
    return lib  # All four functions return int, the ctypes default.


def linear_reference(columns, order):
    """Transpose the columns, then pick row pivots in the given column order."""
    rows = [0] * 32
    for e, column in enumerate(columns):
        while column:
            bit = column & -column
            rows[bit.bit_length() - 1] |= 1 << e
            column ^= bit
    chosen = 0
    for e in order:
        mask = 1 << e
        for i, row in enumerate(rows):
            if row & mask:
                chosen |= mask
                rows.pop(i)
                rows = [r ^ row if r & mask else r for r in rows]
                break
    return chosen.bit_count(), chosen


def graphic_reference(edges, order, vertices):
    """Search the current forest for a path before accepting an edge."""
    neighbors = [0] * vertices
    chosen = 0
    for e in order:
        u, v = edges[e]
        pending = seen = 1 << u
        while pending and not seen & (1 << v):
            bit = pending & -pending
            pending ^= bit
            new = neighbors[bit.bit_length() - 1] & ~seen
            pending |= new
            seen |= new
        if not seen & (1 << v):
            neighbors[u] |= 1 << v
            neighbors[v] |= 1 << u
            chosen |= 1 << e
    return chosen.bit_count(), chosen


def reference(instances, weights, vertices=None):
    order = sorted(range(len(weights)), key=lambda i: (-weights[i], i))
    if vertices is None:
        return [linear_reference(x, order) for x in instances]
    return [graphic_reference(x, order, vertices) for x in instances]


def exhaustive(columns, weights):
    """Small cases only. Compare every independent set by size, weight, then index."""
    best = (-1, 0, (), 0)
    for mask in range(1 << len(columns)):
        included = tuple((mask >> e) & 1 for e in range(len(columns)))
        span = {0}
        weight = 0
        for e, use in enumerate(included):
            if use:
                span |= {x ^ columns[e] for x in span}
                weight += weights[e]
        if len(span) == 1 << mask.bit_count():
            best = max(best, (mask.bit_count(), weight, included, mask))
    return best[0], best[3]


class Batch:
    """Pack instances once. Element e in lane i is at offset e * count + i."""

    def __init__(self, lib, instances, weights, vertices=None):
        count, n = len(instances), len(weights)
        elements = [x for group in zip(*instances, strict=True) for x in group]
        array = U32 * (n * count)
        if vertices is None:
            self.kernel = lib.mg_linear
            inputs = (array(*elements),)
        else:
            self.kernel = lib.mg_graphic
            left = array(*(u for u, _ in elements))
            right = array(*(v for _, v in elements))
            inputs = (vertices, left, right)
        self.ranks = (U32 * count)()
        self.bases = (U32 * count)()
        self.args = (count, n, *inputs, (I32 * n)(*weights), self.ranks, self.bases)

    def run(self, isa):
        status = self.kernel(isa, *self.args)
        if status:
            raise RuntimeError(f"native error {status} for ISA {isa}")

    def results(self):
        return list(zip(self.ranks, self.bases, strict=True))


def varied(n, count, vertices):
    """Mix low and full rank, loops, parallel elements, and high bits in one batch."""
    rng = Random(7919 * n + count)
    for lane in range(count):
        pattern = (lane + count) % 8
        if vertices is None:
            if pattern == 0:
                yield [0] * n
            elif pattern == 1:
                yield [1 << (31 - i) for i in range(n)]
            elif pattern == 2:
                yield [0xFFFFFFFF] * n
            else:
                yield [rng.getrandbits(5 if pattern == 3 else 32) for _ in range(n)]
        elif pattern == 0:
            yield [(vertices - 1, vertices - 1)] * n
        elif pattern == 1:
            yield [(i % vertices, (i + 1) % vertices) for i in range(n)]
        elif pattern == 2:
            yield [(0, vertices - 1)] * n
        else:
            yield [(rng.randrange(vertices), rng.randrange(vertices)) for _ in range(n)]


class NativeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = load_native()
        cls.paths = [i for i in range(-1, len(NAMES)) if cls.lib.mg_supported(i)]

    def check_batch(self, instances, weights, vertices=None, *, brute=False):
        expected = reference(instances, weights, vertices)
        if brute:
            for x, result in zip(instances, expected, strict=True):
                # Over GF(2), edge incidence columns encode the graphic matroid.
                columns = x if vertices is None else [(1 << u) ^ (1 << v) for u, v in x]
                self.assertEqual(exhaustive(columns, weights), result)
        batch = Batch(self.lib, instances, weights, vertices)
        for isa in self.paths:
            with self.subTest(isa=isa, n=len(weights), count=len(instances), vertices=vertices):
                for out in (batch.ranks, batch.bases):
                    out[:] = [SENTINEL] * len(out)
                batch.run(isa)
                self.assertEqual(batch.results(), expected)

    def test_dispatch(self):
        self.assertIn(0, self.paths)
        self.assertIn(-1, self.paths)
        self.assertEqual(self.lib.mg_best(), max(self.paths))
        for isa in (-2, 1, 2, 3):
            if isa not in self.paths:
                code = -2 if isa in (1, 2) else -1
                self.assertEqual(self.lib.mg_supported(isa), 0)
                self.assertEqual(self.lib.mg_linear(isa, 0, 0, None, None, None, None), code)
                self.assertEqual(self.lib.mg_graphic(isa, 0, 0, 1, None, None, None, None, None), code)

    def test_empty(self):
        for isa in self.paths:
            for func, inputs in ((self.lib.mg_linear, (None, None)),
                                 (self.lib.mg_graphic, (1, None, None, None))):
                self.assertEqual(func(isa, 0, 32, *inputs, None, None), 0)
                out = [(U32 * 17)(*([SENTINEL] * 17)) for _ in range(2)]
                self.assertEqual(func(isa, 17, 0, *inputs, *out), 0)
                for buf in out:
                    self.assertEqual(list(buf), [0] * 17)

    def test_invalid_arguments_leave_outputs_untouched(self):
        count = 17
        x, y, weights = (U32 * count)(), (U32 * count)(), (I32 * 1)()
        initial = [SENTINEL] * count
        ranks, bases = (U32 * count)(*initial), (U32 * count)(*initial)
        for isa in self.paths:
            for func, inputs in ((self.lib.mg_linear, (x, weights)),
                                 (self.lib.mg_graphic, (32, x, y, weights))):
                args = [isa, count, 1, *inputs, ranks, bases]
                bad = [(1, ct.c_size_t(-1).value), (2, 33)]
                if len(inputs) == 4:
                    bad.extend([(3, 0), (3, 33)])
                bad.extend((i, None) for i in range(3 if len(inputs) == 2 else 4, len(args)))
                for index, value in bad:
                    trial = args.copy()
                    trial[index] = value
                    self.assertEqual(func(*trial), -1)
                    self.assertEqual(list(ranks), initial)
                    self.assertEqual(list(bases), initial)
            for endpoints in (x, y):
                for index in (0, 8, 16):
                    endpoints[index] = 32
                    self.assertEqual(self.lib.mg_graphic(
                        isa, count, 1, 32, x, y, weights, ranks, bases), -1)
                    endpoints[index] = 0
                    self.assertEqual(list(ranks), initial)
                    self.assertEqual(list(bases), initial)

    def test_tiny_exhaustive(self):
        edges = [(u, v) for u in range(3) for v in range(u, 3)]
        for weights in ((0, 0, 0, 0), (-8, -1, -5, -1)):
            self.check_batch(list(product(range(4), repeat=4)), weights, brute=True)
            self.check_batch(list(product(edges, repeat=4)), weights, 3, brute=True)

    def test_certified_instances(self):
        """Replay each labeled restriction with exact order-preserving priorities."""
        sys.path.insert(0, str(LIBRARY.parents[1] / "src"))
        from matroid.corpus import records

        rows = list(records())
        tables = {r["name"]: r for r in rows if r["kind"] == "matroid"}
        checked = 0
        for row in rows:
            if row["kind"] != "greedy":
                continue
            name = row["name"]
            table = tables[name]
            spec = table["definition"]
            if name == "K4-dual":
                # Opposite edges identify the tetrahedron with its planar dual.
                graph = tables["K4"]["definition"]
                vertices, entries, zero = 4, graph["edges"][::-1], (0, 0)
            elif spec["type"] == "graphic":
                vertices, entries, zero = spec["vertices"], spec["edges"], (0, 0)
            elif spec["type"] == "linear" and spec["p"] == 2:
                entries = [sum(x << i for i, x in enumerate(c)) for c in spec["columns"]]
                vertices, zero = None, 0
            else:
                continue
            weights = list(map(Fraction, row["weights"]))
            distinct = sorted(set(weights))
            priorities = [distinct.index(w) for w in weights]
            # Compare against all independent sets by cardinality, exact sum,
            # and lexicographic preference for smaller indices.
            scores = {}
            for s, rank in enumerate(table["ranks"]):
                if s.bit_count() == rank:
                    tie = tuple((s >> i) & 1 for i in range(table["n"]))
                    scores[s] = (rank, sum(w*b for w, b in zip(weights, tie)), tie)
            instances, expected = [], []
            for mask, rank in enumerate(table["ranks"]):
                allowed = (s for s in scores if s & mask == s)
                best = max(allowed, key=scores.__getitem__)
                expected.append((rank, best))
                instances.append([v if mask >> i & 1 else zero for i, v in enumerate(entries)])
            self.assertEqual(expected[-1][1], row["basis"])
            self.assertEqual(scores[row["basis"]][1], Fraction(row["value"]))
            batch = Batch(self.lib, instances, priorities, vertices)
            for isa in self.paths:
                with self.subTest(isa=isa, matroid=name, case=row["case"]):
                    batch.run(isa)
                    self.assertEqual(batch.results(), expected)
            checked += len(expected)
        self.assertEqual(checked, 9600)

    def test_varied(self):
        extremes = (0, -(1 << 31), 1, 0, (1 << 31) - 1, -1, 47)
        for n in SIZES:
            for count in BATCHES:
                weights = [extremes[(i + count) % len(extremes)] for i in range(n)]
                for vertices in (None, 1 + (n + count - 1) % 32):
                    self.check_batch(list(varied(n, count, vertices)), weights, vertices)


if __name__ == "__main__":
    unittest.main()
