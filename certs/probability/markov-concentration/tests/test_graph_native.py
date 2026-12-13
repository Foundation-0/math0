"""Replay the exact graph records against the independent bounded C verifier."""

import ctypes as ct
import sys
import unittest
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from markovcert.codec import decode, read_q, require

MAX_N = 16
LIMIT = 1 << 50
Vector = ct.c_int64 * MAX_N


class Certificate(ct.Structure):
    _fields_ = [
        ("n", ct.c_uint32), ("u", ct.c_uint32), ("v", ct.c_uint32), ("cut", ct.c_uint32),
        ("adjacency", ct.c_uint32 * MAX_N),
        ("scale", ct.c_int64), ("phi", ct.c_int64), ("resistance", ct.c_int64),
        ("commute", ct.c_int64), ("residual", ct.c_int64),
        ("pi", Vector), ("p", Vector * MAX_N),
        ("hit_u", Vector), ("hit_v", Vector), ("voltage", Vector),
    ]


def pack(record):
    """Clear denominators exactly. Reject values that would wrap at the ABI."""
    n = len(record["pi"])
    c = Certificate()
    require(2 <= n <= MAX_N, "order outside ABI")
    c.n = n
    for key in ("u", "v", "cut"):
        x = record[key]
        require(type(x) is int and 0 <= x < 2**32, "invalid unsigned field")
        setattr(c, key, x)
    for i, j in record["edges"]:
        require(type(i) is int and type(j) is int and 0 <= i < j < n and
                not c.adjacency[i] & (1 << j), "invalid undirected edge")
        c.adjacency[i] |= 1 << j
        c.adjacency[j] |= 1 << i

    scalar_keys = ("phi", "resistance", "commute", "residual")
    vector_keys = ("pi", "hit_u", "hit_v", "voltage")
    rows = [record[key] for key in vector_keys] + record["P"]
    require(len(record["P"]) == n and all(len(row) == n for row in rows), "wrong shape")
    tokens = [record[key] for key in scalar_keys] + [x for row in rows for x in row]
    values = {token: read_q(token) for token in tokens}
    scale = lcm(*(x.denominator for x in values.values()))
    require(scale <= LIMIT, "scale exceeds ABI")
    c.scale = scale
    scaled = {token: int(scale * x) for token, x in values.items()}
    require(all(0 <= x <= LIMIT for x in scaled.values()), "value exceeds ABI")
    for key in scalar_keys:
        setattr(c, key, scaled[record[key]])
    for key in vector_keys:
        getattr(c, key)[:n] = [scaled[x] for x in record[key]]
    for i, row in enumerate(record["P"]):
        c.p[i][:n] = [scaled[x] for x in row]
    return c


class NativeGraphTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lib = ct.CDLL(str(ROOT / "build" / "libmarkov.so"))
        cls.check = lib.mc_graph_verify
        cls.check.argtypes = [ct.POINTER(Certificate)]
        cls.check.restype = ct.c_int
        with (ROOT / "data" / "certificates.jsonl").open("rb") as stream:
            cls.graphs = {r["id"]: r for r in map(decode, stream) if r["kind"] == "graph"}

    def test_graphs(self):
        self.assertEqual(set(self.graphs),
                         {"path", "cycle", "barbell", "hypercube", "petersen", "paley13"})
        for name, record in self.graphs.items():
            with self.subTest(name=name):
                self.assertEqual(self.check(pack(record)), 1)

    def test_extreme_orders(self):
        # K_n has mean hit n-1 off target and effective resistance 2/n.
        for n in (2, MAX_N):
            c = Certificate(n=n, u=0, v=1, cut=(1 << (n // 2)) - 1)
            c.scale = n * (n - 1)
            c.phi = n * n // 2
            c.resistance = 2 * (n - 1)
            c.commute = 2 * (n - 1) * c.scale
            for i in range(n):
                c.adjacency[i] = ((1 << n) - 1) ^ (1 << i)
                c.pi[i] = n - 1
                c.hit_u[i] = 0 if i == c.u else c.commute // 2
                c.hit_v[i] = 0 if i == c.v else c.commute // 2
                c.voltage[i] = (1 + (i == c.u) - (i == c.v)) * (n - 1)
                for j in range(n):
                    c.p[i][j] = n if i != j else 0
            self.assertEqual(self.check(c), 1)

    def test_invalid_scalars(self):
        self.assertEqual(self.check(None), 0)
        for key, x in (("n", 0), ("n", 17), ("u", 6), ("v", 0), ("cut", 0),
                       ("cut", 14), ("cut", 15), ("cut", 63), ("cut", 65536),
                       ("scale", 0), ("scale", 2**63 - 1), ("phi", 0), ("phi", 1),
                       ("resistance", 1), ("commute", 1), ("residual", 1)):
            with self.subTest(key=key, x=x):
                c = pack(self.graphs["cycle"])
                setattr(c, key, x)
                self.assertEqual(self.check(c), 0)

    def test_invalid_coordinates(self):
        for key in ("pi", "hit_u", "hit_v", "voltage"):
            initial = getattr(pack(self.graphs["cycle"]), key)[0]
            for x in (initial + 1, -(2**63), LIMIT + 1, 2**63 - 1):
                with self.subTest(key=key, x=x):
                    c = pack(self.graphs["cycle"])
                    getattr(c, key)[0] = x
                    self.assertEqual(self.check(c), 0)

    def test_invalid_topology_and_kernel(self):
        for bit in (0, 1, 3, 6, 31):
            c = pack(self.graphs["cycle"])
            c.adjacency[0] ^= 1 << bit
            self.assertEqual(self.check(c), 0)
        for i, j in ((0, 1), (0, 0), (15, 15)):
            c = pack(self.graphs["cycle"])
            c.p[i][j] += 1
            self.assertEqual(self.check(c), 0)

    def test_conversion_overflow(self):
        for key, x in (("commute", str(2**64 + 18)), ("phi", f"1/{LIMIT + 1}"),
                       ("cut", 2**32 + 7), ("u", False)):
            with self.assertRaises(ValueError):
                pack(dict(self.graphs["cycle"], **{key: x}))


if __name__ == "__main__":
    unittest.main()
