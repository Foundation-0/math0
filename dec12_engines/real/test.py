"""Reproduce fast box decisions, then exercise the general decision fallback."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
import os
from pathlib import Path
import subprocess
import sys
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervals import exp_bounds
from solve import prepare, solve
from theory import check, clash, decide, field, schema, sentence


THERMAL = ["12*x0-2*x1-e0", "13*x1-3*x0-2*e1"]
# Name, input, expected number of isolated roots, guaranteed differential rank.
CASES = [
    ("omega", dict(box=[[0, 1]], eq=["x0*e0-1"]), 1, 1),
    ("negative-W", dict(box=[[-4, 0]], eq=["x0*e0+1/4"]), 2, 1),
    ("below-fold", dict(box=[[-4, 0]], eq=["x0*e0+1/2"]), 0, None),
    ("W-branch", dict(box=[[-4, 0]], eq=["x0*e0+1/4"], gt=["-x0-1"]), 1, 1),
    ("thermal", dict(box=[[0, 4], [0, 4]], eq=THERMAL), 4, 2),
    ("thermal-cold", dict(box=[[0, 4], [0, 4]], eq=THERMAL, ge=["1-x1"]), 1, 2),
    ("two-crossings", dict(box=[[0, 4]], eq=["e0-3*x0"]), 2, 1),
    ("tangent", dict(box=[[-1, 1]], eq=["e0-1-x0"]), 1, 0),
    ("cubic", dict(box=[[-1, 1]], eq=["e0-1-x0-x0**2/2"]), 1, 0),
    ("strict-face", dict(box=[[-1, 1]], eq=["e0-1-x0"], gt=["x0"]), 0, None),
    ("closed-face", dict(box=[[0, 1]], eq=["e0-1"], ge=["x0"]), 1, 0),
    ("outside", dict(box=[[1, 2]], eq=["e0-1"]), 0, None),
    ("redundant", dict(box=[[0, 2], [0, 4]],
                       eq=["x1-2*x0", "e1-e0**2", "x0*e0-1"]), 1, 1),
    ("hidden", dict(box=[[0, 2], [0, 4]], eq=["e1-e0**2", "x0*e0-1"]), 1, 1),
    ("log-powers", dict(box=[[0, 2], [0, 4]], eq=["e1-4", "e0-2"]), 1, 1),
    ("log-primes", dict(box=[[0, 2], [0, 4]], eq=["e1-3", "e0-2"]), 1, 2),
    ("log-product", dict(box=[[0, 2]]*3, eq=["e0-2", "e1-3", "e2-6"]), 1, 2),
    ("inconsistent", dict(box=[[0, 2]]*2, eq=["e0-2", "e1-3", "e0*e1-7"]), 0, None),
    ("opposite", dict(box=[[-1, 1]]*2, eq=["e0*e1-1", "x1*e1-1"]), 1, 1),
    ("algebraic", dict(box=[[0, 2]], eq=["x0**2-2"]), 1, 1),
    ("excluded", dict(box=[[-2, 2]], eq=["x0**2+1"]), 0, None),
]


def c_test(problem, bounds=None):
    box, (eq, _, _) = prepare(problem)
    tokens = [len(box)]
    for a, b in bounds or [(x.lo, x.hi) for x in box]:
        tokens.extend((a, b))
    for f in eq:
        tokens.append(len(f))
        for (p, k), c in f.items():
            tokens.extend((c, *p, *k))
    return subprocess.check_output([Path(os.environ["ENGINE_BIN"]) / "realbox"],
                                   text=True, input=" ".join(map(str, tokens))).strip()


class Boxes(unittest.TestCase):
    def test_suite(self):
        total = isolated = checked = 0
        start = time.perf_counter()
        for name, problem, count, rank in CASES:
            with self.subTest(case=name):
                result = solve(problem)
                total += result["boxes"]
                self.assertEqual(result["status"], "sat" if count else "unsat")
                self.assertEqual(result["unresolved"], 0)
                self.assertEqual(len(result["roots"]), count)
                isolated += count
                if name in ("hidden", "redundant", "log-powers"):
                    self.assertEqual(result["relations"], [(2, -1)])
                if name == "log-product":
                    self.assertEqual(result["relations"], [(1, 1, -1)])
                for root in result["roots"]:
                    self.assertEqual(root["differential_rank"], [rank, rank])
                    if name in ("tangent", "cubic"):
                        self.assertEqual(root["order"], 2 if name == "tangent" else 3)
                    for a, b in root["box"]:
                        self.assertLess(Q(b) - Q(a), Q(1, 10**12))
                    if root["kind"] == "simple" and not result["relations"]:
                        pad = Q(1, 10**8)
                        box = [(Q(a) - pad, Q(b) + pad) for a, b in root["box"]]
                        self.assertEqual(c_test(problem, box), "unique")
                        checked += 1
        elapsed = time.perf_counter() - start
        print(f"real: {len(CASES)} cases, {total} boxes, {isolated} roots, "
              f"{checked} C replays in {elapsed:.3f}s")

    def test_independent_ranges(self):
        for equations in ([], ["x0+x1"]):
            result = solve(dict(box=[[-1, 1]]*2, eq=equations, gt=["e0-e1"]))
            self.assertEqual(result["status"], "sat")
            x, y = result["roots"][0]["box"]
            self.assertGreater(Q(x[0]), Q(y[0]))
        result = solve(dict(box=[[0, 1]]*2, eq=["e0-e1-1", "x1-1/4"]))
        self.assertEqual(result["status"], "sat")
        self.assertEqual(result["roots"][0]["differential_rank"], [1, 2])

    def test_failure_modes(self):
        self.assertEqual(solve(CASES[0][1], max_nodes=1)["status"], "unknown")
        for expression in ("e2", "1.25", "x0/0", "open('x')", "x0**-1"):
            with self.assertRaises(ValueError):
                solve(dict(box=[[0, 1]], eq=[expression]))
        with self.assertRaises(ValueError):
            solve(dict(box=[[1, 0]]))
        self.assertEqual(c_test(dict(box=[[-1, 1]], eq=["e0-1-x0"])), "unknown")
        self.assertEqual(c_test(dict(box=[[-1, 1]], eq=["e0+1"])), "excluded")
        self.assertEqual(c_test(dict(box=[[-1, 1]]*2, eq=["x1", "x0"])), "unique")
        for data in ("0", "9", "1\0junk 0 1 1 1 0 1", "1 0 1 1 1/0 0 1", "1 0 17 0", "1 0 1 0 x", "1 0 1 1 -1 0 -2"):
            proc = subprocess.run([Path(os.environ["ENGINE_BIN"]) / "realbox"],
                                  input=data, text=True, check=False)
            self.assertEqual(proc.returncode, 2)

    def test_taylor(self):
        with localcontext() as ctx:
            ctx.prec = 100
            for k in range(-100, 101):
                x = Q(k, 7)
                v = exp_bounds(x)
                numeric = Q((Decimal(k) / 7).exp())
                self.assertLessEqual(v.lo, numeric)
                self.assertGreaterEqual(v.hi, numeric)


class Theory(unittest.TestCase):
    def test_language(self):
        for f in field():
            check(f)
        for i in range(256):
            check(schema(i))
        for _, problem, _, _ in CASES:
            check(sentence(*prepare(problem)))
        with self.assertRaises(ValueError):
            decide(("=", 0, "free"))

    def test_tableaux(self):
        self.assertTrue(decide(("=", ("exp", 0), 1)))
        self.assertFalse(decide(("<", 1, 0)))
        self.assertTrue(decide(("all", "x", ("some", "y", ("=", "x", "y"))), limit=8))
        self.assertTrue(decide(("all", "x", ("some", "y", ("=", ("exp", "x"), "y"))), limit=0))
        self.assertFalse(decide(("some", "x", ("<", "x", "x"))))
        self.assertTrue(decide(("all", "x", ("=", ("+", "x", 0), "x"))))
        self.assertTrue(clash([(True, "=", 2, 3), (False, "=", ("exp", 2), ("exp", 3))]))
        self.assertIsNone(decide(("all", "x", ("<", 0, ("exp", "x"))), limit=0))
        self.assertFalse(decide(sentence(*prepare(dict(box=[[0, 1]], gt=["0"]))), limit=1))


if __name__ == "__main__":
    unittest.main()
