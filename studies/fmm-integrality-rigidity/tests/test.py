"""Offline exact checks. Run from the package root."""

import hashlib
import json
import os
import runpy
import subprocess
import tempfile
import unittest
from itertools import permutations
from pathlib import Path

os.chdir(Path(__file__).resolve().parents[1])


def module(name):
    return runpy.run_path("src/" + name + ".py")


def seed(name):
    return json.loads(Path("schemes", name + ".json").read_text())


def records(name):
    return [
        json.loads(line)
        for line in Path("results", name + ".jsonl").read_text().splitlines()
    ]


def det(m):
    return sum(
        (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
        * product4(m[i * 4 + p[i]] for i in range(4))
        for p in permutations(range(4))
    )


def product4(values):
    a, b, c, d = values
    return a * b * c * d


check = module("verify")["check"]


class Audit(unittest.TestCase):
    def test_inputs(self):
        files = sorted(Path("schemes").glob("*.json"))
        expected = records("verified")
        self.assertEqual(len(files), len(expected))
        for path, r in zip(files, expected):
            self.assertEqual(path.name, r["file"])
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), r["sha256"])
            self.assertEqual(
                check(json.loads(path.read_text())),
                {k: v for k, v in r.items() if k not in ("file", "sha256")},
            )

    def test_mutations(self):
        for name, x in [
            ("q444", 0.5),
            ("t444", 2),
            ("b_f444", -1),
            ("z268", True),
            ("t445", "1"),
        ]:
            d = seed(name)
            d["U"][0][0] = x
            self.assertRaises(ValueError, check, d)
        for name in ("t444", "q444", "b_f444", "z277"):
            d = seed(name)
            d["W"][0][0] = int(d["W"][0][0] == 0)
            self.assertRaises(ValueError, check, d)
        d = seed("t245")
        d["rank"] = 32
        self.assertRaises(ValueError, check, d)
        d = seed("t245")
        d["V"][1].pop()
        self.assertRaises(ValueError, check, d)

    def test_traces(self):
        analyze = module("invariants")["analyze"]
        cover = module("covers")["solve"]
        cases = records("invariants")
        self.assertEqual(len(cases), 5)
        for entry in cases:
            rebuilt = analyze(seed(entry["file"]))
            self.assertEqual(
                json.loads(json.dumps(rebuilt)),
                {k: v for k, v in entry.items() if k != "file"},
            )
        self.assertEqual([cover(r) for r in cases], records("covers"))
        self.assertEqual([cover(r)["minimum"] for r in cases], [20, 40, 30, 16, 16])

    def test_square(self):
        for entry in records("rigidity"):
            result = module("rigidity")["prove"](seed(entry["file"]))
            self.assertEqual(
                json.loads(json.dumps(result)),
                {k: v for k, v in entry.items() if k != "file"},
            )
            self.assertEqual(result["left"], [8] * 32)
            self.assertEqual(result["right"], [16] * 16)
            self.assertEqual([d["abs_det"] for d in result["bases"]], ["1"] * 3)
        eq = module("equivalence")["compare"]()
        self.assertEqual(eq, json.loads(Path("results/equivalence.json").read_text()))
        self.assertEqual([abs(det(m)) for m in eq["bases"]], [1, 1, 1])

    def test_duals(self):
        validate = module("check_dual")["validate"]
        r = records("lift")
        self.assertEqual(
            len({json.dumps(t["masks"]) for t in r if t["rank"] == 48}), 320
        )
        self.assertEqual(sum(t["mu_zero"] for t in r), 3)
        for c in r:
            validate(c, check)
        c = r[0].copy()
        c["dual"] = "0x1"
        self.assertRaises(ValueError, validate, c, check)

    def test_lattices(self):
        from math import gcd

        run = module("algebra")["run"]
        for name in ("z268", "z277", "z268_shear", "z277_shear"):
            d = seed(name)
            self.assertTrue(all(gcd(*r) == 1 for k in "UVW" for r in d[k]))
            self.assertEqual(run(d), [(w * w, 1) for w in d["shape"]])

    def test_rectangles(self):
        import contextlib
        import io

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            module("columns")["census"]()
        self.assertEqual(buf.getvalue(), Path("results/columns.jsonl").read_text())
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            module("compat")
        self.assertEqual(buf.getvalue(), Path("results/compat.json").read_text())

    def test_lean_emitter(self):
        render = module("export")["render"]
        self.assertIn("% 2 == 0", render(seed("b_f444")))
        self.assertEqual(render(seed("q444")), Path("results/Example.lean").read_text())
        d = seed("t245")
        d["U"][0][0] = 3
        self.assertRaises(ValueError, render, d)

    def test_walk(self):
        d = seed("t444")
        text = "4 4 4 49\n" + " ".join(
            str(x) for t in zip(*map(d.get, "UVW")) for r in t for x in r
        )
        with tempfile.TemporaryDirectory() as folder:
            for name in ("basis", "walk"):
                subprocess.run(
                    [
                        "g++",
                        "-std=c++20",
                        "-fopenmp",
                        "-O2",
                        "src/" + name + ".cpp",
                        "-o",
                        folder + "/" + name,
                    ],
                    check=True,
                )
            run = subprocess.run(
                [folder + "/walk", "3000", "2", "tiny", folder],
                input=text,
                text=True,
                check=True,
                capture_output=True,
            )
            self.assertEqual(len(run.stdout.splitlines()), 2)
            d = seed("t445")
            text = "4 4 5 61 1\n" + " ".join(
                str(x) for t in zip(*map(d.get, "UVW")) for r in t for x in r
            )
            subprocess.run(
                [folder + "/basis", "project", "test", folder, "2"],
                input=text,
                text=True,
                capture_output=True,
                check=True,
            )
            self.assertEqual(
                json.loads(Path(folder, "test_2.json").read_text()), seed("project444")
            )
            paths = list(Path(folder).glob("*.json"))
            self.assertEqual(len(paths), 5)
            for p in paths:
                check(json.loads(p.read_text()))


if __name__ == "__main__":
    unittest.main(verbosity=2)
