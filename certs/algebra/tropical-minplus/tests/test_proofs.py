"""Transport graph witnesses to a standalone checker with no Python solver."""

import json
import math
import os
import subprocess
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = ROOT / "build" / ("proofcheck-san" if os.getenv("SANITIZE") == "1" else "proofcheck")
KINDS = ("star", "negative", "karp", "eigen")


def records():
    with (ROOT / "data" / "certificates.jsonl").open("rb") as f:
        return [row for row in map(json.loads, f) if row["kind"] in KINDS]


def encode(r):
    """Flatten one trusted fixture. Only rational entries are scaled."""
    kind, n = r["kind"], r["n"]
    data = [1 + KINDS.index(kind), n]
    weights = [None] * (n*n)
    for u, v, w in r["edges"]:
        weights[u*n + v] = w
    data.extend(weights)
    if kind == "star":
        data.extend(r["potential"])
        data.extend(r["tree"])
        for distances, parents in zip(r["dist"], r["parent"], strict=True):
            data.extend(distances)
            data.extend(parents)
    else:
        data.append(len(r["cycle"]) - 1)
        data.extend(r["cycle"])
        if kind == "negative":
            data.append(r["weight"])
        elif kind == "karp":
            data.append(r["mean"])
            data.extend(r["potential"])
            for row in r["dp"]:
                data.extend(row)
        else:
            data.append(r["value"])
            data.extend(r["vector"])
            data.extend((r["transient"], r["period"]))
    scale = math.lcm(*(Fraction(v).denominator for v in data if isinstance(v, str)))
    tokens = ["." if v is None else str(scale * Fraction(v)) if isinstance(v, str)
              else str(v) for v in data]
    return (" ".join(tokens) + "\n").encode("ascii")


def run(payload):
    return subprocess.run([PROGRAM], input=payload, capture_output=True, check=False, timeout=5)


class NativeProofTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not PROGRAM.is_file():
            subprocess.run(["make", "-s", str(PROGRAM.relative_to(ROOT))], cwd=ROOT, check=True)

    def test_accept(self):
        rows = records()
        self.assertEqual(len(rows), 17)
        for r in rows:
            result = run(encode(r))
            self.assertEqual((result.returncode, result.stderr), (0, b""), r["kind"])

    def test_reject(self):
        for r in records():
            k = r["kind"]
            if k == "star":
                r["dist"][0][0] = "-1"
            elif k == "negative":
                r["weight"] = "0"
            elif k == "karp":
                r["dp"][0][0] = "1/7"
            else:
                r["period"] *= 2
            self.rejected(encode(r))

    def rejected(self, payload):
        result = run(payload)
        self.assertEqual((result.returncode, result.stderr), (1, b"invalid graph proof\n"))

    def test_native_boundaries(self):
        first = encode(records()[0])
        for payload in (b"", b"1 65 ", b"1 1 1000000000001 ", b"3 1 . 1 -2 ",
                        first[:-3], first + b"x", b"2 1 -1 1 0 0 -. "):
            self.rejected(payload)

    def test_false_witnesses(self):
        for r in records():
            if r["kind"] == "eigen":
                r["vector"][-1] = "100"
            elif r["kind"] in ("star", "karp"):
                r["potential"][0] = "100"
            else:
                r["cycle"].pop()
            self.rejected(encode(r))


if __name__ == "__main__":
    unittest.main()
