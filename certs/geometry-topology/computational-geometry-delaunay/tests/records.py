"""Wire-format limits, failure diagnostics and exact round trips."""

from fractions import Fraction
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from delaunay_cert.lawson import triangulate
from delaunay_cert.mesh import certify
from delaunay_cert.records import encode, load, number, parse


class Records(unittest.TestCase):
    def test_rational_encoding(self):
        for q, token in [(Fraction(3, 3), 1), (Fraction(-2, 6), "-1/3"),
                         (Fraction(7, 2), "7/2"), (0, 0)]:
            self.assertEqual(encode(q), token)
            self.assertEqual(number(token), q)
        for bad in ["0/4", "-0/7", "1", "+1/4", "0.5", " 2/3", True, 1.0]:
            with self.assertRaises(ValueError):
                number(bad)

    def test_mesh_round_trip(self):
        # A translated rational mesh with an integer-valued flip score.
        x = Fraction(1, 7)
        points = [(x, 0), (4+x, 0), (4+x, 3), (x, 2)]
        initial, steps, final = triangulate(points)
        record = encode(dict(kind="mesh", initial=initial, flips=steps, final=final,
                             points=points, proof=certify(points, final)))
        self.assertEqual(record["flips"][0]["before"], 24)
        self.assertEqual(parse(json.dumps(record)), record)
        record["proof"]["local"] = True
        with self.assertRaises(ValueError):
            parse(json.dumps(record))

    def test_reader(self):
        valid = b'{"kind":"hull","points":[[0,0],[1,0],[0,1]],"cycle":[0,1,2]}'
        with TemporaryDirectory() as directory:
            path = Path(directory) / "cases.jsonl"
            path.write_bytes(valid + b"\n" + valid)
            self.assertEqual(list(load(path)), [parse(valid)] * 2)
            for bad in (b"", b"\xff", b"{}", b" " * 262144, b"{}\n"):
                path.write_bytes(valid + b"\n" + bad + b"\n")
                with self.assertRaisesRegex(ValueError, "line 2"):
                    list(load(path))
            path.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "empty"):
                list(load(path))

    def test_limits(self):
        for points in ([], [[0, 0]] * 65, [[0], [1], [2]]):
            with self.assertRaises(ValueError):
                parse(json.dumps(dict(kind="hull", points=points, cycle=[0, 1, 2])))
        with self.assertRaises(ValueError):
            number("1/" + "3"*513)
        with self.assertRaises(ValueError):
            parse(b"\xff")
        with self.assertRaises(ValueError):
            parse("é" * 140000)

    def test_numeric_aliases(self):
        valid = dict(kind="orient2d", points=[[0, 0], [1, 0], [0, 1]], det=1, sign=1)
        self.assertEqual(parse(json.dumps(valid)), valid)
        for v in ("1", 1.0, True, None, {"value": 1}, [1]):
            for key in ("sign", "det"):
                with self.assertRaises(ValueError):
                    parse(json.dumps({**valid, key: v}))


if __name__ == "__main__":
    unittest.main()
