"""Positive and negative cases for the generic trichotomy checker."""

from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import exact
import examples
import obstructions
import verify


def negatives():
    # Keep all other identities valid when changing a sign or slack.
    zero = examples.encode("optimal", "zero", [[0, 0]] * 2, [0, 0], [0, 0],
                           x=[0, 0], y=[0, 0], value=0)
    for key, sign, reason in (("x", -1, "negative-primal"), ("y", -1, "negative-dual"),
                              ("b", -1, "primal-infeasible"), ("c", 1, "dual-infeasible")):
        yield dict(zero, **{key: ["0", str(Q(sign, 2**100))]}), reason
    for value in ("1", "-1"):
        yield dict(zero, value=value), "value"
    for forgery in obstructions.records():
        if forgery["kind"] == "forgery":
            yield forgery["candidate"], forgery["failure"]

    farkas = examples.encode("infeasible", "separate", [[1, 0], [0, 0]], [-1, 0],
                             [0, 0], y=[1, 0], contradiction=-1)
    yield dict(farkas, y=["1", "-1"]), "negative-farkas"
    yield dict(farkas, A=[["1", "-1"], ["0", "0"]]), "farkas-column"
    for value in ("-2", "0"):
        yield dict(farkas, contradiction=value), "contradiction"

    ray = examples.encode("unbounded", "grow", [[-1, 0], [0, 0]], [1, 0],
                          [1, 0], x0=[0, 0], d=[1, 0], slope=1)
    yield dict(ray, x0=["-1", "0"]), "negative-primal"
    yield dict(ray, b=["-1", "0"]), "primal-infeasible"
    yield dict(ray, d=["1", "-1"]), "negative-direction"
    yield dict(ray, A=[["-1", "0"], ["1", "0"]]), "recession"
    for value in ("-1", "0"):
        yield dict(ray, c=[value, "0"], slope=value), "nonpositive-slope"
    for value in ("0", "2"):
        yield dict(ray, slope=value), "slope"


class Exact(unittest.TestCase):
    def test_positive_examples(self):
        for r in examples.records():
            exact.verify(r)

    def test_invalid_witnesses(self):
        for record, reason in negatives():
            with self.subTest(record=record, reason=reason):
                with self.assertRaisesRegex(exact.Rejected, f"^{reason}$"):
                    exact.verify(record)

    def test_gap_decomposition(self):
        for record in examples.records():
            if record["kind"] == "optimal":
                a, b, c = exact.problem(record)
                x, y = tuple(map(Q, record["x"])), tuple(map(Q, record["y"]))
                left, right = exact.primal(a, b, x), exact.dual(a, c, y)
                self.assertEqual(exact.dot(y, left), 0)
                self.assertEqual(exact.dot(x, right), 0)
                self.assertEqual(exact.dot(b, y), exact.dot(c, x))
        fake = obstructions.records()[0]["candidate"]
        a, b, c = exact.problem(fake)
        x, y = [Q(1)], [Q(2)]
        self.assertEqual(exact.dot(y, exact.primal(a, b, x)), 2)
        self.assertEqual(exact.dot(x, exact.dual(a, c, y)), 1)
        self.assertEqual(exact.dot(b, y) - exact.dot(c, x), 3)

    def test_small_margins(self):
        for r in examples.records():
            if r["name"] == "separation-12":
                self.assertEqual(Q(r["contradiction"]), -Q(1, 2**72))
            if r["name"] == "escape-12":
                self.assertEqual(Q(r["slope"]), Q(1, 2**72))

    def test_roundoff(self):
        for r in obstructions.records():
            obstructions.verify(r)
            if r["kind"] != "drift":
                continue
            ref, trial = r["reference"], r["trial"]
            exact.verify(ref)
            self.assertEqual(trial["rounded_slack"], ["0", "0"])
            self.assertEqual(sorted(trial["exact_slack"]), ["-1", "0"])
            with self.assertRaisesRegex(exact.Rejected, "primal-infeasible"):
                exact.verify(dict(ref, x=trial["x"], y=trial["y"], value=trial["rounded_value"]))
            if r["mode"] == "collapse":
                self.assertEqual((trial["determinant"], trial["rounded_determinant"]), ("-1", "0"))

    def test_canonical_rationals(self):
        for token in (1, False, None, 0.1, "+1", "-0", "00", "1.0", " 1", "3 ",
                      "0/1", "2/2", "1/01", "1/-1", "1/0", "١", "1" * 513):
            with self.assertRaises(exact.Rejected):
                exact.rational(token)
        self.assertEqual(exact.rational("-7/31"), Q(-7, 31))

    def test_shape(self):
        r = examples.records()[0]
        for patch in ({"A": []}, {"b": r["b"][:-1]}, {"c": []}, {"x": []},
                      {"A": [[], *r["A"][1:]]}, {"y": "010"}, {"name": ""},
                      {"kind": []}, {"name": "a\n"}, {"extra": None}):
            with self.assertRaises(exact.Rejected):
                exact.verify(dict(r, **patch))

    def test_stream(self):
        line = verify.encode(examples.records()[0])
        self.assertEqual(verify.check([line]), {"optimal": 1})
        for lines in ([], [line, line], [" "], ["NaN"], ["Infinity"], ["0.0"],
                      ["[" * 5000 + "]" * 5000], ['{"kind":1,"kind":2}']):
            with self.assertRaises(exact.Rejected):
                verify.check(lines)

    def test_corpus_reproducible(self):
        data = (ROOT / "data" / "certificates.jsonl").read_bytes()
        rendered = "".join(verify.encode(r) + "\n" for r in verify.corpus())
        self.assertEqual(data, rendered.encode("utf-8"))
        self.assertEqual(verify.check(rendered.splitlines()), dict(
            optimal=17, infeasible=14, unbounded=14, drift=4, forgery=5, path=7, tu=4))


if __name__ == "__main__":
    unittest.main()
