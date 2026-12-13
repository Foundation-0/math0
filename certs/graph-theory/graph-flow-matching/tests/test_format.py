"""Exercise the exact wire format, stream boundaries and command-line errors."""

import json
import sys
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
from io import BytesIO, StringIO, TextIOWrapper
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import verify
from common import Invalid, edges, encode, integer, rational, vertices


FLOW = dict(kind="max_flow", n=2, s=0, t=1, S=[0], T=[1], edges=[[0, 1]],
            capacities=["2/3"], flow=["2/3"], value="2/3")
TRACE = dict(kind="augmentation", optimum=FLOW, start=[], cycle=[[0, 1]],
             amounts=["2/3"], total="2/3")
LINE = json.dumps(FLOW).encode() + b"\n"


class ExactTypes(unittest.TestCase):
    def test_rational_round_trip(self):
        for x in (0, -(2**130), Fraction(9, 3), Fraction(-1, 7), Fraction(2**128, 5)):
            self.assertEqual(rational(encode(x)), x)
        self.assertEqual(encode(Fraction(9, 3)), 3)
        self.assertEqual(encode(Fraction(-2, 6)), "-1/3")
        for x in (True, 0.5):
            with self.assertRaises(Invalid):
                encode(x)

    def test_noncanonical_fractions(self):
        for x in (True, 0.5, None, [1, 2], "1", "0/3", "1/0", "1/1", "2/4",
                  "1/-3", "+1/3", " 1/3", "1/03", "1_1/3", "a/b", "1/2/3"):
            with self.subTest(x=x), self.assertRaises(Invalid):
                rational(x)

    def test_indices_and_lists(self):
        self.assertEqual(integer(-2, -2, 0), -2)
        for x in (-1, 2, False, 1.0, "0"):
            with self.assertRaises(Invalid):
                integer(x, 0, 1)
        for group in ((0,), "0", {}, [0, 0], [False], [[1]]):
            with self.assertRaises(Invalid):
                vertices(group, 2)
        both = [[1, 0], [0, 1]]
        self.assertEqual(edges(both, 2, directed=True), [(1, 0), (0, 1)])
        for graph in (both, [[0, 0]], [[0, 1, 2]], [[0, 2]], [(0, 1)], {0: 1}):
            with self.assertRaises(Invalid):
                edges(graph, 2)


class WireFormat(unittest.TestCase):
    def test_exact_fields_and_nested_types(self):
        verify.verify(TRACE)
        for obj in (None, [], {}, {"kind": []}, {"kind": "unknown"},
                    dict(FLOW, extra=1), dict(TRACE, cycle=[None]),
                    dict(TRACE, optimum=None), dict(TRACE, optimum=dict(FLOW, extra=1)),
                    dict(TRACE, optimum=dict(FLOW, kind="drift"))):
            with self.subTest(obj=obj), self.assertRaises(Invalid):
                verify.verify(obj)

    def test_replay_limit_counts_partial_cycles(self):
        trace = dict(TRACE, start=[[0, 1]], cycle=[[0, 1], [0, 1]], amounts=[1] * 8)
        with patch("flow.MAX_REPLAY_EDGES", 7), self.assertRaisesRegex(Invalid, "replay limit"):
            verify.verify(trace)

    def test_duplicate_decoded_keys(self):
        for valid in (LINE, json.dumps(TRACE).encode()):
            # In the trace, n belongs to the nested optimality proof.
            repeated = valid.replace(b'"n":', br'"\u006e": 0, "n":')
            with self.assertRaisesRegex(Invalid, "repeated key"):
                verify.read(repeated)

    def test_inexact_literals(self):
        for literal in (b"2.0", b"2e0", b"NaN", b"Infinity", b"-Infinity"):
            with self.assertRaisesRegex(Invalid, "inexact numeric literal"):
                verify.read(LINE.replace(b'"n": 2', b'"n": ' + literal))

    def test_invalid_json(self):
        for line in (b"\xff", b"{", LINE + LINE, b"[" * 3000 + b"]" * 3000):
            with self.assertRaises(Invalid):
                verify.read(line)

    def test_stream_boundaries(self):
        self.assertEqual(verify.check(BytesIO(LINE + LINE.rstrip())), {"max_flow": 2})
        with self.assertRaisesRegex(Invalid, "empty input"):
            verify.check(BytesIO())
        with patch.object(verify, "LINE_LIMIT", len(LINE)):
            with self.assertRaisesRegex(Invalid, "line 2 .*oversize"):
                verify.check(BytesIO(LINE + b" " + LINE))

    def test_stdin_exit_and_summary(self):
        for data in (LINE, LINE + b"\n"):
            out, err = StringIO(), StringIO()
            with (TextIOWrapper(BytesIO(data)) as stream, patch.object(sys, "stdin", stream),
                  patch.object(sys, "argv", ["verify.py", "-"]),
                  redirect_stdout(out), redirect_stderr(err)):
                if data == LINE:
                    verify.main()
                    self.assertEqual(json.loads(out.getvalue()),
                                     {"counts": {"max_flow": 1}, "verified": 1})
                    self.assertEqual(err.getvalue(), "")
                else:
                    with self.assertRaises(SystemExit) as exit_info:
                        verify.main()
                    self.assertEqual(exit_info.exception.code, 1)
                    self.assertIn("line 2 rejected", err.getvalue())
                    self.assertEqual(out.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
