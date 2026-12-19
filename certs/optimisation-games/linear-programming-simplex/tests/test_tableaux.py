"""Replay each stored trace with integer rows and normalized rational rows."""

import sys
import unittest
from fractions import Fraction
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "tests"))

from native import array, backends, library
import paths


LP_OK = 0
LP_MISMATCH = 5


def tableau(trace):
    m = len(trace["b"])
    rows = []
    for i, (coeffs, rhs) in enumerate(zip(trace["A"], trace["b"], strict=True)):
        row = list(map(Fraction, coeffs))
        row.extend(Fraction(i == j) for j in range(m))
        rows.append(row + [Fraction(rhs)])
    rows.append([-Fraction(v) for v in trace["c"]] + [Fraction(0)] * (m + 1))
    return rows


class IntegerTableaux(unittest.TestCase):
    def update(self, isa, k, scale, row, pivot, expected):
        width = len(row)
        out = array([0] * width)
        args = (isa, width, k, scale, row, pivot)
        self.assertEqual(self.lib.lp_pivot(*args, out), LP_OK)
        self.assertEqual(list(out), [v * pivot[k] for v in expected])
        self.assertEqual(self.lib.lp_verify_pivot(*args, out), LP_OK)
        for j in range(width):
            out[j] ^= 1
            self.assertEqual(self.lib.lp_verify_pivot(*args, out), LP_MISMATCH)
            out[j] ^= 1
        return out

    def replay(self, isa, trace):
        rows = tableau(trace)
        m, n = len(trace["b"]), len(trace["c"])
        # If D clears the input denominators, D^(m+1) clears all bordered
        # basis determinants. Each pivot replaces the previous scale with
        # the new basis determinant times this same initial factor.
        D = lcm(*(v.denominator for row in rows for v in row))
        scale = D ** (m + 1)
        raw = [array(int(v * scale) for v in row) for row in rows]
        basis = list(range(n + 1, n + m + 1))
        for state in trace["states"]:
            self.assertEqual(basis, state["basis"])
            x = [Fraction(0)] * n
            for i, j in enumerate(basis):
                if j <= n:
                    x[j - 1] = Fraction(raw[i][-1], scale)
            self.assertEqual(x, list(map(Fraction, state["x"])))
            self.assertEqual([Fraction(v, scale) for v in raw[-1]],
                             list(map(Fraction, state["reduced"] + [state["objective"]])))
            if "enter" not in state:
                break

            r = basis.index(state["leave"])
            k = state["enter"] - 1
            unit = [v / rows[r][k] for v in rows[r]]
            self.assertEqual(str(unit[-1]), state["step"])
            for i, row in enumerate(rows):
                if i == r:
                    continue
                rows[i] = [v - row[k] * u for v, u in zip(row, unit, strict=True)]
                raw[i] = self.update(isa, k, scale, raw[i], raw[r], rows[i])
            # The integer pivot row stays fixed. Only its denominator changes.
            scale = raw[r][k]
            self.assertEqual([Fraction(v, scale) for v in raw[r]], unit)
            rows[r] = unit
            basis[r] = state["enter"]

    def test_native_trace_replay(self):
        self.lib = library()
        supported = backends(self.lib)
        self.assertIn(1, supported)
        traces = paths.records()
        self.assertEqual(len(traces), 7)
        for trace in traces:
            paths.verify(trace)
            for isa in supported:
                with self.subTest(name=trace["name"], isa=isa):
                    self.replay(isa, trace)


if __name__ == "__main__":
    unittest.main()
