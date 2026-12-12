"""Direct Fourier, Gaussian-rational and kick-drift-kick checks."""

import copy
import json
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from spectral import temporal


def _gaussian_step(matrix, state):
    out = []
    for row in matrix:
        x = y = Q(0)
        for (a, b), (c, d) in zip(row, state):
            x += a * c - b * d
            y += a * d + b * c
        out.append([x, y])
    return out


def _dot(row, v):
    return sum(a * b for a, b in zip(row, v))


class TemporalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {r["id"]: r for r in temporal.records()}

    def test_catalogue(self):
        self.assertEqual(len(self.cases), 29)
        for record in self.cases.values():
            temporal.verify(json.loads(json.dumps(record)))

    def test_heat_cfl(self):
        for d, gain in ((1, Q(63001, 62500)), (2, Q(15876, 15625))):
            prefix = f"time-ftcs{d}-"
            edge = self.cases[prefix + "edge"]
            self.assertEqual(edge["weights"], ["4", "0"])
            beyond = self.cases[prefix + "beyond"]
            self.assertEqual(Q(beyond["ratio"]), Q(1, 2 * d) + Q(1, 1000))
            self.assertEqual(beyond["witness"], ["1", str(gain)])
            self.assertFalse(beyond["stable"])

    def test_transport_direction_and_mode(self):
        for sign in (1, -1):
            c = Q(sign * 1001, 1000)
            lf = temporal.cfl("lf", c)
            self.assertEqual(lf["witness"], ["1/2", str(c * c)])
            upwind = temporal.cfl("upwind", c)
            self.assertEqual(upwind["witness"], ["1", str((1 - 2 * abs(c))**2)])
            for name in ("lf", "upwind"):
                at_edge = temporal.cfl(name, sign)
                shift = ["1", "0", "0"] if sign == 1 else ["0", "0", "1"]
                self.assertEqual(at_edge["stencil"], shift)

    def test_wave_root_and_resonance(self):
        for sign in (1, -1):
            edge = temporal.cfl("leapfrog", sign)
            self.assertTrue(edge["stable"])
            self.assertEqual(edge["resonance"], [str((-1)**i * i) for i in range(9)])
            c = Q(sign * 1001, 1000)
            beyond = temporal.cfl("leapfrog", c)
            m = 1 - 2 * c * c
            self.assertLess(m, -1)
            self.assertEqual(beyond["witness"], ["1", str(m * m)])
            self.assertEqual(edge["lr"], [])

    def test_interval_sums_of_squares(self):
        for scheme in ("ftcs1", "ftcs2", "lf", "upwind", "leapfrog"):
            for ratio in (Q(0), Q(1, 7), Q(-1, 7), Q(11, 13), Q(-10, 9)):
                record = temporal.cfl(scheme, ratio)
                temporal.verify_cfl(record)
                if not record["stable"]:
                    continue
                aa, bb = (list(map(Q, roots)) for roots in record["sos"])
                for s in (Q(0), Q(3, 13), Q(1, 2), Q(1)):
                    exact = s * sum((x * (1 - s))**2 for x in aa)
                    exact += (1 - s) * sum((x * s)**2 for x in aa)
                    exact += sum((x * s)**2 for x in bb)
                    if scheme.startswith("ftcs"):
                        gap = 1 - (1 - 4 * int(scheme[-1]) * ratio * s)**2
                    elif scheme == "leapfrog":
                        gap = 1 - (1 - 2 * ratio**2 * s)**2
                    else:
                        real = 1 - 2 * s * (1 if scheme == "lf" else abs(ratio))
                        gap = 1 - real**2 - 4 * ratio**2 * s * (1 - s)
                    self.assertEqual(exact, gap)

    def test_consistency_and_telescoping(self):
        bounds = {"ftcs1": [2, "5/24"], "ftcs2": [2, "11/48"],
                  "lf": [1, "5/4"], "upwind": [1, "3/4"]}
        for scheme, expected in bounds.items():
            r = self.cases[f"time-{scheme}-inside"]
            self.assertEqual(r["lr"], expected)
            w = list(map(Q, r["stencil"]))
            self.assertEqual(sum(map(abs, w)), 1)
            # The constant mode saturates the telescoping estimate.
            dt = abs(Q(r["ratio"])) / 8**expected[0]
            defect = Q(expected[1]) / 8**expected[0]
            error = Q(0)
            for _ in range(1 // dt):
                error = sum(c * error for c in w) + dt * defect
            self.assertEqual(error, defect)
            self.assertEqual(self.cases[f"time-{scheme}-beyond"]["lr"], [])

    def test_cayley_rollout(self):
        record = self.cases["time-cayley"]
        u = [[list(map(Q, z)) for z in row] for row in record["u"]]
        x = [list(map(Q, z)) for z in record["initial"]]
        for _ in range(128):
            x = _gaussian_step(u, x)
            self.assertEqual(sum(a * a + b * b for a, b in x), Q(5, 2))
        self.assertEqual(x, [list(map(Q, z)) for z in record["final"]])

    def test_cayley_hermitian_input(self):
        self.assertEqual(temporal.cayley([[1]], 1), [[[Q(3, 5), Q(4, 5)]]])
        h = [[0, (0, 1)], [(0, -1), 0]]
        u = temporal.cayley(h, 1)
        self.assertEqual(u, [[[Q(3, 5), 0], [Q(-4, 5), 0]],
                             [[Q(4, 5), 0], [Q(3, 5), 0]]])
        self.assertEqual(_gaussian_step(temporal.cayley(h, -1),
                                        _gaussian_step(u, [[1, 2], [3, 4]])),
                         [[1, 2], [3, 4]])

    def test_forged_operator(self):
        fake = self.cases["time-forged"]
        self.assertFalse(fake["unitary"])
        self.assertNotEqual(fake["gram"], self.cases["time-cayley"]["gram"])
        self.assertGreater(Q(fake["norm2"][1]), Q(5, 2))
        with self.assertRaises(ValueError):
            temporal.verify(dict(fake, unitary=True))

    def test_verlet_shadow_energy(self):
        for suffix, energy in (("oscillator", Q(15, 32)), ("string", Q(195, 128))):
            r = self.cases["time-verlet-" + suffix]
            k = [list(map(Q, row)) for row in r["stiffness"]]
            h = Q(r["step"])
            n = len(k)
            q, p = list(map(Q, r["initial"][:n])), list(map(Q, r["initial"][n:]))
            physical = set()
            for _ in range(128):
                p = [v - h * _dot(row, q) / 2 for row, v in zip(k, p)]
                q = [a + h * b for a, b in zip(q, p)]
                force = [_dot(row, q) for row in k]
                p = [v - h * f / 2 for v, f in zip(p, force)]
                e = (_dot(q, force) + _dot(p, p)) / 2
                physical.add(e)
                self.assertEqual(e - h * h * _dot(force, force) / 8, energy)
            self.assertGreater(len(physical), 1)
            self.assertEqual(q + p, list(map(Q, r["final"])))

    def test_verlet_threshold(self):
        matrix, metric = temporal.verlet([[1]], 2)
        self.assertEqual(matrix, [[-1, 2], [0, -1]])
        self.assertEqual(metric, [[0, 0], [0, 1]])
        self.assertLess(temporal.verlet([[1]], 3)[1][0][0], 0)

    def test_euler_growth(self):
        r = self.cases["time-euler"]
        a, b = map(Q, r["energy"])
        self.assertEqual(b / a, Q(5, 4)**128)
        self.assertGreater(b / a, 10**12)

    def test_reject_inexact_and_invalid_inputs(self):
        for operation in (temporal.verlet, temporal.cayley):
            for matrix in ([[1], [2]], [[1, 3], [0, 1]], [], [[0.5]], [[True]]):
                with self.assertRaises(ValueError):
                    operation(matrix, 1)
            with self.assertRaises(ValueError):
                operation([[1]], 0.5)
        with self.assertRaises(ValueError):
            temporal.cayley([[(1, 2)]], 1)
        with self.assertRaises(ValueError):
            temporal.cfl("ftcs1", 0.5)

    def test_canonical_records(self):
        valid = self.cases["time-upwind-inside"]
        for replacement in ("2/4", "1/0", "1e999999999999", "1_0/20", 0.5, True):
            altered = copy.deepcopy(valid)
            altered["stencil"][0] = replacement
            with self.assertRaises(ValueError):
                temporal.verify(altered)
        for bad in (dict(valid, id="time-upwind-edge"), dict(valid, stable=1),
                    dict(valid, extra="0"), dict(valid, sos=[["-1"], ["1"]]),
                    dict(self.cases["time-forged"], steps=True)):
            with self.assertRaises(ValueError):
                temporal.verify(bad)


if __name__ == "__main__":
    unittest.main()
