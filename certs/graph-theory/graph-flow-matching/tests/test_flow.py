"""Independent enumeration and adversarial checks for directed certificates."""

import sys
import unittest
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from common import Invalid
from flow import verify
from flow_cases import maximum, records


class FlowTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.examples = list(records())

    def test_examples(self):
        for record in self.examples:
            verify(record)

    def test_all_three_vertex_capacities(self):
        # Every arc, including the reverse arcs, has capacity 0, 1/3 or 2/3.
        arcs = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
        for caps in product(range(3), repeat=6):
            possible = product(*(range(c + 1) for c in caps))
            best = max(a + b - c - e for a, b, c, d, e, f in possible if a + f == c + d)
            cuts = [caps[0] + caps[1], caps[1] + caps[3]]
            self.assertEqual(best, min(cuts))
            record = maximum(3, [(u, v, Fraction(c, 3)) for (u, v), c in zip(arcs, caps)])
            self.assertEqual(Fraction(record["value"]), Fraction(best, 3))
            verify(record)
            for capacity, side in zip(cuts, ([0], [0, 1])):
                candidate = dict(record, S=side, T=sorted({0, 1, 2} - set(side)))
                if capacity == best:
                    verify(candidate)
                else:
                    with self.assertRaises(Invalid):
                        verify(candidate)

    def test_reverse_residual_rerouting(self):
        # The first shortest path occupies 1→3. Reaching value two cancels it.
        network = [(0, 1, 1), (0, 2, 1), (1, 3, 1), (1, 4, 1),
                   (2, 3, 1), (3, 5, 1), (4, 5, 1)]
        record = maximum(6, network)
        self.assertEqual(record["flow"], [1, 1, 0, 1, 1, 1, 1])
        verify(record)

    def test_disconnected_flow_with_matching_terminal_totals(self):
        record = dict(kind="max_flow", n=4, s=0, t=3, S=[0], T=[1, 2, 3],
                      edges=[[0, 1], [2, 3]], capacities=[1, 1], flow=[1, 1], value=1)
        with self.assertRaises(Invalid):
            verify(record)

    def test_hoffman_signed_bounds(self):
        # Enumerate every interval in {-1, 0, 1} on a triangle with a chord.
        arcs = [[0, 1], [1, 2], [2, 0], [0, 2]]
        intervals = [(a, b) for a in range(-1, 2) for b in range(a, 2)]
        for bounds in product(intervals, repeat=4):
            possible = product(*(range(lo, hi + 1) for lo, hi in bounds))
            flows = [[a, b, c, d] for a, b, c, d in possible if a == b and c == a + d]
            lower, upper = map(list, zip(*bounds))
            base = dict(n=3, edges=arcs, lower=lower, upper=upper)
            cuts = []
            for mask in range(1, 7):
                side = [u for u in range(3) if mask & (1 << u)]
                incoming = sum(lo for (u, v), lo in zip(arcs, lower)
                               if u not in side and v in side)
                outgoing = sum(hi for (u, v), hi in zip(arcs, upper)
                               if u in side and v not in side)
                cuts.append((incoming - outgoing, incoming, outgoing, side))
            gap, incoming, outgoing, side = max(cuts)
            self.assertEqual(bool(flows), gap <= 0)
            obstruction = dict(kind="hoffman", S=side, T=sorted({0, 1, 2} - set(side)),
                               incoming=incoming, outgoing=outgoing, **base)
            if flows:
                verify(dict(kind="circulation", flow=flows[0], **base))
                with self.assertRaises(Invalid):
                    verify(obstruction)
            else:
                verify(obstruction)
                with self.assertRaises(Invalid):
                    verify(dict(kind="circulation", flow=lower, **base))

    def test_diamond_augmentations(self):
        traces = [r for r in self.examples if r["kind"] == "augmentation" and not r["start"]]
        self.assertEqual(sorted(len(t["amounts"]) for t in traces), [32, 2048])
        for trace in traces:
            optimum = trace["optimum"]
            scale = max(optimum["capacities"])
            self.assertEqual(trace["amounts"], [1] * (2 * scale))
            self.assertEqual(trace["total"], optimum["value"])
            with self.assertRaises(Invalid):
                verify(dict(trace, cycle=trace["cycle"][:1]))

    def test_fibonacci_augmentations(self):
        traces = [r for r in self.examples if r["kind"] == "augmentation" and r["start"]]
        self.assertEqual(sorted(len(t["amounts"]) for t in traces), [9, 35, 73])
        for trace in traces:
            amounts = list(map(Fraction, trace["amounts"]))
            # Bound the error against (sqrt(5)-1)/2 by 1/(2q²) using integers.
            p, q = amounts[1].numerator, amounts[1].denominator
            self.assertEqual(isqrt(5 * q**4) - q**2, 2 * p * q)
            self.assertEqual(amounts[0], 1)
            self.assertEqual(amounts[-1], amounts[-2])
            self.assertTrue(all(a - b == c for a, b, c in zip(amounts, amounts[1:], amounts[2:])))
            self.assertEqual(sum(amounts), 2 + amounts[1] - amounts[-1])
            self.assertLess(sum(amounts), 3)
            self.assertEqual(trace["optimum"]["value"], 20)
            # The next scheduled path stalls, even though the flow is suboptimal.
            total = sum(amounts) + amounts[-1]
            with self.assertRaises(Invalid):
                verify(dict(trace, amounts=trace["amounts"] + [trace["amounts"][-1]],
                            total=str(total)))

    def test_drift_ties_to_even(self):
        drift = [r for r in self.examples if r["kind"] == "drift"]
        self.assertEqual({(r["bits"], r["fault"]) for r in drift},
                         set(product((32, 64), ("gap", "conservation"))))
        for record in drift:
            precision = {32: 24, 64: 53}[record["bits"]]
            scale = record["flow"][0]
            # Spacing is two and the lower representable neighbor has an even
            # low significand bit. The extra unit rounds down.
            self.assertEqual(scale.bit_length(), precision + 1)
            self.assertEqual(scale % 4, 0)
            exact = dict(record, kind="max_flow")
            del exact["bits"], exact["fault"]
            with self.assertRaises(Invalid):
                verify(exact)
            if record["fault"] == "gap":
                # At scale + 2 the same unit rounds up, so the gap remains visible.
                forged = dict(record, capacities=[scale + 3], flow=[scale + 2], value=scale + 2)
            else:
                # Cancel the large amounts before adding the unit at vertex one.
                forged = dict(record)
                for name in ("edges", "capacities", "flow"):
                    forged[name] = [record[name][i] for i in (0, 1, 3, 2)]
            with self.assertRaises(Invalid):
                verify(forged)


if __name__ == "__main__":
    unittest.main()
