"""Independent checks of the spectral witnesses and the local invariant."""

from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import graphs


class GraphTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = {r["name"]: r for r in graphs.records()}
        cls.pair = cls.catalog["shrikhande-vs-rook"]

    def test_spectra(self):
        expected = {
            "petersen": [[3, 1], [1, 5], [-2, 4]],
            "clebsch": [[5, 1], [1, 10], [-3, 5]],
            "paley-13": [[6, 1], ["(-1+sqrt(13))/2", 6], ["(-1-sqrt(13))/2", 6]],
            "shrikhande": [[6, 1], [2, 6], [-2, 9]],
            "rook-4": [[6, 1], [2, 6], [-2, 9]],
        }
        for name, spectrum in expected.items():
            graphs.verify(self.catalog[name])
            self.assertEqual(self.catalog[name]["spectrum"], spectrum)
        self.assertEqual(self.catalog["paley-13"]["krein"], ["2/13", "2/13"])

    def test_projector_squares(self):
        # Evaluate the diagonal of (E ∘ E) E = q E by direct multiplication.
        for name in ("petersen", "clebsch", "shrikhande", "rook-4"):
            graph = self.catalog[name]
            v, k, _, _ = graph["parameters"]
            r, s = [x for x, _ in graph["spectrum"][1:]]
            for (x, y), q in zip(((r, s), (s, r)), graph["krein"]):
                for i, row in enumerate(graph["matrix"]):
                    projector = [(a - y*(i == j) - Fraction(k-y, v))/(x-y)
                                 for j, a in enumerate(row)]
                    self.assertEqual(sum(a**3 for a in projector), Fraction(q)*projector[i])

    def test_primitive_domain(self):
        for parameters in ((9, 4, 3, 2), (6, 4, 2, 2), (10, 3, 0, 0), (5, 2, 0, 2)):
            with self.assertRaisesRegex(ValueError, "primitive"):
                graphs._spectral_data(parameters)

    def test_obstructions(self):
        mult = self.catalog["srg-multiplicity"]
        negative = self.catalog["srg-krein"]
        for record in (mult, negative):
            graphs.verify(record)
            v, k, lam, mu = record["parameters"]
            self.assertEqual(k*(k-lam-1), mu*(v-k-1))
        self.assertEqual(mult["spectrum"], [[8, 1], [1, "72/5"], [-4, "28/5"]])
        self.assertEqual(mult["failure"], "multiplicity")
        self.assertEqual(negative["spectrum"], [[9, 1], [1, 21], [-5, 6]])
        self.assertEqual(negative["failure"], "krein")
        self.assertEqual(negative["krein"], ["5/9", "-1/63"])

    def test_wrong_square_despite_regularity(self):
        cubic = [[int((i-j) % 10 in (1, 5, 9)) for j in range(10)] for i in range(10)]
        with self.assertRaisesRegex(ValueError, "square"):
            graphs.check_srg(cubic, [10, 3, 0, 1])

    def test_cycles_at_every_vertex(self):
        graphs.verify(self.pair)
        self.assertEqual(self.pair["left_cycles"], [[6]] * 16)
        self.assertEqual(self.pair["right_cycles"], [[3, 3]] * 16)
        with self.assertRaisesRegex(ValueError, "local invariant"):
            graphs.verify(dict(self.pair, right=self.pair["left"]))

    def test_isomorphism_claims(self):
        left, right = self.pair["left"], self.pair["right"]
        identity = list(range(16))
        graphs.check_isomorphism(left, left, identity)
        graphs.check_isomorphism(right, right, identity[::-1])
        with self.assertRaisesRegex(ValueError, "adjacency"):
            graphs.check_isomorphism(left, right, identity)
        with self.assertRaisesRegex(ValueError, "permutation"):
            graphs.check_isomorphism(left, left, [0] * 16)

    def test_strict_types_and_fields(self):
        graph = self.catalog["petersen"]
        matrix = [row.copy() for row in graph["matrix"]]
        matrix[0][0] = False
        for patch in ({"matrix": matrix}, {"spectrum": [[3, True], [1, 5], [-2, 4]]},
                      {"unexpected": 1}, {"parameters": [10, 3, 0.0, 1]}):
            with self.assertRaises(ValueError):
                graphs.verify({**graph, **patch})


if __name__ == "__main__":
    unittest.main()
