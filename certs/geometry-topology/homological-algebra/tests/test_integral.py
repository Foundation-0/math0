"""Check Smith identities, determinantal divisors and homology predictions."""

import sys
import unittest
from itertools import product
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.integral import cellular, certify, examples, smith, verify, verify_smith


class SmithTests(unittest.TestCase):
    def test_determinantal_divisors(self):
        # All 729 signed ternary 2-by-3 matrices. Compute invariant factors
        # independently using the gcd of the entries and of the three minors.
        for entries in product((-1, 0, 1), repeat=6):
            a, b, c, d, e, f = entries
            matrix = [[a, b, c], [d, e, f]]
            first = gcd(*entries)
            minors = gcd(a * e - b * d, b * f - c * e, a * f - c * d)
            expected = [first] if first else []
            if minors:
                expected.append(minors // first)
            form = smith(matrix)
            verify_smith(matrix, form)
            self.assertEqual(form["diag"], expected, entries)

    def test_divisibility_repair_and_sign(self):
        matrix = [[-4, 0], [0, 6]]
        form = smith(matrix)
        verify_smith(matrix, form)
        self.assertEqual(form["diag"], [2, 12])
        self.assertEqual(matrix, [[-4, 0], [0, 6]])
        identity = [[1, 0], [0, 1]]
        false = {"U": identity, "Uinv": identity, "V": identity,
                 "Vinv": identity, "diag": [4, 6]}
        with self.assertRaisesRegex(ValueError, "divisibility"):
            verify_smith([[4, 0], [0, 6]], false)

    def test_unbounded_integers(self):
        m = 10**80 + 7
        matrix = [[m, m - 1], [m + 1, m]]
        form = smith(matrix)
        verify_smith(matrix, form)
        self.assertEqual(form["diag"], [1, 1])

    def test_non_unimodular_forgery(self):
        # U A V really does equal D. The determinant-two U changes the lattice.
        forgery = {"U": [[2]], "Uinv": [[1]], "V": [[1]], "Vinv": [[1]], "diag": [2]}
        with self.assertRaisesRegex(ValueError, "integral inverse"):
            verify_smith([[1]], forgery)

    def test_ragged_and_inexact(self):
        for bad in ([[1, 2], [3]], [[True]], [[1.0]], [["1"]], [None]):
            with self.assertRaises(ValueError):
                smith(bad)
        form = smith([[1]])
        form["Vinv"][0][0] = True
        with self.assertRaises(ValueError):
            verify_smith([[1]], form)

    def test_empty_dimensions(self):
        for matrix, n in (([], 3), ([], 0), ([[], []], 0)):
            form = smith(matrix, ncols=n)
            verify_smith(matrix, form, ncols=n)
            self.assertEqual(form["diag"], [])
            self.assertEqual(len(form["V"]), n)


class HomologyTests(unittest.TestCase):
    def test_cellular_degrees(self):
        self.assertEqual(cellular(2, [[-1, 2, 2, 1], [1, 1, -2]]),
                         ([1, 2, 2], [[[0, 0]], [[0, 2], [2, -1]]]))
        self.assertEqual(cellular(0, [[]]), ([1, 0, 1], [[[]], []]))
        for bad in (0, 3, -3, 1.0, True):
            with self.assertRaises(ValueError):
                cellular(2, [[bad]])

    def test_known_groups(self):
        expected = {
            "sphere": ([1, 0, 1], []),
            "torus": ([1, 2, 1], []),
            "wedge": ([1, 2, 1], []),
            "rp2": ([1, 0, 0], [2]),
            "klein": ([1, 1, 0], [2]),
            "dunce": ([1, 0, 0], []),
            "nonorientable3": ([1, 2, 0], [2]),
            "disconnected": ([2, 1, 0], [2]),
            "mixed": ([1, 0, 0], [2, 12]),
        }
        for m in (3, 5, 6):
            expected[f"moore{m}"] = ([1, 0, 0], [m])
            expected[f"lens{m}"] = ([1, 0, 0, 1], [m])
        cases = examples()
        self.assertEqual(cases.keys(), expected.keys())
        for name, (ranks, boundaries) in cases.items():
            with self.subTest(name=name):
                cert = certify(ranks, boundaries)
                verify(ranks, boundaries, cert)
                betti, h1 = expected[name]
                self.assertEqual(cert["betti"], betti)
                self.assertEqual(cert["torsion"], [[], h1] + [[]] * (len(betti) - 2))
                self.assertEqual(cert["euler"], sum(betti[::2]) - sum(betti[1::2]))

    def test_tensor_and_shifted_tor(self):
        ranks, boundaries = examples()["rp2"]
        cert = certify(ranks, boundaries)
        verify(ranks, boundaries, cert)
        self.assertEqual(cert["betti"], [1, 0, 0])
        self.assertEqual(cert["uct"], {
            "tensor": [1, 1, 0], "tor": [0, 1, 0], "mod2": [1, 1, 1],
            "lifts": [[], [[[1], [1]]], []],
        })
        cert["uct"]["lifts"][1][0] = [[0], [0]]
        with self.assertRaisesRegex(ValueError, "order-two class"):
            verify(ranks, boundaries, cert)

    def test_nontrivial_kernel_lattice(self):
        ranks = [1, 2, 1]
        boundaries = [[[2, -4]], [[4], [2]]]
        cert = certify(ranks, boundaries)
        verify(ranks, boundaries, cert)
        self.assertEqual(cert["torsion"], [[2], [2], []])
        self.assertEqual(cert["uct"]["mod2"], [1, 2, 1])

    def test_square_obstruction_over_integers(self):
        # The composite vanishes after reduction modulo two.
        valid = [[[0]], [[2]]]
        bad = [[[1]], [[2]]]
        ranks = [1, 1, 1]
        with self.assertRaisesRegex(ValueError, "d1 d2 is nonzero"):
            certify(ranks, bad)
        with self.assertRaisesRegex(ValueError, "d1 d2 is nonzero"):
            verify(ranks, bad, certify(ranks, valid))

    def test_gaps_and_single_degree(self):
        for ranks, boundaries in (([0], []), ([2], []), ([2, 0, 3], [[[], []], []])):
            cert = certify(ranks, boundaries)
            verify(ranks, boundaries, cert)
            self.assertEqual(cert["betti"], ranks)

    def test_bad_grading(self):
        for ranks, boundaries in (([], []), ([-1], []), ([1, 1], []),
                                  ([0, 1], [[[0]]]), ([1, 2], [[[1]]])):
            with self.assertRaises(ValueError):
                certify(ranks, boundaries)


if __name__ == "__main__":
    unittest.main()
