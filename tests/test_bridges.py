"""Operator identities and controls for their hypotheses."""
from fractions import Fraction
from itertools import product
import unittest

from ramcert import bridges, graphs, incidence, spectral
from ramcert.certificate import analyze
from ramcert.examples import corpus, shear
from ramcert.lifts import lift


class BridgeTests(unittest.TestCase):
    def test_double_cover_energy(self):
        for g in (graphs.complete(4), graphs.biclique(3), graphs.petersen()):
            for x in (tuple(Fraction(i-3, i+1) for i in range(len(g))),
                      (1,)*len(g)):
                self.assertEqual(bridges.double_cover_energy(g, x), 2*incidence.energy(g, x))
            # Constant potentials have zero oriented energy on the base.
            self.assertEqual(incidence.energy(g, (1,)*len(g), unsigned=False), 0)
            self.assertGreater(bridges.double_cover_energy(g, (1,)*len(g)), 0)

    def test_complete_graph_relaxation(self):
        for n in range(2, 9):
            # Deviatoric test direction e0-e1 has norm squared 2.
            x = (1, -1) + (0,)*(n-2)
            value = Fraction(incidence.energy(graphs.complete(n), x), 2)
            self.assertEqual(value, n-2)
            for k1, k2 in product((1, Fraction(3, 2)), repeat=2):
                y = Fraction(2*k2, k1*value + 2*k2)
                result = bridges.relaxed_mode(value, k1, k2)
                self.assertEqual(2*result, k1*value*y*y + 2*k2*(1-y)**2)
                self.assertEqual(result > 0, n > 2)
        for bad in (0, -1, True, "2"):
            with self.assertRaises(ValueError):
                bridges.relaxed_mode(1, bad, 2)

    def test_predicted_srg_polynomials(self):
        for g, lam, mu in ((graphs.petersen(), 0, 1),
                           (graphs.hoffman_singleton(), 0, 1),
                           (graphs.higman_sims(), 0, 6),
                           (graphs.paley(29), 6, 7)):
            predicted = bridges.srg_polynomial(len(g), graphs.validate(g), lam, mu)
            self.assertEqual(predicted, spectral.charpoly(g))
        # A conditional implication. No adjacency witness is assumed.
        p = bridges.srg_polynomial(99, 14, 1, 2)
        self.assertEqual(list(spectral.squarefree(p)),
                         [(1, (1, -14)), (44, (1, 4)), (54, (1, -3))])
        self.assertTrue(spectral.jury(spectral.divexact(p, (1, -14)), 14))
        with self.assertRaises(ValueError):
            bridges.srg_polynomial(99, 14, 1, 3)

    def test_sharp_gap(self):
        a = analyze(shear())
        self.assertEqual(a.counts, (0, 1, 0, 0))
        self.assertEqual(a.incidence.rank, 12)
        self.assertTrue(a.gap)
        x = (1,)*4 + (-1,)*4 + (0,)*4
        self.assertEqual(incidence.energy(shear(), x), sum(v*v for v in x))
        self.assertEqual(spectral.count_leq(a.characteristic, -4, 1), 1)
        self.assertEqual(spectral.count_leq(a.characteristic, -41, 10), 0)

    def test_obstructions(self):
        for name, g, _ in corpus():
            if name in ("Upper12", "Lower12"):
                a = analyze(g)
                self.assertEqual(a.incidence.rank, 12)
                self.assertFalse(a.ramanujan or a.graph_rh)
                self.assertEqual(a.gap, name == "Upper12")

    def test_switching_and_permutation(self):
        g = graphs.petersen()
        edges = list(graphs.edges(g))
        for signing in (0, 1, 256, 17425):
            q = spectral.charpoly(g, signing)
            for switch in (1, 7, 65, 703):
                flips = sum(1 << k for k, (i, j) in enumerate(edges)
                            if ((switch >> i) ^ (switch >> j)) & 1)
                self.assertEqual(spectral.charpoly(g, signing ^ flips), q)
            cover = lift(g, signing)
            for a, b in ((3, 1), (7, 12), (19, 0)):
                permuted = graphs.from_edges(20, (((a*i+b) % 20, (a*j+b) % 20)
                                                   for i, j in graphs.edges(cover)))
                self.assertEqual(analyze(permuted).characteristic,
                                 spectral.product(spectral.charpoly(g), q))
