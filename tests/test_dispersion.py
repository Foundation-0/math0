"""Forward data, moment cone, and independent evaluations of dual witnesses."""

from fractions import Fraction as Q
import unittest

from positivity.dispersion import check_moments, facets, hankel, stieltjes, wilson
from positivity.spectra import crossed, poles, spectra, veneziano_spins


class SpectrumTests(unittest.TestCase):
    def test_poles_and_crossing(self):
        gap = Q(3, 2)
        atoms = [(gap, Q(4, 3)), (5, 7)]
        g = tuple(sum(Q(r) / mu**k for mu, r in atoms) for k in range(3, 8))
        a = (2*g[0], 0, 2*g[2], 0, 2*g[4])
        self.assertEqual(crossed(g), a)
        report = wilson(gap, g, a, grid=10)
        self.assertTrue(report.ok)
        self.assertEqual(report.moments, poles(gap, atoms))
        self.assertEqual(report.crossed, tuple(x * gap**i for i, x in enumerate(a)))
        self.assertFalse(wilson(6, g, a).ok)
        self.assertEqual(poles(1, []), (0,) * 5)

    def test_finite_towers(self):
        spins = [(1, 0, 0), (Q(1, 3), Q(2, 3), 0),
                 (Q(1, 4), Q(3, 4), 0), (Q(7, 45), Q(34, 63), Q(32, 105))]
        self.assertEqual([veneziano_spins(n) for n in range(1, 5)], spins)
        cases = spectra()
        for name, residues in [("veneziano", (1, 1, 1, 1)), ("regge", (1, 5, 9, 13))]:
            expected = tuple(sum(Q(r, n**k) for n, r in enumerate(residues, 1))
                             for k in range(3, 8))
            self.assertEqual(cases[name][2], expected)

    def test_positive_boundary_and_interior(self):
        cases = spectra()
        names = {"regge", "veneziano", "scalar", "continuum",
                 "grid-facet", "infinity", "zero"}
        self.assertEqual({n for n in cases if not n.startswith("bad-")}, names)
        for name in sorted(names):
            gap, grid, h, a = cases[name]
            with self.subTest(name=name):
                report = check_moments(h, a, grid)
                self.assertTrue(report.ok)
                self.assertEqual(report.facet_count, grid * (grid+1) // 2)
                self.assertLessEqual(h[1], h[0])
                self.assertGreaterEqual(min(report.determinants), 0)
                if name in {"scalar", "infinity", "zero"}:
                    self.assertEqual(report.determinants, (0,) * 4)
                if name == "scalar":
                    self.assertEqual((gap, h), (4, (Q(1, 8),) * 5))
                if name == "continuum":
                    self.assertEqual(report.determinants,
                                     (Q(1, 72), Q(1, 43200), Q(1, 240), Q(1, 3600)))

    def test_domains(self):
        h = (1,) * 5
        for gap in (0, -1):
            self.assertRaises(ValueError, poles, gap, [])
            self.assertRaises(ValueError, wilson, gap, h, h)
        for atom in ((Q(1, 2), 1), (1, -1)):
            self.assertRaises(ValueError, poles, 1, [atom])
        for grid in (-1, 1, 2, 3, 17, True, Q(4)):
            self.assertRaises(ValueError, check_moments, h, h, grid)
        for value in (True, "1", None, b"1"):
            self.assertRaises(TypeError, poles, 1, [(1, value)])
            self.assertRaises(TypeError, wilson, value, h, h)
            self.assertRaises(TypeError, crossed, (value,) * 5)
            self.assertRaises(TypeError, check_moments, h, (value,) * 5)
            self.assertRaises(TypeError, check_moments, (value,) * 5, h)
        for n in (0, 5, True):
            self.assertRaises(ValueError, veneziano_spins, n)
        self.assertRaises(ValueError, crossed, h[:-1])
        self.assertRaises(ValueError, check_moments, h, h + (0,))
        self.assertRaises(ValueError, check_moments, h[:-1], h)


class MomentTests(unittest.TestCase):
    def test_sections(self):
        self.assertEqual(hankel(range(6), 1), ((1, 2, 3), (2, 3, 4), (3, 4, 5)))
        self.assertEqual(hankel(range(5), 1), ((1, 2), (2, 3)))
        self.assertRaises(ValueError, hankel, [1], 1)
        self.assertRaises(ValueError, hankel, [1], -1)
        self.assertRaises(ValueError, stieltjes, [1])
        self.assertTrue(stieltjes([Q(1, i+1) for i in range(8)]))
        self.assertFalse(stieltjes((1, 1, 1, 0)))
        # A nonnegative measure on the half-line can exceed the unit gap.
        self.assertTrue(stieltjes((1, 2, 4, 8, 16)))

    def test_facet_supports(self):
        for k in (4, 5, 12, 16):
            m = k + 1
            for projected in (False, True):
                supports = set()
                nodes = [Q(j, k)**(2 if projected else 1) for j in range(m)]
                for f in facets(k, projected):
                    values = [sum(c*x**i for i, c in enumerate(f)) for x in nodes]
                    self.assertGreaterEqual(min(values), 0)
                    roots = tuple(j for j, y in enumerate(values) if not y)
                    self.assertEqual(len(roots), 2 if projected else 4)
                    self.assertNotIn(roots, supports)
                    supports.add(roots)
                self.assertEqual(len(supports), m if projected else m*(m-3)//2)

    def test_obstructions(self):
        cases = spectra()
        expected = {
            "bad-crossing-odd": "crossing-3", "bad-crossing-even": "crossing-6",
            "bad-leading": "leading", "bad-slope": "slope", "bad-gap": "gap",
            "bad-hankel": "hankel", "bad-hankel-four": "hankel",
            "bad-shift": "shift", "bad-localizer": "localizer",
            "bad-grid": "crossed-facet", "bad-full-grid": "facet",
        }
        self.assertEqual({n for n in cases if n.startswith("bad-")}, set(expected))
        for name, label in expected.items():
            _, grid, h, a = cases[name]
            with self.subTest(name=name):
                report = check_moments(h, a, grid)
                self.assertFalse(report.ok)
                labels = {v.test for v in report.violations}
                self.assertIn(label, labels)
                if grid:
                    self.assertTrue(check_moments(h, a).ok)
                if name == "bad-full-grid":
                    self.assertEqual(labels, {"facet"})
                for v in report.violations:
                    self.assertEqual(v.evaluate(h, a), v.value)
                    self.assertLess(v.value, 0)
                    # Evaluate each separating inequality on admissible atoms.
                    k = grid or 8
                    for j in range(k + 1):
                        x = Q(j, k)
                        atom = tuple(x**i for i in range(5))
                        image = (2, 0, 2*x**2, 0, 2*x**4)
                        self.assertGreaterEqual(v.evaluate(atom, image), 0)

    def test_determinants(self):
        cases = spectra()
        for name, i, value in [("bad-hankel", 0, -512), ("bad-hankel-four", 1, -150000),
                               ("bad-shift", 2, -100), ("bad-localizer", 3, Q(-297, 16))]:
            _, _, h, a = cases[name]
            self.assertEqual(check_moments(h, a).determinants[i], value)
