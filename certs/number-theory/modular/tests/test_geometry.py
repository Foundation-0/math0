"""Finite grids, very large inputs, paired edges and alternate witnesses."""

from itertools import product
from math import gcd
from unittest import TestCase

from modular_certs.geometry import (
    I, S, T, class_number, decompose, discriminant, geometry_lines, is_reduced,
    reduce_form, reduced_forms, replay, transform, verify_geometry,
)


class Words(TestCase):
    def test_central_sign(self):
        minus_i = (-1, 0, 0, -1)
        self.assertEqual(replay((("S", 2),)), minus_i)
        self.assertEqual(replay((("S", 1), ("T", 1)) * 3), minus_i)
        self.assertEqual(replay((("S", -3),)), S)
        self.assertEqual(replay(()), I)
        self.assertEqual(replay((("T", 1),)), T)

    def test_small_grid(self):
        for m in product(range(-5, 6), repeat=4):
            a, b, c, d = m
            if a * d - b * c == 1:
                self.assertEqual(replay(decompose(m)), m)

    def test_compact_large_integers(self):
        n = 10**5000
        for sign in (1, -1):
            m = (sign, n, 0, sign)
            self.assertLessEqual(len(decompose(m)), 2)
            self.assertEqual(replay(decompose(m)), m)
        m = (1 + n * n, n, n, 1)
        self.assertEqual(replay(decompose(m)), m)

    def test_invalid(self):
        for m in ((1, 0, 0, -1), (0, 0, 0, 0), (True, 0, 0, 1), (1, 1)):
            with self.assertRaises(ValueError):
                decompose(m)
        for word in ((("U", 1),), (("T", "3"),), (("S", False),), (("T",),)):
            with self.assertRaises(ValueError):
                replay(word)


class Reduction(TestCase):
    def test_boundaries_and_content(self):
        for pair in (
            ((2, -2, 3), (2, 2, 3)),
            ((3, -1, 3), (3, 1, 3)),
            ((2, -2, 2), (2, 2, 2)),
            ((4, 0, 2), (2, 0, 4)),
            ((2, -1, 3), (2, -1, 3)),
        ):
            form, target = pair
            reduced, m = reduce_form(form)
            self.assertEqual(reduced, target)
            self.assertEqual(transform(form, m), target)
        n = 10**5000
        self.assertEqual(reduce_form((1, 2 * n, n * n + 1))[0], (1, 0, 1))

    def test_exhaustive_small_inputs(self):
        for a, b, c in product(range(1, 8), range(-10, 11), range(1, 8)):
            form = (a, b, c)
            if discriminant(form) >= 0:
                continue
            reduced, m = reduce_form(form)
            self.assertTrue(is_reduced(reduced))
            self.assertEqual(gcd(*form), gcd(*reduced))
            self.assertEqual(discriminant(form), discriminant(reduced))
            self.assertEqual(reduce_form(reduced), (reduced, I))
            self.assertEqual(transform(form, m), reduced)
            self.assertEqual(reduce_form(transform(form, S))[0], reduced)
            self.assertEqual(reduce_form(transform(form, T))[0], reduced)

    def test_primitive_representatives(self):
        self.assertEqual(reduced_forms(-12), ((1, 0, 3),))
        self.assertEqual(reduced_forms(-23), ((1, 1, 6), (2, -1, 3), (2, 1, 3)))
        self.assertEqual(reduced_forms(-47), (
            (1, 1, 12), (2, -1, 6), (2, 1, 6), (3, -1, 4), (3, 1, 4),
        ))
        for d in (3, 4, 7, 8, 11, 19, 43, 67, 163):
            self.assertEqual(class_number(-d), 1)
        self.assertEqual(class_number(-31), 3)

    def test_invalid(self):
        for d in (0, 1, -1, -2, "-3", True):
            with self.assertRaises(ValueError):
                reduced_forms(d)
        for f in ((1, 2, 1), (1, 3, 2), (-1, 0, -1), (1, False, 1), (1, 1)):
            with self.assertRaises(ValueError):
                reduce_form(f)
        with self.assertRaises(ValueError):
            transform((1, 0, 1), (1, 0, 0, -1))


class GeometryProfile(TestCase):
    def test_alternate_proofs(self):
        records = list(geometry_lines())
        self.assertEqual(len(records), 80)
        records[0] = "WORD 1 0 0 1 2 S 1 S -1"
        i = next(i for i, row in enumerate(records) if row.startswith("REDUCE "))
        tokens = records[i].split()
        tokens[-4:] = [str(-int(x)) for x in tokens[-4:]]
        records[i] = " ".join(tokens)
        lines = iter(records + ["trailer"])
        verify_geometry(lines)
        self.assertEqual(next(lines), "trailer")

    def test_rejected_witnesses(self):
        records = list(geometry_lines())
        # Last example equals I but has a prefix outside the wire range.
        for proof in ("1 S 2", "1 T 00", "0 ", "1 S", "1 S 1000000000000004",
                      "6 T 10000000000 S 1 T 10000000000 T -10000000000 S -1 T -10000000000"):
            with self.assertRaises(ValueError):
                verify_geometry(iter(["WORD 1 0 0 1 " + proof] + records[1:]))
        for i, row in enumerate(records):
            with self.assertRaises(ValueError):
                verify_geometry(iter(records[:i] + [row + " 0"] + records[i + 1:]))
        with self.assertRaises(ValueError):
            verify_geometry(iter(records[:-1]))
