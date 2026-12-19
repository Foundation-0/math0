"""Exhaustive factor tables built by multiplication, without finite division."""

from itertools import product
from unittest import TestCase

from galois.finite import distinct_degrees, division, factors, power, rabin, shape


def _multiply(a, b, p):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % p for x in c)


def _tables(p):
    """Mark every proper monic product. The unmarked entries are irreducible."""
    tables = [{}]
    for n in range(1, 6):
        table = {}
        for k in range(1, n//2 + 1):
            for a, left in tables[k].items():
                for b, right in tables[n-k].items():
                    table[_multiply(a, b, p)] = tuple(
                        sorted(left + right, key=lambda g: (len(g), g)))
        for coeffs in product(range(p), repeat=n):
            f = coeffs + (1,)
            table.setdefault(f, (f,))
        tables.append(table)
    return tables


class FiniteTests(TestCase):
    def test_all_small_monic(self):
        count = squarefree = 0
        for p in (2, 3):
            for table in _tables(p)[2:]:
                for f, expected in table.items():
                    with self.subTest(p=p, f=f):
                        count += 1
                        self.assertEqual(rabin(f, p), len(expected) == 1)
                        if len(set(expected)) != len(expected):
                            with self.assertRaises(ValueError):
                                factors(f, p)
                            continue
                        squarefree += 1
                        blocks = {}
                        for g in expected:
                            d = len(g) - 1
                            blocks[d] = _multiply(blocks.get(d, (1,)), g, p)
                        self.assertEqual(tuple(distinct_degrees(f, p)), tuple(blocks.items()))
                        self.assertEqual(factors(f, p), expected)
        self.assertEqual((count, squarefree), (420, 270))

    def test_rabin_needs_both_conditions(self):
        # Two irreducible quadratics pass x^(3^4) = x in the quotient.
        f = (2, 1, 0, 1, 1)
        self.assertEqual(power((0, 1), 3**4, f, 3), (0, 1))
        self.assertFalse(rabin(f, 3))
        self.assertEqual(factors(f, 3), ((1, 0, 1), (2, 1, 1)))
        # A degree-five product without linear factors passes the gcd test.
        g = (-1, -1, 0, 0, 0, 1)
        self.assertEqual(shape(factors(g, 2)), "23")
        self.assertFalse(rabin(g, 2))

    def test_nonmonic(self):
        self.assertEqual(factors((-1, -6, 0, 8), 5), ((3, 3, 0, 1),))
        self.assertEqual(division((1, 0, 2), (2, 2), 5), ((4, 1), (3,)))
        with self.assertRaises(ZeroDivisionError):
            division((1, 0, 2), (5, 0), 5)

    def test_invalid_reductions(self):
        with self.assertRaises(ValueError):
            power((0, 1), -1, (1, 0, 1), 3)
        for f, p in (((1, 1, 1), 4), ((1, 1), 1), ((1,), 3),
                     ((-1, -6, 0, 8), 2), ((-1, 0, 1), 2),
                     ((0, 0, 1, 1), 3)):
            with self.subTest(p=p, f=f):
                self.assertFalse(rabin(f, p))
                with self.assertRaises(ValueError):
                    factors(f, p)
