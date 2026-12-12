"""Second solvers and a numerical check of every relation and reduction."""

from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import mzv


def fractions_table(w):
    """Direct rational elimination for small weights, without CRT or dual compression."""
    basis = tuple(u for u in mzv.indices(w) if set(u) <= {2, 3})
    pivots = {}
    for relation in mzv.relations(w):
        row = {u: Fraction(n) for u, n in relation.items()}
        while row:
            u = min(k for k in row if k not in basis)
            if u not in pivots:
                pivots[u] = {k: n / row[u] for k, n in row.items()}
                break
            factor = row[u]
            for k, n in pivots[u].items():
                row[k] = row.get(k, 0) - factor * n
                if not row[k]:
                    del row[k]
    rows = {u: tuple(Fraction(u == v) for v in basis) for u in basis}
    for u in sorted(pivots, reverse=True):
        terms = [(rows[k], n) for k, n in pivots[u].items() if k != u]
        rows[u] = tuple(-sum(c[j] * n for c, n in terms) for j in range(len(basis)))
    return basis, rows


def evaluate():
    """Borwein et al., Hölder convolution, using an asymmetric split at 2/5."""
    # H_u(n) = sum over increasing indices <= n. Li_(u,k)(z) uses H_u(n-1).
    N = 210
    one = Decimal(1)
    left, right = Decimal("0.4"), Decimal("0.6")
    powers = [(left**n, right**n) for n in range(1, N + 1)]

    @cache
    def harmonics(u):
        if not u:
            return [one] * (N + 1)
        prefix = harmonics(u[:-1])
        sums = [Decimal(0)]
        for n in range(1, N + 1):
            sums.append(sums[-1] + prefix[n - 1] / n**u[-1])
        return sums

    @cache
    def polylogs(bits):
        if not bits:
            return one, one
        exponents = [len(t) + 1 for t in bits.split("1")[1:]]
        prefix = harmonics(tuple(exponents[:-1]))
        a = b = Decimal(0)
        for n, (x, y) in enumerate(powers, 1):
            coefficient = prefix[n - 1] / n**exponents[-1]
            a += coefficient * x
            b += coefficient * y
        return a, b

    def zeta(u):
        word = "".join("1".ljust(k, "0") for k in u)
        result = Decimal(0)
        for cut in range(len(word) + 1):
            tail = "".join("0" if c == "1" else "1" for c in reversed(word[cut:]))
            result += polylogs(word[:cut])[0] * polylogs(tail)[1]
        return result

    return zeta


class HoffmanTest(unittest.TestCase):
    def test_all(self):
        count = nrelations = 0
        error = relation_error = Decimal(0)
        dims = [1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12]
        with localcontext() as ctx:
            ctx.prec = 55
            zeta = evaluate()
            self.assertLess(abs(zeta((2,)) - Decimal("1.64493406684822643647")), Decimal("1e-20"))
            for w, d in enumerate(dims):
                basis, rows = mzv.table(w)
                self.assertEqual(len(basis), d)
                if w <= 9:
                    self.assertEqual((basis, rows), fractions_table(w))
                values = {u: zeta(u) for u in rows}
                for u, row in rows.items():
                    predicted = sum(values[b] * x.numerator / x.denominator
                                    for b, x in zip(basis, row))
                    error = max(error, abs(predicted - values[u]))
                for relation in mzv.relations(w):
                    residual = sum(values[u] * n for u, n in relation.items())
                    relation_error = max(relation_error, abs(residual))
                    nrelations += 1
                count += len(rows)
        print(f"MZV w=0..12 d={dims} forms={count} max_abs={error:.3E} "
              f"relations={nrelations} max_abs={relation_error:.3E}")
        self.assertEqual(count, 2048)
        self.assertEqual(nrelations, 4079)
        self.assertLess(max(error, relation_error), Decimal("1e-14"))

    def test_examples(self):
        self.assertEqual(mzv.normal_form(()), {(): Fraction(1)})
        self.assertEqual(mzv.normal_form((1, 2)), {(3,): Fraction(1)})
        self.assertEqual(mzv.normal_form((4,)), {(2, 2): Fraction(4, 3)})
        self.assertEqual(mzv.normal_form((1, 3)), {(2, 2): Fraction(1, 3)})
        for index in ((2, 1), (0, 2), (False, 2), (2.0,), (13,)):
            with self.assertRaises(ValueError):
                mzv.normal_form(index)

    def test_corrupt_coordinates(self):
        basis, rows = mzv.table(6)
        corrupted = dict(rows)
        corrupted[(6,)] = (Fraction(0), Fraction(0))
        with self.assertRaises(ArithmeticError):
            mzv.verify(6, basis, corrupted)


if __name__ == "__main__":
    unittest.main()
