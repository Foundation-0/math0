"""External formulas, negative witnesses and whole-file validation."""

import ast
import io
import sys
import unittest
from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.certificates import CASES, DATA, decode, encode, read, records, verify
from src.families import (FAMILIES, ORDER, Family, basis, family_record, ldlt,
                          moment, normalization, obstruction, recurrence, row)
from src.identities import _sturm, cd_record, jacobi_chains, sturm_record


def bareiss(mu, m):
    """Leading determinant by fraction-free elimination on an integer matrix."""
    d = lcm(*(x.denominator for x in mu))
    mat = [[int(mu[i+j]*d) for j in range(m)] for i in range(m)]
    pivot = 1
    for k in range(m-1):
        for i in range(k+1, m):
            for j in range(k+1, m):
                a = mat[i][j]*mat[k][k] - mat[i][k]*mat[k][j]
                mat[i][j], remainder = divmod(a, pivot)
                if remainder:
                    raise ArithmeticError("nonexact Bareiss division")
        pivot = mat[k][k]
    return Q(mat[-1][-1], d**m)


def evaluate(poly, x):
    return sum(Q(a)*x**i for i, a in enumerate(poly))


class FamilyTests(unittest.TestCase):
    def test_named_norms(self):
        for key, f in FAMILIES.items():
            ps, h, _, _ = basis(f)
            for n in range(ORDER+1):
                if f.name == "jacobi":
                    # Integrate the Rodrigues formula by parts n times.
                    numerator = prod((f.a+j)*(f.b+j) for j in range(1, n+1))
                    denominator = prod(f.a+f.b+1+j for j in range(1, 2*n+1))
                    expected = ps[n][-1]*2**n*numerator/denominator
                else:
                    expected = {"legendre": Q(1, 2*n+1),
                                "chebyshev-t": Q(1, 2 if n else 1),
                                "chebyshev-u": 1, "hermite-h": 2**n*factorial(n),
                                "hermite-he": factorial(n), "laguerre": 1}[key]
                self.assertEqual(h[n], expected, (key, n))

    def test_laguerre_and_hermite_coefficients(self):
        laguerre = basis(FAMILIES["laguerre"])[0]
        hermite = basis(FAMILIES["hermite-he"])[0]
        for n in range(ORDER+1):
            self.assertEqual(laguerre[n], tuple(Q((-1)**k*comb(n, k), factorial(k))
                                                for k in range(n+1)))
            for k in range(n+1):
                m = (n-k)//2
                self.assertEqual(hermite[n][k], 0 if (n-k) % 2 else
                                 Q((-1)**m*factorial(n), factorial(k)*factorial(m)*2**m))

    def test_jacobi_specializations(self):
        for a, key in ((Q(-1, 2), "chebyshev-t"), (Q(1, 2), "chebyshev-u"),
                       (0, "legendre")):
            ps, _, diag, sub = basis(Family("jacobi", a, a))
            qs, _, other_diag, other_sub = basis(FAMILIES[key])
            self.assertEqual((diag, sub), (other_diag, other_sub))
            for p, q in zip(ps, qs):
                self.assertEqual([v/p[-1] for v in p], [v/q[-1] for v in q])

    def test_parameters(self):
        for a, b in ((-1, 0), (Q(-3, 2), Q(-1, 2)), (0, -1)):
            with self.assertRaises(ValueError):
                Family("jacobi", a, b)
        with self.assertRaises(TypeError):
            Family("jacobi", 0.3, 0)
        with self.assertRaises(ValueError):
            Family("legendre", 3, 2)
        f = Family("jacobi", Q(-9, 10), Q(-4, 5))
        p, _, _, sub = basis(f)
        self.assertGreater(min(sub), 0)
        self.assertEqual(moment(f, 1), Q(1, 3))
        self.assertTrue(all(normalization(f, v) for v in p))
        self.assertEqual(recurrence(f, 0), (Q(3, 20), Q(-1, 20), 0))

    def test_minors(self):
        for key in FAMILIES:
            r = family_record(key)
            mu = list(map(Q, r["moments"]))
            lower, pivots = ldlt(mu, ORDER+1)
            for i, d in enumerate(r["minors"]):
                self.assertEqual(bareiss(mu, i+1), Q(d))
                self.assertGreater(Q(d), 0)
                for j in range(ORDER+1):
                    self.assertEqual(sum(lower[i][k]*lower[j][k]*pivots[k]
                                         for k in range(min(i, j)+1)), mu[i+j])

    def test_integer_ldlt(self):
        lower, pivots = ldlt([3, 1, 1], 2)
        self.assertEqual(lower[1][0], Q(1, 3))
        self.assertEqual(pivots, [3, Q(2, 3)])
        with self.assertRaises(ValueError):
            ldlt([1.0, 0, 1], 2)
        with self.assertRaises(ValueError):
            ldlt([1, 1], 2)

    def test_signed_measure(self):
        r = obstruction()
        verify(r)
        self.assertEqual(bareiss(list(map(Q, r["moments"])), 2), -2)
        with self.assertRaises(ValueError):
            verify(r | {"norm": "2"})
        with self.assertRaises(ValueError):
            ldlt([Q(1)]*3, 2)


class IdentityTests(unittest.TestCase):
    def test_cd_off_diagonal_and_limit(self):
        x, y = Q(-7, 3), Q(3, 8)
        for key, family in FAMILIES.items():
            ps, h, _, _ = basis(family)
            for n in (0, 1, 6, 12):
                r = cd_record(key, n)
                s = sum(evaluate(p, x)*evaluate(p, y)/norm
                        for p, norm in zip(ps[:n+1], h))
                self.assertEqual(s, sum(x**i*evaluate(p, y)
                                        for i, p in enumerate(r["kernel"])))
                value = evaluate(r["diagonal"], x)
                self.assertGreaterEqual(value, 1)
                self.assertEqual(value, sum(evaluate(p, x)**2/norm
                                            for p, norm in zip(ps[:n+1], h)))
        r = cd_record("legendre", 6)
        self.assertEqual(r["scale"], "7")
        with self.assertRaisesRegex(ValueError, "CD normalization"):
            verify(r | {"scale": "1/7"})

    def test_characteristic_and_interlacing(self):
        for key, family in FAMILIES.items():
            chains = jacobi_chains(key)
            ps = basis(family)[0]
            for k in range(1, ORDER+1):
                self.assertEqual(len(chains[k]), k+1)
                self.assertEqual([Q(c, chains[k][0][-1]) for c in chains[k][0]],
                                 [u/ps[k][-1] for u in ps[k]])

    def test_forged_roots_and_repeated_factors(self):
        r = sturm_record("legendre", 1)
        for intervals in ([["-2", "-1"], ["-1", "1/4"], ["1/4", "1"]],
                          [["-1", "-1/4"], ["-1/4", "0"], ["0", "1"]]):
            with self.assertRaises(ValueError):
                verify(r | {"intervals": intervals})
        with self.assertRaisesRegex(ValueError, "multiple"):
            _sturm(tuple(map(Q, (1, -2, 1))))


class FileTests(unittest.TestCase):
    def test_optimization_safe_sources(self):
        root = DATA.parents[1]
        for file in [root/"certify.py", *root.glob("src/*.py"), *root.glob("tests/*.py")]:
            tree = ast.parse(file.read_bytes(), filename=str(file))
            self.assertFalse(any(isinstance(v, ast.Assert) for v in ast.walk(tree)), file.name)

    def test_byte_reproduction(self):
        self.assertEqual(len(CASES), 290)
        self.assertEqual(DATA.read_bytes(), b"".join(encode(r) for r in records()))

    def test_file_boundaries(self):
        first, second, *_ = DATA.read_bytes().splitlines(keepends=True)
        for fragment in (b"", first, first+first, second, b"\n", first[:-1]):
            with self.assertRaises(ValueError):
                list(read(io.BytesIO(fragment)))

    def test_malformed_json(self):
        valid = encode(obstruction())
        for line in (valid[:-1], valid+b"\n", valid.replace(b'"det"', b'"det":"-2","det"'),
                     b'{"id":1.0}\n', b'{"id":NaN}\n', b'{}\n', b'[1,2]\n',
                     b'['*2048+b']'*2048+b'\n', b'\xff', b'1'*34000):
            with self.assertRaises(ValueError):
                decode(line)

    def test_invalid_types(self):
        r = cd_record("laguerre", 1)
        for changes in ({"n": True}, {"family": None}, {"id": []}, {"kind": "sturm"},
                        {"extra": "1"}, {"scale": 1}, {"kernel": [None, []]}):
            with self.assertRaises(ValueError):
                verify(r | changes)
        for value in ("1e100000000", "+2", "1_2", "1/0", "0/1", "-0", "02", [], 1):
            with self.assertRaises(ValueError):
                row([value], 1)


if __name__ == "__main__":
    unittest.main()
