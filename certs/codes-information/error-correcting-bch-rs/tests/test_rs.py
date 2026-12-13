"""Exact regression, coverage and boundary checks for both key solvers."""

import sys
import unittest
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from certify import PROFILES, check_trace, obstructions, profile, trace
from field import MUL, det_prime, field_records, inv, orbit, prime_record, product_mod
from rs import (DecodeError, ReedSolomon, add, berlekamp_massey, determinant, divide,
                evaluate, multiply, sugiyama, valid_key)


class FieldTests(unittest.TestCase):
    def test_group(self):
        field, contrast = field_records()
        self.assertEqual(field["orders"], [[1, 1], [3, 2], [5, 4], [15, 8], [17, 16],
                                           [51, 32], [85, 64], [255, 128]])
        self.assertEqual(contrast["orders"], [51, 255, 8])
        self.assertEqual(MUL[0x57][0x83], 0xC1)
        self.assertEqual(inv(0x53), 0xCA)
        self.assertEqual(product_mod(0xFF, 3, 0x101), 0)
        with self.assertRaises(ZeroDivisionError):
            inv(0)
        with self.assertRaises(ValueError):
            orbit(3, 0x101)

    def test_cauchy(self):
        self.assertEqual(len(prime_record()["determinants"]), 126)
        self.assertEqual(det_prime([[0, 1], [1, 0]], 17), 16)
        self.assertEqual(det_prime([[1, 2], [2, 4]], 17), 0)
        self.assertEqual(determinant([[0, 1], [1, 0]]), 1)
        self.assertEqual(determinant([[1, 2], [2, 4]]), 0)

    def test_polynomial_division(self):
        for a in ([], [1], [1, 2], [3, 0, 4], [0, 0, 1], list(range(33))):
            for b in ([1], [2, 3], [33, 0, 1]):
                q, r = divide(a, b)
                self.assertLess(len(r), len(b))
                self.assertEqual(add(multiply(q, b), r), a)
        with self.assertRaises(ZeroDivisionError):
            divide([1], [])


class RSTests(unittest.TestCase):
    def test_mds(self):
        for n, k in PROFILES:
            code = profile(n, k)
            record = code.certificate()
            self.assertEqual(record["d"], n - k + 1)
            self.assertEqual(record["minor_count"], comb(n, k))
            if n <= 15:
                self.assertEqual(len(record["determinants"]), comb(n, k))
                self.assertNotIn(0, record["determinants"])
            p = [(x*x + 3) % 256 for x in range(k)]
            words = [evaluate(p, x) for x in code.x]
            self.assertEqual(code.encode(words[:k]), words)
            self.assertFalse(any(code.syndromes(words)))

    def test_all_supports(self):
        for n, k, total in ((8, 4, 423), (11, 5, 8427)):
            code = profile(n, k)
            w = code.encode(range(k))
            count = 0
            for e in range(code.r + 1):
                for erased in combinations(range(n), e):
                    rest = sorted(set(range(n)) - set(erased))
                    for nu in range((code.r - e)//2 + 1):
                        for errors in combinations(rest, nu):
                            damaged = w.copy()
                            for pos in erased + errors:
                                damaged[pos] ^= 1 + (pos * 43 + count) % 255
                            answer = code.decode(damaged, erased)
                            self.assertEqual(answer.word, tuple(w))
                            self.assertEqual(answer.positions, tuple(sorted(erased + errors)))
                            self.assertEqual(answer.bm, answer.euclid)
                            count += 1
            self.assertEqual(count, total)

    def test_single_symbol_values(self):
        code = profile(8, 4)
        for i in range(code.n):
            for delta in range(1, 256):
                word = [0] * code.n
                word[i] = delta
                result = code.decode(word)
                self.assertEqual(result.word, (0,) * code.n)
                self.assertEqual(result.magnitudes, (delta,))

    def test_all_two_symbol_values(self):
        # Sweep the complete nonzero magnitude square at one fixed support.
        code = profile(8, 4)
        for a in range(1, 256):
            for b in range(1, 256):
                answer = code.decode([a] + [0] * 6 + [b])
                self.assertEqual(answer.word, (0,) * 8)
                self.assertEqual(answer.magnitudes, (a, b))

    def test_erased_symbols_may_be_unchanged(self):
        code = profile(10, 5)
        word = code.encode([4, 3, 2, 1, 0])
        for e in range(6):
            received = word.copy()
            if e <= 3:
                received[9] ^= 73
            result = code.decode(received, range(e))
            self.assertEqual(result.word, tuple(word))
            self.assertEqual(result.magnitudes[:e], (0,) * e)

    def test_extreme_dimensions(self):
        for n, k in ((2, 1), (255, 1), (255, 254)):
            code = ReedSolomon(n, k)
            word = code.encode([117] * k)
            self.assertEqual(word, [117] * n)
            self.assertEqual(code.decode([0] * (n-k) + word[n-k:], range(n-k)).word,
                             tuple(word))
            for i in range((n-k)//2):
                word[i] ^= i + 1
            self.assertEqual(code.decode(word).word, (117,) * n)

    def test_solvers(self):
        self.assertEqual(berlekamp_massey([]), [1])
        self.assertEqual(sugiyama([0, 0]), ([1], []))
        for s in ([0, 1], [1], [0, 0, 1]):
            for solver in (berlekamp_massey, sugiyama):
                with self.assertRaises(DecodeError):
                    solver(s)
        for n, k in PROFILES:
            for e in (0, 1, n-k):
                case = trace(profile(n, k), e, (n-k-e)//2)
                check_trace(case, profile(n, k))
                self.assertEqual(len(case["locator"]), 1 + e + (n-k-e)//2)

    def test_obstructions(self):
        bad, singleton, packing, *forgeries = obstructions()
        self.assertEqual(bad["received"], [1, 0, 0, 0, 85, 158, 0, 0])
        self.assertNotEqual(bad["decoded"], bad["sent"])
        self.assertFalse(any(bad["residual"]))
        self.assertGreater(singleton["claimed_distance"], singleton["n"] - singleton["k"] + 1)
        self.assertGreater(packing["required"], packing["space"])
        self.assertEqual(len(forgeries), 2)
        for item in forgeries:
            self.assertTrue(valid_key(item["syndrome"], item["locator"], item["evaluator"]))
            self.assertFalse(valid_key(item["syndrome"], item["bad_locator"], item["bad_evaluator"]))

    def test_key_types(self):
        answer = profile(8, 4).decode([1, 1] + [0]*6)
        self.assertTrue(valid_key(answer.syndrome, answer.locator, answer.evaluator))
        for bad in (-255, 256, False, "1", None):
            self.assertFalse(valid_key([1, 1], [1, bad], [1]))
            self.assertFalse(valid_key([1, 1], [1, 1], [bad]))
            self.assertFalse(valid_key([1, bad], [1, 1], [1]))
        self.assertFalse(valid_key(None, None, []))

    def test_bad_inputs(self):
        for n, k in ((0, 0), (7, 8), (256, 1), (10, True), (3, 0), (8, 8)):
            with self.assertRaises(ValueError):
                ReedSolomon(n, k)
        code = profile(8, 4)
        for erased in ([-1], [8], [1, 1], [True], range(5)):
            with self.assertRaises(ValueError):
                code.decode(bytes(8), erased)
        for word in (bytes(7), [256]*8, [-1]*8, [1.0]*8, [False]*8):
            with self.assertRaises(ValueError):
                code.decode(word)
        with self.assertRaises(ValueError):
            code.encode(bytes(5))
        with self.assertRaises(DecodeError):
            code.decode([1, 1, 1, 0, 0, 0, 0, 0])


if __name__ == "__main__":
    unittest.main()
