#!/usr/bin/env python3
"""Anchors and negative controls for sizes.py."""
import unittest

import sizes as S


class Anchors(unittest.TestCase):
    def test_storeys(self):
        self.assertEqual(S.storeys(0, 2**64), 0)       # 2^64 is the search scale
        self.assertEqual(S.storeys(1, 64), 0)          # 2^64 again
        self.assertEqual(S.storeys(1, 65), 1)          # 2^65 is one log2 away
        self.assertEqual(S.storeys(3, 90), 3)          # 2^2^2^90
        self.assertEqual(S.storeys(2, 161), 2)         # 2^2^161

    def test_log2_ceil(self):
        self.assertEqual([S.log2_ceil(n) for n in (1, 2, 3, 4, 5, 1024, 1025)],
                         [0, 1, 2, 2, 3, 10, 11])

    def test_roth_top(self):
        # degree 3, n = 2: 2^64 * 3^6 * (floor(log2 9) + 2)^5
        self.assertEqual(2**64 * 729 * 5**5,
                         2**64 * 3**6 * (S.nat_log2(9) + 2)**5)

    def test_nothing_is_reachable(self):
        self.assertTrue(all(r["storeys"] >= 2 for r in S.rows()))


class NegativeControls(unittest.TestCase):
    def test_a_searchable_bound_scores_zero(self):
        # Bach's 2 ln^2 n for n < 2^128 is below 2^14
        self.assertEqual(S.storeys(0, 2**14), 0)


if __name__ == "__main__":
    unittest.main()
