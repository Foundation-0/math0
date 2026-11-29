"""Regression tests for the review findings on PR #3 (parser, GF(9), CLI)."""
import os
import tempfile
import unittest

from gfq.field import GF
from gfq.matrix import parse_matrix
from gfq.cli import main


class TestHeaderNeverEatsARow(unittest.TestCase):
    def test_valid_first_row_kept_gf3(self):
        # Previously read "1 2" as a "k n" header and returned [[0, 1]].
        self.assertEqual(parse_matrix("1 2\n0 1\n", GF(3)), [[1, 2], [0, 1]])

    def test_bracketed_first_row_kept_gf3(self):
        self.assertEqual(parse_matrix("[1,2]\n[0,1]\n", GF(3)), [[1, 2], [0, 1]])

    def test_valid_first_row_not_rejected_gf4(self):
        # Previously raised "header says q=1 but --q is 4".
        self.assertEqual(parse_matrix("1 2 3\n0 1 0\n0 0 1\n", GF(4)),
                         [[1, 2, 3], [0, 1, 0], [0, 0, 1]])

    def test_q_k_n_header_still_accepted(self):
        self.assertEqual(parse_matrix("3 2 3\n1 0 2\n0 1 1\n", GF(3)),
                         [[1, 0, 2], [0, 1, 1]])

    def test_k_n_header_of_other_width_accepted(self):
        # "2 3" has two values but the rows have three, so it is a header.
        self.assertEqual(parse_matrix("2 3\n1 0 1\n0 1 2\n", GF(5)),
                         [[1, 0, 1], [0, 1, 2]])

    def test_header_with_wrong_q_rejected(self):
        with self.assertRaises(ValueError):
            parse_matrix("5 2 3\n1 0 2\n0 1 1\n", GF(3))


class TestCompactSingleLine(unittest.TestCase):
    def test_single_compact_row(self):
        self.assertEqual(parse_matrix("20121\n", GF(3)), [[2, 0, 1, 2, 1]])
        self.assertEqual(parse_matrix("102", GF(3)), [[1, 0, 2]])


class TestErrorMessages(unittest.TestCase):
    def test_bad_line_names_that_line(self):
        with self.assertRaises(ValueError) as cm:
            parse_matrix("a b c d\n1 0 1 2\n0 1 2 0\n", GF(3))
        self.assertIn("line 1", str(cm.exception))
        self.assertIn("a b c d", str(cm.exception))
        self.assertNotIn("0 1 2 0", str(cm.exception))

    def test_non_integer_two_token_first_line(self):
        with self.assertRaises(ValueError) as cm:
            parse_matrix("a b\n1 0\n", GF(3))
        self.assertIn("cannot parse matrix line 1", str(cm.exception))


class TestFieldEncoding(unittest.TestCase):
    def test_gf9_uses_conway_polynomial(self):
        # x^2 + 2x + 2 over GF(3): x^2 = x + 1, i.e. mul(3, 3) == 4.
        F = GF(9)
        self.assertEqual(F.mul(3, 3), 4)
        # x is primitive under the Conway polynomial: order 8.
        a, order = 3, 1
        while a != 1:
            a = F.mul(a, 3)
            order += 1
        self.assertEqual(order, 8)

    def test_bool_is_not_a_field_element(self):
        with self.assertRaises(ValueError):
            GF(3).add(True, 1)


class TestCliClosesFile(unittest.TestCase):
    def test_no_resource_warning(self):
        import io
        import warnings
        from contextlib import redirect_stdout
        with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
            f.write("1 0 2\n0 1 1\n")
            path = f.name
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("error", ResourceWarning)
                with redirect_stdout(io.StringIO()):
                    rc = main(["--q", "3", path])
            self.assertEqual(rc, 0)
        finally:
            os.unlink(path)


if __name__ == "__main__":
    unittest.main()
