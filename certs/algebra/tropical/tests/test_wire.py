"""Boundary checks for exact scalar fields, framing and instance fidelity."""

from fractions import Fraction as Q
from unittest import TestCase

from tropical import prove, verify
from tropical.io import LIMIT, MAX_FIELD, Reader, rational
from tropical.opt import assignment
from tropical.geometry import relu


class WireTests(TestCase):
    def test_numeric_types(self):
        for value in (True, False, "1", None, object()):
            with self.assertRaises(ValueError):
                rational(value)
            with self.assertRaises(ValueError):
                assignment([[value]])
            with self.assertRaises(ValueError):
                relu([(1, 0, value, 1)])

    def test_scalar(self):
        for x in (0, MAX_FIELD, -MAX_FIELD, Q(1, MAX_FIELD), Q(-2, 3)):
            self.assertEqual(Reader(f"{x}\n").q(), x)
        for s in ("00", "-0", "+1", "1/1", "4/2", "3/-2", "2/03", "0/2",
                  "-03", "1e1", "1.0", "1/0", "--1", str(MAX_FIELD + 1)):
            with self.assertRaises(ValueError):
                Reader(s + "\n").q()

    def test_frame(self):
        line = prove("ASSIGN 1 0\n")
        verify(line)
        for s in (None, b"", "", " ", "\n", line.rstrip(), " " + line,
                  line + line, line + "\n", line.replace(" ", "  "),
                  line.replace(" ", "\t"), line.replace("0", "０"),
                  "x" * LIMIT + "\n", "x " * 65536 + "x\n"):
            with self.assertRaises(ValueError):
                verify(s)

    def test_producer(self):
        for instance in ("ASSIGN 2 1 2 3", "ASSIGN 1 2 surplus",
                         "GRAPH min 3 2 1 2 0 0 2 0", "GRAPH max 1 2 0 0 1 0 0 2",
                         "GRAPH MAX 1 0", "NEWTON 2 3 0 0 1 1 1 1 2 2 1",
                         "RELU 1 0 1 0 1/1", "relu 1 0 1 0 1"):
            with self.assertRaises(ValueError):
                prove(instance + "\n")
