"""Boundary, rejection and cross-domain regression tests."""

from fractions import Fraction as Q
from pathlib import Path
import unittest

from symplectic import quantum, spectrum
from symplectic.examples import frame, gaussian, group
from symplectic.matrix import J, diag, eye, matrix, scale
from symplectic.verify import verify


class Contract(unittest.TestCase):
    def test_generated_witness(self):
        for b in (1, -1, 2):
            pt = quantum.partial_transpose(quantum.tmsv(3, b))
            self.assertLess(quantum.witness(pt, quantum.negative_witness(pt)), 0)
        for v in (diag((1, 1)), diag((Q(1, 2),)*4)):
            with self.assertRaises(ValueError):
                quantum.negative_witness(v)
        v = matrix(((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, Q(1, 4), Q(1, 8)),
                    (0, 0, Q(1, 8), 1)))
        self.assertLess(quantum.witness(v, quantum.negative_witness(v)), 0)

    def test_global_and_local_congruences(self):
        # This spectrum alone cannot encode a particular bipartition.
        v = diag((Q(1, 2), Q(3, 2))*2)
        shear = matrix(((Q(-1, 2), 1, Q(1, 2), -1), (3, -1, -1, 2),
                        (1, 2, 1, 0), (2, 0, 0, 1)))
        from symplectic.matrix import mul, transpose
        mixed = mul(transpose(shear), mul(v, shear))
        self.assertEqual(spectrum.characteristic(mixed), spectrum.characteristic(v))
        self.assertTrue(quantum.physical(quantum.partial_transpose(v)))
        self.assertFalse(quantum.physical(quantum.partial_transpose(mixed)))
        local = diag((2, 3, Q(1, 2), Q(1, 3)))
        scaled = mul(local, mul(mixed, local))
        self.assertEqual(spectrum.characteristic(quantum.partial_transpose(scaled)),
                         spectrum.characteristic(quantum.partial_transpose(mixed)))

    def test_sign_and_boundary(self):
        for delta in (Q(0), Q(1, 10**7), Q(1, 10**30)):
            x = Q(1, 2) - delta
            v = scale(x, eye(2))
            self.assertEqual(quantum.physical(v), delta == 0)
            self.assertEqual(spectrum.physical(v), delta == 0)
            # A slack of one part per million would accept even the negative cases.
            self.assertGreaterEqual(x + Q(1, 10**6), Q(1, 2))
        # A singular real covariance cannot pass the Hermitian condition.
        self.assertFalse(quantum.physical(diag((1, 0))))
        self.assertFalse(spectrum.physical(diag((1, 0))))

    def test_canonical_input(self):
        data = frame([group("unit", J(1)), gaussian("thermal", eye(4))])
        self.assertEqual(verify(data), b"OK S unit\nOK Q thermal\n")
        for bad in (None, True, bytearray(data), data.decode(), memoryview(data), data[:-1],
                    data.replace(b"unit", b"thermal"), data.replace(b"SC1 2", b"SC1 02")):
            with self.assertRaises(ValueError):
                verify(bad)
        with self.assertRaises(TypeError):
            matrix(((True,),))

    def test_each_record_without_its_last_field(self):
        lines = (Path(__file__).resolve().parents[1] / "certificates/examples.sc").read_bytes()
        for row in lines.splitlines()[1:]:
            # Framing alone would catch a missing LF. Restore it to exercise
            # the proof length after the last scalar has been removed.
            shorter = b"SC1 1\n" + row.rsplit(b" ", 1)[0] + b"\n"
            with self.assertRaises(ValueError):
                verify(shorter)
