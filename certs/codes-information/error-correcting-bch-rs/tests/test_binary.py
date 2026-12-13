"""Regression checks for binary certificates and the public decoders."""

import sys
import unittest
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import binary


class BinaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        records = binary.records()
        cls.certs = {item["id"]: item for item in records}
        if len(records) != len(cls.certs):
            raise ValueError("duplicate binary certificate")

    def test_golay_weight_distribution(self):
        cert = self.certs["golay24"]
        self.assertEqual(cert["words"], 4096)
        self.assertEqual(cert["weights"], [[0, 1], [8, 759], [12, 2576], [16, 759], [24, 1]])
        self.assertEqual((cert["correctable_masks"], cert["detected_quads"]), (2325, 10626))

    def test_golay_dual(self):
        rows = self.certs["golay24"]["rows"]
        for i, row in enumerate(rows):
            self.assertEqual(row, (0xAE3 << i) | (1 << 23))
        for message in range(4096):
            word = binary.golay_encode(message)
            self.assertTrue(all((word & row).bit_count() % 2 == 0 for row in rows))

    def test_golay_syndrome_space(self):
        # The low eleven coefficients directly represent the remainder.
        representatives = [r | (p << 23) for r in range(2048) for p in range(2)]
        self.assertEqual({binary.golay_syndrome(w) for w in representatives}, set(range(4096)))
        distances = Counter()
        for word in representatives:
            decoded = binary.golay_decode(word)
            if decoded is not None:
                self.assertEqual(binary.golay_syndrome(decoded), 0)
                distances[(word ^ decoded).bit_count()] += 1
        self.assertEqual(distances, {0: 1, 1: 24, 2: 276, 3: 2024})

    def test_puncturing_loses_detection(self):
        cert = self.certs["golay23"]
        self.assertEqual(cert["received"], 0x63)
        self.assertEqual(cert["decoded"], 0xAE3)
        for message in (0, 1, 0xFFF, 0x7A3):
            code = binary.golay_encode(message)
            received = code ^ 0x63
            self.assertIsNone(binary.golay_decode(received))
            self.assertEqual(binary.golay_decode(received & 0x7FFFFF, extended=False),
                             (code & 0x7FFFFF) ^ 0xAE3)

    def test_hamming_systematic(self):
        for n, k in ((7, 4), (15, 11)):
            data = [i for i in range(1, n + 1) if i & (i - 1)]
            for m in range(1 << k):
                word = binary.hamming_encode(m, n)
                recovered = sum(((word >> (pos - 1)) & 1) << j for j, pos in enumerate(data))
                self.assertEqual(recovered, m)
            for i in range(n):
                self.assertEqual(binary.hamming_syndrome(1 << i, n), i + 1)

    def test_perfect_decoding(self):
        for n in (7, 15):
            cert = self.certs[f"hamming{n}"]
            counts = Counter(binary.hamming_decode(w, n) for w in range(1 << n))
            self.assertEqual(len(counts), cert["words"])
            self.assertEqual(set(counts.values()), {n + 1})
            self.assertEqual(cert["covered"], 1 << n)

    def test_nonperfect_extension(self):
        cert = self.certs["hamming8"]
        self.assertEqual((cert["space"], cert["covered"]), (256, 144))
        base = [binary.hamming_encode(i, 7) for i in range(16)]
        distance = min(((w ^ cert["uncovered_word"]).bit_count() + w.bit_count() % 2)
                       for w in base)
        self.assertEqual(distance, 2)

    def test_bch_bounds(self):
        for delta, k, generator, excluded in ((5, 7, 0x1D1, 1940), (7, 5, 0x537, 9948)):
            cert = self.certs[f"bch15_{delta}"]
            self.assertEqual((cert["k"], cert["d"], cert["generator"]), (k, delta, generator))
            self.assertEqual(cert["roots"][:delta - 1], list(range(1, delta)))
            self.assertEqual(cert["excluded_supports"], excluded)
            self.assertEqual(generator.bit_count(), delta)

    def test_invalid_inputs(self):
        for bad in (-1, 1 << 24, True, None, "0"):
            with self.assertRaises(ValueError):
                binary.golay_decode(bad)
            with self.assertRaises(ValueError):
                binary.hamming_decode(bad, 15)
        with self.assertRaises(ValueError):
            binary.golay_decode(1 << 23, extended=False)
        with self.assertRaises(ValueError):
            binary.golay_encode(4096)
        with self.assertRaises(ValueError):
            binary.golay_encode(0, extended=1)
        with self.assertRaises(ValueError):
            binary.hamming_encode(16, 7)
        with self.assertRaises(ValueError):
            binary.hamming_decode(0, 8)


if __name__ == "__main__":
    unittest.main()
