"""Run each adversarial byte string through both standalone verifiers."""

import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import certify

DATA = certify.DEFAULT.read_bytes()
LINES = DATA.splitlines(keepends=True)
NATIVE = "verify_san" if os.environ.get("SANITIZED_VERIFIER") == "1" else "verify"


def corruptions():
    # Perturb the concluding claim of each proof. Probe both signed integer
    # limits in every field, including denominators, exponents and matrix entries.
    for line in LINES:
        row = certify.decode(line)
        for delta in (-1, 1):
            yield certify.encode((*row[:-1], row[-1] + delta))
        for i in range(1, len(row)):
            for extreme in (-(1 << 63), (1 << 63) - 1):
                yield certify.encode((*row[:i], extreme, *row[i+1:]))
    # Plausible forgeries, including returns that pass a closure-only check.
    for row in (
        ("tent", 2, 7, 3, -8), ("tent", 2, 9, 6, 64), ("tent", 1, 2, 3, 8),
        ("doubling", 1, 7, 6, 64), ("doubling", 1, 5, 8, 256),
        ("doubling", 2, 14, 3, 8), ("cat", 8, 12, 24), ("cat", 50, 300, 300),
        ("collision", 2, 0, 0, 1, 5, 3, 0), ("split", 3, -1, 5, 2, -1, -1, 2),
        ("area", 2, 0, 0, 1, 1, -1, -1, 2), ("chebyshev", 2, 1, 8, -8),
        ("threshold", 3, 3449490, 3449491, 1000000),
        ("baker", 8, 128, 63, 65), ("logistic", 7, 2, 2, 6, 3, 7, -5, 4),
        ("collapse", 1, 7, 2573485501354569, 2**54, 53, 10002),
        ("reorder", 64, 1, 7, 3, 40, 4602251553553563295, 4592675718748662326),
    ):
        yield certify.encode(row)
    yield from (
        b"", b"\n", b"cat 2 3 3", b"cat 2 3 3\r\n", b"cat  2 3 3\n",
        b" cat 2 3 3\n", b"cat 2 3 3 \n", b"cat\t2 3 3\n",
        b"cat 2 3 3\x00\n", b"cat 2 3 3\xff\n", b"cat 2 3 3\ncat 2 3 3\n",
        b"cat 2 3 3 0\n", b"cat 2 3\n", b"CAT 2 3 3\n", b"unknown 1\n",
        b"cat 02 3 3\n", b"cat +2 3 3\n", b"doubling -0 1 1 2\n",
        b"cat 2 3 9223372036854775808\n", b"cat 2 -9223372036854775809 3\n",
        b"cat 2 3 " + b"1"*600 + b"\n", b"chebyshev" + b" 1"*19 + b"\n",
    )


def native(data, single):
    command = [str(ROOT / "build" / NATIVE)]
    if single:
        command.append("--row")
    return subprocess.run(command + ["-"], input=data, capture_output=True, timeout=5,
                          check=False)


class CorruptionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["make", "-s", f"build/{NATIVE}"], cwd=ROOT, check=True)

    def check_both(self, data, valid, single=True):
        result = native(data, single)
        if valid:
            count = certify.verify(data, single=single)
            self.assertEqual(result.returncode, 0, result.stderr)
            expected = b"verified 1 record\n" if single else f"verified {count} records\n".encode()
            self.assertEqual(result.stdout, expected)
        else:
            with self.assertRaises(ValueError):
                certify.verify(data, single=single)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertTrue(result.stderr.startswith(b"rejected at record "), result.stderr)

    def test_valid_controls(self):
        self.assertEqual(certify.generate(), DATA)
        self.check_both(DATA, True, False)
        for line in LINES:
            self.check_both(line, True)
        for line in (b"tent 6 7 3 8\n", b"doubling 4 7 3 8\n",
                     b"logistic 79 21 2 30 70 79 -1159 441\n"):
            self.check_both(line, True)

    def test_corrupt_records(self):
        # Distinct grids can share both periods and thus the same forged row.
        cases = list(dict.fromkeys(corruptions()))
        self.assertEqual(len(cases), 1575)
        for case in cases:
            with self.subTest(record=case):
                self.check_both(case, False)
        print(f"tested {len(cases)} distinct corruptions against both verifiers")

    def test_corpus_coverage(self):
        for invalid in (
            DATA[:-1], DATA + LINES[0], DATA[len(LINES[0]):],
            LINES[1] + LINES[0] + b"".join(LINES[2:]),
            LINES[1] + b"".join(LINES[1:]),
            DATA.replace(b"tent 2 7 3 8", b"tent 6 7 3 8"),
            DATA.replace(b"cat 2 3 3", b"cat 2 6 6"),
        ):
            self.check_both(invalid, False, False)


if __name__ == "__main__":
    unittest.main()
