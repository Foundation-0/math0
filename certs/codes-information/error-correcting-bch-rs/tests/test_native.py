"""Compare independently compiled C implementations with the exact Python oracle."""

import ctypes as ct
import hashlib
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from certify import CORPUS, profile
from rs import ReedSolomon

ISA = ("scalar", "AVX2", "AVX512F", "auto")
WIDTHS = (1, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 256, 513)
SHAPES = ((2, 1), (7, 3), (10, 5), (11, 5), (15, 9), (24, 16), (31, 14))


def transpose(blocks):
    """Map one output vector per byte offset back to contiguous shards."""
    return b"".join(bytes(row) for row in zip(*blocks, strict=True))


def oracle(code, width):
    key = f"{code.n}/{code.k}/{width}".encode("ascii")
    data = hashlib.shake_256(key).digest(code.k * width)
    words = [code.encode(data[j::width]) for j in range(width)]
    parity = transpose(w[code.k:] for w in words)
    for j, w in enumerate(words):
        w[(j * 17 + 1) % code.n] ^= 1 + j % 255
    noisy = transpose(words)
    syndromes = transpose(code.syndromes(w) for w in words)
    return data, parity, noisy, syndromes


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not all((ROOT / "build" / f"{name}.so").exists() for name in ("kernels", "verify")):
            subprocess.run(["make", "-s", "libs"], cwd=ROOT, check=True)
        lib = ct.CDLL(str(ROOT / "build" / "kernels.so"))
        lib.rs_create.argtypes = (ct.c_uint, ct.c_uint)
        lib.rs_create.restype = ct.c_void_p
        lib.rs_free.argtypes = (ct.c_void_p,)
        lib.rs_free.restype = None
        lib.rs_available.argtypes = (ct.c_int,)
        lib.rs_available.restype = ct.c_int
        for transform in (lib.rs_encode, lib.rs_syndrome):
            transform.argtypes = (ct.c_void_p, ct.c_int, ct.c_size_t, ct.c_char_p, ct.c_void_p)
            transform.restype = ct.c_int
        cls.lib = lib
        cls.paths = [i for i in range(len(ISA)) if lib.rs_available(i)]
        decoder = ct.CDLL(str(ROOT / "build" / "verify.so")).verify_decode
        decoder.argtypes = (ct.c_uint, ct.c_uint, ct.c_char_p, ct.c_char_p, ct.c_void_p)
        decoder.restype = ct.c_int
        cls.decode = decoder

    def test_dispatch(self):
        self.assertIn(0, self.paths)
        self.assertIn(3, self.paths)
        self.assertEqual(self.lib.rs_available(4), 0)
        self.assertIsNone(self.lib.rs_create(256, 1))
        self.assertIsNone(self.lib.rs_create(11, 11))

    def test_kernels(self):
        layouts = [(n, k, w) for n, k in SHAPES for w in WIDTHS]
        layouts += [(255, 223, 33), (255, 254, 67), (255, 1, 17), (64, 32, 129)]
        checked = 0
        for n, k, width in layouts:
            plan = self.lib.rs_create(n, k)
            self.assertTrue(plan)
            try:
                data, parity, noisy, s = oracle(ReedSolomon(n, k), width)
                self.assertTrue(any(s))
                operations = ((self.lib.rs_encode, data, parity),
                              (self.lib.rs_syndrome, data + parity, bytes(len(s))),
                              (self.lib.rs_syndrome, noisy, s))
                for path in self.paths:
                    for op, source, expected in operations:
                        with self.subTest(n=n, k=k, width=width, path=ISA[path], op=op.__name__):
                            result = ct.create_string_buffer(b"\xa5" * len(expected), len(expected))
                            self.assertEqual(op(plan, path, width, source, result), 0)
                            self.assertEqual(result.raw, expected)
                            checked += len(expected)
            finally:
                self.lib.rs_free(plan)
        print(f"kernel parity: {len(layouts)} layouts, {','.join(ISA[i] for i in self.paths)}, "
              f"{checked} output bytes, 0 differing bits")

    def test_native_decoder(self):
        # Feed the same received words to the independent Hankel solver.
        count = 0
        with CORPUS.open("rb") as stream:
            for line in stream:
                item = json.loads(line)
                if not item["id"].startswith("decode_"):
                    continue
                n, k = item["n"], item["k"]
                y = bytes(item["received"])
                mask = bytes(i in item["erasures"] for i in range(n))
                out = ct.create_string_buffer(n)
                self.assertEqual(self.decode(n, k, y, mask, out), 0, item["id"])
                self.assertEqual(out.raw, bytes(item["word"]), item["id"])
                count += 1
        self.assertEqual(count, 367)

    def test_native_errors(self):
        out = ct.create_string_buffer(b"abcdefgh", 8)
        for n, k, mask in ((8, 4, b"\x01"*8), (8, 4, b"\x02"*8),
                           (8, 0, bytes(8)), (8, 8, bytes(8))):
            self.assertEqual(self.decode(n, k, bytes(8), mask, out), -1)
            self.assertEqual(out.raw, b"abcdefgh")
        # Distance three from zero, no codeword within distance two.
        self.assertEqual(self.decode(8, 4, b"\1\1\1" + bytes(5), bytes(8), out), -1)
        self.assertEqual(out.raw, b"abcdefgh")

    def test_native_miscorrection(self):
        target = bytes(profile(8, 4).g[0])
        received = target[:6] + bytes(2)
        out = ct.create_string_buffer(8)
        self.assertEqual(self.decode(8, 4, received, bytes(8), out), 0)
        self.assertEqual(out.raw, target)


if __name__ == "__main__":
    unittest.main()
