"""Kill 120 single-literal mutants of the C stencil coefficient table.

Each of 25 center or axial coefficients is dropped, negated, doubled or
tripled. Each of five denominators is increased by one through four. Compile
the unmodified table and all variants together, changing only table selection
in the production scalar implementation. Every call must succeed. A kill
requires an incorrect rational grid, including after division by the scale.
"""

import ctypes as ct
from fractions import Fraction
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from spectral.stencil import OPERATORS, rollout


def mutants(table):
    fields = ("center", "west", "east", "north", "south", "diagonal", "scale")
    for row in re.finditer(r"\[(\w+)\]\s*=\s*\{([^}]+)\}", table):
        op = row[1].lower()
        literals = list(re.finditer(r"-?\d+", row[2]))
        if op not in OPERATORS or len(literals) != len(fields):
            raise ValueError("unexpected production coefficient table")
        for field, literal in zip(fields, literals):
            if field == "diagonal":
                continue  # Boolean inclusion flag in the production kernel.
            value = int(literal[0])
            alternatives = range(value + 1, value + 5) if field == "scale" else (
                0, -value, 2 * value, 3 * value
            )
            start, end = (row.start(2) + index for index in literal.span())
            for replacement in alternatives:
                altered = table[:start] + str(replacement) + table[end:]
                yield op, field, replacement, altered


def compile_library(directory, source):
    path = Path(directory) / "variants.so"
    compiler = shlex.split(os.environ.get("CC", "cc"))
    subprocess.run([*compiler, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-DSTENCIL_PORTABLE", "-fno-tree-vectorize", "-fPIC", "-shared", "-I", str(ROOT / "csrc"),
                    "-x", "c", "-", "-o", str(path)], input=source, text=True, check=True)
    lib = ct.CDLL(str(path))
    lib.stencil_apply.argtypes = [
        ct.c_size_t, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int,
        ct.POINTER(ct.c_int32), ct.POINTER(ct.c_int64),
    ]
    lib.stencil_apply.restype = ct.c_int
    return lib


class MutationTests(unittest.TestCase):
    def test_scalar_mutants(self):
        source = (ROOT / "csrc" / "stencil.c").read_text(encoding="utf-8")
        declaration = "static const struct coefficients table[] = "
        start = source.index(declaration)
        end = source.index(";", start)
        original = source[start + len(declaration):end]
        cases = list(mutants(original))
        tables = [original] + [table for _, _, _, table in cases]
        self.assertEqual(len(cases), 120)
        self.assertEqual(len(set(tables)), 121)
        injected = ("int variant;\nstatic const struct coefficients variants[][ADVDIFF+1] = {\n"
                    + ",\n".join(tables) + "\n};\n#define table variants[variant]\n")
        program = source[:start] + injected + source[end + 1:]

        rows, cols = 5, 7
        values = [(i + 1) ** 2 for i in range(rows * cols)]
        grid = (ct.c_int32 * len(values))(*values)
        expected = {op: rollout(values, rows, cols, op, "dirichlet", 1, "python")
                    for op in OPERATORS}
        with tempfile.TemporaryDirectory() as directory:
            lib = compile_library(directory, program)
            variant = ct.c_int.in_dll(lib, "variant")

            def evaluate(index, op):
                variant.value = index
                output = (ct.c_int64 * len(values))()
                scale = lib.stencil_apply(rows, cols, OPERATORS.index(op), 0, 1, grid, output)
                self.assertGreater(scale, 0)
                return [Fraction(value, scale) for value in output]

            for op in OPERATORS:
                self.assertEqual(evaluate(0, op), expected[op])
            killed = 0
            for i, (op, field, replacement, _) in enumerate(cases, start=1):
                with self.subTest(op=op, field=field, replacement=replacement):
                    self.assertNotEqual(evaluate(i, op), expected[op])
                    killed += 1
            self.assertEqual(killed, 120)
            print(f"C stencil mutants killed {killed}/{len(cases)}")


if __name__ == "__main__":
    unittest.main()
