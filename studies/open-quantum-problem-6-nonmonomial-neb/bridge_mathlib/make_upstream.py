#!/usr/bin/env python3
"""Mechanically turn FormalConjectures/OpenQuantumProblems/6.lean into a plain Mathlib module.

Usage: make_upstream.py UPSTREAM_6.lean OUT.lean
Only repo-specific lines change: the module header, `@[category ...]` tags, and the two final `sorry`
theorems, which are cut (they are restated verbatim and proved in Bridge.lean). `LatinSquare` is
inlined from FormalConjecturesForMathlib.
"""
import re
import sys

s = open(sys.argv[1], encoding="utf-8").read()
s = s.replace("module\n\npublic import FormalConjecturesUtil\n", """import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
""", 1)
s = s.replace("@[expose] public section\n", """/-- Latin squares (from FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean). -/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  row_injective : ∀ i, Function.Injective (mat i)
  col_injective : ∀ j, Function.Injective (mat.transpose j)
""", 1)
s, k = re.subn(r"@\[category [^\]]*\]\n", "", s)
i = s.index("/--\n**Open Quantum Problem 6 (Schlingemann")
cut = s[i:]
if cut.count("sorry") != 2 or "sorry" in s[:i]:
    raise RuntimeError("unexpected upstream layout")
open(sys.argv[2], "w", encoding="utf-8").write(s[:i] + "end OpenQuantumProblem6\n")
print("category tags removed:", k)
