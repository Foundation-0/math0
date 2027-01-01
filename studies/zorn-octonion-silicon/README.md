# Zorn Split-Octonion Algebra for Residue-Number Arithmetic

Zero-import Lean 4.37.1 formalization of Zorn's split-octonion vector-matrix algebra over `Int`, paired with a deterministic Python Coxeter `E_8` integral octonion engine.

Zorn's algebra represents an octonion as two scalars and two 3-vectors, turning octonion multiplication into dot products and cross products. The Zorn-coordinate formulas have a hand-count of 32 real modular block products versus 64 in the coordinate-schoolbook count. This is not a verified GEMM schedule, a performance result, or an improvement over structured alternatives. For powers of two the formulas apply to data already in Zorn coordinates; the odd-prime Cayley-Dickson conversion does not extend to modulus 4.

## Contents

- `ZornOctonionSilicon.lean`: 1484 lines, 75 public theorems (154 total with private helpers), zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Proves composition norm multiplicativity (`norm_mul`), conjugation anti-homomorphism (`conj_mul`), quadratic characteristic identity (`quadratic_char`), left/right alternative and flexible laws, all three Moufang identities (`left_moufang`, `right_moufang`, `middle_moufang`), and explicit non-associativity (`zorn_not_associative`).

  - Proves Lagrange two-square solvability modulo every odd prime (`odd_prime_sum_two_squares`), multiplicativity of the Cayley-Dickson to Zorn split map at every odd prime (the historical theorem names contain iso; neither inverse nor bijectivity is formalized) (`twist_div_iso`, `odd_prime_split_iso`), pairwise-coprime CRT matrix multiplication soundness (`crt_matMul_sound`, `crt_matMul_odd_primes`), and arithmetic count identities for the coordinate-schoolbook 32-vs-64 comparison (not a verified block schedule) (`gemm_collapse`, `fused_gemm_count`, `gemm_collapse_rect`).

  - Proves quadratic Artin-Hensel idempotent lifting (`artin_hensel_step`, `artin_hensel_sq`, `artin_hensel_mod256`, `artin_hensel_mod65536`, `artin_hensel_mod_2_32`) and constructive 8-case simplicity of `Zorn(F_2)` (`zorn_f2_simple`, `zorn_unit_of_odd_norm`).

- `check_axioms.lean`: 77 lines, standalone axiom audit printing axioms for all 75 public theorems without polluting the main Lean module.

- `zorn_e8_rns_engine.py`: 2387 lines, standalone Python standard library engine verifying the Coxeter `E_8` octonion to Zorn isomorphism across all 53 odd primes up to 251, `O_{E8}/(2) ~= Zorn(F_2)` (136 Arf-0 norm-zero elements, 74 idempotents), Artin-Hensel-Peirce frames at `256`, `65536`, and `2^32`, and the 8-GEMM `4K` schedule.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o ZornOctonionSilicon.olean ZornOctonionSilicon.lean
LEAN_PATH=. leanchecker --fresh ZornOctonionSilicon
LEAN_PATH=. lean check_axioms.lean
```

All 75 public theorems passed `#print axioms`: 1 depends on no axioms, and 74 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python engine run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B zorn_e8_rns_engine.py
python3 -I -O -B zorn_e8_rns_engine.py
python3 -I -B -W error zorn_e8_rns_engine.py
```

Output SHA-256 across all three modes: `fa438d8e2735` (receipt body SHA-256 `aa5ca4ad7d3f`).
