# Mandelbrot Quotient Law, Finite Hat Guessing, Planar Degree Thresholds, and Rational Interpolation

This study provides a standalone Lean 4.37.1 proof module and an exact integer Python verifier across four discrete mathematics and dynamical systems topics. Every proof uses only Lean core `Init`, with zero Mathlib imports, zero floating-point arithmetic, zero `sorry`, and zero compiler-trusted tactics. It gives reviewers self-contained, kernel-checked certificates.

## Scope and Results

The Lean module `MlcQuotientHatsHn468Gaps156Core.lean` proves 85 public theorems (plus 7 private helper lemmas) across three parts:

| Part | Topic | Public Theorems | Verified Results |
| :--- | :--- | :---: | :--- |
| 1 | Mandelbrot external angles and continued fractions | 29 | Exhaustive `2,047 / 2,047` equivalence `parentOk <-> childStrict` (`n = 2..12`: 379 valid, 1,658 smaller, 10 tie-only); `D = 723 = 3 * 241` refutation of naive `D \| (2^n + 1)`; universal quotient-order tie law; period-2 multiplier separation at `c = -7/8` (`1/2` vs `49/128`); all-depth `-2/5` signed CF impossibility; Period-3 fixed-scale brackets; satellite gaps and `RI29` bound. |
| 2 | Finite hat guessing and Schanuel tower | 26 | Universal circle-tiling unique-guess, `floor(E/L)` and `ceil(E/L)` bounds, residue conservation, and minimax optimality; universal even/odd XOR antipodal-free code theorem and `2^(n - 1)` ceiling (`16`, `64`, `256`); kernel-checked `Q_8 -> Z_2^2` 256-vertex octet surplus `{1/4..2} >= r/64 + 1/8`; cofactor balance (`256` length-4 in Lean, `16,384` length-7 in Python); Schanuel `t_0..t_3` floors `[1, 1, 1, 2]`. |
| 3 | Planar `K_{2,3}`-free thresholds, `gaps156`, halt gates, and Laver tables | 30 | Universal `K_{2,3}`-free tangent identity and sum cap; `hn-468` 89 vertex prices, `j <= 16` cap absorption (`n = 139, r = 139`), sharp `467` vs `468` threshold; `hn-87` `n = 3..86` pincer (`+14137/15000` vs `-324182/5625` and `-178119/625`); `gaps156` Lebesgue constants (`13/4`, `2047/378`, `1373761/161700`), 256 shifted-Legendre identities, net margin `> 1/20000`; TM unique halt gate `(44, 0)`, Laver uniqueness and `A_1..A_5` (`1, 2, 4, 4, 8`), plus synthesis. |

## Files

- `MlcQuotientHatsHn468Gaps156Core.lean`: Pure-`Init` Lean 4.37.1 proof module (85 public theorems, 7 private lemmas).

- `check_axioms.lean`: Axiom printout covering all 85 public theorems in declaration order.

- `verify_mlc_quotient_hats_hn468_gaps156.py`: Standalone Python 3 exact integer and `fractions.Fraction` verifier (zero floats, zero bare `assert` statements, zero true-division operators) with 5 negative mutation checks.

- `lean-toolchain`: Pins `leanprover/lean4:v4.37.1`.

- `SHA256SUMS.txt`: SHA-256 manifest covering all 5 study files except the manifest itself.

## Reproduction and Verification

Compile and replay with Lean 4.37.1:

```bash
mkdir -p /tmp/mlc_build
lean -DwarningAsError=true -M 2048 -j 1 -o /tmp/mlc_build/MlcQuotientHatsHn468Gaps156Core.olean MlcQuotientHatsHn468Gaps156Core.lean
LEAN_PATH=/tmp/mlc_build leanchecker --fresh MlcQuotientHatsHn468Gaps156Core
LEAN_PATH=/tmp/mlc_build lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
```

Run the standalone exact Python verifier across three interpreter modes and check file hashes:

```bash
python3 -I -B verify_mlc_quotient_hats_hn468_gaps156.py
python3 -I -O -B verify_mlc_quotient_hats_hn468_gaps156.py
python3 -I -B -W error verify_mlc_quotient_hats_hn468_gaps156.py
sha256sum -c SHA256SUMS.txt
```

## Verification Summary

| Check | Outcome |
| :--- | :--- |
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0, zero warnings (29.97s user) |
| `leanchecker --fresh MlcQuotientHatsHn468Gaps156Core` | Exit 0 (49.95s user) |
| `check_axioms.lean` (85 of 85 public theorems) | 31 zero-axiom, 2 `[propext]`, 14 `[propext, Classical.choice]`, 38 `[propext, Classical.choice, Quot.sound]`, 0 bad |
| Uncached axiom closure audit | 501 roots audited, 0 policy violations, 0 cache underreports, 0 kernel closure extras |
| Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`) | Exit 0 across all 3 modes, 0 bytes stderr, identical stdout SHA-256 `d58de0bdab49c243e0c5e9810bb7b2bca0b850a00e98a720122fb895d49acbbf`, 5 of 5 negative mutation checks caught |
