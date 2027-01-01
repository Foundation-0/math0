# Unit-Distance E8 Graphs, H54 Bunkbed Bell-5 Transfer, Lonely Runner, and Power-Fold Diophantine Study

This study packages 78 standalone Lean 4.37.1 theorems (using only the core `Init` library, with no Mathlib, no `Std`, no `sorry`, no `native_decide`, and no option overrides) together with an independent zero-float Python verifier across three connected algebraic and combinatorial problems.

## Contents

- `Space8E8H54Bell5SftCore.lean`: pure-`Init` Lean 4.37.1 formalization covering all 78 public theorems.

- `check_axioms.lean`: prints the axiom dependency of every public theorem.

- `verify_space8_e8_h54_bell5_sft.py`: standalone Python verifier using only the standard library (`int` and `fractions.Fraction`), zero floats, zero bare `assert` statements, and seven mutation traps.

- `SHA256SUMS.txt`: SHA-256 manifest for the study files.

## What Is Proven

| Section | Certified Results |
| --- | --- |
| Section 0: Core helpers (`14` theorems) | Proves two-level block quantifier soundness and completeness (`allRange_sound`, `allRange_complete`), pure-`Init` strong induction (`nat_strong_ind`), universal color-class double counting (`sumRange_partition_by_color`), the fractional-chromatic Farkas lower bound (`fractional_chromatic_lower_bound`), Euclid's lemma and coprime powers, exact binomial expansions modulo `d^2` and `n`, and irrationality of `sqrt 5` (`five_not_square_nat`). |
| Pillar 1A: `space8` and the `E_8` lattice (`13` theorems) | Proves the universal Walsh-Hadamard isometry `||W_8 x||^2 = 8 ||x||^2` over `Z^8`. Certifies all 26 vertices in `(1/2) Z^8` and all 226 exact unit edges (`25` origin edges and `201` sphere edges), proves all `25/25` non-origin scaled vectors `2 v_i` have norm squared `4` (`22` weight-4 plus `3` axis) and map under `W_8 / 2` into `D_8^+`, and verifies that all 300 pairwise inner products lie strictly in `{0: 99, 2: 201}`. Proves both `0` and `11` are universal apexes, certifies `omega >= 9` and `alpha = 3`, proves the `37/3` fractional-chromatic Farkas lower bound (`37 <= 3 k` and `13 <= k` for every proper `k`-coloring), and verifies an explicit 13-coloring (`chi = 13`). |
| Pillar 1B: `sphere3D` in `(1/4) Z[sqrt 2]^3` (`7` theorems) | Proves symmetry and non-negativity of the `Z[sqrt 2]` squared-distance form, certifies all 30 vertices, 88 exact unit edges (`29` origin and `59` sphere edges), universal apex `0`, a 4-clique, and an 11-vertex independent set. Proves soundness of a compact 3-coloring refutation tree (`ref3_sound`), applies a 138-node certificate to prove `5 <= k` for every proper `k`-coloring, and verifies an explicit 5-coloring (`chi = 5`). |
| Pillar 1C: `G449` in `Z[zeta_42]` (`7` theorems) | Proves the universal `49x` scaling identity `z42NormSq (7 d) = 49 z42NormSq d` and unit-check equivalence (`2401` on `7 d` iff `49` on `d`). Proves the universal `F_43` cyclotomic evaluation homomorphism across three split conjugate root pairs of `Phi_42(x)`. Certifies that all `449 x 12 = 5,388` coordinates of `G449` are divisible by `7`, uses the `F_43` homomorphism to prove completeness of all 2,198 unit edges across all `100,576` vertex pairs, verifies degree bounds `5 <= deg(v) <= 25` (`sum deg = 4,396`) and `483` triangles, and proves universal geometric `K_4`-freeness. |
| Pillar 2A: `H_54` Bunkbed Bell-5 transfer (`17` theorems) | Certifies all 52 canonical restricted growth strings for `{A, B, C, u, cur}` and matches the `Vec52` transition operators against the canonical union-find definitions. Proves `130` edges (`50` path plus `[20, 30, 30]` hub spokes), universal exact mass conservation `sum(D_50) = (num + q)^130` for all `num, q : Nat`, exact `52 x 52` gluing kernel counts (`691` stay-only, `329` cross-only, `1,684` neutral), and symbolic equivalence of the fast bilinear forms. Discharges inside the Lean kernel (with no VM `#guard`) the exact `p = 1/2` gap `-44048346544912417043202761606423595644343 < 0` and relative scale bound `< (2^130)^2 / (4 * 10^37)`, plus exact rational signs at `49/100` (`POS`), `495/1000` (`POS`), `545/1000` (`NEG`), and `55/100` (`POS`), enclosing the narrow violation window `(0.495, 0.550)`. |
| Pillar 2B: Lonely Runner `k = 7, v_i <= 10` (`4` theorems) | Certifies a 16-element rational time pool (`1 <= p < q <= 14`) covering all `C(10, 7) = 120` strictly increasing 7-tuples in `{1, ..., 10}`, lifting the finite check to a universal quantified theorem over all `1 <= v1 < ... < v7 <= 10`. |
| Pillar 3: Power-fold Diophantine probe law (`16` theorems) | Analyzes `(y + 1)^k - y^k = 2^(k-1)` on `(0, 1]`: proves `y = 1/2` is the unique rational collision at `k = 2`, proves `k = 3` already separates all rationals (reducing to `(2n + d)^2 = 5 d^2`) with real golden-ratio bracket `(61803/100000, 61804/100000)`, proves for `k = 4` that cancelling `d` drops mod-5 solutions from `5` to unique `(0, 0)` and rules out rational solutions by 5-adic descent while `4 y^3 + 6 y^2 + 4 y - 7` changes sign on `(69384/100000, 69385/100000)`. Proves the universal Rational Root Theorem bounds `d | k` and `n | (2^(k-1) - 1)`, rules out all rational collisions in `(0, 1]` universally for every `3 <= k <= 40`, and proves the universal IVT sign change for all `k >= 2`. |

## How to Replay

Run the Python verifier across all three isolated interpreter modes. All three runs exit 0 with empty stderr and byte-identical stdout SHA-256 `b7500e6af80da526035f039e013c1a809e25ccd42728c827cb92b13e47ca93ef`:

```bash
python3 -I -B verify_space8_e8_h54_bell5_sft.py > out_ib.json
python3 -I -O -B verify_space8_e8_h54_bell5_sft.py > out_iob.json
python3 -I -B -W error verify_space8_e8_h54_bell5_sft.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `Space8E8H54Bell5SftCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and verify the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/Space8E8H54Bell5SftCore.olean" Space8E8H54Bell5SftCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh Space8E8H54Bell5SftCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/Space8E8H54Bell5SftCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Scope Limits

For `G449`, the Lean file proves exact coordinate divisibility by 7, `49x` norm-squared reduction, completeness of the 2,198 geometric unit-distance edges, degree bounds, 483 triangles, and geometric `K_4`-freeness; 4-colorability UNSAT of `G449` requires an external SAT/DRAT proof and is outside this study.

For `H_54`, the Lean kernel proves exact `p = 1/2` refutation and the rational endpoints enclosing `(0.495, 0.550)` directly from the 130-edge Bell-5 transfer operator, while the Python verifier independently cross-checks all 10 rational probabilities against the run-length Bell-5 DP.

For the power-fold probe equation, rational separation is proven universally for all `3 <= k <= 40`; a single closed-form proof covering all `k > 40` remains open.
