# Forced gCLM and 2D alpha-SQG Hopf Bounds

Pure-`Init` Lean 4.37.1 formalization of exact rational bounds for the forced generalized Constantin-Lax-Majda (gCLM) `H^2` threshold and the 2D `alpha`-SQG Hopf sign obstruction, paired with a deterministic Python verifier.

## Contents

- `ForcedGCLMSQGHopf.lean`: 908 lines, 107 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`. Uses `set_option maxHeartbeats 80000000` for exact rational clearing steps and includes 32 trailing `#print axioms` checks.

  - Proves continued-fraction and half-index bracket identities (`oddCount_eq_half`, `half_index_three_fifths`, `bracket_nests`, `cf_prefix`, `prefix_does_not_separate`, `class0_half_index_bracket`).

  - Proves Blaschke uniqueness, Pringsheim gap, and central-weight slab bounds (`blaschke_unique`, `pringsheim_gap`, `weight_le_centre`, `rectangle_slab`, `barrier_certificate`).

  - Proves the `Pi_2` Hopf sign obstruction and Euler quartic positivity (`hopf_pos`, `pi2_no_real_root`, `pi2_index_two`, `euler_quartic_pos`, `euler_one_step_positive`).

- `verify_gclm_sqg_hopf.py`: 851 lines, standalone Python standard library verifier using exact `Fraction` arithmetic, with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 and `leanchecker --fresh` (isolated directory, zero errors, zero warnings):

```bash
lean --root=. -o ForcedGCLMSQGHopf.olean ForcedGCLMSQGHopf.lean
LEAN_PATH=. leanchecker --fresh ForcedGCLMSQGHopf
```

All 107 public theorems passed `#print axioms`: 4 depend on no axioms, and 103 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_gclm_sqg_hopf.py
python3 -I -O -B verify_gclm_sqg_hopf.py
python3 -I -B -W error verify_gclm_sqg_hopf.py
```

Output SHA-256 across all three modes: `fea8e64d6c565f59`.
