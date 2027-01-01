# Exact A2 contraction, fixed-leaf wrapping sums and finite E4M3 checks

Standalone Lean 4.37.1 (`import Init` only) formalization and exact Python verifier for low-precision polar iteration (`Mockingbird`), wrapping `int64` ceiling-norm arithmetic, and finite 2-slice E4M3 quantization checks.

This study proves the exact `A_2` triple-critical contraction bound `0 <= 1 - f(s) <= (5/2)(1 - s)^3` for all rational inputs in `[0, 1]`, proves that every binary reduction tree with the same ordered leaf list gives the exact same wrapping `int64` sum with sharp flat length `N_max = 2^23`, and proves the sharp `1/1024` bound on the 513 grid points `x/1024` in `[1/2, 1]` (attained at `529/1024`). The Python quantizer checks the particular scaled witness `529/256` with error `1/256`; neither a universal peak-binade bound nor quantizer scale-equivariance is proved here.

## Contents

- `MockingbirdCert.lean`: 352 lines, 31 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `maxHeartbeats` overrides.

  - Section 1 (Exact `A_2` contraction and `CERT8` jets): proves `a2_cleared_factor`, `a2_fixed_point_one`, `a2_fixed_point_zero`, `a2_jet_at_one`, `a2_quad_nonneg`, `a2_quad_le_20`, universal rational contraction (`a2_cubic_contraction_cleared`), `cert8_step8_offsets`, `cert8_step8_jet_at_one`, and exact binary64/fp32 `1.0125` margin gaps (`ortho_margin_binary64_gap`, `ortho_margin_fp32_gap`).

  - Section 2 (Fixed-leaf wrapping `int64` sums): proves `wrap64Add_comm`, `wrap64Add_assoc`, `foldWrap64_append`, `foldWrap64_swap`, `foldWrap64_reverse`, binary-tree invariance for the same ordered leaves (`treeEvalWrap64_eq_foldWrap64`; head swap and reverse separately proved, arbitrary permutations not stated), `termMax40_val` (`1,099,511,496,705`), `int64_nmax_flat_exact` (`2^23`), `int64_nmax_shifted_and_caps`, and `ceilSum_sandwich`.

  - Section 3 (2-slice E4M3 binade bounds and `split_flags` falsifiers): proves `two_slice_e4m3_unit_bound` (`<= 1/1024` across all 513 grid points `x/1024` on `[1/2, 1]`), `two_slice_e4m3_attained_529` (`529/1024`), `two_slice_vs_975e4_and_bf16` (refuting `9.75e-4` by `1/640000` and beating BF16 `1/512`), `two_slice_binade_scaling` and `peak_binade_witness_529_256` (literal scaled arithmetic and comparisons only, not quantizer theorems), and `split_flags_band_exit_falsifiers`.

- `check_axioms.lean`: 33 lines, standalone axiom audit printing axioms for all 31 public theorems without modifying the main Lean file.

- `mockingbird_fp8_int64_cert_engine.py`: 197 lines, Python standard library (`int`, `fractions.Fraction`, `hashlib`) verifier with zero bare `assert` statements checking all three sections independently. Its scaled-witness calculations check individual points in four binades, not exhaustive `[2,4)` quantizer bounds.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o MockingbirdCert.olean MockingbirdCert.lean
LEAN_PATH=. leanchecker --fresh MockingbirdCert
LEAN_PATH=. lean check_axioms.lean
```

All 31 public theorems passed `#print axioms`: 15 depend on no axioms, and 16 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Python engine run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B mockingbird_fp8_int64_cert_engine.py
python3 -I -O -B mockingbird_fp8_int64_cert_engine.py
python3 -I -B -W error mockingbird_fp8_int64_cert_engine.py
```

Output SHA-256 across all three modes: `1208eb9d87ad` (receipt body SHA-256 `527926a9213786aa`, status `MOCKINGBIRD_FP8_INT64_CERT_PASS`).
