# Size-3 `{S, F}` Basis Classification, Magma and `BCKW` Phase Transitions, Quantum Generator Kernel Cartan Bounds, and Spectral-Distillation Identities

This study provides 151 standalone Lean 4.37.1 theorems (`Init` only) and an exact Python verifier. It covers four tracks: all 16 size-3 combinators in Jay's `{S, F}` calculus, order-2/3 left-identity magma obstructions and `BCKW` contraction, Quantum Generator Kernel Cartan bounds, and rational identities for 3D Kolmogorov truncation, Leray projection, and DOPD.

## Attribution

Pillar 1 and Pillar 2 build on Barry Jay's `{S, F}` factorable combinatory calculus and the Lean 4 library `sigilante/lean-ski` (with `sigilante/paper-ski-in-ski`). That library proves `S F` is the unique size-2 single-combinator basis, gives the size-3 witness `F (F S)`, and separates non-erasing bases with finite magmas and syntactic invariants.

All code here is an independent pure-`Init` formalization extending the size-3 classification, finite-magma bounds, and `BCKW` contraction transition.

Pillar 3 formalizes exact algebraic properties of the Quantum Generator Kernel formulas in [arXiv:2602.00361v2](https://arxiv.org/abs/2602.00361). Pillar 4 formalizes exact rational identities motivated by the 3D PDE autoencoder study in [arXiv:2605.15284v2](https://arxiv.org/abs/2605.15284) and the recurrent-depth distillation study in [arXiv:2612.44397v1](https://arxiv.org/abs/2612.44397).

## What is proved

| Pillar | Key Lean theorems (`SkiBasisQgkLerayDopdCore.lean`) | Independent Python verifier (`verify_ski_basis_qgk_leray_dopd.py`) |
| --- | --- | --- |
| **1. Size-3 `{S, F}` basis classification (57 theorems)** | `size3_SF_complete_classification`, `basis_F_FS_complete`, `basis_F_SF_complete`, `basis_FS_F_complete`, `basis_SS_F_complete`, `basis_SF_S_complete`, `basis_SF_F_complete`, `safeSSF_no_atom`, `not_complete_S_SF`, plus blocking invariants for all 9 other non-bases | Replays all 6 basis reduction certificates (`F (F S)`, `F (S F)`, `F S F`, `S S F`, `S F S`, `S F F`), checks all 10 non-basis invariants, and explores 400 states and 1,561 non-deterministic steps under `SafeSSF` with 0 atom escapes |
| **2. Finite magmas and `BCKW` transition (33 theorems)** | `no_order2_magma_sep_SBI_W`, `no_order3_magma_sep_SBI_W`, `no_order2_magma_sep_SCWTI_B`, `no_order3_magma_sep_SCWTI_B`, `laverA1_LD_and_no_S` through `laverA3_LD_and_no_S`, `bckw_wCount_le1_strongly_normalizing`, `bckw_wCount_le2_steps`, `bckw_wCount_2_universal_church`, `bckw_wCount_3_breaks_conservation` | Exhausts all 733 left-identity magmas of orders 2 and 3 (`0` separators), verifies Laver tables `A_1..A_3` lack `S`, checks `#W = 2` Scott-to-Church execution for `n = 0..6`, and checks `#W = 3 -> 4` growth |
| **3. QGK Cartan split and expressibility bounds (22 theorems)** | `jacobsthal_factorization`, `cartan_split_su`, `cartan_dead_fraction_identity`, `vgg_first_order_nullity_pos`, `vgg_odd_nullity_exact_one_third`, `qgk_exact_Q_rank_eta1` through `qgk_exact_Q_rank_eta3`, `eq35_empty_interval_contradiction`, `thmF5_lower_bound_counterexample`, `thmF5_upper_bound_unbounded`, `classical_quad2eta_dominates_qgk`, `table5_mnist_cifar_exact_savings` | Checks Cartan dimensions and Jacobsthal group counts for `eta = 1..8`, exact rational Gaussian elimination ranks `2, 6, 14` (nullities `1, 9, 49`), Eq. (35) empty-interval ratio, unbounded lower-bound proxy for Theorem F.5, and Table 5 operation savings |
| **4. Kolmogorov, Leray, and DOPD identities (17 theorems)** | `kolmogorov_energy_uv_exact`, `kolmogorov_uv_energy_le_fifth`, `kolmogorov_uv_enstrophy_gt_15_16`, `kolmogorov_enstrophy_amplification_gt_m_sq`, `kolmogorov_K512_exact`, `leray_idempotent`, `leray_trace_eq_two`, `leray_frob_sq_eq_two`, `leray_off_diag_share_le_one_third`, `leray_diagonal_mode_exact_one_third`, `dopd_zero_sum_simplex`, `dopd_vs_sft_suppression_universal`, `dopd_suppression_160x_witness`, `thmA2_vacuous_iff`, `redapt_table9_table10a_exact` | Verifies Kolmogorov UV energy and enstrophy fractions for `m = 2, 3, 4, 8`, checks Leray off-diagonal shares (`1/3`, `1/4`, `0`), verifies the 160x DOPD suppression ratio, checks Theorem A.2 sign regimes, and checks Table 9 pass-1 ratios (`144/31` and `260/27`) |

In addition, the module defines 8 shared integer helpers and 14 cleared-denominator rational (`RatQ`) lemmas used across Pillars 3 and 4 (`8 + 14 + 57 + 33 + 22 + 17 = 151` public theorems).

## Scope and boundaries

In Pillar 1, `SFBasisComplete X` certifies that `X` reduces to both atoms `S` and `F` via application trees built from `X` under non-deterministic `SFStep`, which suffices to generate every `{S, F}` term. Non-completeness for `S (S F)` holds under arbitrary multi-step `SFStep` reduction via the mutual syntactic invariant `(SafeV, SafeP)`.

In Pillar 2, the magma non-existence theorems cover all finite left-identity magmas of order 2 (`4` magmas) and order 3 (`729` magmas). No claim is made about order 4 or larger magmas. In `BCKW`, `bckw_wCount_2_universal_church` proves Scott-to-Church iteration for all natural numbers `n` at `#W = 2`; full encoding of an arbitrary lambda term into `#W = 2` is not formalized inside the Lean file.

In Pillar 3, the Lie-algebra rank theorems use fraction-free Gaussian elimination over integer matrices for `eta = 1, 2, 3`, paired with universal dimension identities for all `eta >= 1`.

The Theorem F.5 unboundedness theorem `thmF5_upper_bound_unbounded` proves divergence of the rational lower bound `eActLB` via the rational Taylor inequality `(1 + 1 + 1/2 + 1/6 + 1/24 + 1/120 + 1/720)^2 < 8` (giving `ln(2) > 2/3`) rather than `Real.log`.

In Pillar 4, the Kolmogorov, Leray, DOPD, and Theorem A.2 theorems prove exact algebraic and rational identities from the stated formulas and published table ratios. No fluid simulation, PDE solver, or neural-network training run is included.

## Files

| File | Purpose |
| --- | --- |
| `SkiBasisQgkLerayDopdCore.lean` | 151 public theorems using Lean 4.37.1 `Init` only (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, zero heartbeat or recursion overrides) |
| `check_axioms.lean` | Prints `#print axioms` for all 151 public theorems (62 zero-axiom, 6 `[propext]`, 16 `[propext, Classical.choice]`, 67 `[propext, Classical.choice, Quot.sound]`) |
| `verify_ski_basis_qgk_leray_dopd.py` | Independent standard-library Python verifier using exact `int` and `fractions.Fraction` (6,000 checks, zero floats, zero bare `assert` statements) |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `SHA256SUMS.txt` | SHA-256 checksums for the study files |

## Reproducing verification

Run the exact Python verifier in three strict isolated modes (all three exit 0 with byte-identical stdout SHA-256 `7e9b924dc755e57e0c4efba2654b85b160efefe58c996f109cab552ae5395842` and report SHA-256 `9c1b379e3e2de6059c3d679a12f96039a8b020814874aa1ebe87ab7fea74382c`):

```bash
python3 -I -B verify_ski_basis_qgk_leray_dopd.py > out1.json
python3 -I -O -B verify_ski_basis_qgk_leray_dopd.py > out2.json
python3 -I -B -W error verify_ski_basis_qgk_leray_dopd.py > out3.json
diff -u out1.json out2.json && diff -u out1.json out3.json
rm -f out1.json out2.json out3.json
```

Compile `SkiBasisQgkLerayDopdCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/SkiBasisQgkLerayDopdCore.olean" SkiBasisQgkLerayDopdCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh SkiBasisQgkLerayDopdCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/SkiBasisQgkLerayDopdCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```
