# Obtuse Spherical SDP Phase Transition, Uniqueness, and Forced-Clique m-Point Cutoff (Track F0-A)

This package proves the exact phase diagram for semidefinite programming relaxations of obtuse spherical codes (`N = d + k` unit vectors in `R^d`, `1 <= k <= d`, off-diagonal inner products in `[-1, 0]`). It closes the Delsarte pair-LP open question in `Foundation-0/math0` PR #353 section 7.

It also characterizes the sharp all-degree 3-point Cohn-Woo SDP phase transition and unique optimal triple measure (under repeated-point collision identities `T(1, 1, 1) = 1` and planar `det G = 0` rank support), and proves the exact forced-clique obstruction cutoff `m_cut = floor(d/k) + 2` for every non-divisible pair.

Core algebraic proofs on finite rational tables, cleared tail polynomials, conditional rigidity structures, and clique-cutoff recurrences are machine-checked in pure-`Init` Lean `v4.36.0` (`193` authored theorems, `196` named entries in `VerifyAxioms.lean`, `1,153` total environment constants audited recursively in `CheckSignatures.lean`, `1,146` fresh-replay-eligible constants), paired with an exact-rational Python oracle and `Foundation-0/counterfactual-harness` 4-gate grader.

## 1. Summary of Main Results

| Result | Statement | Lean `v4.36.0` Entry Points | Exact Oracle Check |
|---|---|---|---|
| **Theorem 1 (Pair LP)** | `F_2(d, k) = W = (d + k)^2 / d` for all `d >= 2, 1 <= k <= d` via `(1 - theta) nu_simplex + theta nu_cross`. Exact block-partition integrality gap `Delta_LP = rho(k - rho) / (d q(q + 1)) > 0` iff `k` does not divide `d`, optimal and attained over all positive block partitions. | `mixPair_obtuse`, `mixPair_mass`, `mixPair_attains_welch`, `mixPair_inherits`, `mixPair_three_two`, `deltaLP_formula`, `deltaLP_pos_iff_not_dvd`, `balanced_is_optimal`, `balanced_is_attained` | `819` pairs (`d = 2..40`), `662` strict non-divisible gaps, exact `(3, 2)` Theorem 6 match |
| **Theorem 2 (3-Point SDP Phase & Uniqueness)** | Under the repeated-point collision identities (`T(1, 1, 1) = 1`, slice consistency) and Gram-rank support (`det G >= 0` for `d >= 3`, `det G = 0` for `d = 2`), `F_3(d, k) = W` iff `2k <= d` or `k = d`, with unique optimal triple measure `T*`. For `d/2 < k < d`, Welch rigidity forces positive mass on `(-h, -h, -h)` with negative Gram det (`-25/27` at `(3, 2)`) and negative rooted degree-3 diagonal `M_3(1, 1) < 0` without assuming Gram support. | `rooted_forms_nonneg`, `tripleTable_rooted_psd`, `tripleTable_attains_welch`, `case1_nonneg`, `case2_nonneg` (`k^8 C` const `9611280`), `five_two_tail` (`B_6` det `51916/421875`), `four_two_tail` (`B_8`), `WelchThreePoint.table_unique`, `no_three_point_attainment` | `900` feasible `2k <= d` pairs (`699` non-divisible) + `59` cross-polytope `k = d` endpoints + `870` obstructed pairs (`d = 2..60`), `5,670` `B_4` + `462` `B_8` checks, `0` negative tail coeffs, collision & planar necessity witnesses |
| **Theorem 3 (Forced-Clique `m`-Point Cutoff)** | For every non-divisible `(d, k)` (`q = floor(d/k)`), Welch attainment in `CliqueHierarchy` forces falling-factorial clique mass `E(t) = prod_{j=0}^{t-2}(r - j)`. At `m_cut = q + 2`, positive clique mass sits on negative Gram det (`(5, 2)`: `F_3 = W = 49/5` yet at `m = 4`, `E(4) = 15/8`, `det G = -343/625 < 0`). At `m_cut + 1`, forced clique mass turns negative (`E(5) = -15/16`). Below `m_cut`, `E(t) > 0` and `det G >= 0` (full `m >= 4` SDP feasibility below `m_cut` remains open). | `CliqueHierarchy.recurrence`, `CliqueHierarchy.clique_mass`, `elimDet_cliqueGram`, `cliqueGram_ones_form`, `universal_cutoff`, `cutoff_det_is_elimDet`, `hierarchy_cutoff`, `no_obstruction_below_cutoff`, `no_cutoff_of_integer`, `cutoff_three_two`, `cutoff_five_two`, `five_two_three_point_attains`, `cutoff_seven_two` | `662` non-divisible cutoffs + `157` divisible controls (`d = 2..40`), exact Gaussian elimination det matched identically on all `749/819` pairs with matrix size `<= 10` |

Full proofs, the necessity witnesses for repeated-point collision and planar rank constraints, and explicit external input boundaries appear in [THEOREM_AND_PROOFS.md](THEOREM_AND_PROOFS.md).

## 2. Verification Artifacts and Receipts

- **Pure-`Init` Lean `v4.36.0` (`lean/`):** `2,972` LOC across four proof modules (`Gegenbauer.lean` `442` LOC / `44` theorems, `PairLP.lean` `406` / `26`, `FractionalTriple.lean` `1,012` / `62`, `RigidityAndCutoff.lean` `1,112` / `61`), `4` LOC in `SphericalSDPPhase.lean`, `209` LOC in `VerifyAxioms.lean` (`3,185` total proof-package LOC), plus `CheckSignatures.lean` (structural `eqExprExact` verifier checking exact AST structure, binder names modulo macro scopes, binder infos, and `levelParams`, plus full `1,153`-constant kernel axiom audit) and `axioms_receipt.txt`.
  - Zero Mathlib, zero `sorry`, zero `sorryAx`, zero `admit`, zero `native_decide`, zero `Float`, zero `partial`, zero custom axioms.
  - `lake build` enforces `-DwarningAsError=true` in `lakefile.toml` and exits `0` with `0` warnings.
  - `lake env lean -DwarningAsError=true CheckSignatures.lean` verifies `35` headline theorem signatures, `10` prerequisite definitions (`LaplaceEnvelopes`, `welchValue`, `cliqueDet`, etc.), pure-`Init` imports, and recursive kernel axioms on all `1,153` environment constants (`1,146` fresh-replay-eligible + `7` compiler-generated `_unsafe_rec` helpers).
  - `lake env lean -DwarningAsError=true VerifyAxioms.lean` matches pinned `lean/axioms_receipt.txt` byte-for-byte (`196` distinct entries: `193` authored theorems plus `3` structure witnesses `forcedWelch`, `forcedTable`, `forcedHierarchy`, all strictly `[propext, Classical.choice, Quot.sound]`).
  - `lake env leanchecker --fresh` exits `0` on `SphericalSDPPhase` (all `1,146` replay-eligible constants) and `VerifyAxioms`.
- **Exact-Rational Oracle & Vendored `counterfactual-harness` (`verify_f0a_oracle.py`, `vendor/counterfactual_harness/`):**
  - Pure stdlib `int` and `fractions.Fraction`, zero bare `assert` statements, zero float literals or `float` references/aliases, and bit-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
  - All `11` vendored `Foundation-0/counterfactual-harness` files are SHA-256 pinned inside `verify_f0a_oracle.py` (with zero symlinks or shadow files allowed in `vendor/`) and pass `from counterfactual_harness.selftest import run_self_test`.
  - **Graded Counterfactual Verdict (`data/f0a_counterfactual_verdict.json`, `data/f0a_counterfactual_grade.json`):** Verdict verified read-only byte-for-byte and grade verified by exact canonical dictionary equality against the live oracle (`3` slices: `2` class-balanced 50/50 slices plus `1` cutoff slice, `all_gates_passed = true`, `final_score = 1.000000000000`, `score_is_exact = true`, `eps = 1/20`, `smoothed_product = 9261/8000`, `decoy_collapse = 0 <= 1/10`, `equivariance = 0 <= 1/100` across `3` genuine representation-level perturbations, `positive_control = 1 >= 9/10`, `frame_parity == 16`).
  - **Kind-Pinned Planted Fault & Clean-Twin Suite (`--fault-test`):** `24/24` planted mutants caught by `24` distinct `VerificationError.kind` codes and `24/24` clean twins returning non-empty validator receipts.
  - Covered faults: Pair-to-3pt and 3pt-to-4pt witness swaps, `k = 1` phantom row, `r = 2` and `(5, 2)` `B_4` failures, triple decoy, wrong projected dimension, degree-3 obstruction without Gram support, repeated-point collision i.i.d. mixture, planar `d = 2` rank-3 measure, `shell_permutation` sensitivity, shipped-verdict tampering, `FLOAT_FORBIDDEN`, vendor tampering, per-gate counterfactual failures, and doc tampering.

## 3. Reproducibility

Run the full offline verification script from this directory:

```bash
./r4.sh
```

`r4.sh` runs pre-Python symlink, strict `SHA256SUMS` format (`30/30` pinned entries, `--strict`), bidirectional `! -type d` inventory, and static hygiene checks before invoking Python. It then replays `verify_f0a_oracle.py --fault-test` across all three isolated `-I` modes, verifies the vendored CLI grade under `-I -B` with duplicate-key rejection tied to the live oracle `verdict_sha256`, and runs `lake build`, `CheckSignatures.lean`, byte-exact `VerifyAxioms.lean` diff against `lean/axioms_receipt.txt`, and `lake env leanchecker --fresh`.

## 4. Literature Positioning

This package builds on Bachoc and Vallentin (*J. AMS* 2008, `arXiv:math/0608426`) and Cohn and Woo (*J. AMS* 2012, `arXiv:1103.0485`). Full-text checks of both sources show zero overlap with fixed-`N` obtuse Welch gaps, the fractional `r`-simplex triple measure, or the `r = 2` transition.

Two related papers study distinct problems. Bilyk, Ferizovic, Glazyrin, Matzke, and Park (*Proc. AMS* 2024, DOI `10.1090/proc/16868`) optimize intrinsic 3-point potential energies rather than 3-point SDP relaxations of the 2-point frame potential. Young (2026, DOI `10.5281/zenodo.21126359`) studies the acute-angle rectified frame potential for `N = 2d + 1` rather than obtuse codes with `N = d + k <= 2d`.

## 5. Model Provenance for Independent Cross-Family Audit

- **Lean `v4.36.0` proof modules (`lean/SphericalSDPPhase*.lean`, `lean/VerifyAxioms.lean`):** Authored unmodified by Claude Code `claude-opus-5-6` (`--effort high`, `ant-router` `ROUTE_AMBER_FAIL_CLOSED`, `task_sha256: bd6a55db445febda2d6f00150f8f6c29c287d4384f5766c018e56a93e4d47142`). Cross-family target auditor: Codex (`gpt-6.3-astra`).
- **Python oracle, fault suite, `CheckSignatures.lean`, `r4.sh`, and documentation:** Authored by Gemini (`cartographer`). Cross-family target auditors: Claude Code `claude-opus-5-6` and Codex.
