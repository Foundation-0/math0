<!-- SPDX-License-Identifier: MIT -->
# Verification Receipt: StrassenSpectrumDSI

Exact-rational Lean 4 formalization (core `Init` only) of soundness results around Strassen
preordered semirings, a chi^2 data-processing inequality with exact drop, a rational
polymatroid fibring identity, three classes of classical doubly-stochastic channels, a finite
Ville bound on betting trees, and periodic linear recurrences. Licensing and literature are in
`LICENSE` and `ATTRIBUTION.md`.

## 1. Results of this run

| Check | Result |
| :--- | :--- |
| Toolchain | `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []` |
| `lake build` | exit 0, 0 warnings, 0 errors |
| `lake env lean VerifyAxioms.lean` | exit 0; 292 / 292 declarations within `[propext, Quot.sound]` |
| Axiom histogram (292 declarations) | 85 `[]`, 69 `[propext]`, 1 `[Quot.sound]`, 137 `[propext, Quot.sound]` |
| `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, custom axioms | 0 |
| `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_strassen_spectrum_dsi.py` (live Lean) | `"status": "PASS"` in all three modes, identical output |
| Same three modes on `test_strassen_spectrum_dsi_r5.py` | `OK: 22 test groups passed` in all three; no `__pycache__` left |
| Mutation testing of the verifier against the test suite (all mutants, 4 workers) | 175 / 175 killed (100%), null mutant passes |
| Independent bundle audit (hygiene, safety, Lean scan, project import allowed) | PASS, 0 findings |

`VerifyAxioms.lean` prints every non-private `theorem` (197), `def` / `abbrev` and named
`instance` (95). `#print axioms` reports the transitive closure of axioms over every constant
a declaration uses, so the 11 `private` declarations, `where`-auxiliary lemmas, structure
projections and `deriving` instances are covered through the public declarations that use them.

Every case split in the Lean sources is an `if h : p then ... else ...` on a `Decidable`
proposition; `by_cases`, `by_contra`, `Int.le_total` and any `Classical.` reference are rejected
by the static audit, and the live audit confirms 0 `Classical.choice`.

## 2. Scope of each part

### Part A (`StrassenSpectrumDSI/StrassenSpectrum.lean`, 34 theorems)
- **Soundness only.** `catalytic_obstruction_sound`, `additive_multiplicative_catalyst_sound`,
  `strassen_catalyst_comparison_sound` (Finite-Catalyst Comparison Soundness),
  `finite_power_amortization_sound` and `asymptotic_amortization_sound` prove that an explicit
  certificate implies spectral domination. The converse (Strassen's Positivstellensatz) is not
  proved.
- `PreorderedCommSemiring` omits Strassen's order embedding of `ℕ` and his boundedness
  condition. `RatSpectralPoint` ranges over ℚ≥0-valued monotone homomorphisms, so "every
  spectral point" means every rational spectral point.
- `strassen_catalyst_comparison_sound` needs the bound `a' + w ≤ q·(c·Y)`; R5-2 shows that
  bounding `w` alone is not enough in a non-cancellative semiring.
- **Strassen's identity is connected to the bound.** `MatMul22RankCert r` is a rank-`r`
  bilinear decomposition of 2×2 matrix multiplication over ℤ. `strassenCert : MatMul22RankCert 7`
  is built from Strassen's coefficient tables; its correctness (`strassen_cert_correct`) is
  proved through `strassen_mm222_exact_identity`, without which the proof does not go through.
  `rank_cert_spectral_bound` lifts `t ≤ r·1` to `φ(t) ≤ r` and `φ(t^k) ≤ r^k`, and
  `strassen_mm222_spectral_bound` instantiates it with `strassenCert`. The step "a rank-`r`
  decomposition gives `t ≤ r·1`" is a hypothesis (`hrank`) about the semiring model: Strassen's
  tensor-restriction argument is not formalized.
- `mm222_profile_sandwich` is a consistency check in the toy profile semiring `ℕ^4`:
  `profileOfCert strassenCert = (4, 4, 4, 7)`; the flattening value 4 is a modelling input, not
  a derived lower bound.
- Witnesses: `z2_strict_catalytic_separation`, `z2_comparison_certificate_witness`, and
  `z2_asymptotic_amortization_witness` (`X = (0,1) ≰ (1,0) = Y` but `X^n ≤ Y^n·(1,1)` for all
  `n ≥ 1`, which exercises `asymptotic_amortization_sound`).

### Part B (`StrassenSpectrumDSI/Chi2DPIPolymatroid.lean`, 22 theorems)
- `chi2_dpi`: `D(Kp‖Kq) ≤ D(p‖q)` for column-stochastic `K`, any `p`, and `q > 0`; output rows
  with `(Kq)_i = 0` are allowed in `chi2_dpi` only.
- `chi2_dpi_exact_drop` requires `Kq > 0` coordinatewise.
- `polymatroid_fibring_identity` and `polymatroid_fibring_drop_le` (rational analogue of the
  Gowers–Green–Manners–Tao fibring identity). `concrete_fibring_strict_drop_witness` states the
  four determinacy equalities explicitly and the strict drop `I_h = 1`, all by `decide`.

### Part C (`StrassenSpectrumDSI/ThreeRegimeChannels.lean`, 21 theorems)
- Classical finite-state doubly-stochastic Markov channels only. No quantum state, environment
  fragment or catalyst is modelled; the three classes are analogous in algebraic structure to
  decoherence (depolarizing channel: `(1-γ)²` chi^2 contraction, unique fixed point),
  broadcast-type structures (idempotent block averaging with orthogonal block supports), and
  reversible mixing (permutation channels: chi^2 isometry). Nothing here is a statement about
  Quantum Darwinism or quantum Spectrum Broadcast Structure.
- `block_swap_marginal_invariance`: the block-swapping permutation `0↔2, 1↔3` preserves chi^2
  and leaves the marginal `(p_0 + p_2, p_1 + p_3)` unchanged.
- `three_class_channel_separation` separates the three channels on `Fin 4` by exact invariants.

### Part D (`StrassenSpectrumDSI/RatBetTreeDSI.lean`, 12 theorems)
- `rat_bet_tree_finite_hitting_bound`: `hitProb t T ≤ z / T` for finite rational
  supermartingale trees and `T > 0`; the `T = 20` witness is tight.
- `eprocess_step_expect_le` needs only `w ≥ 0`, `λ ≥ 0`, `∑ p_i = 1` and `∑ p_i s_i ≤ 0`;
  nonnegativity of the bet factor (`λ ∈ [0,1]`, `s ≥ -1`) is the separate `eStepFactor_nonneg`.
- Periods: `p ∈ {3, 4, 6}` are second-order Chebyshev recurrences. `period2_chebyshev_periodic`
  uses the first-order recurrence `x_{k+1} + x_k = 0` (root `-1`); the second-order `p = 2`
  recurrence `x_{k+2} + 2x_{k+1} + x_k = 0` has the repeated root `-1` and non-periodic
  solutions `(a + bk)(-1)^k`, and is not covered (the verifier checks that it is not periodic).
- `period3_chebyshev_periodic_and_hankel`: the period divides 3 (constant zero sequences are
  included) and the order-3 Hankel determinant vanishes.

## 3. Exact-arithmetic verifier

`verify_strassen_spectrum_dsi.py` uses only `int` and `Fraction` and type-checks all inputs.
`chi2_div` refuses any reference with `q_j ≤ 0`; output-side zero-mass rows are handled
explicitly (`(Kq)_i = 0` forces `(Kp)_i = 0`, otherwise it refuses). The Lean convention
`inv 0 = 0` is never relied on under the stated hypotheses. Every check is a gated
`require(ok_*(...))`.

Lean audit in the verifier: nested comment, string and char-literal stripping; word-boundary
bans on `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`,
`partial`, `macro`, `elab`, `Classical.`, `ofReduceBool`, `trustCompiler`, `by_cases`, `by_contra`,
`Int.le_total`, `import Mathlib`, `import Lean`; declaration parsing that handles `private`,
`protected` and `@[...]`; set equality between non-private declarations and `VerifyAxioms.lean`;
a SHA-256 check of every shipped file against the table below; and, in live mode, `lake build`
(0 warnings) before `lake env lean VerifyAxioms.lean`. With `--static-only` the status is
`STATIC_ONLY_UNVERIFIED` (exit code 2), never `PASS`.

R5 must-fail controls (9 / 9 refused with their exact codes; each first checks that its setup
is a genuine violation):

1. `R5_STRASSEN_ZERO_CATALYST`: in `ℕ × ℕ` with `φ` = first coordinate, `X = (2,0)`, `Y = (1,0)`,
   `C = (0,1)` give `X·C = Y·C` and `φ(X) = 2 > 1 = φ(Y)` with `φ(C) = 0`.
2. `R5_STRASSEN_UNBOUNDED_A_PRIME`: in `ℕ_{≤100}`, the certificate equality and `w ≤ q·(c·Y)` hold
   but `C·X = 20 > 2 = C·Y`; only `a' + w ≤ q·(c·Y)` fails.
3. `R5_STRASSEN_FINITE_HORIZON_ONLY`: `3^n ≤ 2^n·4` holds for `n ≤ 3` and fails at the explicit
   horizon `n* = 11`.
4. `R5_CHI2_NON_STOCHASTIC_COLSUM`: `K = 2I` inflates chi^2.
5. `R5_CHI2_NEGATIVE_ENTRY_UNIT_COLSUM`: `[[3/2, -1/2], [-1/2, 3/2]]` (unit column sums) inflates
   chi^2 fourfold.
6. `R5_POLYMATROID_NON_SUBMODULAR`: `h(A) = |A|^2` gives `I_h = -2`.
7. `R5_CHANNEL_NO_STRICT_CONTRACTION`: `γ = 0` gives a doubly-stochastic identity channel that
   fixes `u` but leaves chi^2 unchanged and also fixes `e_0 ≠ u`.
8. `R5_BETTREE_SUBMARTINGALE_VIOLATION`: drift `E[W_1] = 2` gives `hitProb = 2/20 > 1/20`.
9. `R5_DSI_NONPERIODIC_SURROGATE`: `(1, 0, 0, 1, 2, -1, 3)` breaks the period-3 recurrence and has
   a nonzero Hankel determinant.

`test_strassen_spectrum_dsi_r5.py` tests each refusal guard directly (including boundary
values), inverts every gated call site in every gated function (pinned in `GATE_MANIFEST`,
with a structural check that every `require` is gated), and runs hygiene, receipt-binding and
axiom-parser tests on temporary fixture bundles, plus the live pipeline with a fake runner.

## 4. SHA-256 manifest (all shipped files except this receipt)

| File | SHA-256 |
| :--- | :--- |
| `ATTRIBUTION.md` | `f6f0d8432658bf648977b5bf1f3bddaf69b3416b3bf8083dc8d43e8228dc058b` |
| `LICENSE` | `4265d9c3c3ed95288949bf9a5d05f3ef6f73d38d236f6c83c1365908d0811451` |
| `StrassenSpectrumDSI.lean` | `0624398e15986d127597c9a8738539c715f750c1fbb63970ff0d94950cd9b6e4` |
| `StrassenSpectrumDSI/Chi2DPIPolymatroid.lean` | `2159f4d44e9effff097e71da9508796f5ddf5aa4d2a6d64d7eb86f133e7824c6` |
| `StrassenSpectrumDSI/RatBetTreeDSI.lean` | `591c5decb4480a577647c29ec595a42e72cb4de4eb5888ea9c34a251304c303c` |
| `StrassenSpectrumDSI/RatQ.lean` | `a1b10dc84dbadefca8bec1566aa8ba236cdd9f13fdf9120ca969458ebfb0d64d` |
| `StrassenSpectrumDSI/StrassenSpectrum.lean` | `3ce361ca3543fe0e210211bd563979758482d2a359a0f1767f4e69fbdac9553b` |
| `StrassenSpectrumDSI/ThreeRegimeChannels.lean` | `4ccfd17eb21b1e359afbd470fac15a7265cd604cfa7499d3c2ef8060d7c284a3` |
| `VerifyAxioms.lean` | `18b8c43702bc8cbb3b146ca131f77e10c5fa8900a18b99d28c2311dba0a7b3ae` |
| `lake-manifest.json` | `16578872dc52123b5b3511e032ea08a4ff90b2e527eaaf5b23810b0304728d8b` |
| `lakefile.toml` | `3494decd3e376afce299446ae11c2c15dccf2159e301a92a075e1723f9340287` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `test_strassen_spectrum_dsi_r5.py` | `f8d9c80f91aa23caeff53e9b2b5632c082899a06741b8e3066510ac6b62069da` |
| `verify_strassen_spectrum_dsi.py` | `e764002b70ed26c9787683ade0542f780e931669cdbc9bf99f0d5d08b6331a39` |
