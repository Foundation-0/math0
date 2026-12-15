# Finite-Profile Catalytic Strassen Positivstellensatz Converse

Strassen's general Positivstellensatz characterises asymptotic preorder across an arbitrary preordered commutative semiring via its compact Hausdorff space of real-valued spectral points, built non-constructively via Zorn's lemma or Hahn–Banach separation. That infinite-dimensional real theorem is not what is proved here.

What this pure Lean `4.36.0` (`Init`-only, zero Mathlib, zero external packages) formalisation proves is the exact rational counterpart for finite-dimensional profiles, finite catalytic move cones, and arbitrary fixed finite Kronecker powers, paired with constructive rational Farkas duality via certified Fourier–Motzkin elimination, kernel-checked `2 × 2` matrix-multiplication decompositions, exact Boolean Kronecker rectangle-partition additivity, a sharp two-move Pareto boundary, and five formal counterexamples establishing the necessity of every structural hypothesis.

## Architecture and Trust Boundary

- **Zero custom-type trust gap at the review surface:** [`Challenge.lean`](Challenge.lean) (`280` lines, `< 20` KiB, zero imports) states all `20` exported theorems in namespace `StrassenConverse` using solely Lean 4 core `Init` types (`Nat`, `Int`, `Rat`, `Fin`, `Bool`).
- **Constructive `RatQ` core + verified `Rat` bridge:** the four internal proof modules (`RatQ`, `FarkasStrong`, `StrassenConverse`, `SumOrGapStrassenBraid`; `260` authored theorems, `1,016` kernel declarations) carry out all rational Fourier–Motzkin elimination, denominator clearing, spectral classifications, tensor rank verification, and obstructions over unreduced rationals `RatQ` using strictly `[propext, Quot.sound]` — zero `Classical.choice`, zero `sorry`, zero `native_decide`, enforced automatically by [`scripts/check.sh`](scripts/check.sh). [`StrassenPositivstellensatz/Bridge.lean`](StrassenPositivstellensatz/Bridge.lean) proves an exact ordered-field isomorphism between `RatQ` and Lean's standard `Init` `Rat` and transports all `20` theorems to [`Solution.lean`](Solution.lean).
- **Exact axiom disclosure:** `StrassenConverse.concrete_semirings_valid` depends on `[propext, Quot.sound]`; the remaining `19` exported theorems depend on `[propext, Classical.choice, Quot.sound]` strictly because Lean 4's core `Init.Data.Rat` operations and order lemmas invoke `Classical.choice` internally.

## What Is Proved (20 Exported Theorems)

1. **Preordered semirings and general rational soundness (`concrete_semirings_valid`, `catalytic_obstruction_sound`, `single_power_catalyst_sound`, `asymptotic_amortization_sound`):**
   - `Z2Semiring` (`ℕ[ℤ/2ℤ]`) and `TensorProfile` (`ℕ^4` under coordinatewise addition, multiplication, and order) satisfy `IsPreorderedCommSemiring`.
   - On any `PreorderedSemiringOps` with a `RatSpectralPoint φ`, catalytic domination `x · z ≤ y · z` (`φ(z) > 0`), single-power catalytic domination `x^n · z ≤ y^n · z` (`n ≥ 1`), and asymptotically amortised domination `∀ n ≥ 1, x^n · z ≤ y^n · w` (`φ(z) > 0`) each imply `φ(x) ≤ φ(y)`, proved via an exact rational Bernoulli–Archimedean argument.
2. **Constructive rational Farkas and cone duality (`farkas_strong_dichotomy`, `farkas_iff_not_dual`, `conic_farkas_duality`, `nat_cone_farkas_duality`):**
   - Certified Fourier–Motzkin elimination over `ℚ` proves that for every `A : Fin m → Fin n → Rat` and `b : Fin m → Rat`, either `A w ≤ b` has a rational solution or a nonnegative dual certificate `y` with `yᵀ A = 0` and `y · b < 0` exists, and never both.
   - Specialising to nonnegative cones and clearing rational denominators produces the exact natural-cone equivalence `NatCatalyticCert u v x y ↔ ¬ NatConeSeparator u v x y` together with constructive disjunction.
3. **Finite-profile spectral classifications and catalytic Positivstellensatz converses (`z2_spectral_classification`, `z2_catalytic_positivstellensatz_converse`, `tensor_spectral_classification`, `tensor_positivstellensatz_converse`, `catalytic_cone_positivstellensatz`, `finite_power_catalytic_positivstellensatz`):**
   - On `Z2Semiring`, the augmentation map `(a, b) ↦ a + b` is the unique rational spectral point, and spectral domination `∀ φ, φ(x) ≤ φ(y)` is equivalent both to one-step catalytic domination `x · (1, 1) ≤ y · (1, 1)` and to all-powers catalytic domination `∀ n, x^n · (1, 1) ≤ y^n · (1, 1)`.
   - On `TensorProfile`, the rational spectral points are precisely the four coordinate projections, and spectral domination is equivalent both to direct coordinatewise order `x ≤ y` and to amortised power domination with a spectrally positive catalyst.
   - For any finite move family `u_k ⪯ v_k` (`k : Fin m`) on `TensorProfile`, universal domination over all nonnegative move-respecting spectral weightings `w : Fin 4 → Rat` is equivalent to `CatalyticConeDom u v x y` — existence of `D > 0` and `q : Fin m → Nat` with `D · x + ∑_k q_k · v_k ≤ D · y + ∑_k q_k · u_k` coordinatewise — with exact mutual exclusivity against `SpectralConeSeparator`. Applying this characterisation to the lifted power family `(u_k)^r ⪯ (v_k)^r` yields `finite_power_catalytic_positivstellensatz` for every fixed finite Kronecker power `r : Nat`.
4. **Concrete benchmarks, Kronecker-additivity contrast, and Pareto boundary (`mm222_rank_certificates_and_powers`, `boolean_kron_id_rank_additive_and_derange3`, `two_move_pareto_boundary`):**
   - Kernel-checked `64`-entry integer tensor certificates `MatMul22RankCert 7` (Strassen 1969) and `MatMul22RankCert 8` (naive) for `2 × 2` matrix multiplication, the universal evaluation theorem `c.eval a b k = mm222Eval a b k`, `φ(mm222Profile) ≤ 7`, and strict power separation `7^k < 8^k` for every `k ≥ 1` (instantiated at `k = 3, 4, 5`: `343 < 512`, `2401 < 4096`, `16807 < 32768`).
   - Exact weight and disjoint Boolean rectangle-partition sum-rank additivity under block-diagonal Kronecker products `I_N ⊗ B`, instantiated at `derange3 = J_3 - I_3` (exact weight `6N`, exact sum-rank `3N`, and strictly linear spectral scaling `φ(⟨3N, 3N, 6N, 3N⟩) = N · φ(⟨3, 3, 6, 3⟩)` for all `N : Nat`).
   - Combining the `mm222` move `⟨4, 4, 4, 7⟩ ⪯ ⟨7, 7, 7, 5⟩` with the `derange3` move `⟨3, 3, 6, 3⟩ ⪯ ⟨5, 5, 4, 4⟩` yields the exact universal Pareto boundary `CatalyticConeDom move2U move2V ⟨0, 0, 1, 1⟩ ⟨a, b, 0, 0⟩ ↔ 19 ≤ a ∧ 19 ≤ b`, witnessed by `D = 1, q = [3, 5]` at `⟨19, 19, 0, 0⟩` and the tight separator `w = (0, 1, 7, 12)` at `⟨18, 18, 0, 0⟩`.
5. **Five formal sharpness obstructions (`z2_parity_and_zero_catalyst_obstructions`, `signed_and_nonsubmult_obstructions`, `farkas_scaling_necessity_and_boundary_obstruction`):**
   - **Catalyst necessity:** on `Z2Semiring`, `⟨0, 2⟩` and `⟨3, 0⟩` satisfy spectral and catalytic domination at all powers, yet direct order fails at every odd power `2k + 1`.
   - **Catalyst positivity necessity:** multiplying by `⟨1, 1, 1, 0⟩` collapses `mm222NaiveProfile^n` below `mm222Profile^n` for all `n`, even though the fourth projection strictly separates `7 < 8`.
   - **Nonnegativity necessity:** the signed ring homomorphism `signedChar (a, b) = a - b` preserves `0, 1, +, *`, yet takes negative values, reverses order on `⟨1, 0⟩ ≤ ⟨1, 2⟩`, and flips inequalities under squaring.
   - **Submultiplicativity necessity:** `avgFunctional x = (x.r1 + x.rankBound) / 2` is nonnegative, unital, additive, and monotone, yet fails submultiplicativity (`121/4 < 65/2`) and reverses its comparison between `mm222Profile^k` and `(6 · 1)^k` at `k = 4`.
   - **Rational scaling necessity and boundary tightness:** under `move1`, `⟨0, 0, 0, 1⟩` vs `⟨2, 2, 2, 0⟩` has no unit-scaling (`D = 1`) certificate for any `q`, succeeds at `D = 2, q = 1`, while `⟨0, 0, 0, 2⟩` vs `⟨1, 1, 1, 0⟩` is refuted by the tight boundary weighting `w = (2, 0, 0, 3)`.

## Explicit Scope Boundaries (What Is Not Proved)

- **No infinite-dimensional real asymptotic spectrum:** Strassen's general theorem over arbitrary preordered commutative semirings and real-valued spectral points lies outside this formalisation.
- **No general matrix-multiplication exponent bounds:** only exact `2 × 2` decompositions (`R = 7` vs `R = 8`) and coordinate-profile Kronecker powers are formalised, not general `n × n` tensor rank lower bounds or estimates on `ω`.
- **No non-block-diagonal Boolean Kronecker collapse:** Boolean sum-rank additivity is proved specifically for block-diagonal products `I_N ⊗ B`.

## Module Layout

| File | Role |
|---|---|
| `Challenge.lean` | Self-contained pure-`Init` specification (`280` lines, `0` imports, `20` target theorems over standard `Nat`/`Int`/`Rat`/`Fin`/`Bool`). |
| `Solution.lean` | Public proof module proving all `20` target theorems with byte-identical signatures. |
| `StrassenPositivstellensatz/Defs.lean` | Shared pure-`Init` definitions (byte-identical to the definition prefix of `Challenge.lean`). |
| `StrassenPositivstellensatz/RatQ.lean` | Constructive unreduced rationals `RatQ`, ordered-field arithmetic, Bernoulli/Archimedean power lemmas, finite sums, denominator clearing (`128` authored theorems; `0` `Classical.choice`). |
| `StrassenPositivstellensatz/FarkasStrong.lean` | Integer-list Farkas soundness, certified rational Fourier–Motzkin elimination, strong conic and natural-cone Farkas duality (`34` authored theorems; `0` `Classical.choice`). |
| `StrassenPositivstellensatz/StrassenConverse.lean` | Semiring soundness, `Z2Semiring` and `TensorProfile` spectral classifications and converses, finite-move-cone and fixed finite-power Positivstellensatz (`43` authored theorems; `0` `Classical.choice`). |
| `StrassenPositivstellensatz/SumOrGapStrassenBraid.lean` | Certified `mm222` rank-7/rank-8 tensors, `7^k < 8^k`, Boolean Kronecker additivity on `I_N ⊗ B`, exact two-move Pareto boundary, and five sharpness obstructions (`55` authored theorems; `0` `Classical.choice`). |
| `StrassenPositivstellensatz/Bridge.lean` | Verified ordered-field isomorphism `RatQ ≃ Rat` transporting all `20` theorems to the pure-`Init` `Challenge`/`Solution` interface (`93` authored theorems). |
| `StrassenPositivstellensatz.lean` | Root library file re-exporting all six submodules. |
| `comparator.json` | Comparator specification auditing all `20` theorems in `Challenge` against `Solution`. |
| `formalization.yaml` | Machine-readable `v0.4` metadata, scope boundaries, classical sources, and theorem alignment. |
| `scripts/check.sh` | Single-command reproducible verification harness (build, source hygiene, exact kernel `Expr`/dependency/axiom audit, `leanchecker --fresh`, 3-mode Python + 24-mutant suite, and ISO C11 `-O3` + ASan/UBSan parity). |
| `strassen_pos_verify.py` / `test_strassen_pos.py` / `src/strassen_pos_cert.c` / `certificate.json` | Independent zero-float exact `Fraction`/`int` Python verifier, `24`-mutant semantic test suite, overflow-checked ISO C11 verifier, and canonical compact JSON certificate. |

## Reproducing Locally

Requires Lean `4.36.0` (pinned by `lean-toolchain`), Python `3.11+`, and a C11 compiler (`cc`):

```bash
cd studies/strassen-positivstellensatz-converse
./scripts/check.sh
```

Options:
- `./scripts/check.sh --quick` skips the from-scratch `lake env leanchecker --fresh Solution` kernel replay.
- `LAKE_SERIAL=1 ./scripts/check.sh` builds Lean modules sequentially in topological order on memory-constrained hosts.

## Licence

Apache-2.0 — see the repository root [`LICENSE`](../../LICENSE).
