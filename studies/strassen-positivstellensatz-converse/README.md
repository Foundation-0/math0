# Finite-Power Catalytic Strassen Positivstellensatz Converse on `TensorProfile`

This study formalises and independently verifies an exact, constructive finite-power catalytic Positivstellensatz converse over the tensor-profile semiring, connecting three pieces that usually sit in separate modules: Strassen's asymptotic spectrum (the space of order-preserving semiring homomorphisms into the nonnegative numbers), constructive rational Farkas duality via certified Fourier–Motzkin elimination (an exact linear-inequality separation procedure that outputs either a feasible point or a nonnegative linear proof of infeasibility), and exact Boolean Kronecker additivity from `SumOrGap` (where rectangle partitions of block-diagonal Boolean matrices scale strictly linearly rather than submultiplicatively).

Every Lean theorem builds in pure Lean `4.36.0` `Init` with zero Mathlib imports, zero `sorry`, zero `Classical.choice`, and zero compiler-trust axioms. All 204 public theorems and both certified matrix-multiplication decompositions pass `VerifyAxioms.lean` with axioms restricted strictly to `[]` or subsets of `[propext, Quot.sound]`, and replay cleanly under `lake env leanchecker --fresh StrassenPositivstellensatz`.

## Scope and Honest Boundary

Strassen's general Positivstellensatz characterises asymptotic preorder across an arbitrary preordered commutative semiring via its full real-valued asymptotic spectrum (an infinite-dimensional compact Hausdorff space constructed via Zorn's lemma or Hahn–Banach separation). That infinite-dimensional real theorem is not proved here.

What is proved constructively here, without `Classical.choice`, is the exact rational finite-profile and finite-move-cone counterpart:

1. **General rational soundness on any `PreorderedCommSemiring`:** catalytic domination (`x^n · c ≤ y^n · c` for a spectrally positive catalyst `c`), single-power domination, and asymptotic amortised domination (`x^n · c ≤ y^n · d`) all imply `φ(x) ≤ φ(y)` for every rational spectral point `φ`, proved via an exact rational Bernoulli and Archimedean argument.
2. **Exact converse on `ℕ[ℤ/2ℤ]` (`Z2Semiring`):** every rational spectral point coincides with the augmentation map `(a, b) ↦ a + b`, and spectral domination `∀ φ, φ(x) ≤ φ(y)` is equivalent to catalytic domination `∀ n, x^n · (1, 1) ≤ y^n · (1, 1)` (as well as one-step catalytic domination `x · (1, 1) ≤ y · (1, 1)`).
3. **Exact converse on `TensorProfile`:** every rational spectral point on `TensorProfile = ℕ^4` (three flattening bounds and one bilinear rank bound, under coordinatewise addition and multiplication) equals one of the four coordinate projections. Spectral domination is equivalent both to direct coordinatewise order `x ≤ y` and to amortised power domination.
4. **Finite-move-cone catalytic Positivstellensatz converse (`TensorProfile` × `FarkasStrong`):** given any finite family of generating moves `u_k ⪯ v_k` (`k < M`) on `TensorProfile`, constructive rational Fourier–Motzkin elimination yields an exact dichotomy: either a nonnegative move-respecting spectral weighting `w ∈ ℚ_{≥ 0}^4` strictly separates `Φ_w(y) < Φ_w(x)` (`SpectralConeSeparator`), or there exist natural scaling and catalytic move multiplicities `D ≥ 1`, `q : Fin M → ℕ` such that
   `D · x + ∑_k q_k · v_k ≤ D · y + ∑_k q_k · u_k` coordinatewise (`CatalyticConeDom`).
   The same exact equivalence extends to finite Kronecker powers `x^n, y^n` (`finite_power_catalytic_positivstellensatz`).

## Concrete Benchmarks and Braids

### 1. Exact `2 × 2` Matrix Multiplication (`mm222`)

`SumOrGapStrassenBraid.lean` kernel-verifies both Strassen's 7-multiplication factorisation (`strassenCert`, `R = 7`) and the standard 8-multiplication factorisation (`naiveCert`, `R = 8`) on all 64 tensor entries `T_{i,j,k}` (`i, j, k ∈ Fin 4`), and proves `MatMul22RankCert.eval_eq_mm222`: every certified decomposition evaluates identically to `2 × 2` matrix multiplication on all integer matrices.

On `mm222Profile = ⟨4, 4, 4, 7⟩` against `mm222NaiveProfile = ⟨4, 4, 4, 8⟩`:

- Every rational spectral point satisfies `φ(mm222Profile) ≤ 7` (`mm222_spectral_le_seven`).
- Every Kronecker power `k ≥ 1` satisfies strict rank separation `7^k < 8^k` (`pow_seven_lt_pow_eight`, `mm222_pow_rank_lt_naive`), instantiated explicitly at `k = 3` (`343 < 512`), `k = 4` (`2401 < 4096`), and `k = 5` (`16807 < 32768`).

### 2. `SumOrGap` Boolean Kronecker Additivity Contrast

To contrast Strassen's submultiplicative power amplification against a strictly additive regime inside the same `TensorProfile` framework, `SumOrGapStrassenBraid.lean` proves pure-`Init` upper and lower bounds for Boolean rectangle partitions under block-diagonal Kronecker products `I_N ⊗ B` (`rank_sum_id_kron_upper`, `rank_sum_id_kron_lower`).

For the `3 × 3` off-diagonal matrix `derange3 = J_3 - I_3` (weight `6`, maximum off-diagonal rectangle area `2`, exact sum-rank `3`):

- `I_N ⊗ derange3` has exact weight `6N` and exact Boolean sum-rank `3N` for every `N : ℕ` (`sumOrGap_kron_id_derange3_exact`).
- Its profile scales strictly linearly as `N · ⟨3, 3, 6, 3⟩`, so every rational spectral point scales linearly (`sumOrGap_kron_id_spectral_linear`).
- Braiding the `mm222` move `⟨4, 4, 4, 7⟩ ⪯ ⟨7, 7, 7, 5⟩` with the `derange3` move `⟨3, 3, 6, 3⟩ ⪯ ⟨5, 5, 4, 4⟩` produces a sharp two-move Pareto boundary on `x = ⟨0, 0, 1, 1⟩`: `y = ⟨19, 19, 0, 0⟩` is catalytically dominated with `D = 1, q = [3, 5]` (requiring both moves strictly, saturating all four coordinates at `⟨46, 46, 42, 36⟩`), whereas dropping `y` by one unit to `⟨18, 18, 0, 0⟩` is strictly separated by `w = (0, 1, 7, 12)` (`18 < 19`, with both moves tight at `116 = 116` and `81 = 81`).

## Five Formal Sharpness Obstructions

Each structural hypothesis in the converse is paired with a formalised counterexample showing exact failure when dropped:

1. **Catalyst necessity (`z2_parity_obstruction`):** on `ℕ[ℤ/2ℤ]`, `x = ⟨0, 2⟩` and `y = ⟨3, 0⟩` satisfy `φ(x) = 2 < 3 = φ(y)` for every spectral point and catalytic domination with `⟨1, 1⟩` at all powers, yet direct order `x^(2k+1) ≤ y^(2k+1)` fails at every odd power `2k + 1`.
2. **Spectral positivity of the catalyst (`zero_catalyst_collapse`):** multiplying by `z = ⟨1, 1, 1, 0⟩` collapses the rank coordinate so `mm222Naive^n · z ≤ mm222^n · z` holds for every `n`, even though `rankBoundPoint(mm222) = 7 < 8 = rankBoundPoint(mm222Naive)`.
3. **Nonnegativity necessity (`signed_hom_breaks_monotonicity_and_powers`):** the signed ring homomorphism `χ(a, b) = a - b` on `ℕ[ℤ/2ℤ]` preserves `0, 1, +, *`, yet takes negative values (`χ(0, 1) = -1`), reverses order on `⟨1, 0⟩ ≤ ⟨1, 2⟩`, and flips inequalities under squaring (`χ(0, 3) = -3 < 2 = χ(2, 0)` while `χ((0, 3)^2) = 9 > 4 = χ((2, 0)^2)`).
4. **Submultiplicativity necessity (`non_submultiplicative_breaks_power_separation`):** `ψ_avg(x) = (x.r1 + x.rankBound) / 2` is nonnegative, monotone, additive, and unital, yet fails submultiplicativity (`121/4 < 65/2`) and ranks `mm222^k < (6·1)^k` for `k = 1, 2, 3` before reversing to `2657/2 > 1296` at `k = 4`.
5. **Rational scaling necessity and boundary separation (`farkas_scaling_necessity_and_boundary_obstruction`):** under the single move `⟨4, 4, 4, 7⟩ ⪯ ⟨7, 7, 7, 5⟩`, `x_frac = ⟨0, 0, 0, 1⟩` and `y_frac = ⟨2, 2, 2, 0⟩` admit no unit-scaling witness (`D = 1` fails for every `q : ℕ`), yet succeed at `D = 2, q = 1` (and via Fourier–Motzkin at `D = 3, q = 2`); meanwhile `x_fail = ⟨0, 0, 0, 2⟩, y_fail = ⟨1, 1, 1, 0⟩` is refuted by the tight boundary weighting `w = (2, 0, 0, 3)` (`Φ_w(u_0) = 29 = Φ_w(v_0)`, `Φ_w(y_fail) = 2 < 6 = Φ_w(x_fail)`).

## Module Layout

| File | Role |
|---|---|
| `StrassenPositivstellensatz/RatQ.lean` | Constructive unreduced rationals `RatQ`, ordered-field arithmetic, Bernoulli/Archimedean power lemmas, finite sums, denominator clearing, `finSnoc` (`123` public theorems). |
| `StrassenPositivstellensatz/FarkasStrong.lean` | Integer-list Farkas soundness, constructive certified rational Fourier–Motzkin elimination, strong conic Farkas dichotomy, denominator-cleared natural-cone Farkas (`21` public theorems). |
| `StrassenPositivstellensatz/StrassenConverse.lean` | `PreorderedCommSemiring`, `RatSpectralPoint`, catalytic/amortised soundness, `Z2Semiring` and `TensorProfile` spectral classifications and converses, finite-power catalytic move-cone Positivstellensatz (`34` public theorems). |
| `StrassenPositivstellensatz/SumOrGapStrassenBraid.lean` | Certified `mm222` rank-7 and rank-8 decompositions, `7^k < 8^k` amplification, pure-`Init` `SumOrGap` Kronecker additivity, and all five formal sharpness obstructions (`26` public theorems). |
| `VerifyAxioms.lean` | Exhaustive `#print axioms` audit over all `204` public theorems plus `strassenCert` and `naiveCert` (`206` declarations total). |
| `src/strassen_pos_cert.c` | Independent ISO C11 exact integer/rational oracle (`0` `float`/`double`/`math.h`/`__int128`, overflow-checked `int64_t` arithmetic). |
| `strassen_pos_verify.py` | Independent Python exact `int`/`Fraction` verifier (`0` bare `assert`, `0` float literals, `0` `/` or `**` AST operators) with 5-way C11 parity checker. |
| `test_strassen_pos.py` | Static AST/C11/Lean hygiene auditor, 5-way parity check, and `24` non-tautological semantic mutation tests (`100%` kill rate under `-I -B`, `-I -O -B`, and `-I -B -W error`). |
| `certificate.json` | Canonical compact JSON certificate verified byte-for-byte across all five execution modes. |
| `verification_receipt.json` | Machine-readable audit summary covering Lean, axiom, `leanchecker`, 5-way parity, and mutant kill results. |
| `SHA256SUMS` | SHA-256 checksums for all tracked source and certificate artefacts in this study. |

## Reproducing Locally

All commands assume Lean `4.36.0`, Python `3.11+`, and a standard C11 compiler (`cc`):

```bash
cd studies/strassen-positivstellensatz-converse

# 1. Build pure-Init Lean 4.36.0 library, audit all 206 axioms, and replay fresh kernel checker
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh StrassenPositivstellensatz

# 2. Verify 5-way exact byte-identical SHA-256 parity (Python 3x -I == C11 -O3 == C11 ASan/UBSan)
PYTHONDONTWRITEBYTECODE=1 python3 -I -B strassen_pos_verify.py --check-c11-parity --verbose

# 3. Run AST/C11/Lean hygiene audit and all 24 semantic mutation tests in all three isolated Python modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_strassen_pos.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_strassen_pos.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_strassen_pos.py

# 4. Verify SHA-256 manifest
sha256sum -c SHA256SUMS
```
