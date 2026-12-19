# Universal Curvature-Rigidity Law and Four Companion Modules

Five Lean 4 modules written against `lsernau/abc-lean` at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` with Lean 4.36.0. The files import `New.*`, `Theorems.*` and `Lib.*` modules from that repository, so they cannot be built from this repository alone. 

**Compiled and replayed:** all five files compile against that commit with exit 0 and no warnings, and every one of the 96 `#print axioms` lines in them reports exactly `[propext, Classical.choice, Quot.sound]`. The recorded output is in [`replay/`](replay/) (one text file per source file, plus `ENVIRONMENT.txt` with the toolchain and commits), and the workflow `abc-curvature-rigidity-ci.yml` replays it on every change to this study. 

This shows that Lean's kernel accepts the files with standard axioms only. The upstream proofs (`Theorems.abc`, `Theorems.abc_many_terms` and the Witt-vanishing development) were built, not re-derived or reviewed here. A grep of the five files finds no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `opaque`.

## The headline: one distance law for full-norm arithmetic filtrations

Take two digit profiles `b, c` under one full-norm envelope on the same random vector `V`, with a uniform variable `Z` determining that vector. For every real `t ≥ 0`:

```
0 ≤ d(ζ_b, ζ_c ∔ t·ℐ(Z))² = ‖b−c‖²_Haar − 2t·[M(b)−M(c)] + t²·H(Z)
```

The right side vanishes exactly when the two cone points coincide. Only the scalar expression uses subtraction; the left side uses the metric, the cone dilation and twice the midpoint. No basis of the filtration cone, choice of digit coordinates, or Gram matrix inverse enters the identity (`universal_curvature_rigidity`).

**Dual absorption form.** For any test point `z` in the cone, the defect `D(x,y,z) = ⟨x, y∔z⟩ − ⟨x,y⟩ − ⟨x,z⟩` is nonnegative, and

```
d(x, y∔z)² + 2·D(x,y,z) = ‖b−c‖²_Haar + ‖z‖² − 2(⟨x,z⟩ − ⟨y,z⟩)
```

At `z = 0` this recovers the plain digit distance; at arbitrary `z`, a zero right side forces both distance and defect to vanish.

**Tightened adelic height rigidity.** For the Lipschitz height `h_Λ` with positive entropy `H(Z) > 0`:

```
|h_Λ(ζ_b) − h_Λ(ζ_c)|² ≤ Λ² · (‖b−c‖²_Haar − (M(b)−M(c))² / H(Z))
```

Zero transverse energy forces equal heights. This improves the ordinary Lipschitz estimate whenever `Λ > 0` and the masses differ (`height_rigidity`, `height_variation`, `height_cut_rigidity`).

**Dirichlet–Bessel energy inequality.** For Haar-orthogonal increments `d_k` with `δ_k = I(d_k,d_k) > 0` and partial sums `b_i`:

```
∑_k M(d_k)²/δ_k = ∑_k (M(b_k)−M(b_{k−1}))²/δ_k ≤ H(Z)
```

with equality exactly when `ζ_{∑(M(d_k)/δ_k)d_k} = ℐ(Z)` (`dirichlet_bessel`, `dirichlet_bessel_eq_iff`). The filtration Gram matrix equals the Brownian covariance `min(t_i,t_j)` (`filtration_gram_eq_brownian`).

**Explicit tripod curved-cone obstruction.** The three unit rays of the tripod cone have Gram matrix with diagonal 1 and off-diagonal −1, so the all-ones test gives `1ᵀG1 = −3 < 0`. Cone Gram matrices need not be positive semidefinite (`tripod_gram_not_psd`). Order alone also fails: doubling a unit-mass window gives `I(b,2b) = 2` while the smaller squared norm is 1 (`nested_profile_counterexample`).

## Scope: unified geometric skeleton vs. branch-specific flesh

| Branch | What the skeleton provides | What remains branch-specific |
|---|---|---|
| Zeta / RH | `zeta_witt_bridge` says a chart from the Zeta upper bound and a Witt digit-uniform tuple give equal distances for common weights | The actual zero-free region and functional equation inputs |
| Vojta / abc | `ternary_chart_bridge` links the distance law to the chart estimate; `AbcSharp70` states the slope-two abc bound with additive log error $2^{2^{70}}$, conditional on the pinned upstream development | The specific auxiliary polynomial construction and Gibbs count |
| Mordell | The height rigidity inequality bounds height variation by Haar distance | The specific height machinery on elliptic curves |
| Artin | The parseval/mass inequalities constrain information content | The specific L-function and density inputs |

The geometric skeleton (full-norm digit lifts, Haar pairing, cone metric, information point) is shared. The flesh that turns the skeleton into a proof of any individual conjecture remains separate.

## The five modules

### `UniversalCurvatureRigidity.lean`: 50 theorems

Namespace `CurvatureRigidity`. The master distance inequality, dual absorption form, tightened adelic height rigidity, arithmetic Parseval (`mass_sq_le`: `M(b)² ≤ I(b,b)·H(Z)`), signed Gram energy and augmented Gram PSD, information Bessel, Dirichlet–Bessel with equality criterion, Brownian-filtration Gram identity, and the tripod obstruction (`−3 < 0`). Also includes the Brownian-Gram clock submodule (`CurvatureRigidity.BrownianGram.Clock`) with LDLᵀ factorisation, determinant product formula, tridiagonal inverse, and Dirichlet energy.

### `AbcSharp70.lean`: 88 theorems

Namespace `Abc.Sharp70`. **Slope-two abc with additive logarithmic error $2^{2^{70}}$.** This is not the abc conjecture, which has exponent $1+\varepsilon$ on the radical. It rests on the pinned upstream Witt-vanishing development, whose proof is outside this PR and is not re-checked here. For every rational `x ≠ 0,1`:

```
absLogHeight₁ x ≤ 2·logRadical x + 2^(2^70)
```

For positive coprime `a,b` with `a+b=c`: `c ≤ exp(2^(2^70)) · rad(abc)²` (`abc_explicit`). For `N > 2^(2^70) + 6`, no positive integer solutions to `x^N + y^N = z^N` (`fermat_last_theorem_sharp`), a threshold far weaker than Wiles' theorem. The strict Gibbs count (`few_of_two_le`) holds for every prime `p ≥ 2`; the tightened vanishing threshold uses exponent `1034822493844992000000 < 2^70`.

### `Erdos977OrderClass.lean`: 12 theorems

Namespace `Erdos977`. **Erdős problem #977, conditional on the upstream theorem `Theorems.abc`.** `erdos_977` is proved by applying `Theorems.abc` from the pinned external repository, so it is unconditional only relative to that theorem, whose proof is outside this PR. Its axiom output is recorded in `replay/Erdos977OrderClass.txt` (`'Theorems.abc' depends on axioms: [propext, Classical.choice, Quot.sound]`). `P⁺(2ⁿ−1)/n → ∞` (`erdos_977`), with the Stewart variant `P⁺(2ⁿ−1) ≥ n^(1 + 1/(104·log log n))` eventually. The full simple-prime mass law: for `a ≥ 2`, the sum of `log p` over large simple prime divisors of `aⁿ ± 1`, divided by `n`, tends to `log a` (`full_mass`). The non-Wieferich refinement retains the same limit with an explicit odd non-Wieferich filter (`non_wieferich_mass`). The order argument and multiplicity estimates (`filtered_order_bound`, `radical_sq_dvd_mul_simple`, `simple_non_wieferich`, `small_mass_tendsto`) use no abc hypothesis.

### `ManyTermsUnlocks.lean`: 7 theorems

Namespace `ManyTerms`. **Many-term Diophantine unlocks.** `four_uniform` proves finiteness of positive primitive `x ∈ ℕ⁴` with `x₀ᵏ + x₁ᵏ + x₂ᵏ = x₃ᵏ` for `k = 7` or `k ≥ 9`. The case `k ≥ 13` uses only the many-term abc; `k = 7` and `9 ≤ k ≤ 12` use the Fermat surface theorem. **The genuine k=8 obstruction:** the surface theorem omits exponent 8, and the integer abc estimate alone gives no gap for `k ≤ 12`, so `k=8` remains a wall. `factorial_three_high` proves finiteness of `1 + a! + b! = yᵏ` for `k ≥ 4`. `four_uniform` and `factorial_three_high` apply the upstream `Theorems.abc_many_terms`, and `sparse_overlap`/`surface_height` call upstream `Theorems.erdos_szemeredi_three_sets` and `Theorems.fermat_surface_effective`. Those results are conditional on the pinned upstream theorems, whose proofs are outside this PR.

### `BrownianGramDirichlet.lean`: 20 theorems

Namespace `BrownianGram.Clock`. For a monotone clock `0 = t₀ ≤ t₁ ≤ … ≤ t_W` with positive increments `δᵢ`: the Brownian covariance Gram matrix `G_{ij} = t_{min(i,j)}` satisfies `det G = ∏δᵢ` (`det_gram`), `G = L·diag(δ)·Lᵀ` (`gram_eq_L_D_Lt`), `G⁻¹ = Δᵀ·diag(1/δ)·Δ` is tridiagonal (`gramInv_tridiagonal`), and `vᵀG⁻¹v = ∑(vᵢ−vᵢ₋₁)²/δᵢ` (`dirichlet_energy`). Includes `meanDeficit_step` for the Gibbs jet-count deficit and `eqAClock` constructing a positive-increment clock from `tᵢ = log(q)·E(i)`.

## Unverified remarks

The following paragraph is author analysis. The named declarations do not appear in any of the five Lean files in this study, and no check in this PR covers them.

**Negative Gaussian GHZ rate finding.** The Gaussian-layer GHZ rate `ghzRateOn` is submodular under union/intersection (`ghzRateOn_submodular`) and exactly Minkowski-additive (`ghzRateOn_add`), with net rate tending to `(s−t)²/2`. This is a classical polymatroid-shaped inequality, **not** a quantum SSA statement. No rigorous bridge to holographic entropy cones, Ryu–Takayanagi, or quantum marginals is reopened: `ghzRateOn` is a classical H₀-like quantity, not von Neumann entropy; the monoid operations differ (Kronecker vs. state-tensor+partial-trace vs. Minkowski); and exact Minkowski additivity plus degree-1 homogeneity are incompatible with quantum entropy. The submodularity theorem is real and load-bearing within the Gaussian construction, but the "SSA verdict change" is a change of shape, not of physics.

## Reproduction

Pinned dependency: `lsernau/abc-lean` at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, Lean 4.36.0.

```sh
cd /path/to/abc-lean/repo
for f in UniversalCurvatureRigidity AbcSharp70 Erdos977OrderClass ManyTermsUnlocks BrownianGramDirichlet; do
  lake env lean studies/abc-curvature-rigidity/lean/${f}.lean
done
```

Recorded results (compiled and replayed locally on 2026-12-19, details in `replay/ENVIRONMENT.txt`):

| File | Exit code | Warnings | `#print axioms` lines | Axiom sets |
|---|---:|---:|---:|---|
| `UniversalCurvatureRigidity.lean` | 0 | 0 | 53 | all `[propext, Classical.choice, Quot.sound]` |
| `AbcSharp70.lean` | 0 | 0 | 4 | all standard |
| `Erdos977OrderClass.lean` | 0 | 0 | 13 | all standard |
| `ManyTermsUnlocks.lean` | 0 | 0 | 14 | all standard |
| `BrownianGramDirichlet.lean` | 0 | 0 | 12 | all standard |
| `Theorems.abc_many_terms` (extra check, `replay/Extra.txt`) | 0 | 0 | 1 | standard |

Some of the lists wrap over two lines in the logs. The headline theorems `universal_curvature_rigidity`, `at70`, `abc_explicit`, `fermat_last_theorem_sharp`, `erdos_977`, `four_uniform`, `Theorems.abc` and `Theorems.abc_many_terms` are all in the logs. The files also compile together with the vendored section of `AbcSharp70.lean` (lines 265 to 2619) against the pinned imports, so that section does not clash with upstream names.

The GitHub workflow `.github/workflows/abc-curvature-rigidity-ci.yml` repeats this from a clean checkout. It pins `lsernau/abc-lean` at the commit above, uses the Mathlib cache, fails on any warning or error, and checks the headline axiom sets. It runs only when this study or the workflow changes.

### Theorem counts

| File | Theorems |
|---|---:|
| `UniversalCurvatureRigidity.lean` | 50 |
| `AbcSharp70.lean` | 88 |
| `Erdos977OrderClass.lean` | 12 |
| `ManyTermsUnlocks.lean` | 7 |
| `BrownianGramDirichlet.lean` | 20 |
| **Total as listed** | **177** |

The counts are public `theorem` declarations only. They exclude 5 private theorems and 10 private lemmas in `AbcSharp70.lean`, 21 private lemmas in `Erdos977OrderClass.lean`, and 7 private theorems in `ManyTermsUnlocks.lean`. The 177 total double counts one development: `UniversalCurvatureRigidity.lean` lines 288 to 520 re-include the whole Brownian-Gram clock development, and all 20 theorems of `BrownianGramDirichlet.lean` appear there again under `CurvatureRigidity.BrownianGram`. The duplication is intentional, so each file can be checked standalone, and the number of distinct public theorems is about 157. About 2,300 lines of `AbcSharp70.lean` are vendored from upstream, so its 88 count mostly counts upstream results.

### Checksums

See [SHA256SUMS](SHA256SUMS). Verify with `sha256sum -c SHA256SUMS` from this directory.
