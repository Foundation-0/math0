/-
Adapted from lsernau/abc-lean, revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Licensed under Apache-2.0. See LICENSE and NOTICE.
Changes: arbitrary nonzero affine coefficients indexed by the intercept,
new line labels, scaled point ordinates and a uniform bound on the resulting affine image.
-/
import AffineRefinement
import New.Corollaries.SumProduct.Main

/-!
# Uniform affine expansion or product expansion

Adapted from the proofs in `New.Corollaries.SumProduct` (EntropyBounds, Main, Explicit).
The affine maps may be chosen after seeing the input sets. The only restriction
besides nonzero linear coefficient is that their constant terms are distinct.
The arithmetic obstruction is exactly the upstream theorem on units near one.
-/

open Finset Real NumberField AbsoluteValue MeasureTheory Module Growth
open scoped BigOperators Interval Pointwise

namespace SumProduct
namespace Refinement

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {A B C : Finset K}
  {ρ : K → Kˣ} {σ τ : Refinement A B C} {w : Place K} {k u : ℕ} {t : ℝ}

/-- **If `(b, a c)` nearly determines `log |c|`, then `log |c|` hardly varies.** Take a random
triple `(a, b, c)` of a refinement `σ` of largest affinePotential, with `a` and `c` not zero. Let
`W = σ.pieceAndPoint`, that is `(b, a c)` with the parts of the two partitions. Suppose that
`log |c|_w` is within `t` of a function `Γ` of `W` outside an event of probability at most
`exp (-(9 k) ^ 4) / (36 k ^ 2)`, where `t > 0` and `k ≥ 1`. Then the spread is below
`200 k ^ 2 t`. -/
theorem affineSpread_lt {Γ : Finset (Triple K) × K × K × Finset K → ℝ} {m : ℕ} (hA : 0 ∉ A)
    (hC : 0 ∉ σ.slopes) (hk : (1 : ℝ) ≤ k) (h : IsMaxOn (affinePotential ρ k m) Set.univ σ) (t_pos : 0 < t)
    (seldom : 36 * k ^ 2 * σ.triples.prob
      (fun ω ↦ t < |log (w.abs ω.c) - Γ (σ.pieceAndPoint ω)|) ≤ exp (-(9 * k) ^ 4)) :
    σ.spread w < 200 * k ^ 2 * t := by
  -- Let `f = log |·|_w`. Take the distance of `f c` from its median, and of `f a` from the median
  -- of `f` on the class of `a`. Piece and point hide both and determine their sum `S`.
  let f (x : K) := log (w.abs x)
  let μ := σ.triples.quantile (f ·.c) 2
  let F (c : K) := μ - f c
  let G (a : K) := (σ.classes.part a).quantile f 2 - f a
  let S : Finset (Triple K) × K × K × Finset K → ℝ := fun (_, _, ac, X) ↦
    X.quantile f 2 + μ - f ac
  have sum (ω) (hω : ω ∈ σ.triples) : G ω.a + F ω.c = S (σ.pieceAndPoint ω) := by
    have additive : f (ω.a * ω.c) = f ω.a + f ω.c := by
      simp only [f, map_mul]
      rw [log_mul] <;> grind [w.abs.eq_zero]
    simp only [F, G, S, pieceAndPoint, point]
    linarith
  -- In each class the sum differs from `G` by `F`.
  have class_le (ω) (hω : ω ∈ σ.triples) :
      𝔼 χ ∈ σ.classFibre ω, |G χ.a| ≤ 18 * k ^ 2 * 𝔼 χ ∈ σ.classFibre ω, |F χ.c| := by
    -- In the class fibre `a` is uniform on its class `X`.
    set X := σ.classes.part ω.a
    have mem : ω.a ∈ A := (mem_product.1 hω).1
    have median (τ : ℝ) := calc (σ.classFibre ω).prob (Crosses G τ ·.a)
        _ = X.prob (Crosses G τ) := by
          rw [σ.classFibre_eq_product hω, prob_product_fst σ.nonempty.snd]
        _ = X.prob fun a ↦ τ ∈ Ι 0 (X.quantile f 2 - f a) := prob_congr fun a ha ↦ by
          simp only [Crosses, G, X, σ.classes.part_eq_of_mem (σ.classes.part_mem.2 mem) ha]
        _ ≤ 2⁻¹ := prob_mem_uIoc_le ⟨_, σ.classes.mem_part mem⟩ τ
    refine (expect_abs_le_mul_expect_abs_sub
      (fun τ ↦ affineHidesEntropy_classFibre h (Crosses G τ)) median S).trans_eq ?_
    congr! 2 with χ hχ
    simp [← sum χ (fibre_subset ω hχ)]
  have G_le : 𝔼 ω ∈ σ.triples, |G ω.a| ≤ 18 * k ^ 2 * 𝔼 ω ∈ σ.triples, |F ω.c| := by
    simpa [← mul_expect, expect_expect_fibre] using expect_le_expect class_le
  -- `G` depends on `a` alone and `F` on `c` alone, so they are independent.
  have independent (u u' : ℝ → Prop) : σ.triples.prob (fun ω ↦ u (G ω.a) ∧ u' (F ω.c)) =
      σ.triples.prob (u <| G ·.a) * σ.triples.prob (u' <| F ·.c) :=
    prob_product_and (u <| G ·) fun y : K × K ↦ u' (F y.2)
  have F_lt : 𝔼 ω ∈ σ.triples, |F ω.c| < 100 * k ^ 2 * t :=
    expect_abs_lt_of_approx (fun τ ↦ affineHidesEntropy_slope h (Crosses F τ)) sum independent
      σ.nonempty hk t_pos (median := prob_mem_uIoc_le σ.nonempty) G_le (Γ := (μ - Γ ·))
      (by simpa [F, abs_sub_comm] using seldom)
  calc σ.spread w ≤ 𝔼 ω ∈ σ.triples, 𝔼 ω' ∈ σ.piece ω, (|F ω.c| + |F ω'.c|) :=
        expect_le_expect fun ω hω ↦ expect_le_expect fun ω' hω' ↦ by
          have eq : f (ω.c / ω'.c) = F ω'.c - F ω.c := by
            simp only [F, f, map_div₀]
            rw [log_div] <;> grind [w.abs.eq_zero, mem_fibre]
          exact (congrArg abs eq).trans_le (by grw [abs_sub, add_comm])
    _ < 200 * k ^ 2 * t := by
        simp +contextual only [expect_add_distrib, expect_expect_fibre,
          fibre_nonempty, expect_const]
        linarith

variable {m : ℕ} (hC : 0 ∉ τ.slopes)
include hC
variable (hu : exp ((11 * k) ^ 8) ≤ u) (hm : (k * (2 * u) : ℝ) ≤ m)
include hu hm

/-- **The point nearly determines `log |c|`, unless values of `c` are often close.** Let `τ` be a
`Refinement` whose slopes `c` are nonzero, and `F` a set of its triples `(a, b, c)`, read as points
`(b, ρ(b) a c)` on lines `z + x c = (ρ(b) a + b) c`. Suppose that `F` is nonempty, `k ≥ 1`, and the entropy of
every partition of `F` is at most `k` times the mean loss of `affineLogDegree` when triples are counted in
their part only (`NoAffineCut`). Let `u ≥ exp ((11 k) ^ 8)`, `m ≥ 2 k u` and `t > 0`. Let `p`
be the probability that `c / c'` is close to one at the place `w` to depth `t` (`IsCloseToOne`) for
two random triples of `F`, or `0` if `F` has only one (the mean of `closeShare`). Then `log |c|_w`
is within `t` of a function `Γ` of `τ.point`, that is of `(b, a c)` and the part of `τ.classes` that
holds `a`, outside an event of probability at most `(12 + u p) / exp ((11 k) ^ 4)`. -/
theorem affineApproximation {t : ℝ} (t_pos : 0 < t) (F : Finset (Triple K))
    (uncut : NoAffineCut ρ k m τ.point F) (subset : F ⊆ τ.triples) :
    ∃ Γ : K × K × Finset K → ℝ,
      exp ((11 * k) ^ 4) * F.prob (fun ω ↦ t < |log (w.abs ω.c) - Γ (τ.point ω)|) ≤
        12 + u * 𝔼 ω ∈ F, closeShare w t F ω := by
  obtain single | two := le_or_gt #F 1
  · -- There is only one slope.
    obtain ⟨ω, rfl⟩ := card_eq_one.1 (single.antisymm uncut.nonempty.card_pos)
    use fun _ ↦ log (w.abs ω.c)
    simp [closeShare, prob, filter_singleton, t_pos.not_gt]
  -- Apply the result of `SlopeClustering` to the points `(b, ρ(b) a c)` on the lines
  -- `z + x c = (ρ(b) a + b) c`.
  have c_ne : ∀ ω ∈ F, ω.c ≠ 0 := by grind
  -- The odds are `r`, and the exponent of the expander is `4 k`.
  have one_le := uncut.one_le
  set r := exp ((11 * k) ^ 4)
  have le_r : 3 ≤ r := (add_one_le_exp _).trans' (by grw [← one_le]; norm_num)
  have pow_le := calc r ^ (4 * k + 1) ^ 4
      _ ≤ r ^ (11 * k) ^ 4 := pow_le_pow_right₀ (by linarith) <|
        Nat.pow_le_pow_left (by norm_cast at one_le; omega) 4
      _ = exp ((11 * k) ^ 8) := by
        rw [← exp_nat_mul]
        exact congrArg exp (by push_cast; ring)
      _ ≤ u := hu
  let z (ω : Triple K) := (ρ ω.b : K) * (ω.a * ω.c)
  have incidence (ω : Triple K) :
      z ω + ω.b * ω.c = (affineLine ρ ω).1 * ω.c := by
    simp [z, affineLine, add_mul, mul_assoc]
  have expander : HasLargeComponents (4 * k) F (fun ω ↦ (ω.b, z ω))
      fun ω ↦ (ω.c, z ω + ω.b * ω.c) := by
    refine uncut.hasLargeComponents.mono ?_
    rintro ω χ _ (hp | hl)
    · left
      grind [point]
    · right
      have hc : ω.c = χ.c := by simpa only [affineLine] using congrArg Prod.snd hl
      rw [incidence, incidence, hl, hc]
  have thin (b : K) : u * F.prob (·.b = b) ≤ 1 := uncut.mul_prob_eq_le_one two hm b
  obtain ⟨Γ, le⟩ := expander.exists_approx_log_abs_slope w le_r c_ne pow_le thin t
  refine ⟨fun (x, z, _) ↦ Γ x ((ρ x : K) * z), le.trans ?_⟩
  gcongr with ω
  exact prob_mono fun ω' hω' close ↦ ⟨two, isCloseToOne_div_of_abs_sub_le (c_ne ω' hω') close⟩

variable (hA : 0 ∉ A) (hk : (1 : ℝ) ≤ k) (h : IsMaxOn (affinePotential ρ k m) Set.univ τ)
include hA hk h

/-- **If `log |c|` varies, then the values of `c` in a piece are often close.** Let `τ` maximise
`affinePotential ρ k m`, with `0 ∉ A`, nonzero slopes `c` and `k ≥ 1`, and let `u ≥ exp ((11 k) ^ 8)`,
`m ≥ 2 k u` and `t > 0`. Take a random triple `(a, b, c)`
and a random triple `(a', b', c')` in its piece. Suppose that the mean of `|log |c / c'|_w|` (the
`spread`) is at least `200 k ^ 2 t`. Then with probability above `200 k ^ 2 / u` the piece has two
or more triples and `c / c'` is close to one to depth `t` (`closeShare`). -/
theorem affine_lt_mul_expect_closeShare {t : ℝ} (t_pos : 0 < t) (large : 200 * k ^ 2 * t ≤ τ.spread w) :
    200 * k ^ 2 < u * 𝔼 ω ∈ τ.triples, closeShare w t (τ.piece ω) ω := by
  -- Otherwise, by (iii), piece and point determine `log |c|` up to `t`, outside an event so
  -- unlikely that (ii) applies.
  by_contra! seldom
  choose! Γ le using affineApproximation (ρ := ρ) hC hu hm (w := w) t_pos
  let Off (F : Finset (Triple K)) (ω : Triple K) := t < |log (w.abs ω.c) - Γ F (τ.point ω)|
  have mul_le := calc exp ((11 * k) ^ 4) * τ.triples.prob (fun ω ↦ Off (τ.piece ω) ω)
      _ = 𝔼 ω ∈ τ.triples, exp ((11 * k) ^ 4) * (τ.piece ω).prob (Off (τ.piece ω)) := by
        rw [← mul_expect, expect_prob_fibre _ Off]
      _ ≤ 𝔼 ω ∈ τ.triples, (12 + u * 𝔼 χ ∈ τ.piece ω, closeShare w t (τ.piece ω) χ) :=
        expect_le_expect fun ω hω ↦ le _ (noAffineCut h hk hω) (fibre_subset ω)
      _ ≤ 12 + 200 * k ^ 2 := by
        grw [expect_add_distrib, expect_const τ.nonempty, ← mul_expect, expect_expect_fibre_self,
          seldom]
  have rare : 36 * k ^ 2 * τ.triples.prob (fun ω ↦ Off (τ.piece ω) ω) ≤ exp (-(9 * k) ^ 4) := by
    refine le_of_mul_le_mul_left ?_ (exp_pos ((11 * k) ^ 4))
    grw [mul_left_comm, mul_le, ← exp_add, ← add_one_le_exp]
    nlinarith [one_le_pow₀ hk (n := 2)]
  exact (affineSpread_lt hA hC hk h t_pos (Γ := Γ.uncurry) rare).not_ge large

/-- At a place of positive spread, `affine_lt_mul_expect_closeShare` holds for the depth
`spread / (200 k ^ 2)`, and at a prime this depth may be raised to `valueGroupStep`. -/
theorem affine_lt_mul_expect_closeShare_max (pos : 0 < τ.spread w) : 200 * k ^ 2 < u * 𝔼 ω ∈ τ.triples,
    closeShare w (max w.valueGroupStep (τ.spread w / (200 * k ^ 2))) (τ.piece ω) ω := by
  have depth_pos : 0 < τ.spread w / (200 * k ^ 2) := by positivity
  refine (affine_lt_mul_expect_closeShare hC hu hm hA hk h depth_pos
    (mul_div_cancel₀ _ (by positivity)).le).trans_le ?_
  gcongr with ω
  exact prob_mono fun _ _ ↦ And.imp_right (·.max_valueGroupStep depth_pos)

omit [NumberField K] hA hu in
/-- A likely property of the ratios has many witnesses. Let `τ` maximise `affinePotential ρ k m`, with
nonzero slopes `c` and `k ≥ 1`, and let
`m ≥ 2 k u`. Fix a kept triple `(a, b, c)` whose piece has at least two kept triples. If `c / c'`
satisfies `Q` with probability above `1 / u`, for a random kept triple `(a', b', c')` of this piece,
then more than `2 ^ m` elements of `K` satisfy `Q`. -/
theorem affine_two_pow_lt_encard_of_prob_div {Q : K → Prop} {ω} (hω : ω ∈ τ.triples)
    (two : 1 < #(τ.piece ω)) (likely : 1 < u * (τ.piece ω).prob (Q <| ω.c / ·.c)) :
    (2 ^ m : ℕ) < {x | Q x}.encard := by
  -- Otherwise the event `E` is unlikely: it has few triples at each point, as they differ in `c'`.
  by_contra! few
  let ratio (χ : Triple K) := ω.c / χ.c
  let E (χ : Triple K) := Q (ratio χ)
  have thin (χ) (holds : E χ) : log #(((τ.piece ω).fibre E χ).fibre τ.point χ) ≤ m := by
    set t := ((τ.piece ω).fibre E χ).fibre τ.point χ
    -- The ratios at the triples of `t` satisfy `Q`, and slope and point determine the triple.
    have maps : Set.MapsTo ratio t {x | Q x} := fun _ ↦ by grind [mem_fibre]
    have injective : Set.InjOn ratio t := fun χ hχ χ' hχ' eq ↦ by
      have same : χ.c = χ'.c := by simpa [ratio, div_eq_mul_inv, show ω.c ≠ 0 by grind] using eq
      grind [mem_fibre, point, show χ.c ≠ 0 by grind [mem_fibre] ]
    have card_le : #t ≤ 2 ^ m := mod_cast (Set.encard_le_encard_of_injOn maps injective).trans few
    calc log #t ≤ log (2 ^ m : ℕ) := log_natCast_le_log_natCast card_le
      _ = m * log 2 := by simp
      _ ≤ m := by grw [log_two_le_one, mul_one]
  exact likely.not_ge <| (noAffineCut h hk hω).mul_prob_le_one_of_degree_le two hm
    fun χ _ holds ↦ .inr (thin χ holds)

/-- **Many units are near one.** Let the refinement `τ` of `A × B × C` maximise `affinePotential ρ k m`,
with `0 ∉ A`, nonzero slopes `c` and `k ≥ 1`, and
let some piece have at least two of the kept triples (`τ.triples`). Let the constants be large in
the order `k`, `u`, `m`, namely `u ≥ exp ((11 k) ^ 8)` and `m ≥ 2 k u`. Then there is a divisor `Δ`,
at least `w.valueGroupStep` at each `w` in its support, with more than `2 ^ m` units near one: units
outside the support, of height at most `u L` and total depth at least `L / u`, where `L` is the
average of `Δ` (`IsUnitNearOne`). The proof finds them among the ratios of two elements of `C`. -/
theorem affine_many_units {ω₀} (hω₀ : ω₀ ∈ τ.triples)
    (two : 1 < #(τ.piece ω₀)) :
    ∃ Δ : Place K →₀ ℝ, (∀ w, Δ w ≠ 0 → w.valueGroupStep ≤ Δ w) ∧
      (2 ^ m : ℕ) < {x | IsUnitNearOne Δ u x}.encard := by
  -- At the places of nonzero spread ask for the depth `spread / (200 k ^ 2)`, raised to
  -- `valueGroupStep`. The average `L` of this divisor bounds the mean height of `c / c'`.
  let c : ℝ := 200 * k ^ 2
  have le_c : 4 ≤ c := by linarith [one_le_pow₀ hk (n := 2)]
  obtain ⟨Δ, Δ_eq⟩ : ∃ Δ : Place K →₀ ℝ, ∀ w,
      Δ w = if τ.spread w = 0 then 0 else max w.valueGroupStep (τ.spread w / c) :=
    ⟨.ofSupportFinite _ (τ.hasFiniteSupport_spread.subset (by simp +contextual)),
      congrFun Finsupp.ofSupportFinite_coe⟩
  have spread_nonneg (w) : 0 ≤ τ.spread w := by unfold spread; positivity
  have div_le (w) : τ.spread w / c ≤ Δ w := by grind
  have spread_le_mul (w) : τ.spread w ≤ c * Δ w := (div_le_iff₀' (by positivity)).1 (div_le w)
  have step_le (w) (ne : Δ w ≠ 0) : w.valueGroupStep ≤ Δ w := by grind
  have nonneg (w) : 0 ≤ Δ w := by grind [w.valueGroupStep_nonneg]
  set L := placeAverage Δ
  have L_nonneg : 0 ≤ L := placeAverage_nonneg nonneg
  let height (ω) := 𝔼 ω' ∈ τ.piece ω, absLogHeight₁ (ω.c / ω'.c)
  have height_le : 2 * 𝔼 ω ∈ τ.triples, height ω ≤ c * L := by
    rw [← placeAverage_spread, ← placeAverage_const_mul]
    exact placeAverage_mono spread_le_mul
  -- At each place of the support the ratios are often close, so their mean total depth is large.
  let meanDepth (ω) := placeAverage fun w ↦ Δ w * closeShare w (Δ w) (τ.piece ω) ω
  have often (w) : c * Δ w ≤ u * 𝔼 ω ∈ τ.triples, Δ w * closeShare w (Δ w) (τ.piece ω) ω := by
    obtain zero | pos := (spread_nonneg w).eq_or_lt'
    · simp [Δ_eq, zero]
    have lt : c < u * 𝔼 ω ∈ τ.triples, closeShare w (Δ w) (τ.piece ω) ω := by
      rw [Δ_eq, ite_eq_right pos.ne']
      exact affine_lt_mul_expect_closeShare_max hC hu hm hA hk h pos
    rw [← mul_expect]
    linear_combination mul_le_mul_of_nonneg_left lt.le (nonneg w)
  have mean_le := calc 𝔼 ω ∈ τ.triples, (2 * L + height ω)
      _ ≤ c * L := by
        rw [expect_add_distrib, expect_const τ.nonempty]
        linear_combination height_le / 2 + L * le_c / 2
      _ ≤ 𝔼 ω ∈ τ.triples, u * meanDepth ω := by
        rw [← mul_expect, ← placeAverage_expect, ← placeAverage_const_mul, ← placeAverage_const_mul]
        exact placeAverage_mono often
  -- So it is large at some triple, in a piece with two triples: single triples have no depth.
  obtain ⟨ω, hω, two, deep⟩ :
      ∃ ω ∈ τ.triples, 1 < #(τ.piece ω) ∧ 2 * L + height ω ≤ u * meanDepth ω := by
    by_contra! lt
    refine mean_le.not_gt (expect_lt_expect (fun ω hω ↦ ?_) ⟨ω₀, hω₀, lt ω₀ hω₀ two⟩)
    by_cases two : 1 < #(τ.piece ω)
    · exact (lt ω hω two).le
    · have height_nonneg : 0 ≤ height ω := expect_nonneg fun _ _ ↦ absLogHeight₁_nonneg _
      have no_depth : meanDepth ω = 0 := by simp [meanDepth, closeShare, two, prob]
      rw [no_depth, mul_zero]
      positivity
  -- Its ratios are often units near one, and so there are many.
  have unit (ω') (hω' : ω' ∈ τ.piece ω) (w) (zero : Δ w = 0) : w.abs (ω.c / ω'.c) = 1 := by
    have spread_le : τ.spread w ≤ 0 := by simpa [zero] using spread_le_mul w
    exact abs_div_eq_one hC (spread_le.antisymm (spread_nonneg w)) hω hω'
  have depth_eq : meanDepth ω = 𝔼 ω' ∈ τ.piece ω, placeAverage (depth Δ (ω.c / ω'.c)) := by
    classical
    rw [← placeAverage_expect]
    simp only [meanDepth, closeShare, two, true_and, prob_eq_expect, mul_expect, mul_boole,
      Finsupp.filter_apply]
  have one_lt : (1 : ℝ) < u := (one_lt_exp_iff.2 (by positivity)).trans_le hu
  have likely : 1 < u * (τ.piece ω).prob (IsUnitNearOne Δ u <| ω.c / ·.c) :=
    one_lt_mul_prob_isUnitNearOne (fibre_nonempty hω) one_lt nonneg unit (by rwa [← depth_eq])
  exact ⟨Δ, step_le, affine_two_pow_lt_encard_of_prob_div hC hm hk h hω two likely⟩

end Refinement

variable {F : Type} [Field F] [NumberField F] [DecidableEq F] {A : Finset F}

/-- A tower of three twos on `y > 88 k` is at least `exp ((11 k) ^ 8)`, the lower bound for `u` in
`Refinement.affine_many_units`. The proof shows it already for two twos. -/
private theorem affine_exp_pow_le_tower {k y : ℕ} (lt : 88 * k < y) : exp ((11 * k) ^ 8) ≤ tower 3 y := by
  have power_le : 2 * (11 * k) ^ 8 ≤ 2 ^ y := by
    grw [Nat.pow_le_two_pow_mul (11 * _), ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  calc exp ((11 * k) ^ 8) ≤ 2 ^ 2 ^ y := exp_le_two_pow (mod_cast power_le)
    _ ≤ tower 3 y := mod_cast tower_mono (by omega : 2 ≤ 3) le_rfl

/-- **Uniform affine expansion for three sets.** Let `A`, `B`, `C` be nonempty sets of at most `N`
elements, with `0 ∉ A, C`, in a number field of degree `d`, and let `s = n + 1`. If
`N ≥ tower 9 (700 s + d)`, then `|affineImage ρ A B|` exceeds `|A| |B| N ^ (-1 / s)` or `|A C|` exceeds
`|A| |C| N ^ (-1 / s)`. -/
theorem lt_card_affine_or_lt_card_mul (ρ : F → Fˣ) (n : ℕ) {B C : Finset F} {N : ℕ} (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (hA₀ : 0 ∉ A) (hC₀ : 0 ∉ C) (hAN : #A ≤ N) (hBN : #B ≤ N)
    (hCN : #C ≤ N) (hN : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(affineImage ρ A B) ∨
      (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C) := by
  -- Otherwise the largest affinePotential (`Refinement.affinePotential`) of weight `k = 7 s` gives over
  -- `2 ^ m` units near one (`IsUnitNearOne`); of the weight, six parts pay for `2 log |A × B × C|`.
  -- Take for `m` the tower of eight twos for which Vojta's inequality allows `2 ^ m` such units. It
  -- is large against `k` and `u`, and small against `log N`.
  by_contra! ⟨hsum, hmul⟩
  have N_pos := hA.card_pos.trans_le hAN
  -- Write the two failures as `N ^ (1 / s) |affineImage ρ A B| ≤ |A| |B|` and `N ^ (1 / s) |A C| ≤ |A| |C|`.
  rw [← Nat.cast_add_one, one_div, rpow_neg N.cast_nonneg, le_mul_inv_iff₀' (by positivity)]
    at hsum hmul
  have hs : 0 < n + 1 := n.succ_pos
  generalize n + 1 = s at *
  -- Choose the constants: `y` exceeds `d` and `88 k`, and `σ x` is `tower 8 x`.
  obtain ⟨k, k_eq⟩ : ∃ k : ℕ, k = 7 * s := exists_eq
  obtain ⟨y, y_eq⟩ : ∃ y : ℕ, y = 88 * k + finrank ℚ F + 1 := exists_eq
  let u := tower 3 y
  let σ := GrowthScale.fixedTower 5
  let m := σ (y + 20)
  have hu : exp ((11 * k) ^ 8) ≤ u := affine_exp_pow_le_tower (by omega)
  have one_le : (1 : ℝ) ≤ k := mod_cast by omega
  -- The sizes are `k, u ≤ σ y ≪ m ≪ σ (y + 30) ≤ log₂ N`: sums and products of a few numbers
  -- below `σ x` stay below `σ (x + 10)`, and `y + 30 = 616 s + d + 31` is at most `700 s + d`.
  have k_le : k ≤ σ y := (le_tower 8 y).trans' (by omega)
  have u_le : u ≤ σ y := tower_mono (by omega) le_rfl
  have hm : k * (2 * u) ≤ m := by small [k_le, u_le]
  have m_le : 2 * (k * (m + 2)) ≤ σ (y + 30) := by small [k_le]
  have top_le : y + 30 ≤ 700 * s + finrank ℚ F := by omega
  have large : 2 ^ σ (y + 30) ≤ N := (tower_mono (k := 9) le_rfl top_le).trans hN
  have le_log : (k * (m + 2) : ℝ) ≤ log N := (le_log_iff_exp_le (mod_cast N_pos)).2 <|
    calc exp (k * (m + 2)) ≤ 2 ^ σ (y + 30) := exp_le_two_pow (mod_cast m_le)
      _ ≤ N := mod_cast large
  -- Some refinement of `A × B × C` (`Refinement`) has a large affinePotential.
  have space_le : log #(A ×ˢ B ×ˢ C) ≤ 3 * log N := by
    grw [card_product, card_product, hAN, hBN, hCN, ← pow_three, Nat.cast_pow, log_pow]
    rfl
  have saving_eq : k * log ((N : ℝ) ^ (s : ℝ)⁻¹) = 7 * log N := by
    rw [log_rpow (by positivity), k_eq]
    push_cast
    field
  obtain ⟨τ₀, le_affinePotential⟩ : ∃ τ₀ : Refinement A B C,
      k * (log ((N : ℝ) ^ (s : ℝ)⁻¹) - 1) - 2 * log #(A ×ˢ B ×ˢ C) ≤ τ₀.affinePotential ρ k m :=
    Refinement.exists_le_affinePotential ρ k m (hA.product (hB.product hC)) (by positivity) hsum hmul
  -- The bound is at least `7 log N - k - 6 log N`, and `log N ≥ k m + 2 k`.
  have large_affinePotential : k * m < τ₀.affinePotential ρ k m := by linarith
  -- So at the largest affinePotential some piece has two triples, and many ratios are units near one.
  obtain ⟨τ, stable : IsMaxOn (Refinement.affinePotential ρ k m) Set.univ τ, ω, hω : ω ∈ τ.triples,
    two : 1 < #(τ.piece ω)⟩ := τ₀.exists_isMaxOn_affinePotential large_affinePotential
  obtain ⟨Δ, step_le, many : (2 ^ m : ℕ) < {x | IsUnitNearOne Δ u x}.encard⟩ :=
    τ.affine_many_units (notMem_mono τ.subset hC₀) hu (mod_cast hm) hA₀
      one_le stable hω two
  -- But units near one are few: at most `tower 9 (y + 20) = 2 ^ m`.
  have degree_le : finrank ℚ F ≤ u := (le_tower 3 y).trans' (by omega)
  have few : {x | IsUnitNearOne Δ u x}.encard ≤ (2 ^ m : ℕ) :=
    encard_isUnitNearOne_le_tower degree_le step_le le_rfl
  exact many.not_ge few

#print axioms lt_card_affine_or_lt_card_mul
end SumProduct

#print axioms SumProduct.Refinement.affineSpread_lt
#print axioms SumProduct.Refinement.affineApproximation
#print axioms SumProduct.Refinement.affine_lt_mul_expect_closeShare
#print axioms SumProduct.Refinement.affine_lt_mul_expect_closeShare_max
#print axioms SumProduct.Refinement.affine_two_pow_lt_encard_of_prob_div
#print axioms SumProduct.Refinement.affine_many_units
