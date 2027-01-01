/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from lsernau/abc-lean, commit 6b1a33c,
New/Corollaries/ManyTermAbc/Main.lean, Theorems/AbcManyTerms.lean,
and New/Vojta/TangentVectors/{Parameters,Main}.lean.
See NOTICE for the upstream copyright and attribution notices.
Modifications include independent relation and precision parameters,
a maximum of two bounds for height, and analysis of the Gibbs count.
-/
import New.Corollaries.ManyTermAbc.Enlarge
import New.Vojta.Abc.WittVanishingOnLine
import New.Vojta.AuxiliaryPolynomial.Main

/-! An effective bound for vanishing sums from the short tangent theorem,
and necessary conditions on the one-vector, two-centre counting argument. -/

noncomputable section
namespace InternalEngine
open Real Module Submodule NumberField IsDedekindDomain AdelicNorm LogTangent Function
  VanishingSum

/-- Coefficient of the error in the height comparison of the two subspaces. -/
def loss (n : ℕ) := n.choose 2 * (n + 3) + n

/-- Height budget in units of the short vector length, for error at most 1/q. -/
def budget (n q : ℕ) := loss n * (1 + (n.choose 2 + 1) * q)

/-- The echelon entries cost a linear function of the height budget. -/
def entryBound (n t : ℕ) := (n + 1) ^ 2 * (t + (n + 3))

/-- Only the arity controls the size and number of relations. -/
def relationSize (n : ℕ) := (n + 5) ^ (n + 5)

/-- A logarithmic tail allowance suffices even for the second centre. -/
def tailBits (k : ℕ) := 5 * (k.log2 + 1) + 11

def jetLog (r k : ℕ) := 100 * k * (r * (r * tailBits k + 5))

/-- Construct the actual parameters of the short tangent theorem. -/
theorem parameters {ι : Type} [Fintype ι] {k H : ℕ} (hH : 0 < H) (le : H ≤ k)
    (hk : 3 * (Fintype.card ι + 1) ≤ k) :
    ∃ P : ShortTangentParameters ι, P.H = H ∧ P.precision = k ∧
      P.logJetOrder = jetLog (Fintype.card ι + 1) k ∧
      P.tailExponent = (Fintype.card ι + 1) * tailBits k := by
  let r := Fintype.card ι + 1
  let b := tailBits k
  let l := jetLog r k
  have rpos : 0 < r := by unfold r; omega
  have hr : 3 * r ≤ k := hk
  have hk' : 0 < k := hH.trans_le le
  have log_lt : k.log2 < k := (Nat.log2_lt hk'.ne').mpr k.lt_two_pow_self
  have b_le : b + 5 ≤ 20 * k := by unfold b tailBits; omega
  have jet_le : l ≤ 2000 * k ^ 4 := by
    calc l ≤ 100 * k * (r * (r * (b + 5))) := by
          change 100 * k * (r * (r * b + 5)) ≤ _
          gcongr
          linarith
      _ ≤ 100 * k * (k * (k * (20 * k))) := by gcongr <;> omega
      _ = _ := by ring
  have log_le : (k + l) * (3 * r) ≤ 2 ^ b :=
    calc _ ≤ (k ^ 4 + 2000 * k ^ 4) * k := by
          exact Nat.mul_le_mul (Nat.add_le_add (Nat.le_self_pow (by decide) _) jet_le) hr
      _ ≤ k ^ 5 * 2 ^ 11 := by nlinarith only [Nat.zero_le (k ^ 5)]
      _ ≤ (2 ^ (k.log2 + 1)) ^ 5 * 2 ^ 11 := by gcongr; exact Nat.lt_log2_self.le
      _ = 2 ^ b := by unfold b tailBits; rw [pow_add 2 (5 * (k.log2 + 1)) 11, pow_mul']
  have mul_pow : (2 * l) ^ r ≤ 2 ^ (r * b) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by nlinarith [Nat.le_mul_of_pos_right l rpos]) _
  have H_le : H ≤ 2 ^ k := le.trans k.lt_two_pow_self.le
  have double : ((H * 2 ^ l) ^ 3) ^ r ≤ 2 ^ 2 ^ (r * b) :=
    calc _ ≤ 2 ^ ((k + l) * (3 * r)) := by grw [H_le, ← pow_add, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ 2 ^ b := Nat.pow_le_pow_right two_pos log_le
      _ ≤ _ := by grw [← Nat.le_mul_of_pos_left b rpos]
  exact ⟨⟨H, k, r * b, l, hH, hk', le_rfl, mul_pow, double⟩, rfl, rfl, rfl, rfl⟩

def precision (B g : ℕ) := 8 * B * (g + 1) ^ 5

def shortExponent (B g : ℕ) :=
  2 ^ 120 * ((2 * g + 1) * jetLog (2 * g + 1) (precision B g))

open Fintype Size in
/-- One short vector with the new jet order. Apply the parameterized
relation-or-family alternative directly to a singleton coordinate. -/
theorem short_vector {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    {B g κ : ℕ} {x : ι → F} {ℓ : ℝ} (card_le : card ι ≤ g)
    (hκ : 2 ^ shortExponent B g ≤ κ) (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ)
    (hJ : 2 ^ κ * degreeDiscrError F κ ≤ B * ℓ) {l : ι} (lt_height : ℓ < absLogHeight₁ (x l)) :
    ∃ u ∈ relationTangentSpace g x, u ≠ 0 ∧ IsShort x ℓ u := by
  have hB : 0 < B := (pos_of_pow_mul_le (Λ := 0) (R := 2) le_rfl le_rfl (by simpa using hJ)).1
  have g_pos : 0 < g := (card_pos_iff.2 ⟨l⟩).trans_le card_le
  let k := precision B g
  have le_k : 8 * (g + 1) ≤ k :=
    Nat.le_of_dvd (by unfold k precision; positivity) ⟨B * (g + 1) ^ 4, by unfold k precision; ring⟩
  have card_bound : card (ι ⊕ ι) + 1 ≤ 2 * g + 1 := by rw [card_sum]; omega
  obtain ⟨P, hH, hp, he, _⟩ := parameters (ι := ι ⊕ ι) (k := k) g_pos (by omega) (by omega)
  have hk : 8 * B * (card ι + 1) ^ 5 ≤ P.precision := by
    rw [hp]
    unfold k precision
    gcongr
  have H_le : P.H ≤ P.logJetOrder := by
    calc P.H ≤ P.precision := by omega
      _ ≤ P.logJetOrder := P.mul_le_logJetOrder.trans' (by lia)
  have le_κ : P.width 1 ^ 18 ≤ κ := (P.width_one_pow_le H_le).trans <|
    hκ.trans' <| Nat.pow_le_pow_right two_pos (by
      rw [he]
      change _ ≤ 2 ^ 120 * ((2 * g + 1) * jetLog (2 * g + 1) k)
      unfold jetLog
      gcongr)
  -- Apply the alternative to the single coordinate `l`, with `R = 2`.
  have no_relation : ¬HasBoundedHeightRelation 1 (ℓ / 2) fun _ : Unit ↦ x l := fun relation ↦ by
    linarith [relation.absLogHeight₁_le]
  have family : HasShortFamily Unit x (relationTangentSpace g x) ℓ := hH ▸
    (hasBoundedHeightRelation_or_hasShortFamily_of_parameters (hΛ := le_rfl)
      (Set.empty_subset _) (.punit l)
      height_le hk (hR := le_rfl) le_κ (by simpa)).resolve_left no_relation
  -- The family has one member.
  obtain ⟨u, t, independent, short, sum_le⟩ := family
  exact ⟨u (), (short ()).1, fun zero ↦ independent.ne_zero () (by simp [zero, div_eq_mul_inv]),
    (short ()).2.mono (by simpa using sum_le)⟩

/-- For fixed arity this grows as O(q log(q+1)). -/
def tangentExponent (n q : ℕ) := shortExponent (entryBound n (budget n q)) (relationSize n)

variable {F : Type} [Field F] [NumberField F] {n κ : ℕ} {x : Fin (n + 1) → F}
  {S : Set (HeightOneSpectrum (𝓞 F))}

/-- Separate the allowance for heights from the complexity of polynomial relations. -/
theorem osculating_of_budget {t : ℕ} {ℓ : ℝ}
    (hκ : 2 ^ shortExponent (entryBound n t) (relationSize n) ≤ κ)
    (sum : ∑ i, x i = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0)
    (hx : ∀ i, x i ≠ 0)
    (finite : S.Finite) (equal : ∀ v ∉ S, ∀ i j, v.valuation F (x i) = v.valuation F (x j))
    (one_le : 1 ≤ ℓ) (height_le : absLogHeight x + truncatedCount S ≤ t * ℓ)
    (large : 2 ^ κ * degreeDiscrError F κ ≤ entryBound n t * ℓ) :
    IsOsculating x (truncatedCount S + (n + 2) * ℓ) (sumZero F _) := by
  set N := truncatedCount S
  have hN : 0 ≤ N := truncatedCount_nonneg
  have hℓ : 0 ≤ ℓ := zero_le_one.trans one_le
  obtain ⟨V, le, maximal⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun W ↦ W ≤ sumZero F _ ∧ IsOsculating x (N + (n + 2) * ℓ) W) (F ∙ x)
    ⟨by simpa, isOsculating_span_singleton hx (ne_iff.2 ⟨0, hx 0⟩)⟩
  have flag : IsOsculating x (N + (n + 2) * ℓ) V := maximal.prop.2
  by_cases! low : ∀ l, absLogHeight₁ (echelonPoint V l) ≤ ℓ
  · have room : (n + 1) * ℓ ≤ N + (n + 2) * ℓ := by linarith
    rwa [← eq_sumZero_of_height_le (by simpa using le) subsum hx hℓ maximal (by simpa) low]
  obtain ⟨l, high⟩ := low
  have rank_le : finrank F V ≤ n + 1 := by simpa using V.finrank_le
  have hh : 0 ≤ absLogHeight x := absLogHeight_nonneg x
  have entry_le (l) := calc absLogHeight₁ (echelonPoint V l)
    _ ≤ (supNorm F _).height V := l.1.absLogHeight₁_le ..
    _ ≤ ((n + 1) ^ 2 : ℕ) * absLogHeight x + ((n + 1) ^ 2 : ℕ) * (N + (n + 2) * ℓ + 1) := by
        grw [flag.height_supNorm_le hx, Nat.choose_le_pow, rank_le]
        gcongr
        exact Nat.le_self_pow two_ne_zero _
    _ ≤ ((n + 1) ^ 2 * (t + (n + 3)) : ℕ) * ℓ := by
        push_cast
        linear_combination (n + 1) ^ 2 * (height_le + one_le)
  obtain ⟨u, tangent, u_ne, short⟩ :=
    short_vector (card_echelonBasis_prod_le (by simp : Fintype.card (Fin (n + 1)) = n + 1))
      hκ entry_le large high
  have size_le : Fintype.card (Fin (n + 1)) + 3 ≤ relationSize n := by
    rw [Fintype.card_fin]
    exact le_trans (by omega : n + 1 + 3 ≤ n + 5) (Nat.le_self_pow (by omega) _)
  have room : ℓ + (n + 1) ≤ (n + 2) * ℓ := by linear_combination (n + 1) * one_le
  exact absurd (eq_zero_of_isShort (Size.relationTangentSpace_anti size_le le_rfl tangent) hx hℓ
    finite equal (by simpa [N]) short maximal) u_ne

/-- The height comparison before choosing a length for the short tangent vector. -/
theorem height_of_osculating {ℓ N : ℝ} (hx : ∀ i, x i ≠ 0) (one_le : 1 ≤ ℓ)
    (flag : IsOsculating x (N + (n + 2) * ℓ) (sumZero F _)) :
    absLogHeight x ≤ n.choose 2 * N + loss n * ℓ := by
  let h := absLogHeight x
  let φ : Dual F (Fin (n + 1) → F) := ∑ i, .proj i
  have outside : φ (Pi.single 0 1) ≠ 0 := by simp [φ]
  have rank : finrank F φ.ker = n := by
    simpa using φ.finrank_ker_add_one_of_ne_zero fun zero ↦ by simp [zero] at outside
  change IsOsculating x (N + (n + 2) * ℓ) φ.ker at flag
  have upper : (weightedSupNorm x).height φ.ker ≤ n.choose 2 * (N + (n + 2) * ℓ + 1) := by
    simpa [rank] using flag.height_le (N := weightedSupNorm x) (α := fun _ ↦ 0) (by simp)
  -- The unit vectors agree modulo `H`, and the `i`-th has the norm `1 / |x i|`. So they are near
  -- `H`. As the whole space has the height zero, this bounds the height of `H` from below.
  have near : (weightedSupNorm x).MeanLogDistLE φ.ker (-h) (Pi.single 0 1) := by
    refine ⟨fun w ↦ -log (⨆ i, w.abs (x i)), by fun_prop,
      by simp [h, absLogHeight_eq_placeAverage], fun w ↦ ?_⟩
    obtain ⟨i, largest⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
    refine ⟨Pi.single i 1 - Pi.single 0 1, by simp [φ],
      (weightedSupNorm_le_iff hx (exp_nonneg _)).2 fun j ↦ ?_⟩
    obtain rfl | ne := eq_or_ne j i
    · simp [← largest, exp_neg, exp_log, hx]
    · simp [ne, mul_nonneg, exp_nonneg]
  have lower : 0 ≤ (weightedSupNorm x).height φ.ker + (-h + n) := by
    grw [← height_weightedSupNorm_top x, ← φ.span_singleton_sup_ker_eq_top outside, sup_comm,
      near.height_le outside, rank]
  unfold loss
  push_cast
  change h ≤ _
  linear_combination upper + lower + (n.choose 2 + (n : ℝ)) * one_le

/-- Solve the branch where the height itself determines the tangent length. -/
theorem solve_budget {h N : ℝ} {q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (ineq : h ≤ n.choose 2 * N + loss n * ((h + N) / budget n q)) :
    h ≤ (n.choose 2 + 1 / (q : ℝ)) * N := by
  have hA : (0 : ℝ) < loss n := by unfold loss; positivity
  have hq' : (0 : ℝ) < q := by positivity
  unfold budget at ineq
  push_cast at ineq
  field_simp at ineq ⊢
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n.choose 2 + 1 by positivity)
  linarith only [ineq]

/-- A quantitative S-unit inequality for arbitrary number fields.
Outside S all coordinates have equal order. No normalization of x is needed. -/
theorem sUnit_height {q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hκ : 2 ^ tangentExponent n q ≤ κ)
    (sum : ∑ i, x i = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0)
    (finite : S.Finite) (equal : ∀ v ∉ S, ∀ i j, v.valuation F (x i) = v.valuation F (x j)) :
    absLogHeight x ≤ max
      ((n.choose 2 + 1 / (q : ℝ)) * truncatedCount S)
      (n.choose 2 * truncatedCount S + loss n *
        max 1 (2 ^ κ * degreeDiscrError F κ / entryBound n (budget n q))) := by
  have hx (i) : x i ≠ 0 := by
    simpa using subsum {i}
      (by simp) fun eq ↦ by simpa [Nat.ne_of_gt hn] using congr(($eq).card).symm
  let t := budget n q
  let E := 2 ^ κ * degreeDiscrError F κ
  let a := (absLogHeight x + truncatedCount S) / t
  let b := max 1 (E / entryBound n t)
  have tpos : (0 : ℝ) < t := by unfold t budget loss; positivity
  have Bpos : (0 : ℝ) < entryBound n t := by unfold entryBound; positivity
  have one : 1 ≤ max a b := (le_max_left _ _).trans (le_max_right _ _)
  have height := (div_le_iff₀' tpos).mp (le_max_left a b)
  have large : E ≤ entryBound n t * max a b :=
    (div_le_iff₀' Bpos).mp ((le_max_right _ _).trans (le_max_right _ _))
  have flag := osculating_of_budget (κ := κ) (t := t) hκ sum subsum hx finite equal one height large
  have bound := height_of_osculating hx one flag
  rcases le_total b a with hb | ha
  · rw [max_eq_left hb] at bound
    exact le_max_of_le_left (solve_budget hn hq bound)
  · rw [max_eq_right ha] at bound
    exact le_max_of_le_right bound

/-- Index bound at a zero of a power sum with no proper vanishing subsum.
The support is fixed for the coefficients and bases separately. -/
theorem power_sum_index {q m : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hκ : 2 ^ tangentExponent n q ≤ κ) {a b : Fin (n + 1) → F}
    (ha : ∀ i, a i ≠ 0) (hb : 0 < absLogHeight b)
    (sum : ∑ i, a i * b i ^ m = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ →
      ∑ i ∈ I, a i * b i ^ m ≠ 0)
    (finite : S.Finite)
    (ea : ∀ v ∉ S, ∀ i j, v.valuation F (a i) = v.valuation F (a j))
    (eb : ∀ v ∉ S, ∀ i j, v.valuation F (b i) = v.valuation F (b j)) :
    (m : ℝ) ≤ (max
      ((n.choose 2 + 1 / (q : ℝ)) * truncatedCount S)
      (n.choose 2 * truncatedCount S + loss n *
        max 1 (2 ^ κ * degreeDiscrError F κ / entryBound n (budget n q))) +
          absLogHeight (fun i ↦ (a i)⁻¹)) / absLogHeight b := by
  let y := fun i ↦ a i * b i ^ m
  have bound := sUnit_height (x := y) hn hq hκ sum subsum finite (by
    intro v hv i j
    simp only [y, map_mul, map_pow, ea v hv i j, eb v hv i j])
  apply (le_div_iff₀ hb).mpr
  rw [← absLogHeight_pow]
  have cancel : (fun i ↦ y i * (a i)⁻¹) = (fun i ↦ b i ^ m) := by
    funext i
    dsimp only [y]
    rw [mul_right_comm, mul_inv_cancel₀ (ha i), one_mul]
  rw [← cancel]
  exact (absLogHeight_mul_le y (fun i ↦ (a i)⁻¹)).trans (add_le_add_left bound _)

#print axioms power_sum_index
#print axioms parameters
#print axioms short_vector
#print axioms osculating_of_budget
#print axioms height_of_osculating
#print axioms solve_budget
#print axioms sUnit_height

open UniqueFactorizationMonoid

/-- For primitive integer solutions the same estimate bounds each coordinate.
Taking R to be any positive multiple of the radical also works. -/
theorem integer_height {q R : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hκ : 2 ^ tangentExponent n q ≤ κ) {z : Fin (n + 1) → ℤ}
    (coprime : Finset.univ.gcd z = 1) (sum_eq : ∑ i, z i = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ → ∑ i ∈ I, z i ≠ 0)
    (hR : R ≠ 0) (rad : radical (∏ j, z j).natAbs ∣ R) (i : Fin (n + 1)) :
    log |(z i : ℝ)| ≤ max
      ((n.choose 2 + 1 / (q : ℝ)) * log R)
      (n.choose 2 * log R + loss n *
        max 1 ((2 : ℝ) ^ κ / entryBound n (budget n q))) := by
  have hx (j) : z j ≠ 0 := by
    simpa using subsum {j}
      (by simp) fun eq ↦ by simpa [Nat.ne_of_gt hn] using congr(($eq).card).symm
  have prod_ne : (∏ j, z j).natAbs ≠ 0 := by simp [Finset.prod_eq_zero_iff, hx]
  let y := (Int.cast ∘ z : _ → ℚ)
  have height_le : log |(z i : ℝ)| ≤ absLogHeight y := by
    rw [absLogHeight_eq_logHeight_div_finrank, Rat.logHeight_eq_max_abs_of_gcd_eq_one coprime,
      finrank_self, Nat.cast_one, div_one]
    exact log_le_log (by simp [hx]) (mod_cast Finite.le_ciSup (fun j ↦ |z j|) i)
  let T := {v : HeightOneSpectrum (𝓞 ℚ) | ∃ j l, v.valuation ℚ (y j) ≠ v.valuation ℚ (y l)}
  have finite : T.Finite :=
    (Set.finite_iUnion fun j ↦ HeightOneSpectrum.finite_setOf_valuation_ne_one
      (show y j ≠ 0 by simp [y, hx])).subset
      fun _ ⟨j, l, ne⟩ ↦ Set.mem_iUnion.2
        (not_forall.1 fun units ↦ ne ((units j).trans (units l).symm))
  have count_le : truncatedCount T ≤ log R := by
    refine truncatedCount_le_log_of_p_dvd hR fun v ⟨j, l, ne⟩ ↦
      dvd_trans ((dvd_radical_iff_of_irreducible v.prime_p prod_ne).2 ?_) rad
    by_contra not_dvd
    have unit (m) : v.valuation ℚ (z m) = 1 := by
      have abs_unit : v.valuation ℚ (z m).natAbs = 1 := v.valuation_natCast_eq_one_iff.2 fun dvd ↦
        not_dvd (dvd.trans (Int.natAbs_dvd_natAbs.2 (Finset.dvd_prod_of_mem z (by simp))))
      obtain eq | eq := abs_choice (z m : ℚ) <;> simpa [eq] using abs_unit
    exact ne ((unit j).trans (unit l).symm)
  have bound := sUnit_height (x := y) hn hq hκ (by simpa [y] using congr(($sum_eq : ℚ)))
    (fun I nonempty proper ↦ by simpa [y] using Int.cast_ne_zero (α := ℚ).2 (subsum I nonempty proper))
    finite (by simp [T])
  rw [degreeDiscrError_rat, mul_one] at bound
  exact height_le.trans (bound.trans (by gcongr))

#print axioms integer_height
end InternalEngine

namespace InternalEngine
open Real WittJet JetCount
open scoped ENNReal

variable {p m l B D j i c : ℕ} [Fact p.Prime]

/-- A Gibbs count has growth at most one per unit of weight. Paying the
low-weight cost at both centres spends one copy of the starting mean. -/
theorem window_cost {β : ℝ} (hβ : 0 < β) {L U : ℕ} {P : ℝ≥0∞}
    (few : 2 * (meanDeficit p m β L + P) < meanDeficit p m β U) :
    L < U ∧ meanDeficit p m β L + 2 * P < ((U - L : ℕ) : ℝ≥0∞) := by
  let E := meanDeficit p m β
  have upper : E U ≤ E L + ((U - L : ℕ) : ℝ≥0∞) := by
    unfold E meanDeficit
    rw [← gibbsMean_const (p := p) (m := m) hβ ((U - L : ℕ) : ℝ≥0∞), ← gibbsMean_add]
    exact gibbsMean_mono fun _ ↦ mod_cast by omega
  have finite : E L ≠ ⊤ := ((meanDeficit_le_self hβ L).trans_lt (by finiteness)).ne
  have cost : E L + 2 * P < ((U - L : ℕ) : ℝ≥0∞) := by
    apply (ENNReal.add_lt_add_iff_left finite).mp
    calc E L + (E L + 2 * P) = 2 * (E L + P) := by ring
      _ < E U := few
      _ ≤ _ := upper
  refine ⟨?_, cost⟩
  by_contra! le
  rw [Nat.sub_eq_zero_of_le le, Nat.cast_zero] at cost
  exact (not_lt_of_ge (by simp)) cost

/-- Necessary conditions for the actual one-vector two-centre count.
The margin, weight unit and degree cutoff are free. Even discarding the entire
pole charge, the dyadic jet order must grow exponentially in D/j. -/
theorem twoCentre_obstruction (hm : m = 2 ^ l) (hB : 0 < B)
    (margin : B ≤ 2 * (i * p ^ m)) (deg : c + i < D + j)
    (few : 2 * (meanDeficit p m (log 2 / B) ((D + i) * p ^ m + 1) +
      4 * B * tailBound m (log 2 / B) (D * p ^ m : ℕ)) <
        meanDeficit p m (log 2 / B) (c * p ^ m)) :
    2 * i < j ∧ 2 * D < max 4 (2 * l + 1) * j := by
  let L := (D + i) * p ^ m + 1
  let U := c * p ^ m
  let y := U - L
  have ⟨h, cost⟩ := window_cost (by positivity) few
  have hLU : L < U := h
  have cc : D + i < c := Nat.lt_of_mul_lt_mul_right (lt_trans (Nat.lt_succ_self _) h)
  have low : meanDeficit p m (log 2 / B) L < y := (le_add_of_nonneg_right (by simp)).trans_lt cost
  have gap : L < (l + 1) * B + 2 * y := by
    by_contra! le
    have grow := meanDeficit_add_le (p := p) hm hB (n := 1) (y := y) le_rfl le
    have lower := (le_add_of_nonneg_left (by simp)).trans grow
    exact low.not_ge (by simpa using lower)
  have scale : (l + 1) * B ≤ (l + 1) * (2 * (i * p ^ m)) :=
    Nat.mul_le_mul_left _ margin
  have needed : 3 * (D + i) < (l + 1) * (2 * i) + 2 * c := by
    apply Nat.lt_of_mul_lt_mul_right (a := p ^ m)
    have diff : y + L = U := Nat.sub_add_cancel hLU.le
    unfold L at gap diff
    unfold U at diff
    nlinarith only [diff, gap, scale]
  refine ⟨by omega, ?_⟩
  rcases le_total l 1 with hl | hl
  · rw [max_eq_left (by omega)]
    nlinarith [Nat.mul_le_mul_right (2 * i) hl]
  · by_cases he : l = 1
    · subst l
      norm_num at needed ⊢
      omega
    rw [max_eq_right (by omega)]
    nlinarith only [needed, deg, Nat.mul_le_mul_right (j - 2 * i) (show 3 ≤ 2 * l by omega),
      show j - 2 * i + 2 * i = j by omega,
      congrArg (l * ·) (show j - 2 * i + 2 * i = j by omega)]

/-- The two-centre test combined with the slope requirement alone. -/
theorem jet_depth_required {n : ℕ} (hm : m = 2 ^ l) (hB : 0 < B)
    (margin : B ≤ 2 * (i * p ^ m)) (deg : c + i < D + j)
    (few : 2 * (meanDeficit p m (log 2 / B) ((D + i) * p ^ m + 1) +
      4 * B * tailBound m (log 2 / B) (D * p ^ m : ℕ)) <
        meanDeficit p m (log 2 / B) (c * p ^ m))
    (slope : j * (n + 2) ≤ D) : 2 ^ (n + 2) ≤ m := by
  obtain ⟨_, barrier⟩ := twoCentre_obstruction hm hB margin deg few
  have lt : 2 * (n + 2) < max 4 (2 * l + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := j)
    nlinarith
  exact hm ▸ Nat.pow_le_pow_right two_pos (by omega)

#print axioms window_cost
#print axioms twoCentre_obstruction
#print axioms jet_depth_required
end InternalEngine

namespace InternalEngine
open Real WittJet JetCount
open scoped ENNReal

variable {p m l B D j i c : ℕ} [Fact p.Prime]

/-- The lower bound uses the three successive dyadic tail estimates, with
no rounding loss when the weight unit is divisible by sixteen. -/
theorem three_interval_gain {b L : ℕ} (hm : m = 2 ^ l) (hB : 0 < B)
    (unit : B = 16 * b) (hL : (l + 3) * B + 8 * b ≤ L) :
    ((27 * b : ℕ) : ℝ≥0∞) ≤ meanDeficit p m (log 2 / B) L := by
  let E := meanDeficit p m (log 2 / B)
  have g₁ : E ((l + 1) * B) + ((8 * b : ℕ) : ℝ≥0∞) ≤ E ((l + 2) * B) := by
    simpa using meanDeficit_add_le (p := p) hm hB (n := 1) (y := 8 * b)
      (c' := (l + 2) * B) le_rfl (by linarith)
  have g₂ : E ((l + 2) * B) + ((12 * b : ℕ) : ℝ≥0∞) ≤ E ((l + 3) * B) := by
    simpa [← mul_assoc] using meanDeficit_add_le (p := p) hm hB (n := 2) (y := 4 * b)
      (c' := (l + 3) * B) le_rfl (by linarith)
  have g₃ : E ((l + 3) * B) + ((7 * b : ℕ) : ℝ≥0∞) ≤ E L := by
    simpa using meanDeficit_add_le (p := p) hm hB (n := 3) (y := b) le_rfl hL
  refine le_trans ?_ g₃
  grw [← g₂, ← g₁, ← show 0 ≤ E ((l + 1) * B) by simp]
  exact le_of_eq (by push_cast; ring)

/-- At the chosen shift the charged pole cost, including both centres,
is exactly one unit. This is an identity for the majorant. -/
theorem pole_charge (hm : m = 2 ^ l) (hB : 0 < B) {g : ℕ} (hg : g = (l + 3) * B) :
    2 * (4 * B * tailBound m (log 2 / B) g) = B := by
  have eq : (m : ℝ) * exp (-(log 2 / B) * g) = 1 / 8 := by
    rw [neg_mul, exp_neg, hg, exp_mul_eq hB, hm, pow_add]
    push_cast
    field
  rw [tailBound, eq, ← ENNReal.ofReal_natCast B, ← ENNReal.ofReal_ofNat (n := 4),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Specialization to the shared shift and degree scaling of both proofs.
This still allows any larger margin, and any integer cutoff c. -/
theorem shifted_count_obstruction {d : ℕ} (hm : m = 2 ^ l) (hd : 0 < d)
    (hB : B = 16 * d * p ^ m) (hD : D = 16 * d * (l + 3))
    (margin : B ≤ 2 * (i * p ^ m)) (deg : c + i < D + j)
    (few : 2 * (meanDeficit p m (log 2 / B) ((D + i) * p ^ m + 1) +
      4 * B * tailBound m (log 2 / B) (D * p ^ m : ℕ)) <
        meanDeficit p m (log 2 / B) (c * p ^ m)) : 59 * d < j := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have pos : 0 < B := by rw [hB]; positivity
  have unit : B = 16 * (d * p ^ m) := by rw [hB, mul_assoc]
  have shift : D * p ^ m = (l + 3) * B := by rw [hD, hB]; ring
  obtain ⟨_, cost⟩ := window_cost (by positivity) few
  rw [pole_charge hm pos shift] at cost
  have low := three_interval_gain (p := p) hm pos unit
    (L := (D + i) * p ^ m + 1) (by rw [← shift, add_mul]; omega)
  have paid : 27 * (d * p ^ m) + B < c * p ^ m - ((D + i) * p ^ m + 1) :=
    by exact_mod_cast (add_le_add_left low (B : ℝ≥0∞)).trans_lt cost
  have degree := Nat.mul_lt_mul_of_pos_right deg (show 0 < p ^ m by positivity)
  rw [add_mul, add_mul] at degree
  rw [add_mul] at paid
  apply Nat.lt_of_mul_lt_mul_right (a := p ^ m)
  rw [mul_assoc]
  omega

/-- Any slope certificate with the common shift needs l+3 > 59(n+2)/16.
Even with a zero chart error, the loss of degree in this test remains. -/
theorem shifted_depth {d n : ℕ} (cost : 59 * d < j)
    (slope : j * (n + 2) ≤ 16 * d * (l + 3)) : 59 * (n + 2) < 16 * (l + 3) := by
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  nlinarith only [slope, Nat.mul_lt_mul_of_pos_right cost (show 0 < n + 2 by omega)]

/-- The two independent factors of Witt depth in the raw threshold.
This applies with either scale multiplier, and even with multiplier one. -/
theorem raw_threshold_floor {X R : ℕ} (hX : 2 ≤ X) (hR : 1 ≤ R)
    (hm : m = 2 ^ l) :
    2 ^ 2 ^ (2 * l + 1) ≤ (X ^ (2 * m + 7)) ^ (R * (m + 1)) := by
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left hX _).trans (Nat.pow_le_pow_right (by omega) ?_)
  rw [pow_succ', mul_comm 2 l, pow_mul, ← hm]
  have lower := Nat.le_mul_of_pos_left (m + 1) hR
  nlinarith [Nat.mul_le_mul_left (2 * m + 7) lower]

#print axioms three_interval_gain
#print axioms pole_charge
#print axioms shifted_count_obstruction
#print axioms shifted_depth
#print axioms raw_threshold_floor
end InternalEngine
