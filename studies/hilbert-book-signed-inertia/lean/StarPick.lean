import CatZeroCone

/-! A real half-plane inverse Pick kernel as a star Schur complement.
Each coordinate uses four arms, with 4r+3 additional arms orthogonal to all tests. -/
noncomputable section
namespace HilbertBook
open Finset
variable {ι : Type*} [Fintype ι]

abbrev Arms (ι : Type*) [Fintype ι] :=
  (ι × Fin 4) ⊕ Fin (4 * Fintype.card ι + 3)

def corr (x : ι → ℝ) : Arms ι → ℝ
  | .inl (i, _) => -x i
  | .inr _ => 0

def schur {κ : Type*} [Fintype κ] (h : ℝ) (c d : κ → ℝ) : ℝ :=
  h - (∑ i, c i * d i) / 2 +
    (∑ i, c i) * (∑ i, d i) / (2 * ((Fintype.card κ : ℝ) - 2))

def liftTest (x : ι → ℝ) (i : ι) :=
  x i + (8 / (Real.sqrt (8 * Fintype.card ι + 1) + 1)) * ∑ j, x j

theorem liftTest_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ liftTest x i := by
  unfold liftTest
  have : 0 ≤ ∑ j, x j := sum_nonneg fun j _ => hx j
  have := hx i
  positivity

theorem star_residual (x y : ι → ℝ) :
    schur (∑ i, x i * y i) (corr x) (corr y) =
      -(∑ i, x i * y i) +
      8 * (∑ i, x i) * (∑ i, y i) / (8 * Fintype.card ι + 1) := by
  have hs (z : ι → ℝ) : (∑ a, corr z a) = -4 * ∑ i, z i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [corr, ← Finset.mul_sum]
  have hq : (∑ a, corr x a * corr y a) = 4 * ∑ i, x i * y i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [corr, ← Finset.mul_sum]
  have hn : (Fintype.card (Arms ι) : ℝ) - 2 = 8 * Fintype.card ι + 1 := by
    simp [Arms]; ring
  rw [schur, hq, hs, hs, hn]
  field_simp
  ring

theorem star_negative (x y : ι → ℝ) :
    schur (∑ i, liftTest x i * liftTest y i) (corr (liftTest x)) (corr (liftTest y)) =
      -(∑ i, x i * y i) := by
  let r : ℝ := Fintype.card ι
  let t := Real.sqrt (8*r + 1)
  let a := 8 / (t+1)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 8*r+1 := Real.sq_sqrt (by positivity)
  have ha : 1 + r*a = t := by
    unfold a
    field_simp
    linarith
  have hb : 2*a + r*a^2 = 8 := by
    calc
      _ = a * (1 + (1 + r*a)) := by ring
      _ = 8 := by rw [ha, add_comm 1 t]; exact div_mul_cancel₀ _ (by positivity)
  have hs (z : ι → ℝ) : (∑ i, liftTest z i) = t * ∑ i, z i := by
    change (∑ i, (z i + a * ∑ j, z j)) = _
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← ha]
    change (∑ i, z i) + r * (a * ∑ j, z j) = _
    ring
  have hq : (∑ i, liftTest x i * liftTest y i) =
      (∑ i, x i * y i) + 8 * (∑ i, x i) * ∑ j, y j := by
    change (∑ i, (x i + a * ∑ j, x j) * (y i + a * ∑ j, y j)) = _
    simp only [add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul]
    rw [← hb]
    unfold r
    ring
  rw [star_residual, hs, hs, hq]
  change _ + 8 * (t * _) * (t * _) / (8*r+1) = _
  field_simp
  linear_combination 8 * (∑ i, x i) * (∑ i, y i) * ht2

def invProd (ds : List ℝ) (u : ℝ) := (ds.map fun d => (u+d)/(u-d)).prod

def regular (ds : List ℝ) (u : ℝ) := 0 < u ∧ ∀ d ∈ ds, d < u

def feature : (ds : List ℝ) → ℝ → Fin ds.length → ℝ
  | [], _ => Fin.elim0
  | d :: ds, u => Fin.cons (Real.sqrt (2*d)/(u-d)) (fun i => (u+d)/(u-d) * feature ds u i)

theorem feature_formula (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
      (∀ u, regular ds u → ∀ i, 0 ≤ feature ds u i) ∧
      ∀ u v, regular ds u → regular ds v →
        (1 - invProd ds u * invProd ds v) / (u+v) = -(∑ i, feature ds u i * feature ds v i) := by
  induction ds with
  | nil =>
    simp [invProd]
  | cons d ds ih =>
    have hp := hd d List.mem_cons_self
    obtain ⟨hg, he⟩ := ih (fun b h => hd b (List.mem_cons_of_mem _ h))
    have tail (u) (h : regular (d :: ds) u) : regular ds u :=
      ⟨h.1, fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩
    constructor
    · intro u hu i
      have h := sub_pos.mpr (hu.2 d List.mem_cons_self)
      have hu' := hu.1
      cases i using Fin.cases with
      | zero => simp only [feature, Fin.cons_zero]; positivity
      | succ j =>
        simp only [feature, Fin.cons_succ]
        exact mul_nonneg (by positivity) (hg _ (tail _ hu) j)
    · intro u v hu hv
      have h := sub_pos.mpr (hu.2 d List.mem_cons_self)
      have k := sub_pos.mpr (hv.2 d List.mem_cons_self)
      have l := add_pos hu.1 hv.1
      have e (w) : invProd (d :: ds) w = (w+d)/(w-d) * invProd ds w := by simp [invProd]
      simp only [feature, List.length_cons, e, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hm : (∑ i, ((u+d)/(u-d) * feature ds u i) * ((v+d)/(v-d) * feature ds v i)) =
          ((u+d)/(u-d) * ((v+d)/(v-d))) * ∑ i, feature ds u i * feature ds v i := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hm, neg_add, ← mul_neg _ (∑ i, feature ds u i * feature ds v i), ← he u v (tail _ hu) (tail _ hv)]
      field_simp
      rw [Real.sq_sqrt (show 0 ≤ d*2 by positivity)]
      ring

/-- On a common positive ray all features of the inverse product have one sign. -/
theorem inverse_features (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
    ∃ f : ℝ → Fin ds.length → ℝ,
      (∀ u, regular ds u → ∀ i, 0 ≤ f u i) ∧
      ∀ u v, regular ds u → regular ds v →
        (1 - invProd ds u * invProd ds v) / (u+v) = -(∑ i, f u i * f v i) :=
  ⟨feature ds, feature_formula ds hd⟩

/-- Entrywise representation, simultaneously on the whole ray, with no change
of basis in the sample variables. -/
theorem inverse_pick_star (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
    ∃ y : ℝ → Fin ds.length → ℝ,
      (∀ u, regular ds u → ∀ i, 0 ≤ y u i) ∧
      ∀ u v, regular ds u → regular ds v →
        schur (∑ i, y u i * y v i) (corr (y u)) (corr (y v)) =
          (1 - invProd ds u * invProd ds v) / (u+v) := by
  obtain ⟨f, hf, he⟩ := inverse_features ds hd
  exact ⟨fun u => liftTest (f u), fun u hu => liftTest_nonneg (hf u hu),
    fun u v hu hv => (star_negative (f u) (f v)).trans (he u v hu hv).symm⟩

#print axioms star_negative
#print axioms inverse_pick_star
end HilbertBook

namespace HilbertBook
noncomputable section
variable {κ : Type*} [Fintype κ]

def starSolve (d : κ → ℝ) (i : κ) :=
  d i / 2 - (∑ j, d j) / (2 * ((Fintype.card κ : ℝ) - 2))

/-- Multiplication by 2I - 11ᵀ after solving gives the right hand side. -/
theorem starSolve_right (hn : 2 < Fintype.card κ) (d : κ → ℝ) (i : κ) :
    2 * starSolve d i - (∑ j, starSolve d j) = d i := by
  have hk : 0 < (Fintype.card κ : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  unfold starSolve
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem schur_eq (h : ℝ) (c d : κ → ℝ) :
    schur h c d = h - ∑ i, c i * starSolve d i := by
  simp only [schur, starSolve, mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_mul]
  ring

/-- A joint flat test of squared norm r with all correlations in [-1,0]
cannot have strictly negative residual unless there are at least 8r+3 arms. -/
theorem sharp_arms (r : ℕ) (c : κ → ℝ) (hn : 2 < Fintype.card κ)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 0) (h : schur r c c < 0) :
    8*r + 3 ≤ Fintype.card κ := by
  have hk : 0 < (Fintype.card κ : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have hu : (∑ i, c i * c i) ≤ -(∑ i, c i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [(hc i).1, (hc i).2]
  have he : (8 : ℝ) * r < (Fintype.card κ : ℝ) - 2 := by
    by_contra! hl
    rw [schur, ← lt_sub_iff_add_lt', zero_sub, div_lt_iff₀ (by positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_right hu hk.le, mul_le_mul_of_nonneg_right hl hk.le,
      sq_nonneg (2 * (∑ i, c i) + ((Fintype.card κ : ℝ) - 2))]
  have : 8*r + 2 < Fintype.card κ := by exact_mod_cast (lt_sub_iff_add_lt.mp he)
  omega

#print axioms starSolve_right
#print axioms schur_eq
#print axioms sharp_arms
end
end HilbertBook

namespace HilbertBook
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- The whole test orthant has negative definite Schur form. -/
theorem orthant_negative (x : ι → ℝ) (hx : x ≠ 0) :
    schur (∑ i, x i * x i) (corr x) (corr x) < 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have hp : 0 < ∑ i, x i * x i :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) x
  simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq] at h
  rw [star_residual, neg_add_lt_iff_lt_add, add_zero, div_lt_iff₀ (by positivity)]
  nlinarith

theorem arm_count : Fintype.card (Arms ι) = 8 * Fintype.card ι + 3 := by
  simp [Arms]; omega

#print axioms orthant_negative
#print axioms arm_count
end
end HilbertBook
