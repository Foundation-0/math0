import CatZeroCone

noncomputable section
namespace HilbertBook.Barrier
open Finset
variable {ι α : Type*} [Fintype ι] [Fintype α]

def score (k : ℝ) (c : ι → ℝ) := k * (∑ i, (c i)^2) - (∑ i, c i)^2

theorem shift {k h : ℝ} (hk : 0 < k) (hn : (Fintype.card ι : ℝ) = k+2)
    (c d : ι → ℝ) (hs : (∑ i, c i) = -(∑ i, d i) - k*h)
    (hb : ∀ i, (c i)^2 ≤ (d i + h)^2) :
    score k c ≤ score k d + 2*k*h^2 := by
  have hu := sum_le_sum (s := univ) (fun i _ => hb i)
  simp only [add_sq, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← mul_sum, hn] at hu
  unfold score
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_left hu hk.le]

theorem col_shift (c : ι → ℝ) (opp : ∀ i j, i ≠ j → c i + c j ≤ 0)
    {k : ℝ} (hn : (Fintype.card ι : ℝ) = k+2) :
    ∃ (h : ℝ) (d : ι → ℝ), 0 ≤ h ∧ (∀ i, 0 ≤ d i) ∧
      (∀ i, |c i| = d i + h) ∧ (∑ i, c i) = -(∑ i, d i) - k*h := by
  classical
  by_cases e : ∃ i, 0 < c i
  · obtain ⟨j,hj⟩ := e
    let d := fun i => |c i| - c j
    refine ⟨c j,d,hj.le,?_,fun i => by simp [d],?_⟩
    · intro i
      by_cases eq : i = j
      · simpa [d,eq] using le_abs_self (c j)
      · exact sub_nonneg.mpr (by linarith [opp i j eq, neg_le_abs (c i)])
    · have he (i) : c i = -d i - c j + (if i = j then 2 * c j else 0) := by
        by_cases eq : i = j
        · simp [eq,d,abs_of_pos hj]; ring
        · have hu : c i ≤ 0 := by linarith [opp i j eq]
          simp [d,eq,abs_of_nonpos hu]
      calc
        _ = ∑ i, (-d i - c j + (if i = j then 2 * c j else 0)) :=
          sum_congr rfl fun i _ => he i
        _ = _ := by simp [sum_add_distrib, sum_sub_distrib, hn]; ring
  · push Not at e
    exact ⟨0, fun i => -c i, le_rfl, fun i => neg_nonneg.mpr (e i),
      fun i => by simp [abs_of_nonpos (e i)], by simp⟩

theorem row_bound {s R : ℝ} (hs : 0 < s) (hr : (Fintype.card α : ℝ) = s^2)
    (x : α → ℝ) (hx : ∀ j, 0 ≤ x j) (hR : 0 ≤ R) (he : (∑ j, x j^2) ≤ R^2) :
    s * (∑ j, x j^2) + (∑ j, x j)^2 ≤ (s+1)*R*(∑ j, x j) := by
  let t := Real.sqrt (∑ j, x j^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hq : t^2 = ∑ j, x j^2 := Real.sq_sqrt (by positivity)
  have hm := sum_nonneg (s := univ) fun j _ => hx j
  have h1 : t ≤ ∑ j, x j := by
    rw [← sq_le_sq₀ ht hm, hq]
    exact sum_sq_le_sq_sum_of_nonneg fun j _ => hx j
  have h2 : (∑ j, x j) ≤ s*t := by
    rw [← sq_le_sq₀ hm (by positivity), mul_pow, hq, ← hr, ← card_univ]
    exact sq_sum_le_card_mul_sum_sq
  have h3 : t ≤ R := by rwa [← sq_le_sq₀ ht hR, hq]
  rw [← hq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (show 0 ≤ s+1 by positivity)) hm]

theorem optimize {k s A R T V W : ℝ} (hk : 0 < k) (hs : 1 ≤ s)
    (ha : 0 ≤ A) (hr : R^2 = 1 - A) (hks : k ≤ 8*s)
    (hv : V ≤ (s+1)*R*T) (hw : T^2 ≤ s^2*W) :
    k*V - (s*W + T^2) + 2*k*(s+s^2)*A ≤ 2*k*s^2*(s+1) := by
  have hs' : 0 < s := by linarith
  have ht : k*V - (s*W+T^2) ≤ k^2*s*(s+1)*R^2/4 := by
    apply le_of_mul_le_mul_left _ hs'
    linarith only [hw, mul_le_mul_of_nonneg_left hv (mul_pos hk hs').le,
      mul_nonneg (show 0 ≤ s+1 by positivity) (sq_nonneg (k*s*R-2*T))]
  have hb : k^2*s*(s+1)*R^2/4 ≤ 2*k*s^2*(s+1)*R^2 := by
    linarith only [mul_le_mul_of_nonneg_right hks (show 0 ≤ k*s*(s+1)*R^2 by positivity)]
  have hc := ht.trans hb
  rw [hr] at hc
  linarith only [hc, mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2*k*s*(s+1)*A by positivity)]

/-- A trace bound plus a single diagonal-direction bound force the threshold.
Here c is indexed first by test axis and then by arm. -/
theorem combined_barrier {k s : ℝ} (hk : 0 < k) (hs : 1 ≤ s)
    (hn : (Fintype.card ι : ℝ) = k+2) (hr : (Fintype.card α : ℝ) = s^2)
    (c : α → ι → ℝ) (box : ∀ i, (∑ j, c j i ^ 2) ≤ 1)
    (opp : ∀ j i l, i ≠ l → c j i + c j l ≤ 0)
    (diag : 2*k*s^2 < ∑ j, score k (c j))
    (joint : 2*k*s^2 < score k (fun i => ∑ j, c j i)) : 8*s < k ∧
      (12 ≤ s^2 → 2*s^2 < (k+2-2*s^2)*(s^2-2*s-1)) := by
  classical
  have hs' : 0 < s := by linarith
  have : Nonempty ι := Fintype.card_pos_iff.mp (by exact_mod_cast
    (show 0 < (Fintype.card ι : ℝ) by linarith))
  choose h d hh hd he hsum using fun j => col_shift (c j) (opp j) hn
  let A := ∑ j, h j^2
  let H := ∑ j, h j
  let R := Real.sqrt (1-A)
  let t := fun i => ∑ j, d j i
  let T := ∑ i, t i
  let W := ∑ j, (∑ i, d j i)^2
  let V := s * (∑ j, ∑ i, d j i^2) + ∑ i, t i^2
  have ha : 0 ≤ A := by unfold A; positivity
  have hdq (i) : (∑ j, d j i^2) + A ≤ 1 := by
    unfold A
    rw [← sum_add_distrib]
    apply le_trans _ (box i)
    refine sum_le_sum fun j _ => ?_
    rw [← sq_abs (c j i), he]
    nlinarith only [mul_nonneg (hd j i) (hh j)]
  have har : 0 ≤ 1 - A := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    linarith [hdq i, show 0 ≤ ∑ j, d j i^2 by positivity]
  have hR : R^2 = 1-A := Real.sq_sqrt har
  have hdiag : (∑ j, score k (c j)) ≤ (∑ j, score k (d j)) + 2*k*A := by
    unfold A
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => shift hk hn _ _ (hsum j) (fun i => ?_)
    rw [← sq_abs (c j i), he]
  have hsingle : score k (fun i => ∑ j, c j i) ≤ score k t + 2*k*H^2 := by
    apply shift hk hn
    · unfold t H
      rw [sum_comm]
      simp_rw [hsum]
      rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_comm (f := d)]
    · intro i
      rw [← sq_abs (∑ j, c j i)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc
        _ ≤ ∑ j, |c j i| := abs_sum_le_sum_abs _ _
        _ = t i + H := by simp only [he, sum_add_distrib, t, H]
  have hv : V ≤ (s+1)*R*T := by
    unfold V T t
    rw [sum_comm (f := fun j i => d j i ^ 2), mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => row_bound hs' hr (fun j => d j i)
      (fun j => hd j i) (Real.sqrt_nonneg _) ?_
    rw [hR]; linarith [hdq i]
  have hw : T^2 ≤ s^2*W := by
    unfold T t W
    rw [sum_comm, ← hr, ← card_univ]
    exact sq_sum_le_card_mul_sum_sq
  have hH : H^2 ≤ s^2*A := by
    rw [← hr, ← card_univ]
    exact sq_sum_le_card_mul_sum_sq
  have hid : s * (∑ j, score k (d j)) + score k t = k*V-(s*W+T^2) := by
    unfold score V W T
    rw [sum_sub_distrib, ← mul_sum]
    ring
  have base : 8*s < k := by
    by_contra! hks
    have hu := optimize hk hs ha hR hks hv hw
    linarith only [hu, hid, mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*k by positivity),
      mul_lt_mul_of_pos_left (diag.trans_le hdiag) hs', joint.trans_le hsingle]
  refine ⟨base, fun h12 => ?_⟩
  let b := k+2-2*s^2
  by_contra! bad
  change b*(s^2-2*s-1) ≤ 2*s^2 at bad
  have hs3 : 3 ≤ s := by nlinarith
  have hpos : 0 < s^2-2*s-1 := by nlinarith
  have hbs : b ≤ 2*s := by
    apply le_of_mul_le_mul_right _ hpos
    apply bad.trans
    have e : 0 ≤ s^2-3*s-1 := by nlinarith [sq_nonneg (s-3)]
    linarith only [mul_nonneg hs'.le e]
  have hbad : 0 ≤ (b+2*s)^2-k*b := by
    unfold b at *
    linarith only [bad]
  have htot : (∑ j, ∑ i, d j i^2) ≤ (k+2)*R^2 := by
    rw [sum_comm, ← hn, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun i _ => by rw [hR]; linarith [hdq i]
  have hd' := diag.trans_le hdiag
  have hj' := joint.trans_le hsingle
  have hm := mul_nonneg (show 0 ≤ s^2-1 by linarith) (mul_nonneg hk.le ha)
  have hf : T^2+2*k*s*(s*R)^2 < k*(s*R)*T := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ s+1 by positivity)
    have hu := mul_lt_mul_of_pos_left hd' hs'
    have hv' := mul_le_mul_of_nonneg_left hv hk.le
    have hH' := mul_le_mul_of_nonneg_left hH hk.le
    simp only [mul_pow,hR]
    linarith only [mul_lt_mul_of_pos_left hu hs', mul_lt_mul_of_pos_left hj' hs',
      mul_le_mul_of_nonneg_left hv' hs'.le, mul_le_mul_of_nonneg_left hH' hs'.le,
      mul_nonneg (sq_nonneg s) hm, hw, congrArg (fun x => s*x) hid]
  have ht' : T^2 < k*b*(s*R)^2 := by
    unfold score at hd'
    rw [sum_sub_distrib, ← mul_sum] at hd'
    change 2*k*s^2 < k*_ - W + 2*k*A at hd'
    unfold b
    rw [mul_pow,hR]
    rw [hR] at htot
    linarith only [hw, mul_lt_mul_of_pos_left hd' (sq_pos_of_pos hs'),
      mul_le_mul_of_nonneg_left htot (show 0 ≤ k*s^2 by positivity), mul_nonneg (sq_nonneg s) hm]
  have hb : 0 < b := by
    by_contra! h
    linarith [sq_nonneg T, mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le h)
      (sq_nonneg (s*R))]
  linarith only [mul_lt_mul_of_pos_left hf (show 0 < 2*(b+2*s) by positivity),
    mul_le_mul_of_nonneg_left ht'.le (show 0 ≤ k-2*(b+2*s) by linarith),
    mul_nonneg hk.le (sq_nonneg (T-(b+2*s)*(s*R))),
    mul_nonneg (mul_nonneg hk.le hbad) (sq_nonneg (s*R))]

#print axioms combined_barrier

theorem signed_barrier_aux {k s : ℝ} (hk : 0 < k) (hs : 1 ≤ s)
    (hn : (Fintype.card ι : ℝ) = k+2) (hr : (Fintype.card α : ℝ) = s^2)
    (c : α → ι → ℝ) (box : ∀ i, (∑ j, c j i ^ 2) ≤ 1)
    (opp : ∀ j i l, i ≠ l → c j i + c j l ≤ 0)
    (diag : 2*k*s^2 < ∑ j, score k (c j))
    (joint : 2*k*s^2 < score k (fun i => ∑ j, c j i)) : 8*s < k := by
  exact (combined_barrier hk hs hn hr c box opp diag joint).1

def residual (q : ℝ) (c : ι → ℝ) : ℝ :=
  q - (∑ i, c i ^ 2)/2 + (∑ i, c i)^2 / (2 * ((Fintype.card ι : ℝ) - 2))

theorem score_of_neg {q : ℝ} {c : ι → ℝ} {k : ℝ} (hk : 0 < k)
    (hn : (Fintype.card ι : ℝ) = k + 2) (neg : residual q c < 0) :
    2*k*q < score k c := by
  rw [residual, hn, add_sub_cancel_right] at neg
  field_simp at neg
  unfold score
  linarith

theorem signed_barrier [Nonempty α] (hn : 2 < Fintype.card ι)
    (c : α → ι → ℝ) (box : ∀ i, (∑ j, c j i ^ 2) ≤ 1)
    (opp : ∀ j i l, i ≠ l → c j i + c j l ≤ 0)
    (diag : ∀ j, residual 1 (c j) < 0)
    (joint : residual (Fintype.card α) (fun i => ∑ j, c j i) < 0) :
    2 + 8 * Real.sqrt (Fintype.card α) < (Fintype.card ι : ℝ) := by
  let k := (Fintype.card ι : ℝ) - 2
  have hk : 0 < k := sub_pos.mpr (by exact_mod_cast hn)
  have he : (Fintype.card ι : ℝ) = k + 2 := (sub_add_cancel _ _).symm
  have hs : (1:ℝ) ≤ Real.sqrt (Fintype.card α) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos (α := α)
  have hr := (Real.sq_sqrt (show 0 ≤ (Fintype.card α : ℝ) by positivity)).symm
  have hu := sum_lt_sum_of_nonempty univ_nonempty fun j _ => score_of_neg hk he (diag j)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, mul_comm, hr] at hu
  have hj := score_of_neg hk he joint
  rw [hr] at hj
  have hh := signed_barrier_aux hk hs he hr c box opp hu hj
  linarith

#print axioms signed_barrier
end HilbertBook.Barrier

namespace HilbertBook.Barrier
open CatZeroCone
open scoped RealInnerProductSpace

/-- For a unit arm, linearity of its pairing on a flat orthant gives
the row bound by applying Reshetnyak to the positive and negative parts. -/
theorem flat_row {α X : Type*} [Fintype α] [CatZeroCone X]
    (u : X) (hu : ‖u‖ = 1) (c : α → ℝ)
    (Y : (α → ℝ) → X)
    (iso : ∀ x y, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
      dist (Y x) (Y y)^2 = ∑ j, (x j - y j)^2)
    (linear : ∀ x, (∀ j, 0 ≤ x j) → ⟪u, Y x⟫ = ∑ j, x j * c j) :
    (∑ j, c j^2) ≤ 1 := by
  let p := fun j => max (c j) 0
  let m := fun j => max (-c j) 0
  have hp (j) : 0 ≤ p j := le_max_right _ _
  have hm (j) : 0 ≤ m j := le_max_right _ _
  have he (j) : p j - m j = c j := by unfold p m; grind
  have h := inner_sub_inner_le u (Y p) (Y m)
  rw [hu, one_mul, linear p hp, linear m hm, ← Finset.sum_sub_distrib] at h
  simp only [← sub_mul, he, ← sq] at h
  have hq := iso p m hp hm
  simp only [he] at hq
  by_contra! hn
  nlinarith

/-- The cone version uses just a flat orthant with linear arm pairings. -/
theorem cone_barrier {ι α X : Type*} [Fintype ι] [Fintype α] [Nonempty α] [CatZeroCone X]
    (hn : 2 < Fintype.card ι) (u : ι → X) (unit : ∀ i, ‖u i‖ = 1)
    (op : ∀ i l, i ≠ l → u i ∔ u l = 0) (c : α → ι → ℝ)
    (Y : (α → ℝ) → X)
    (iso : ∀ x y, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
      dist (Y x) (Y y)^2 = ∑ j, (x j - y j)^2)
    (linear : ∀ i x, (∀ j, 0 ≤ x j) → ⟪u i, Y x⟫ = ∑ j, x j * c j i)
    (diag : ∀ j, residual 1 (c j) < 0)
    (joint : residual (Fintype.card α) (fun i => ∑ j, c j i) < 0) :
    2 + 8 * Real.sqrt (Fintype.card α) < (Fintype.card ι : ℝ) := by
  classical
  refine signed_barrier hn c (fun i => flat_row (u i) (unit i) _ Y iso (linear i)) ?_ diag joint
  intro j i l hil
  let e := fun m => if m = j then (1 : ℝ) else 0
  have he (m) : 0 ≤ e m := by unfold e; split <;> norm_num
  have h := inner_add_inner_le (Y e) (u i) (u l)
  rw [op i l hil, CatZeroCone.inner_zero_right, CatZeroCone.inner_comm (Y e),
    CatZeroCone.inner_comm (Y e), linear i e he, linear l e he] at h
  simpa [e] using h

#print axioms cone_barrier
end HilbertBook.Barrier
