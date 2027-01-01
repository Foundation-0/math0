import CliqueFreeReduction

/- Coordinate optimization on the nonnegative orthant. The logarithm
   inequality also handles the boundary of the cube without derivatives. -/

namespace OAI.CliqueFreeLog
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cross (w q : V → ℝ) : ℝ :=
  ∑ v, w v * ∑ x ∈ G.neighborFinset v, q x

theorem cross_symm (w q : V → ℝ) : cross G w q = cross G q w := by
  simp only [cross, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
    Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [G.adj_comm y x, mul_comm]

private theorem cross_update [DecidableEq V] (w q : V → ℝ) (v : V) (t : ℝ) :
    cross G (Function.update w v t) q =
      cross G w q + (t - w v) * ∑ x ∈ G.neighborFinset v, q x := by
  unfold cross
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single v]
  · simp [sub_mul]
  · intro y _ hy
    simp [Function.update_of_ne hy]
  · simp

private theorem update_value [DecidableEq V] (w : V → ℝ) (v : V) (t : ℝ) :
    let s := ∑ x ∈ G.neighborFinset v, w x
    potential G (Function.update w v t) - potential G w =
      (t - t * Real.log t - t * s) - (w v - w v * Real.log (w v) - w v * s) := by
  let q := Function.update w v t
  have hq : ∑ x ∈ G.neighborFinset v, q x = ∑ x ∈ G.neighborFinset v, w x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact Function.update_of_ne (show x ≠ v by
      intro he
      exact G.notMem_neighborFinset_self v (he ▸ hx)) _ _
  have he : cross G q q = cross G w w + 2 * (t - w v) * ∑ x ∈ G.neighborFinset v, w x := by
    rw [show cross G q q = _ from cross_update G w q v t, hq, cross_symm G w q,
      show cross G q w = _ from cross_update G w w v t]
    ring
  let f (x : ℝ) := x - x * Real.log x
  have hf : (∑ x, f (q x)) - (∑ x, f (w x)) = f t - f (w v) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
    · simp [q]
    · intro x _ hx
      simp [q, Function.update_of_ne hx]
    · simp
  change ((∑ x, f (q x)) - cross G q q / 2) - ((∑ x, f (w x)) - cross G w w / 2) =
    (f t - t * _) - (f (w v) - w v * _)
  rw [he]
  linarith

private theorem improve [DecidableEq V] (w : V → ℝ) (v : V) (hw : 0 ≤ w v)
    (h : w v ≠ Real.exp (-(∑ x ∈ G.neighborFinset v, w x))) :
    potential G w <
      potential G (Function.update w v (Real.exp (-(∑ x ∈ G.neighborFinset v, w x)))) := by
  let s := ∑ x ∈ G.neighborFinset v, w x
  let t := Real.exp (-s)
  have ht : 0 < t := Real.exp_pos _
  have hl : Real.log t = -s := Real.log_exp _
  apply sub_pos.mp
  rw [update_value]
  change 0 < (t - t * Real.log t - t * s) - (w v - w v * Real.log (w v) - w v * s)
  rw [hl]
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz]
    linarith
  · have hi := Real.log_lt_sub_one_of_pos (div_pos ht hp)
      (fun he => h ((div_eq_one_iff_eq hp.ne').mp he).symm)
    rw [Real.log_div ht.ne' hp.ne', hl] at hi
    have hh := mul_lt_mul_of_pos_right hi hp
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hh
    linarith

theorem stationary (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) (v : V) :
    w v = Real.exp (-(∑ x ∈ G.neighborFinset v, w x)) := by
  classical
  by_contra h
  apply (improve G w v (hw.1 v) h).not_ge
  apply hm
  have hs : 0 ≤ ∑ x ∈ G.neighborFinset v, w x := Finset.sum_nonneg fun x _ => hw.1 x
  constructor
  · intro x
    rw [Function.update_apply]
    split
    · exact (Real.exp_pos _).le
    · exact hw.1 x
  · intro x
    rw [Function.update_apply]
    split
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    · exact hw.2 x

theorem global_max (w : V → ℝ) (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) :
    ∀ q : V → ℝ, 0 ≤ q → potential G q ≤ potential G w := by
  classical
  suffices ∀ S : Finset V, ∀ q : V → ℝ, 0 ≤ q → (∀ x ∉ S, q x ≤ 1) →
      potential G q ≤ potential G w from fun q hq => this Finset.univ q hq (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro q hq h
    exact hm ⟨hq,fun x => h x (by simp)⟩
  | @insert v S _ ih =>
    intro q hq h
    by_cases hb : q v ≤ 1
    · apply ih q hq
      intro x hx
      by_cases he : x = v
      · exact he ▸ hb
      · exact h x (by simp [he,hx])
    have hs : 0 ≤ ∑ x ∈ G.neighborFinset v, q x := Finset.sum_nonneg fun x _ => hq x
    have ht := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    refine (improve G q v (hq v) (fun e => hb (e.symm ▸ ht))).le.trans (ih _ ?_ ?_)
    · intro x
      rw [Function.update_apply]
      split
      · exact (Real.exp_pos _).le
      · exact hq x
    · intro x hx
      rw [Function.update_apply]
      split
      · exact ht
      · exact h x (by simp_all)

private theorem cross_diff (w q : V → ℝ) :
    cross G (q-w) (q-w) = cross G q q - 2 * cross G q w + cross G w w := by
  have h (a : V → ℝ) : cross G (q-w) a = cross G q a - cross G w a := by
    simp only [cross, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h, cross_symm G q (q-w), cross_symm G w (q-w), h, h, cross_symm G w q]
  ring

/-- The exact variational identity, valid even when q has zero coordinates. -/
theorem variation (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) (q : V → ℝ) :
    potential G w - potential G q =
      (∑ v, (q v * Real.log (q v / w v) - q v + w v)) + cross G (q-w) (q-w) / 2 := by
  have hw' (v : V) : 0 < w v := by rw [stationary G w hw hm v]; exact Real.exp_pos _
  have hs (v : V) : Real.log (w v) = -(∑ x ∈ G.neighborFinset v, w x) := by
    rw [stationary G w hw hm v, Real.log_exp]
  have hh (v : V) :
      q v * Real.log (q v / w v) - q v + w v =
        (w v - w v * Real.log (w v)) - (q v - q v * Real.log (q v)) -
          w v * (∑ x ∈ G.neighborFinset v, w x) + q v * ∑ x ∈ G.neighborFinset v, w x := by
    by_cases hq : q v = 0
    · rw [hq, hs]
      ring
    · rw [Real.log_div hq (hw' v).ne', hs]
      ring
  rw [cross_diff]
  simp only [hh, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold potential cross
  simp only [Finset.sum_sub_distrib]
  ring

theorem variation_nonneg (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) (q : V → ℝ) (hq : 0 ≤ q) :
    0 ≤ (∑ v, (q v * Real.log (q v / w v) - q v + w v)) + cross G (q-w) (q-w) / 2 := by
  rw [← variation G w hw hm q]
  exact sub_nonneg.mpr (global_max G w hm q hq)

/-- Cut down to any subset by setting all removed coordinates to zero. -/
theorem cut_loss (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) (A : Set V) [DecidablePred (· ∈ A)] :
    let q : V → ℝ := fun x => if x ∈ A then w x else 0
    let z : V → ℝ := fun x => if x ∈ A then 0 else w x
    potential G w - potential G q = (∑ v, z v) + cross G z z / 2 := by
  intro q z
  have he : q - w = -z := by
    funext v
    by_cases h : v ∈ A <;> simp [q,z,h]
  have hv (v : V) : q v * Real.log (q v / w v) - q v + w v = z v := by
    have hn : w v ≠ 0 := by rw [stationary G w hw hm v]; exact (Real.exp_pos _).ne'
    by_cases h : v ∈ A <;> simp [q,z,h,hn]
  rw [variation G w hw hm q, he]
  simp only [hv, cross, Pi.neg_apply, Finset.sum_neg_distrib, neg_mul_neg]

private theorem restrict_sum (A : Set V) [Fintype A] [DecidablePred (· ∈ A)]
    (f : V → ℝ) :
    (∑ x : A, f x.val) = ∑ x, if x ∈ A then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

private theorem potential_induced (A : Set V) [Fintype A] [DecidablePred (· ∈ A)]
    [DecidableRel (G.induce A).Adj] (w : V → ℝ) :
    potential (G.induce A) (fun x => w x.val) =
      potential G (fun x => if x ∈ A then w x else 0) := by
  let q : V → ℝ := fun x => if x ∈ A then w x else 0
  have h (x : A) :
      (∑ y ∈ (G.induce A).neighborFinset x, w y.val) = ∑ y ∈ G.neighborFinset x.val, q y := by
    rw [SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
      Finset.sum_filter, Finset.sum_filter]
    simp only [SimpleGraph.induce_adj]
    rw [restrict_sum A (fun y => if G.Adj x.val y then w y else 0)]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ A <;> simp [q,hy]
  unfold potential
  simp_rw [h]
  rw [restrict_sum A (fun x => w x - w x * Real.log (w x)),
    restrict_sum A (fun x => w x * ∑ y ∈ G.neighborFinset x, q y)]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ A <;> simp [hx]
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ A <;> simp [hx,q]

def inside (w : V → ℝ) (v : V) (x : V) : ℝ := if G.Adj v x then w x else 0

open scoped Classical in
theorem closed_loss (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) (v : V) :
    let s := ∑ x ∈ G.neighborFinset v, w x
    potential G w - potential (G.induce (survivors G v)) (fun x => w x.val) =
      w v + s + w v * s + cross G (inside G w v) (inside G w v) / 2 := by
  let z := inside G w v
  let r := Function.update z v (w v)
  let s := ∑ x ∈ G.neighborFinset v, w x
  have hz : z v = 0 := by simp [z,inside]
  have he : (fun x => if x ∈ survivors G v then (0 : ℝ) else w x) = r := by
    funext x
    by_cases hx : x = v
    · subst x
      simp [r,survivors]
    · simp [r,z,inside,Function.update_of_ne hx,survivors,Ne.symm hx]
  have hs : ∑ x, z x = s := by
    simp [s,z,inside,SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
  have hr : ∑ x, r x = w v + s := by
    have h (x : V) : r x = (if x = v then w x else 0) + z x := by
      by_cases hx : x = v
      · subst x
        simp [r,hz]
      · simp [r,hx]
    simp_rw [h]
    rw [Finset.sum_add_distrib, hs]
    simp
  have h1 : ∑ x ∈ G.neighborFinset v, z x = s := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [z,inside,(G.mem_neighborFinset v x).mp hx]
  have h2 : ∑ x ∈ G.neighborFinset v, r x = s := by
    apply Finset.sum_congr rfl
    intro x hx
    have ha := (G.mem_neighborFinset v x).mp hx
    simp [r,z,inside,ha,ha.ne.symm]
  have hc : cross G r r = cross G z z + 2 * w v * s := by
    rw [show cross G r r = _ from cross_update G z r v (w v), h2, cross_symm G z r,
      show cross G r z = _ from cross_update G z z v (w v), h1, hz]
    ring
  rw [potential_induced, cut_loss G w hw hm, he, hr, hc]
  change w v + s + (cross G z z + 2 * w v * s) / 2 =
    w v + s + w v * s + cross G z z / 2
  ring

theorem mass_bound (w : V → ℝ) (hw : w ∈ Set.Icc (0 : V → ℝ) 1)
    (hm : IsMaxOn (potential G) (Set.Icc 0 1) w) (Δ : ℝ) (hd : 3 ≤ Δ)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    cross G w w ≤ (∑ v, w v) * Real.log Δ := by
  have hp : 0 < Δ := by linarith
  have hl : 1 ≤ Real.log Δ :=
    (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  let s (v : V) := ∑ x ∈ G.neighborFinset v, w x
  have hs : ∑ v, s v ≤ (∑ v, w v) * Δ := by
    have he : (∑ v, s v) = cross G (fun _ => 1) w := by simp [s,cross]
    rw [he, cross_symm, Finset.sum_mul]
    unfold cross
    apply Finset.sum_le_sum
    intro v _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    exact mul_le_mul_of_nonneg_left (hdeg v) (hw.1 v)
  have pos (v : V) : 0 < w v := by rw [stationary G w hw hm v]; exact Real.exp_pos _
  have logw (v : V) : Real.log (w v) = -s v := by
    rw [stationary G w hw hm v, Real.log_exp]
  have low (v : V) : (2 : ℝ) ≤ w v * Δ + s v := by
    have h := Real.log_le_sub_one_of_pos (mul_pos (pos v) hp)
    rw [Real.log_mul (pos v).ne' hp.ne', logw] at h
    linarith
  have hwlow : (Fintype.card V : ℝ) / Δ ≤ ∑ v, w v := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => low v
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul] at h
    rw [div_le_iff₀ hp]
    linarith
  have high (v : V) : w v * s v ≤ w v * Real.log Δ - w v + 1 / Δ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (pos v) hp))
    rw [Real.log_inv, Real.log_mul (pos v).ne' hp.ne', logw] at h
    have hh := mul_le_mul_of_nonneg_left h (pos v).le
    have he : w v * (w v * Δ)⁻¹ = 1 / Δ := by
      have h0 := pos v
      field_simp
    rw [mul_sub, he] at hh
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => high v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one] at h
  change (∑ v, w v * s v) ≤ _
  linarith

/-- Oriented weighted triangles count each triangle six times.
    The cross term counts each edge twice. -/
def TriangleEstimate (r : ℕ) (B : ℝ) : Prop :=
  ∀ {U : Type} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj],
    H.CliqueFree r → ∀ w ∈ Set.Icc (0 : U → ℝ) 1,
    IsMaxOn (potential H) (Set.Icc 0 1) w →
    ∑ v, w v * cross H (inside H w v) (inside H w v) ≤ 3 * B * cross H w w

theorem pruning_of_triangles (r : ℕ) (B : ℝ) (hb : 0 ≤ B) (ht : TriangleEstimate r B) :
    PruningEstimate r (3 + 3 * B / 2) := by
  classical
  intro U _ _ H _ hf Δ hd hdeg w hw hm
  let s (v : U) := ∑ x ∈ H.neighborFinset v, w x
  let t (v : U) := cross H (inside H w v) (inside H w v)
  let L (v : U) := potential H w - potential (H.induce (survivors H v)) (fun x => w x.val)
  have hs (v : U) : 0 ≤ s v := Finset.sum_nonneg fun x _ => hw.1 x
  have hL (v : U) : w v * L v ≤ w v + 2 * (w v * s v) + w v * t v / 2 := by
    have h : L v = w v + s v + w v * s v + t v / 2 := closed_loss H w hw hm v
    rw [h]
    have h0 : 0 ≤ w v := hw.1 v
    have h1 : w v ≤ 1 := hw.2 v
    nlinarith [mul_le_mul_of_nonneg_right h1 h0,
      mul_le_mul_of_nonneg_right h1 (mul_nonneg h0 (hs v))]
  have hc := Finset.sum_le_sum (s := Finset.univ) fun v _ => hL v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hc
  have hl : 1 ≤ Real.log Δ :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have htotal : (∑ v, w v * L v) ≤ ∑ v, w v * ((3 + 3 * B / 2) * Real.log Δ) := by
    rw [← Finset.sum_mul]
    have h1 := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ ∑ v, w v from Finset.sum_nonneg fun v _ => hw.1 v)
    have h2 := mass_bound H w hw hm Δ hd hdeg
    have h3 : (∑ v, w v * t v) ≤ 3 * B * cross H w w := ht H hf w hw hm
    change (∑ v, w v * L v) ≤ (∑ v, w v) + 2 * cross H w w + (∑ v, w v * t v) / 2 at hc
    linarith [mul_le_mul_of_nonneg_left h2 hb]
  obtain ⟨v,_,hv⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htotal
  have hp : 0 < w v := by rw [stationary H w hw hm v]; exact Real.exp_pos _
  have h := le_of_mul_le_mul_left hv hp
  refine ⟨v, ?_⟩
  unfold L at h
  linarith

theorem average_of_triangles (r : ℕ) (B : ℝ) (hb : 0 ≤ B) (ht : TriangleEstimate r B) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ) := by
  exact average_of_pruning r _ (by linarith : 0 < 3 + 3 * B / 2) (pruning_of_triangles r B hb ht)

end
end OAI.CliqueFreeLog
