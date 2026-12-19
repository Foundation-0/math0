import Mathlib.Topology.Order.LiminfLimsup
import Erdos155Partial

/-!
# Adaptive windows for the Sidon maximum

Count the ranks j crossed by each interval [n,n+w(n)]. For each fixed
rank the earliest crossing confines all later crossings to its window.
This works for arbitrary widths, with no regularity in n.
-/

open Erdos155Partial Finset Filter
open scoped Topology

namespace Density

theorem mono : Monotone F := by
  intro i j hij
  obtain ⟨B,hb,hs,hc⟩ := exists_F i
  rw [← hc]
  exact card_le_F (hb.trans (Icc_subset_Icc le_rfl hij)) hs

/-- The rank j stands for moving from cardinality j to j+1. -/
private noncomputable def hits (U X : ℕ) (w : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (Ioc U X).filter (fun n => j ∈ Ico (F n) (F (n+w n)))

private theorem first {U X : ℕ} {w : ℕ → ℕ} {j : ℕ}
    (hne : (hits U X w j).Nonempty) :
    ∃ m ∈ Ioc U X, F m ≤ j ∧ (hits U X w j).card ≤ w m := by
  let m := (hits U X w j).min' hne
  obtain ⟨hm,hmj⟩ := mem_filter.mp (show m ∈ hits U X w j from min'_mem _ _)
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hmj
  have hsub : hits U X w j ⊆ Ico m (m+w m) := by
    intro n hn
    refine mem_Ico.mpr ⟨min'_le _ _ hn, ?_⟩
    have hnj := (mem_Ico.mp (mem_filter.mp hn).2).1
    exact lt_of_not_ge (fun h => (mono h |>.trans hnj).not_gt hhi)
  refine ⟨m,hm,hlo,?_⟩
  simpa using card_le_card hsub

private theorem count {U X K : ℕ} {w : ℕ → ℕ}
    (hK : ∀ n ∈ Ioc U X, w n ≤ K) :
    (∑ n ∈ Ioc U X, (F (n+w n)-F n)) =
      ∑ j ∈ Ico (F U) (F (X+K)), (hits U X w j).card := by
  unfold hits
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro n hn
  have hs := mem_Ioc.mp hn
  have hsub : Ico (F n) (F (n+w n)) ⊆ Ico (F U) (F (X+K)) :=
    Ico_subset_Ico (mono hs.1.le) (mono (Nat.add_le_add hs.2 (hK n hn)))
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, Nat.card_Ico]

private theorem rank_sum (l r : ℕ) :
    2 * (∑ j ∈ Ico l r, j) = (r-l)*(r+l-1) := by
  rw [sum_Ico_eq_sum_range, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  by_cases hlr : l < r
  · have he : r+l-1 = 2*l+(r-l-1) := by omega
    rw [he]
    nlinarith only [sum_range_id_mul_two (r-l)]
  · simp [Nat.sub_eq_zero_of_le (not_lt.mp hlr)]

private theorem twice (U X : ℕ) (w : ℕ → ℕ) :
    2*((Ioc U X).filter (fun n => F n + 2 ≤ F (n+w n))).card ≤
      ∑ n ∈ Ioc U X, (F (n+w n)-F n) := by
  rw [card_filter, mul_sum]
  apply sum_le_sum
  intro n _
  split <;> omega

/-- Finite adaptive-window bound, including the cap on double jumps. -/
theorem adaptive {U X K a b D : ℕ} (w : ℕ → ℕ)
    (hK : ∀ n ∈ Finset.Ioc U X, w n ≤ K)
    (hw : ∀ n ∈ Finset.Ioc U X, b*w n ≤ a*F n+D) :
    2*b*(∑ n ∈ Finset.Ioc U X, (F (n+w n)-F n)) ≤
      (F (X+K)-F U)*(a*(F (X+K)+F U-1)+2*D) ∧
    4*b*((Finset.Ioc U X).filter (fun n => F n + 2 ≤ F (n+w n))).card ≤
      (F (X+K)-F U)*(a*(F (X+K)+F U-1)+2*D) := by
  have hbound (j : ℕ) : b*(hits U X w j).card ≤ a*j+D := by
    by_cases he : (hits U X w j).Nonempty
    · obtain ⟨m,hm,hj,hc⟩ := first he
      exact (Nat.mul_le_mul_left b hc).trans ((hw m hm).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left a hj) D))
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hsum := sum_le_sum (s := Ico (F U) (F (X+K))) (fun j _ => hbound j)
  rw [← mul_sum, ← count hK, sum_add_distrib, ← mul_sum, sum_const,
    Nat.card_Ico, smul_eq_mul] at hsum
  constructor
  · nlinarith only [hsum, congrArg (fun z => a*z) (rank_sum (F U) (F (X+K)))]
  · nlinarith only [hsum, congrArg (fun z => a*z) (rank_sum (F U) (F (X+K))),
      Nat.mul_le_mul_left b (twice U X w)]

/-- Number of double-jump windows with starts in 1,...,X. -/
noncomputable def bad (w : ℕ → ℕ) (X : ℕ) : ℕ :=
  ((Ioc 0 X).filter (fun n => F n + 2 ≤ F (n+w n))).card

private theorem real_bound {U X K : ℕ} {a : ℝ} (w : ℕ → ℕ) (ha : 0 ≤ a) (hu : U ≤ X)
    (hK : ∀ n ∈ Ioc U X, w n ≤ K)
    (hw : ∀ n ∈ Ioc U X, (w n : ℝ) ≤ a*F n) :
    (bad w X : ℝ) ≤ U + a/4 * (F (X+K) : ℝ)^2 := by
  let P (n : ℕ) := F n + 2 ≤ F (n+w n)
  have hprefix : bad w X ≤ U + ((Ioc U X).filter P).card := by
    unfold bad
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le U) hu, filter_union]
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    simpa using card_filter_le (Ioc 0 U) P
  have hinteger : 2 * bad w X ≤ 2*U + ∑ j ∈ range (F (X+K)), (hits U X w j).card := by
    have hs : Ico (F U) (F (X+K)) ⊆ range (F (X+K)) := fun _ hx =>
      mem_range.mpr (mem_Ico.mp hx).2
    have htwo := twice U X w
    rw [count hK] at htwo
    have hh := htwo.trans (sum_le_sum_of_subset hs)
    unfold P at hprefix
    omega
  have hb (j : ℕ) : ((hits U X w j).card : ℝ) ≤ a*j := by
    by_cases he : (hits U X w j).Nonempty
    · obtain ⟨m,hm,hj,hc⟩ := first he
      exact (Nat.cast_le.mpr hc).trans
        ((hw m hm).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) ha))
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
      positivity
  have hsum := sum_le_sum (s := range (F (X+K))) (fun j _ => hb j)
  rw [← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at hsum
  have htri (m : ℕ) : ((∑ j ∈ range m, j : ℕ) : ℝ)*2 ≤ (m : ℝ)^2 := by
    have h : (∑ j ∈ range m, j)*2 ≤ m^2 := by
      rw [sum_range_id_mul_two, sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast h
  have hcast : (2:ℝ)*bad w X ≤ 2*U +
      ((∑ j ∈ range (F (X+K)), (hits U X w j).card : ℕ) : ℝ) := by
    exact_mod_cast hinteger
  nlinarith only [hcast, hsum, mul_le_mul_of_nonneg_left (htri (F (X+K))) ha]

private theorem ratio {ε : ℝ} (he : 0 ≤ ε) {n : ℕ} (hn : 0 < n) :
    (((n+⌊ε*Real.sqrt n⌋₊ : ℕ) : ℝ) / n) ≤
      1 + ε*(Real.sqrt n)⁻¹ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos_of_pos hn'
  have hl : (⌊ε*Real.sqrt n⌋₊ : ℝ) ≤ ε*Real.sqrt n := Nat.floor_le (by positivity)
  rw [Nat.cast_add, div_le_iff₀ hn']
  have hmul : ε * (Real.sqrt n)⁻¹ * n = ε*Real.sqrt n := by
    calc
      _ = ε * (Real.sqrt n)⁻¹ * (Real.sqrt n)^2 := by rw [Real.sq_sqrt hn'.le]
      _ = ε*Real.sqrt n := by field_simp
  linarith

/-- The classical asymptotic for F implies a density bound at the critical
square-root scale. The widths need not be monotone. -/
theorem upper_density (hF : Tendsto (fun n : ℕ => (F n : ℝ) / Real.sqrt n) atTop (𝓝 1))
    {ε : ℝ} (he : 0 ≤ ε) (w : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, (w n : ℝ) ≤ ε * Real.sqrt n) :
    limsup (fun X : ℕ => (bad w X : ℝ) / X) atTop ≤ ε/4 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro δ hδ
  have ha : ε < 4*δ := by linarith
  have hd : 0 < δ := by linarith
  have hc : ε/(4*δ) < 1 := (div_lt_one (by positivity)).mpr ha
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((hw.and (hF.eventually_const_lt hc)).and
    (eventually_gt_atTop 0))
  let K (X : ℕ) := ⌊ε*Real.sqrt X⌋₊
  let Y (X : ℕ) := X + K X
  let H (X : ℕ) := (U:ℝ) * (X:ℝ)⁻¹ +
    δ * ((F (Y X) : ℝ) / Real.sqrt (Y X))^2 * (1 + ε*(Real.sqrt X)⁻¹)
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have hN : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hH : Tendsto H atTop (𝓝 δ) := by
    have h := (hN.const_mul (U:ℝ)).add ((((hF.comp hY).pow 2).const_mul δ).mul
      ((hS.const_mul ε).const_add 1))
    simpa [H,Function.comp_def] using h
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun X : ℕ => (bad w X : ℝ)/X) :=
    isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => by positivity)
  rw [← hH.limsup_eq]
  refine limsup_le_limsup ?_ hcob hH.isBoundedUnder_le
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop 0] with X hux hx
  have hK : ∀ n ∈ Ioc U X, w n ≤ K X := by
    intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
    apply Nat.le_floor
    exact (hU n hn1.le).1.1.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn2)) he)
  have hw' : ∀ n ∈ Ioc U X, (w n : ℝ) ≤ 4*δ*F n := by
    intro n hn
    obtain ⟨⟨hw1,hw2⟩,hn0⟩ := hU n (mem_Ioc.mp hn).1.le
    have hs : 0 < Real.sqrt n := by positivity
    have h := (div_lt_div_iff₀ (by positivity : 0 < 4*δ) hs).mp hw2
    linarith
  have hbound := real_bound w (by positivity : 0 ≤ 4*δ) hux hK hw'
  have hX : (0:ℝ) < X := by positivity
  have hY' : (0:ℝ) < Y X := by unfold Y; positivity
  change (bad w X : ℝ)/X ≤ H X
  calc
    _ ≤ ((U:ℝ) + 4*δ/4 * (F (Y X):ℝ)^2) / X :=
      div_le_div_of_nonneg_right hbound hX.le
    _ = (U:ℝ)*(X:ℝ)⁻¹ + δ*((F (Y X):ℝ) / Real.sqrt (Y X))^2 * ((Y X : ℝ)/X) := by
      rw [div_pow, Real.sq_sqrt hY'.le]
      field_simp
    _ ≤ H X := add_le_add_right (mul_le_mul_of_nonneg_left (ratio he hx) (by positivity)) _

/-! ## Matching asymptotic for the mean jump -/

private theorem F_zero : F 0 = 0 := by
  obtain ⟨S,hS,_,hc⟩ := exists_F 0
  have h : S = ∅ := subset_empty.mp (by simpa using hS)
  simp [← hc,h]

/-- Total gain in the first X windows. -/
noncomputable def gain (w : ℕ → ℕ) (X : ℕ) : ℕ :=
  ∑ n ∈ Ioc 0 X, (F (n+w n) - F n)

private theorem gain_eq {w : ℕ → ℕ} (hw : Monotone w) (X : ℕ) :
    gain w X = ∑ j ∈ range (F (X+w X)), (hits 0 X w j).card := by
  have hc := count (U := 0) (X := X) (w := w) (K := w X)
    (fun n hn => hw (mem_Ioc.mp hn).2)
  have he (r : ℕ) : Ico 0 r = range r := by ext; simp
  simpa [F_zero, he, gain] using hc

private theorem triangular (m : ℕ) : ((∑ j ∈ range m, j : ℕ) : ℝ)*2 + m = (m : ℝ)^2 := by
  have h : (∑ j ∈ range m, j)*2 + m = m^2 := by
    rw [sum_range_id_mul_two]
    cases m <;> simp
    ring
  exact_mod_cast h

private theorem gain_upper {w : ℕ → ℕ} (hw : Monotone w) {a C : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ C) (h : ∀ n, (w n : ℝ) ≤ a*F n+C) (X : ℕ) :
    (gain w X : ℝ) ≤ a/2*(F (X+w X) : ℝ)^2 + C*F (X+w X) := by
  let y := F (X+w X)
  have hb (j : ℕ) : ((hits 0 X w j).card : ℝ) ≤ a*j+C := by
    by_cases he : (hits 0 X w j).Nonempty
    · obtain ⟨m,_,hj,hm⟩ := first he
      exact (Nat.cast_le.mpr hm).trans ((h m).trans (by gcongr))
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
      positivity
  have hs := sum_le_sum (s := range y) (fun j _ => hb j)
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_const, card_range,
    nsmul_eq_mul] at hs
  rw [gain_eq hw]
  change ((∑ j ∈ range y, (hits 0 X w j).card : ℕ) : ℝ) ≤ a/2*(y:ℝ)^2 + C*y
  nlinarith only [hs, congrArg (fun z => a*z) (triangular y),
    mul_nonneg ha (Nat.cast_nonneg (α := ℝ) y)]

/-- If m is the first positive start whose right endpoint has passed rank j,
then every start m,...,m+w(m−1)−1 crosses j. -/
private theorem cover {w : ℕ → ℕ} (hw : Monotone w) (hz : w 0 = 0)
    {X j : ℕ} (hj : j < F X) :
    ∃ m, 0 < m ∧ j < F (m+w m) ∧ w (m-1) ≤ (hits 0 X w j).card := by
  let S := (Icc 0 X).filter fun n => j < F (n+w n)
  have he : S.Nonempty := ⟨X,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le X, le_rfl⟩,
    hj.trans_le (mono (Nat.le_add_right X _))⟩⟩
  let m := S.min' he
  obtain ⟨hm,hjm⟩ := mem_filter.mp (show m ∈ S from min'_mem S he)
  have hm0 : 0 < m := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn,hz,F_zero] at hjm
  have hprev : F (m-1+w (m-1)) ≤ j := by
    by_contra! hbad
    have hx := mem_Icc.mp hm
    have hh : m-1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hbad⟩
    have : m ≤ m-1 := min'_le S _ hh
    omega
  have hsub : Ico m (m+w (m-1)) ⊆ hits 0 X w j := by
    intro n hn
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    have hnj := (mono (show n ≤ m-1+w (m-1) by omega)).trans hprev
    have hnx : n ≤ X := by
      by_contra! h
      exact hj.not_ge ((mono h.le).trans hnj)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hnx⟩,mem_Ico.mpr ⟨hnj,
      hjm.trans_le (mono (Nat.add_le_add hl (hw hl)))⟩⟩
  exact ⟨m, hm0, hjm, by simpa using card_le_card hsub⟩

private theorem gain_lower {w : ℕ → ℕ} (hw : Monotone w) (hz : w 0 = 0)
    {a C : ℝ} (ha : 0 ≤ a) (h : ∀ n, 0 < n → a*F (n+w n) ≤ w (n-1)+C) (X : ℕ) :
    a/2*(F X : ℝ)^2 - (C+a/2)*F X ≤ gain w X := by
  have hb (j : ℕ) (hj : j ∈ range (F X)) :
      a*j ≤ ((hits 0 X w j).card : ℝ) + C := by
    obtain ⟨m,hm,hj',hh⟩ := cover hw hz (mem_range.mp hj)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj'.le) ha).trans
      ((h m hm).trans (by gcongr))
  have hs := sum_le_sum hb
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_const, card_range,
    nsmul_eq_mul] at hs
  have hle : (∑ j ∈ range (F X), (hits 0 X w j).card) ≤ gain w X := by
    rw [gain_eq hw]
    exact sum_le_sum_of_subset (range_mono (mono (Nat.le_add_right X _)))
  have hle' := Nat.cast_le (α := ℝ) |>.mpr hle
  nlinarith only [hs, hle', congrArg (fun z => a*z) (triangular (F X))]

private theorem inv_sqrt :
    Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem stretch (hF : Tendsto (fun n : ℕ => (F n : ℝ) / Real.sqrt n) atTop (𝓝 1))
    {ε : ℝ} (he : 0 ≤ ε) :
    Tendsto (fun n : ℕ => (F (n+⌊ε*Real.sqrt n⌋₊) : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
  let Y (n : ℕ) := n+⌊ε*Real.sqrt n⌋₊
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have htop : Tendsto (fun n : ℕ => 1 + ε*(Real.sqrt n)⁻¹) atTop (𝓝 1) := by
    simpa using (inv_sqrt.const_mul ε).const_add 1
  have hrat : Tendsto (fun n : ℕ => (Y n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by positivity
      rw [le_div_iff₀ hn',one_mul]
      exact Nat.cast_le.mpr (Nat.le_add_right n _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact ratio he hn
  have hs := (hF.comp hY).mul hrat.sqrt
  rw [Real.sqrt_one, mul_one] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hy : 0 < Y n := by unfold Y; omega
  have hy' : 0 < Real.sqrt (Y n) := by positivity
  change (F (Y n) : ℝ) / Real.sqrt (Y n) * Real.sqrt ((Y n : ℝ) / n) = (F (Y n) : ℝ) / Real.sqrt n
  rw [Real.sqrt_div (by positivity)]
  field_simp

private theorem scaled {G : ℕ → ℕ}
    (hg : Tendsto (fun n : ℕ => (G n : ℝ) / Real.sqrt n) atTop (𝓝 1)) (a C : ℝ) :
    Tendsto (fun n : ℕ => (a/2*(G n : ℝ)^2+C*G n)/n) atTop (𝓝 (a/2)) := by
  have hh := ((hg.pow 2).const_mul (a/2)).add ((hg.const_mul C).mul inv_sqrt)
  simp only [one_pow,mul_one,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < Real.sqrt n := by positivity
  change a/2*((G n:ℝ)/Real.sqrt n)^2 + C*((G n:ℝ)/Real.sqrt n)*(Real.sqrt n)⁻¹ =
    (a/2*(G n : ℝ)^2+C*G n)/n
  calc
    _ = (a/2*(G n : ℝ)^2+C*G n)/(Real.sqrt n)^2 := by field_simp
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

private theorem width_loss {ε : ℝ} (he : 0 ≤ ε) {n : ℕ} (hn : 0 < n) :
    ε * Real.sqrt n ≤ (⌊ε*Real.sqrt (n-1 : ℕ)⌋₊ : ℝ) + (ε+1) := by
  have hs : Real.sqrt n ≤ Real.sqrt (n-1 : ℕ) + 1 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hh : (n : ℝ) = (↑(n-1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n = (n-1)+1 by omega)
    nlinarith only [hh, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n-1)),
      Real.sqrt_nonneg ((n-1 : ℕ) : ℝ)]
  linarith [mul_le_mul_of_nonneg_left hs he, Nat.lt_floor_add_one (ε*Real.sqrt (n-1 : ℕ))]

/-- For square-root windows the asymptotic mean increment exists and equals
ε/2. The only external premise is the classical first-order asymptotic. -/
theorem mean (hF : Tendsto (fun n : ℕ => (F n : ℝ) / Real.sqrt n) atTop (𝓝 1))
    {ε : ℝ} (he : 0 ≤ ε) :
    Tendsto (fun X : ℕ => (gain (fun n => ⌊ε*Real.sqrt n⌋₊) X : ℝ) / X)
      atTop (𝓝 (ε/2)) := by
  let w (n : ℕ) := ⌊ε*Real.sqrt n⌋₊
  have hw : Monotone w := fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr h)) he)
  have hz : w 0 = 0 := by simp [w]
  have hg : Tendsto (fun n : ℕ => (F (n+w n) : ℝ)/Real.sqrt n) atTop (𝓝 1) :=
    stretch hF he
  apply tendsto_order.mpr
  constructor
  · intro d hd
    by_cases hneg : d < 0
    · exact Eventually.of_forall fun n => hneg.trans_le (by positivity)
    let a := d+ε/2
    have ha : 0 < a := by unfold a; linarith
    have had : d < a/2 := by unfold a; linarith
    have hae : a < ε := by unfold a; linarith
    obtain ⟨U,hU⟩ := eventually_atTop.mp
      (hg.eventually_lt_const (show 1 < ε/a from (one_lt_div ha).mpr hae))
    let C := a*F (U+w U)+(ε+1)
    have hb (n : ℕ) (hn : 0 < n) : a*F (n+w n) ≤ (w (n-1):ℝ)+C := by
      unfold C
      by_cases hl : U ≤ n
      · have h := (div_lt_div_iff₀ (by positivity : 0 < Real.sqrt n) ha).mp (hU n hl)
        have hloss : ε*Real.sqrt n ≤ (w (n-1):ℝ)+(ε+1) := width_loss he hn
        linarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (F (U+w U)))]
      · have hle := mono (Nat.add_le_add (not_le.mp hl).le (hw (not_le.mp hl).le))
        have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hle) ha.le
        linarith [Nat.cast_nonneg (α := ℝ) (w (n-1))]
    filter_upwards [(scaled hF a (-(C+a/2))).eventually_const_lt had] with X hx
    apply hx.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [neg_mul, ← sub_eq_add_neg]
    exact gain_lower hw hz ha.le hb X
  · intro d hd
    let a := d+ε/2
    have ha : 0 < a := by unfold a; linarith
    have had : a/2 < d := by unfold a; linarith
    have hae : ε < a := by unfold a; linarith
    obtain ⟨U,hU⟩ := eventually_atTop.mp (hF.eventually_const_lt
      (show ε/a < 1 from (div_lt_one ha).mpr hae))
    have hb (n : ℕ) : (w n:ℝ) ≤ a*F n + w U := by
      by_cases hn : n ≤ U
      · exact (Nat.cast_le.mpr (hw hn)).trans (le_add_of_nonneg_left (by positivity))
      have hn' : 0 < n := by omega
      have h := (div_lt_div_iff₀ ha (by positivity : 0 < Real.sqrt n)).mp (hU n (by omega))
      have hl : (w n:ℝ) ≤ ε * Real.sqrt n := Nat.floor_le (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) (w U)]
    filter_upwards [(scaled hg a (w U)).eventually_lt_const had] with X hx
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (gain_upper hw ha.le (by positivity) hb X) (by positivity)) hx

end Density

#print axioms Density.adaptive
#print axioms Density.upper_density
#print axioms Density.mean
