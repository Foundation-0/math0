import Prefix

/-! A conditional transfer of a secondary term from the rough sum to the optimum.
The mean-tail hypothesis and the reference asymptotic are explicit inputs. -/
namespace Erdos1210.Prefix
noncomputable section
open Finset Filter Topology

/-- Cesàro mean over integers 1 through N inclusive. -/
def mean (f : ℕ → ℝ) (N : ℕ) := (∑ j ∈ range N, f (j+1)) / (N : ℝ)

/-- Mean over one period immediately after the exceptional initial segment. -/
def periodMean (f : ℕ → ℝ) (Y p : ℕ) :=
  (∑ j ∈ range p, f (Y+j+1)) / (p : ℝ)

/-- A sequence periodic after Y has a Cesàro limit equal to its period mean. -/
theorem mean_eventually_periodic (f : ℕ → ℝ) (Y p : ℕ) (hp : 0 < p)
    (h : ∀ n > Y, f (n + p) = f n) :
    Tendsto (mean f) atTop (𝓝 (periodMean f Y p)) := by
  let S := fun N : ℕ => ∑ j ∈ range N, f (j+1)
  let c := periodMean f Y p
  let D := fun N : ℕ => S N - (N:ℝ)*c
  have base : S (Y+p) = S Y + (p:ℝ)*c := by
    unfold S c periodMean
    rw [sum_range_add]
    have hp' : (p:ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hp']
  have shift : ∀ N ≥ Y, S (N+p) = S N + (p:ℝ)*c := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact base
    | succ n hn ih =>
      have hS : ∀ k, S (k+1) = S k + f (k+1) := fun k => sum_range_succ _ k
      rw [show n+1+p=n+p+1 by omega, hS, ih, hS n, show n+p+1=n+1+p by omega,
        h (n+1) (by omega), add_right_comm]
  have per (n : ℕ) (hn : Y ≤ n) : D (n+p) = D n := by
    unfold D
    rw [shift n hn, Nat.cast_add]
    ring
  let C := ∑ j ∈ range (Y+p), |D j|
  have bound (n : ℕ) : |D n| ≤ C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < Y+p
      · exact single_le_sum (f := fun j => |D j|) (fun j _ => abs_nonneg _) (mem_range.mpr hlt)
      · have he := per (n-p) (by omega)
        rw [Nat.sub_add_cancel (by omega : p ≤ n)] at he
        rw [he]
        exact ih (n-p) (by omega)
  have lim : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp lim ε he
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlt := hN n (by omega)
  rw [Real.dist_eq, sub_zero] at hlt
  rw [Real.dist_eq]
  change |S n / (n:ℝ) - c| < ε
  rw [show S n / (n:ℝ) - c = D n / n by unfold D; field_simp, abs_div,
    abs_of_pos hn0]
  exact lt_of_le_of_lt ((div_le_div_of_nonneg_right (bound n) hn0.le).trans (le_abs_self _)) hlt

def gapPrefix (Y n : ℕ) : ℝ := gap n (min Y (n-1))
def fullGap (n : ℕ) : ℝ := gap n (n-1)
def gapPeriod (Y : ℕ) : ℝ := periodMean (gapPrefix Y) Y (primorial Y)

theorem mean_gapPrefix (Y : ℕ) :
    Tendsto (mean (gapPrefix Y)) atTop (𝓝 (gapPeriod Y)) := by
  apply mean_eventually_periodic _ _ _ (primorial_pos Y)
  intro n hn
  have hmod : n ≡ n + primorial Y [MOD primorial Y] := by
    rw [Nat.modEq_iff_dvd' (by omega)]
    simp
  unfold gapPrefix
  rw [min_eq_left (show Y ≤ n + primorial Y - 1 by omega),
    min_eq_left (show Y ≤ n - 1 by omega), gap_periodic hn (by omega) hmod]

/-- The uniform vanishing tail for the gap means. -/
def MeanTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop, ∀ᶠ N in atTop,
    |mean fullGap N - mean (gapPrefix Y) N| ≤ ε

theorem mean_gap_limit (ht : MeanTail) : ∃ k : ℝ,
    Tendsto (mean fullGap) atTop (𝓝 k) ∧ Tendsto gapPeriod atTop (𝓝 k) := by
  have hC : CauchySeq (mean fullGap) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    have h4 : 0 < ε / 4 := by positivity
    obtain ⟨Y, hY⟩ := (ht _ h4).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp hY
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp (mean_gapPrefix Y).cauchySeq _ h4
    refine ⟨max N M, fun m hm n hn => ?_⟩
    have h1 := abs_le.mp (hN m (by omega))
    have h2 := abs_le.mp (hN n (by omega))
    have h3 := hM m (by omega) n (by omega)
    rw [Real.dist_eq] at h3 ⊢
    have h3' := abs_lt.mp h3
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨k, hk, Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (ht _ h4)
  refine ⟨Y, fun y hy => ?_⟩
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hY y hy)
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hk _ h4
  obtain ⟨C, hC⟩ := Metric.tendsto_atTop.mp (mean_gapPrefix y) _ h4
  let n := A+B+C
  have h1 := abs_le.mp (hA n (by unfold n; omega))
  have h2 := hB n (by unfold n; omega)
  have h3 := hC n (by unfold n; omega)
  rw [Real.dist_eq] at h2 h3 ⊢
  have h2' := abs_lt.mp h2
  have h3' := abs_lt.mp h3
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def fullOpt (n : ℕ) : ℝ := opt n (n-1)
def fullRef (n : ℕ) : ℝ := weight (reference n (n-1))

/-- A secondary term for the mean of the reference transfers to the mean optimum.
The increment is precisely the limit of the finite period means. -/
theorem mean_secondary (ht : MeanTail) (main : ℕ → ℝ) (c : ℝ)
    (href : Tendsto (fun N => mean fullRef N - main N) atTop (𝓝 c)) :
    ∃ k : ℝ, Tendsto gapPeriod atTop (𝓝 k) ∧
      Tendsto (fun N => mean fullOpt N - main N) atTop (𝓝 (c+k)) := by
  obtain ⟨k,hk,hp⟩ := mean_gap_limit ht
  refine ⟨k, hp, (href.add hk).congr' ?_⟩
  have hf (n : ℕ) : fullGap n = fullOpt n - fullRef n := by
    simp [fullGap, gap, fullOpt, fullRef]
  filter_upwards with N
  simp only [mean, hf, sum_sub_distrib, sub_div]
  ring

/-- A sufficient condition uses only the weighted non-rough remainder of
one maximizing choice at each endpoint, with no uniqueness requirement. -/
theorem tail_of_remainders (S : ℕ → Finset ℕ)
    (hs : ∀ n ≥ 1, Feasible n (n-1) (S n))
    (ho : ∀ n ≥ 1, opt n (n-1) = weight (S n))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ Y in atTop, ∀ᶠ N in atTop,
      mean (fun n => (weight (remainder n Y (S n)) : ℝ)) N ≤ ε) :
    MeanTail := by
  intro ε he
  filter_upwards [hr ε he] with Y hY
  filter_upwards [hY] with N hN
  unfold mean at hN ⊢
  rw [← sub_div, ← sum_sub_distrib]
  have hle (j : ℕ) :
      0 ≤ fullGap (j+1) - gapPrefix Y (j+1) ∧
      fullGap (j+1) - gapPrefix Y (j+1) ≤
        (weight (remainder (j+1) Y (S (j+1))) : ℝ) := by
    unfold fullGap gapPrefix
    constructor
    · apply sub_nonneg.mpr
      exact_mod_cast gap_mono (min_le_right Y (j+1-1)) (show j+1-1 < j+1 by omega)
    · by_cases h : Y ≤ j+1-1
      · rw [min_eq_left h]
        exact_mod_cast gap_tail h (hs _ (by omega)) (ho _ (by omega))
      · rw [min_eq_right (by omega : j+1-1 ≤ Y), sub_self]
        have hn : 0 ≤ weight (remainder (j+1) Y (S (j+1))) :=
          sum_nonneg fun _ _ => by positivity
        exact_mod_cast hn
  rw [abs_of_nonneg (div_nonneg (sum_nonneg fun j _ => (hle j).1) (Nat.cast_nonneg N))]
  exact (div_le_div_of_nonneg_right (sum_le_sum fun j _ => (hle j).2) (Nat.cast_nonneg N)).trans hN

/-- The limit from the transfer theorem is approached from below. -/
theorem gapPeriod_mono : Monotone gapPeriod := by
  intro Y Z h
  apply le_of_tendsto_of_tendsto (mean_gapPrefix Y) (mean_gapPrefix Z)
  filter_upwards with N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply sum_le_sum
  intro j _
  unfold gapPrefix
  exact_mod_cast gap_mono (min_le_min_right (j+1-1) h)
    (show min Z (j+1-1) < j+1 by omega)

end
end Erdos1210.Prefix

#print axioms Erdos1210.Prefix.mean_eventually_periodic
#print axioms Erdos1210.Prefix.mean_gapPrefix
#print axioms Erdos1210.Prefix.mean_gap_limit
#print axioms Erdos1210.Prefix.mean_secondary
#print axioms Erdos1210.Prefix.tail_of_remainders
#print axioms Erdos1210.Prefix.gapPeriod_mono
