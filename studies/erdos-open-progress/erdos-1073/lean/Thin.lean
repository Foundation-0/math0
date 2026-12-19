import Erdos1073Partial
/- Growth via finite Dirichlet sums. Cutoffs are strict. -/
open Nat Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1073
open Classical in
def sectionOf (P : ℕ → Prop) (X : ℕ) := (range X).filter P
@[simp] theorem mem_section {P : ℕ → Prop} {X n : ℕ} :
    n ∈ sectionOf P X ↔ n < X ∧ P n := by simp [sectionOf]

def Small (P : ℕ → Prop) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ᶠ X : ℕ in atTop, (#(sectionOf P X) : ℝ) ≤ (X : ℝ) ^ s
def w (s : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ (-s)
theorem w0 (s : ℝ) (d : ℕ) : 0 ≤ w s d := Real.rpow_nonneg (by positivity) _
theorem wmono {s : ℝ} (hs : 0 < s) {u v : ℕ} (hu : 0 < u) (h : u ≤ v) :
    w s v ≤ w s u :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hu) (by exact_mod_cast h) (by linarith)
theorem wmul (s : ℝ) (u v : ℕ) : w s (u*v) = w s u * w s v := by
  simp only [w, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg v)]

def Mass (P : ℕ → Prop) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Finset ℕ, (∀ d ∈ t, P d) → ∑ d ∈ t, w s d ≤ C

theorem scaled {P : ℕ → Prop} (h : Small P) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 0 < d → (#(sectionOf P (d+1)) : ℝ) ≤ C * (d : ℝ)^s := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h s hs)
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hw : 0 ≤ (2:ℝ)^s := by positivity
  refine ⟨(N:ℝ)+1+2^s, by linarith, ?_⟩
  intro d hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  by_cases hnd : N ≤ d+1
  · refine (hN _ hnd).trans ?_
    calc
      _ ≤ ((2 : ℝ)*d)^s := Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hs.le
      _ = 2^s * (d:ℝ)^s := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by gcongr; linarith
  · have hb : #(sectionOf P (d+1)) ≤ d+1 := (card_filter_le _ _).trans_eq (card_range _)
    have hc : (#(sectionOf P (d+1)) : ℝ) ≤ N := by exact_mod_cast (show #(sectionOf P (d+1)) ≤ N by omega)
    exact hc.trans ((show (N:ℝ) ≤ N+1+2^s by linarith).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd1 hs.le)))

theorem mass_of_small {P : ℕ → Prop} (pos : ∀ d, P d → 0 < d) (h : Small P)
    {s : ℝ} (hs : 0 < s) : Mass P s := by
  obtain ⟨C,hc,hc'⟩ := scaled h (show 0 < s/2 by linarith)
  let f := fun n : ℕ => (n:ℝ)^(-(2:ℝ))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hn : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (by positivity) _
  refine ⟨C^2 * ∑' i, f i, mul_nonneg (sq_nonneg _) (tsum_nonneg hn), ?_⟩
  intro t ht
  let r := fun d => #(sectionOf P (d+1))
  have strict : ∀ a ∈ t, ∀ b ∈ t, a < b → r a < r b := by
    intro a _ b hb hab
    apply card_lt_card
    constructor
    · intro j hj
      rw [mem_section] at hj ⊢
      exact ⟨by omega, hj.2⟩
    · intro hsub
      have := hsub (mem_section.mpr (show b < b+1 ∧ P b from ⟨by omega, ht b hb⟩))
      rw [mem_section] at this
      omega
  have inj : Set.InjOn r (t : Set ℕ) := by
    intro a ha b hb e
    rcases lt_trichotomy a b with hab|hab|hab
    · exact ((strict a ha b hb hab).ne e).elim
    · exact hab
    · exact ((strict b hb a ha hab).ne e.symm).elim
  calc
    _ ≤ ∑ d ∈ t, C^2 * f (r d) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 := pos d (ht d hd)
      have hr : 1 ≤ r d := one_le_card.mpr ⟨d, mem_section.mpr ⟨by omega, ht d hd⟩⟩
      have hrr : 0 < (r d:ℝ) := by exact_mod_cast (show 0 < r d from hr)
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
      have H : (r d : ℝ)^2 ≤ C^2 * (d:ℝ)^s := by
        calc
          _ ≤ (C * (d:ℝ)^(s/2))^2 := by gcongr; exact hc' d hd0
          _ = _ := by
            rw [mul_pow, ← Real.rpow_mul_natCast hd'.le]
            norm_num
      dsimp [w, f]
      rw [Real.rpow_neg hd'.le, Real.rpow_neg hrr.le, Real.rpow_two]
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact H
    _ = C^2 * ∑ i ∈ t.image r, f i := by rw [sum_image inj, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun i _ => hn i)) (sq_nonneg _)

theorem small_of_mass {P : ℕ → Prop} (pos : ∀ d, P d → 0 < d)
    (h : ∀ s, 0 < s → Mass P s) : Small P := by
  intro s hs
  have he : 0 < s/2 := by linarith
  obtain ⟨C,_,hc⟩ := h _ he
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(s/2)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop C), eventually_gt_atTop 0] with X hX h0
  have hx : 0 < (X:ℝ) := by positivity
  have key : (#(sectionOf P X):ℝ) * w (s/2) X ≤ C := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (hc (sectionOf P X) (fun d hd => (mem_section.mp hd).2))
    intro d hd
    exact wmono he (pos _ (mem_section.mp hd).2) (mem_section.mp hd).1.le
  unfold w at key
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at key
  refine key.trans ?_
  calc
    _ ≤ (X:ℝ)^(s/2) * (X:ℝ)^(s/2) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx, add_halves]

end Erdos1073
