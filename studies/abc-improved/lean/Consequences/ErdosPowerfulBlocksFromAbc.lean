import Consequences.Wave4Block
/-!
Definition and statements adapted from google-deepmind/formal-conjectures,
ErdosProblems/367.lean. Copyright 2026 The Formal Conjectures Authors, Apache-2.0.
-/
open Filter Asymptotics UniqueFactorizationMonoid Wave4 Finset
namespace Erdos367

def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

lemma B_pos (r n : ℕ) : 0 < B r n := by
  unfold B
  rw [Nat.support_factorization]
  exact prod_pos fun _ h => pow_pos (Nat.pos_of_mem_primeFactors (mem_filter.mp h).1) _

lemma fact_B (r n p : ℕ) :
    (B r n).factorization p = if r ≤ n.factorization p then n.factorization p else 0 := by
  let f := n.factorization.filter (fun q => r ≤ n.factorization q)
  have le : f ≤ n.factorization := by
    intro i; simp [f,Finsupp.filter_apply]; split <;> omega
  have eq : B r n = f.prod (· ^ ·) := by
    unfold B Finsupp.prod f
    rw [Finsupp.support_filter]
    exact prod_congr rfl fun i hi => by rw [Finsupp.filter_apply, ite_eq_left (mem_filter.mp hi).2]
  rw [eq,Nat.factorization_prod_pow_eq_self_of_le_factorization le]
  exact Finsupp.filter_apply _ _ _

lemma prod_B_dvd (r : ℕ) {s : Finset ℕ} (h : ∀ i ∈ s, 0 < i) :
    (∏ i ∈ s, B r i) ∣ B r (∏ i ∈ s, i) := by
  apply (Nat.factorization_le_iff_dvd (prod_pos (fun i _ => B_pos r i)).ne' (B_pos _ _).ne').mp
  intro p
  rw [fact_B, Nat.factorization_prod_apply (fun i _ => (B_pos r i).ne'),
      Nat.factorization_prod_apply (fun i hi => (h i hi).ne')]
  split
  · exact sum_le_sum fun i _ => by rw [fact_B]; split <;> omega
  · refine le_of_eq (sum_eq_zero fun i hi => ?_)
    have := single_le_sum (f := fun i : ℕ => i.factorization p) (fun _ _ => Nat.zero_le _) hi
    rw [fact_B, ite_eq_right (by omega)]

lemma B_rad {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    B r n ^ (r-1) * radical n ^ r ≤ n ^ r := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  rw [B, Nat.support_factorization, Nat.radical_eq_prod_primeFactors, prod_filter,
    ← prod_pow, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp => ?_
  have pp := Nat.pos_of_mem_primeFactors hp
  have pe := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
    hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  split
  · rw [← pow_mul, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right pp
    rw [Nat.mul_sub, mul_one]
    have := Nat.le_mul_of_pos_right (n.factorization p) (show 0 < r by omega)
    omega
  · rw [one_pow,one_mul]
    gcongr; exact Nat.le_self_pow (by omega) _

theorem full_bound (habc : FCAbc) {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r)
    {t : ℝ} (ht : (r:ℝ) < t * ((r:ℝ)-1)) :
    ∀ᶠ n : ℕ in atTop, (B r (block n k) : ℝ) < (n:ℝ)^t := by
  have pr : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let ε := (t*((r:ℝ)-1) - r)/r
  have he : 0 < ε := div_pos (sub_pos.mpr ht) pr
  filter_upwards [block_bound habc hk he, eventually_gt_atTop 0] with n h hn
  have hp := block_pos hn k
  have rp := Nat.radical_pos (block n k)
  by_contra! bad
  apply (pow_lt_pow_left₀ h (by positivity) (show r ≠ 0 by omega)).not_ge
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (1+ε)*(r:ℝ) = t * ↑(r-1 : ℕ) by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; unfold ε; field_simp; ring,
    Real.rpow_mul_natCast (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bad _) (by positivity)).trans ?_
  exact_mod_cast B_rad hr hp

lemma decay {u v : ℝ} (huv : u < v) {f : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n:ℝ)^u) :
    Tendsto (fun n => (f n : ℝ)/(n:ℝ)^v) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (sub_pos.mpr huv)).comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [h,eventually_gt_atTop 0] with n hn pn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (by positivity : (0:ℝ) < n)]
  gcongr

lemma interval_le {n k r : ℕ} (hn : 0 < n) :
    (∏ m ∈ Ico n (n + (k+1)), B r m) ≤ B r (block n k) := by
  rw [← Nat.add_assoc, Ico_add_one_right_eq_Icc]
  exact Nat.le_of_dvd (B_pos _ _) (prod_B_dvd r fun _ hi => hn.trans_le (mem_Icc.mp hi).1)

theorem erdos_367.variants.higher_full_parts_abc_two (habc : FCAbc) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 1 / ((r : ℝ) - 1) < ε →
      Tendsto (fun n ↦ ((∏ m ∈ .Ico n (n + 2), B r m : ℕ) : ℝ) / (n : ℝ) ^ (1 + ε))
        atTop (nhds 0) := by
  intro r hr ε he
  obtain ⟨a,ha,hb⟩ := exists_between he
  have pr : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have ht : (r:ℝ) < (1+a)*((r:ℝ)-1) := by linarith [(div_lt_iff₀ pr).mp ha]
  apply decay (show 1+a < 1+ε by linarith)
  filter_upwards [full_bound habc (le_refl 1) hr ht, eventually_gt_atTop 0] with n h hn
  exact (Nat.cast_le.mpr (interval_le (k:=1) hn)).trans h.le

lemma two_bound (habc : FCAbc) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (B 2 (block n k) : ℝ) < (n:ℝ)^(2+ε) :=
  full_bound habc hk le_rfl (by push_cast; linarith)

theorem erdos_367.variants.parts_i_of_abc (habc : FCAbc) : ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  intro k hk
  let f (n : ℕ) := B 2 (block n k)
  let e (n : ℕ) := max 0 (Real.logb n (f n) - 2)
  have aux (n : ℕ) (hn : 1 < n) : (1:ℝ) < n := by exact_mod_cast hn
  have pf (n : ℕ) : (0:ℝ) < f n := by exact_mod_cast B_pos _ _
  refine ⟨e, (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [two_bound habc hk (half_pos he), eventually_gt_atTop 1] with n h hn
    have pn := aux n hn
    have le := Real.logb_le_logb_of_le pn (pf n) h.le
    rw [Real.logb_rpow (by linarith) pn.ne'] at le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ e n from le_max_left _ _)]
    exact max_lt he (by linarith)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have pn := aux n hn
    have sub : Ico n (n+k) ⊆ Ico n (n+(k+1)) := Ico_subset_Ico le_rfl (by omega)
    calc
      _ ≤ (f n : ℝ) := Nat.cast_le.mpr ((prod_le_prod_of_subset_of_one_le sub
        fun m _ _ => B_pos 2 m).trans (interval_le (by omega)))
      _ = (n:ℝ)^Real.logb n (f n) := (Real.rpow_logb (by linarith) pn.ne' (pf n)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le pn.le (by unfold e; grind)

end Erdos367
