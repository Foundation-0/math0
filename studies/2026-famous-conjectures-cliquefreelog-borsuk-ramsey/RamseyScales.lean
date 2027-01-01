import RamseyCompact
import RamseyEndpoints

/- Synchronization by adjoining one interval at a time. The endpoint at
   stage m has all weights 1/t minus a common offset for 1 ≤ t ≤ m.
   A final common choice of the larger path removes this offset. -/

namespace OAI.EuclideanRamsey
noncomputable section

variable {s d : ℕ} {shape : Fin s → Fin s → ℝ}

/-- A shared endpoint with arbitrarily small ratio of the two weights. -/
def TwoScales (shape : Fin s → Fin s → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (w : Fin s → FreeGroup (ℕ →₀ ℝ)) (a b : ℝ),
    0 < a ∧ b / a < 1 / (n : ℝ) ∧
    WeightedPath finiteSq shape w a ∧ WeightedPath finiteSq shape w b

theorem finiteSq_scale (c : ℝ) (x y : ℕ →₀ ℝ) :
    finiteSq (c • x) (c • y) = c ^ 2 * finiteSq x y := by
  unfold finiteSq
  rw [← smul_sub, Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, Finsupp.sum, Finset.mul_sum]

theorem scale_path {w : Fin s → FreeGroup (ℕ →₀ ℝ)} {t : ℝ}
    (hw : WeightedPath finiteSq shape w t) (c : ℝ) :
    WeightedPath finiteSq shape
      (fun i => FreeGroup.map (fun x : ℕ →₀ ℝ => c • x) (w i)) (c^2 * t) := by
  induction hw with
  | common x =>
    rw [mul_zero]
    exact .common _
  | copy f t ht hf =>
    simp only [FreeGroup.map.of]
    exact .copy (fun i => c • f i) _ (mul_nonneg (sq_nonneg _) ht)
      (fun i j => by rw [finiteSq_scale, hf, mul_assoc])
  | mul _ _ ih ig =>
    simp only [map_mul, mul_add]
    exact .mul ih ig

private theorem identical_interval {w : Fin s → FreeGroup (ℕ →₀ ℝ)} {a b : ℝ}
    (ha : 0 < a) (h : WeightedPath finiteSq shape w a)
    (h' : WeightedPath finiteSq shape w b) (l : ℝ) (hl : 0 ≤ l) :
    ∃ z, WeightedPath finiteSq shape z l ∧ WeightedPath finiteSq shape z (b/a * l) := by
  have ht := scale_path h (Real.sqrt (l/a))
  have hu := scale_path h' (Real.sqrt (l/a))
  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ha.ne'] at ht
  rw [Real.sq_sqrt (by positivity), show l / a * b = b/a * l by ring] at hu
  exact ⟨_,ht,hu⟩

private theorem synchronize {ρ : ℝ} (hρ : ρ < 1)
    (h : ∀ l : ℝ, 0 ≤ l → ∃ z, WeightedPath finiteSq shape z l ∧
      WeightedPath finiteSq shape z (ρ * l))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ z, ∀ t : ℕ, 1 ≤ t → t ≤ m →
      WeightedPath finiteSq shape z (1 / (t : ℝ) - (1 / (m : ℝ) - ρ) / (1 - ρ)) := by
  have hp : 0 < 1 - ρ := sub_pos.mpr hρ
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨fun _ => 1, ?_⟩
    intro t ht ht'
    rw [le_antisymm ht' ht]
    simp only [Nat.cast_one, div_one, div_self hp.ne', sub_self]
    exact .common _
  | succ m hm ih =>
    obtain ⟨z,hz⟩ := ih
    let α (j : ℕ) := (1 / (j : ℝ) - ρ) / (1 - ρ)
    have hmono : α (m+1) ≤ α m := by
      apply div_le_div_of_nonneg_right _ hp.le
      refine sub_le_sub ?_ le_rfl
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < m by omega)
      · exact_mod_cast Nat.le_succ m
    obtain ⟨u,hu,hu'⟩ := h _ (sub_nonneg.mpr hmono)
    refine ⟨fun i => z i * u i, ?_⟩
    intro t ht htm
    by_cases ht' : t ≤ m
    · convert WeightedPath.mul (hz t ht ht') hu using 1
      unfold α
      ring
    · have he : t = m+1 := by omega
      subst t
      convert WeightedPath.mul (hz m hm le_rfl) hu' using 1
      unfold α
      have hid (j : ℕ) : (1 - ρ) * ((1 / (j:ℝ) - ρ) / (1 - ρ)) = 1 / (j:ℝ) - ρ :=
        mul_div_cancel₀ _ hp.ne'
      linarith only [hid m, hid (m+1)]

theorem endpoints_of_scales (h : TwoScales shape) : Endpoints finiteSq shape := by
  intro n hn
  obtain ⟨w,a,b,ha,hr,h1,h2⟩ := h n hn
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hr1 : b/a < 1 := hr.trans_le (by simpa using one_div_le_one_div_of_le zero_lt_one hn')
  have step := identical_interval ha h1 h2
  obtain ⟨z,hz⟩ := synchronize hr1 step n hn
  obtain ⟨u,hu,_⟩ := step _ (div_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hr1.le))
  refine ⟨fun i => z i * u i, ?_⟩
  intro t ht htn
  simpa only [sub_add_cancel] using WeightedPath.mul (hz t ht htn) hu

theorem ramsey_of_scales (a : Fin s → Space d)
    (h : TwoScales (fun i j => dist (a i) (a j) ^ 2)) : Ramsey a := by
  exact ramsey_of_word a finiteSq finite_letters
    (fun r _ c => word_ramsey _ _ (endpoints_of_scales h) r c)

end
end OAI.EuclideanRamsey
