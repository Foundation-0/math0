import Balance

namespace BelyiTowers

/-- Count exceptional points, not the sum of their multiplicities. -/
def misses (m : Nat) (xs : List Nat) := xs.countP fun e => decide (¬m ∣ e)

def exceptions (fs : List Fibre) := total fs (fun f => misses f.order f.parts)

theorem local_saving {m : Nat} (hm : 0 < m) (xs : List Nat) :
    (xs.length : Rat) - cost m xs ≤ misses m xs ∧
    ((xs.length : Rat) - cost m xs = misses m xs ↔ ∀ e ∈ xs, m ∣ e) := by
  have hp := Rat.natCast_pos.mpr hm
  induction xs with
  | nil => simp [cost, modes, misses]; grind
  | cons e xs ih =>
    have split : cost m (e::xs) = (m.gcd e : Rat)/m + cost m xs := by
      simp only [cost, modes, List.map_cons, List.sum_cons, Rat.natCast_add]
      grind
    simp only [List.length_cons, Rat.natCast_add, split, List.forall_mem_cons]
    by_cases he : m ∣ e
    · have same : misses m (e::xs) = misses m xs := by simp [misses, he]
      have eq : (m.gcd e : Rat)/m = 1 := by
        rw [Nat.gcd_eq_left he]
        have := Rat.ne_of_gt hp
        grind
      rw [same, eq]
      grind
    · have succ : misses m (e::xs) = misses m xs + 1 := by simp [misses, he]
      have pos : 0 < (m.gcd e : Rat)/m := by
        rw [Rat.lt_div_iff hp, Rat.zero_mul]
        exact Rat.natCast_pos.mpr (Nat.gcd_pos_of_pos_left e hm)
      rw [succ, Rat.natCast_add]
      grind

theorem saving_bound {D : Nat} {fs : List Fibre} (hv : Valid D fs) :
    saving fs ≤ exceptions fs ∧
    (saving fs = exceptions fs ↔ ∀ f ∈ fs, ∀ e ∈ f.parts, f.order ∣ e) := by
  induction fs with
  | nil => simp [saving, reduced, weight, exceptions, total]; grind
  | cons f fs ih =>
    simp only [Valid, List.forall_mem_cons] at hv
    specialize ih hv.2
    have h := local_saving hv.1.1 f.parts
    simp only [saving, reduced, weight, exceptions, total, List.map_cons,
      List.sum_cons, List.forall_mem_cons] at ih ⊢
    grind

/-- A many-fibre divisibility bound with a complete equality criterion. -/
theorem divisibility_bound {D g h R : Nat} {fs : List Fibre} (hv : Valid D fs)
    (rh : Hurwitz D g h R fs) :
    let a := D * (2 * (h : Rat) - 2 + fs.length - reciprocal fs) + R
    let b := 2 * (g : Rat) - 2 + exceptions fs
    a ≤ b ∧ (a = b ↔ ∀ f ∈ fs, ∀ e ∈ f.parts, e = f.order) := by
  have h1 := conservation hv rh
  have h2 := (fibre_balance hv).2.2
  have h3 := saving_bound hv
  dsimp
  refine ⟨by grind, ?_⟩
  constructor
  · intro he f hf e hm
    have hc : correction fs = 0 := by grind
    have hs : saving fs = exceptions fs := by grind
    exact Nat.dvd_antisymm (h2.2.mp hc f hf e hm) (h3.2.mp hs f hf e hm)
  · intro he
    have hc := h2.2.mpr (fun f hf e hm => by simp [he f hf e hm])
    have hs := h3.2.mpr (fun f hf e hm => by simp [he f hf e hm])
    grind

/-- Slope bounds alone allow every scale at and below the critical margin. -/
theorem scale_dichotomy (d w lam : Rat) (hl : 0 ≤ lam) :
    (lam*w < d ↔ ∃ bound : Rat, ∀ L H rho : Rat,
      d*L ≤ H → rho ≤ w*L → H ≤ lam*rho + 1 → L ≤ bound) := by
  constructor
  · intro h
    refine ⟨1 / (d - lam*w), ?_⟩
    intro L H rho a b c
    have hb := Rat.mul_le_mul_of_nonneg_left b hl
    have hp : 0 < d - lam*w := by grind
    have ht := Rat.div_lt_iff (a := 1) (c := L) hp
    grind
  · rintro ⟨B, h⟩
    apply Classical.byContradiction
    intro neg
    let L := max B 0 + 1
    have hL : 0 ≤ L := by unfold L; grind
    have hB : B < L := by unfold L; grind
    have ht := Rat.mul_le_mul_of_nonneg_right (show d ≤ lam*w by grind) hL
    have := h L (d*L) (w*L) Rat.le_refl Rat.le_refl (by grind)
    grind

#print axioms local_saving
#print axioms saving_bound
#print axioms divisibility_bound
#print axioms scale_dichotomy

end BelyiTowers
