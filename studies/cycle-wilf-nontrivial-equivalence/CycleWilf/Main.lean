import CycleWilf.Bijection

/-!
# Question 7.1

The cycle `loop m` on `m + 5` entries gives a pair of patterns of size `m + 6` that are cycle-Wilf
equivalent and are not related by inverse or reverse-complement.
-/

namespace CycleWilf

/-- `σ` and `τ` are cycle-Wilf equivalent: they are avoided equally often at every size. -/
def CycleWilfEq {k l : Nat} (σ : Perm k) (τ : Perm l) : Prop := ∀ n, cav n σ = cav n τ

/-- `τ` is none of the four patterns obtained from `σ` by inverse and reverse-complement. -/
def Unrelated {k : Nat} (σ τ : Perm k) : Prop :=
  τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ revPerm * σ * revPerm ∧ τ ≠ revPerm * σ⁻¹ * revPerm

/-! ## When the pair is nontrivial -/

theorem plus_inj {k : Nat} {c d : Perm k} (h : plus c = plus d) : c = d := Perm.ext fun i => by
  have : (c i).succ = (d i).succ := congrArg (fun π : Perm (k + 1) => π i.succ) h
  exact Fin.succ_inj.mp this

theorem plus_inv {k : Nat} (c : Perm k) : (plus c)⁻¹ = plus c⁻¹ := Perm.ext fun i =>
  Fin.cases rfl (fun _ => rfl) i

/-- If a pattern `plus d` is a reverse-complement of `plus c`, then `c` fixes its last entry. -/
theorem last_fixed {k : Nat} {c d : Perm (k + 1)} (h : plus d = rc (plus c)) :
    c (rev 0) = rev 0 := by
  have h1 : (0 : Fin (k + 2)) = rev (plus c (rev 0)) :=
    congrArg (fun π : Perm (k + 2) => π 0) h
  have h2 : (rev 0 : Fin (k + 2)) = plus c (rev 0) := by
    rw [← rev_rev (plus c (rev 0)), ← h1]
  have h3 : (rev 0 : Fin (k + 2)) = (rev 0 : Fin (k + 1)).succ := Fin.ext rfl
  rw [h3, plus_succ] at h2
  exact (Fin.succ_inj.mp h2).symm

/-- `plus c` and `plus (rc c)` are unrelated when `rc c` is neither `c` nor its inverse and `c`
moves its last entry. -/
theorem unrelated_plus {k : Nat} {c : Perm (k + 1)} (h1 : rc c ≠ c) (h2 : rc c ≠ c⁻¹)
    (h3 : c (rev 0) ≠ rev 0) : Unrelated (plus c) (plus (rc c)) := by
  refine ⟨fun h => h1 (plus_inj h), fun h => h2 (plus_inj (h.trans (plus_inv c))),
    fun h => h3 (last_fixed h), fun h => ?_⟩
  have h : plus (rc c) = rc (plus c⁻¹) := by rw [← plus_inv]; exact h
  have h4 : c.invFun (rev 0) = rev 0 := last_fixed h
  refine h3 ?_
  have := c.right_inv (rev 0)
  rwa [h4] at this

/-! ## The cycle `0, 1, ..., m + 2, m + 4, m + 3` -/

/-- The map behind `loop`. -/
def next (m x : Nat) : Nat :=
  if x = m + 3 then 0 else if x = m + 4 then m + 3 else if x = m + 2 then m + 4 else x + 1

/-- The inverse of `next`. -/
def prev (m x : Nat) : Nat :=
  if x = 0 then m + 3 else if x = m + 3 then m + 4 else if x = m + 4 then m + 2 else x - 1

theorem ne_add {m a b : Nat} (h : a ≠ b) : m + a ≠ m + b := fun e => h (Nat.add_left_cancel e)

theorem next_small {m x : Nat} (h : x < m + 2) : next m x = x + 1 := by
  unfold next
  rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_succ_self _))),
    ite_eq_right (Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_add_of_pos_right (k := 2) (by decide)))),
    ite_eq_right (Nat.ne_of_lt h)]

theorem next_a (m : Nat) : next m (m + 2) = m + 4 := by
  unfold next
  rw [ite_eq_right (ne_add (by decide)), ite_eq_right (ne_add (by decide)), ite_eq_left rfl]

theorem next_b (m : Nat) : next m (m + 4) = m + 3 := by
  unfold next
  rw [ite_eq_right (ne_add (by decide)), ite_eq_left rfl]

theorem next_c (m : Nat) : next m (m + 3) = 0 := by unfold next; rw [ite_eq_left rfl]

theorem prev_small {m x : Nat} (h : x < m + 2) : prev m (x + 1) = x := by
  unfold prev
  rw [ite_eq_right (Nat.succ_ne_zero x),
    ite_eq_right (Nat.ne_of_lt (Nat.succ_lt_succ h)),
    ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.succ_lt_succ h)))]
  rfl

theorem prev_a (m : Nat) : prev m (m + 4) = m + 2 := by
  unfold prev
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (ne_add (by decide)), ite_eq_left rfl]

theorem prev_b (m : Nat) : prev m (m + 3) = m + 4 := by
  unfold prev
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left rfl]

theorem prev_c (m : Nat) : prev m 0 = m + 3 := by unfold prev; rw [ite_eq_left rfl]

/-- The four kinds of entry below `m + 5`. -/
theorem four_cases {m x : Nat} (h : x < m + 5) :
    x < m + 2 ∨ x = m + 2 ∨ x = m + 3 ∨ x = m + 4 := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem next_lt {m x : Nat} (h : x < m + 5) : next m x < m + 5 := by
  rcases four_cases h with h | h | h | h
  · rw [next_small h]; exact Nat.lt_trans (Nat.succ_lt_succ h) (Nat.add_lt_add_left (by decide) m)
  · rw [h, next_a]; exact Nat.lt_succ_self _
  · rw [h, next_c]; exact Nat.succ_pos _
  · rw [h, next_b]; exact Nat.add_lt_add_left (by decide) m

theorem prev_lt {m x : Nat} (h : x < m + 5) : prev m x < m + 5 := by
  cases x with
  | zero => rw [prev_c]; exact Nat.add_lt_add_left (by decide) m
  | succ x =>
    rcases four_cases h with h | h | h | h
    · rw [prev_small (Nat.lt_of_succ_lt h)]; exact Nat.lt_of_succ_lt ‹_›
    · rw [prev_small (by rw [← h]; exact Nat.lt_succ_self x)]; exact Nat.lt_of_succ_lt ‹_›
    · rw [h, prev_b]; exact Nat.lt_succ_self _
    · rw [h, prev_a]; exact Nat.add_lt_add_left (by decide) m

theorem prev_next {m x : Nat} (h : x < m + 5) : prev m (next m x) = x := by
  rcases four_cases h with h | h | h | h
  · rw [next_small h, prev_small h]
  · rw [h, next_a, prev_a]
  · rw [h, next_c, prev_c]
  · rw [h, next_b, prev_b]

theorem next_prev {m x : Nat} (h : x < m + 5) : next m (prev m x) = x := by
  cases x with
  | zero => rw [prev_c, next_c]
  | succ x =>
    rcases four_cases h with h | h | h | h
    · rw [prev_small (Nat.lt_of_succ_lt h), next_small (Nat.lt_of_succ_lt h)]
    · have h' : x < m + 2 := by rw [← h]; exact Nat.lt_succ_self x
      rw [prev_small h', next_small h']
    · rw [h, prev_b, next_b]
    · rw [h, prev_a, next_a]

/-- The cycle `0, 1, ..., m + 2, m + 4, m + 3` on `m + 5` entries. -/
def loop (m : Nat) : Perm (m + 5) where
  toFun x := ⟨next m x.val, next_lt x.isLt⟩
  invFun x := ⟨prev m x.val, prev_lt x.isLt⟩
  left_inv x := Fin.ext (prev_next x.isLt)
  right_inv x := Fin.ext (next_prev x.isLt)

theorem same_next {m : Nat} {x y : Fin (m + 5)} (h : next m x.val = y.val) :
    Same (loop m) x y := ⟨1, Fin.ext h⟩

theorem from_zero (m : Nat) : ∀ (x : Nat) (h : x < m + 3),
    Same (loop m) 0 ⟨x, Nat.lt_trans h (Nat.add_lt_add_left (by decide) m)⟩
  | 0, _ => Same.refl _ _
  | x + 1, h => (from_zero m x (Nat.lt_of_succ_lt h)).trans
      (same_next (next_small (Nat.lt_of_succ_lt_succ h)))

theorem oneCycle_loop (m : Nat) : OneCycle (loop m) := by
  have h2 := from_zero m (m + 2) (Nat.lt_succ_self _)
  have h4 : Same (loop m) 0 ⟨m + 4, Nat.lt_succ_self _⟩ := h2.trans (same_next (next_a m))
  have h3 : Same (loop m) 0 ⟨m + 3, Nat.add_lt_add_left (by decide) m⟩ :=
    h4.trans (same_next (next_b m))
  have h0 : ∀ i, Same (loop m) 0 i := by
    rintro ⟨x, hx⟩
    rcases four_cases hx with h | h | h | h
    · exact from_zero m x (Nat.lt_succ_of_lt h)
    · subst h; exact h2
    · subst h; exact h3
    · subst h; exact h4
  exact fun i j => (h0 i).symm.trans (h0 j)

/-- The value of `rc (loop m)` at `1`. -/
theorem rc_loop_one (m : Nat) : (rc (loop m) ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩).val = m + 4 := by
  show m + 5 - (next m (m + 3) + 1) = m + 4
  rw [next_c]
  rfl

theorem rc_loop_ne (m : Nat) : rc (loop m) ≠ loop m := fun h => by
  have h1 := rc_loop_one m
  rw [h] at h1
  have h1 : next m 1 = m + 4 := h1
  rw [next_small (Nat.succ_lt_succ (Nat.succ_pos _))] at h1
  exact absurd (Nat.succ.inj (Nat.succ.inj h1)) (Nat.succ_ne_zero _).symm

theorem rc_loop_ne_inv (m : Nat) : rc (loop m) ≠ (loop m)⁻¹ := fun h => by
  have h1 := rc_loop_one m
  rw [h] at h1
  have h1 : prev m (0 + 1) = m + 4 := h1
  rw [prev_small (Nat.succ_pos _)] at h1
  exact absurd h1 (Nat.succ_ne_zero _).symm

theorem loop_last (m : Nat) : loop m (rev 0) ≠ rev 0 := fun h => by
  have h1 : next m (m + 4) = m + 4 := congrArg Fin.val h
  rw [next_b] at h1
  exact absurd h1 (ne_add (by decide))

/-! ## Answers -/

/-- There is a nontrivial pair of every size from 6 upwards. -/
theorem nontrivial_pair (m : Nat) :
    CycleWilfEq (plus (loop m)) (plus (rc (loop m))) ∧
      Unrelated (plus (loop m)) (plus (rc (loop m))) :=
  ⟨cav_plus_rc (oneCycle_loop m),
    unrelated_plus (rc_loop_ne m) (rc_loop_ne_inv m) (loop_last m)⟩

/-- **Question 7.1 of arXiv:2612.29990 has the answer yes.** -/
theorem nontrivial_equivalence :
    ∃ k : Nat, 0 < k ∧ ∃ σ τ : Perm k,
      (∀ n : Nat, cav n σ = cav n τ) ∧
      τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ revPerm * σ * revPerm ∧ τ ≠ revPerm * σ⁻¹ * revPerm :=
  ⟨6, by decide, plus (loop 0), plus (rc (loop 0)), nontrivial_pair 0⟩

/-- The same answer stated with sizes of sets, without the function `cav`. -/
theorem nontrivial_equivalence_sets :
    ∃ k : Nat, 0 < k ∧ ∃ σ τ : Perm k,
      (∀ n : Nat, ∃ N : Nat, IsCard (fun π : Perm n => ¬ CycleContains π σ) N ∧
        IsCard (fun π : Perm n => ¬ CycleContains π τ) N) ∧
      τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ revPerm * σ * revPerm ∧ τ ≠ revPerm * σ⁻¹ * revPerm :=
  ⟨6, by decide, plus (loop 0), plus (rc (loop 0)),
    fun n => ⟨cav n (plus (loop 0)), isCard_cav n _, by
      rw [(nontrivial_pair 0).1 n]; exact isCard_cav n _⟩,
    (nontrivial_pair 0).2⟩

/-- Nontrivial pairs exist for every size `k ≥ 6`. -/
theorem nontrivial_every_size (k : Nat) (hk : 6 ≤ k) :
    ∃ σ τ : Perm k, CycleWilfEq σ τ ∧ Unrelated σ τ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  exact ⟨_, _, nontrivial_pair m⟩

/-- The pair of size 6 in one-line notation, with entries counted from 0. -/
theorem witness_values :
    (finList 6).map (fun i => (plus (loop 0) i).val) = [0, 2, 3, 5, 1, 4] ∧
      (finList 6).map (fun i => (plus (rc (loop 0)) i).val) = [0, 2, 5, 1, 3, 4] := by
  decide

/-- Containment is not a vacuous condition: at size 6 the pattern contains itself and the identity
avoids it. -/
theorem contains_check : CycleContains (plus (loop 0)) (plus (loop 0)) ∧
    ¬ CycleContains (⟨id, id, fun _ => rfl, fun _ => rfl⟩ : Perm 6) (plus (loop 0)) := by
  refine ⟨keep_all _, ?_⟩
  rintro ⟨f, hf, hr⟩
  obtain ⟨t, _, h, _⟩ := hr 1
  have h : f 1 = f 2 := by
    have e : ∀ (t : Nat) (x : Fin 6), iter (fun x : Fin 6 => x) t x = x := by
      intro t
      induction t with
      | zero => exact fun _ => rfl
      | succ t ih => exact fun x => ih x
    exact (e t _).symm.trans h
  exact absurd (h ▸ hf 1 2 (by decide)) (Nat.lt_irrefl _)

end CycleWilf
