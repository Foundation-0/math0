import Eim1Cert.Det
/-!
# What the two acts of *Marionettes* determine

Three machines run three jobs each. The hand of machine B is raised by `h`. The unknown costs are
`x = A3`, `y = B2`, `z = B3`, `u = C1`, `v = C2`, and `w` is the release of machine C.
-/
namespace Eim1.Marionettes
open Eim1

def mx (a b : Nat) : Nat := if a ≤ b then b else a

theorem mx_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : mx a b ≤ c := by
  unfold mx; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact h2
  · simp only [h, ↓reduceIte]; exact h1
theorem le_left (a b : Nat) : a ≤ mx a b := by
  unfold mx; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact Nat.le_refl a
theorem le_right (a b : Nat) : b ≤ mx a b := by
  unfold mx; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact Nat.le_refl b
  · simp only [h, ↓reduceIte]; exact Nat.le_of_not_le h
theorem mx_or (a b : Nat) : mx a b = a ∨ mx a b = b := by
  unfold mx; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact Or.inr trivial
  · simp only [h, ↓reduceIte]; exact Or.inl trivial
theorem mx_add (a b c : Nat) : mx a b + c = mx (a + c) (b + c) := by
  unfold mx; by_cases h : a ≤ b
  · simp only [h, Nat.add_le_add_right h c, ↓reduceIte]
  · have : ¬ a + c ≤ b + c := fun q => h (Nat.le_of_add_le_add_right q)
    simp only [h, this, ↓reduceIte]
theorem mx_left {a b : Nat} (h : b ≤ a) : mx a b = a := Nat.le_antisymm (mx_le (Nat.le_refl a) h) (le_left a b)
theorem mx_right {a b : Nat} (h : a ≤ b) : mx a b = b := Nat.le_antisymm (mx_le h (Nat.le_refl b)) (le_right a b)

/-! Starting times. Machine A starts its jobs at `0, 1, 4`. -/
def B1 (h : Nat) : Nat := 2 + h
def B2 (h : Nat) : Nat := mx 4 (B1 h + 1)
def B3 (x y h : Nat) : Nat := mx (4 + x) (B2 h + y)
def C1 (w h : Nat) : Nat := mx w (B1 h + 1)
def C2 (y u w h : Nat) : Nat := mx (C1 w h + u) (B2 h + y)
def C3 (x y z u v w h : Nat) : Nat := mx (B3 x y h + z) (C2 y u w h + v)

/-- What the text says: job C2 stands still at `+2` and has moved at `+3`, and job C3 stands
still at `+4` and has moved at `+5`. -/
def Acts (x y z u v w : Nat) : Prop :=
  C2 y u w 2 = C2 y u w 0 ∧ C2 y u w 0 < C2 y u w 3 ∧
  C3 x y z u v w 4 = C3 x y z u v w 0 ∧ C3 x y z u v w 0 < C3 x y z u v w 5
instance (x y z u v w) : Decidable (Acts x y z u v w) := by unfold Acts; exact inferInstance

/-- A job that waits for a fixed time `a` and a moving time `b + h` first moves after `h = k`
exactly when `a = b + k`. -/
theorem switch (a b : Nat) {k : Nat} (hk : 0 < k) :
    (mx a (b + k) = mx a (b + 0) ∧ mx a (b + 0) < mx a (b + (k + 1))) ↔ a = b + k := by
  constructor
  · intro ⟨h1, h2⟩
    cases Nat.lt_or_ge b a with
    | inl g =>
      have e : mx a (b + 0) = a := mx_left (Nat.le_of_lt g)
      rw [e] at h1 h2
      have l1 : b + k ≤ a := h1 ▸ le_right a (b + k)
      refine Nat.le_antisymm (Nat.le_of_lt_succ ?_) l1
      cases mx_or a (b + (k + 1)) with
      | inl q => rw [q] at h2; exact absurd h2 (Nat.lt_irrefl _)
      | inr q => rw [q] at h2; exact h2
    | inr g =>
      have e : mx a (b + 0) = b := mx_right g
      rw [e] at h1
      exact absurd (Nat.le_trans (le_right a (b + k)) (Nat.le_of_eq h1)) (Nat.not_le.mpr (Nat.lt_add_of_pos_right hk))
  · intro e; subst e
    rw [mx_left (Nat.le_refl _), mx_left (Nat.add_le_add_left (Nat.zero_le k) b), mx_right (Nat.add_le_add_left (Nat.le_succ k) b)]
    exact ⟨rfl, Nat.lt_succ_self _⟩

/-- Such a job moves by `(h - k)_+`. -/
theorem moved (b k h : Nat) : mx (b + k) (b + h) = b + k + (h - k) := by
  cases Nat.le_total h k with
  | inl g => rw [mx_left (Nat.add_le_add_left g b), Nat.sub_eq_zero_of_le g, Nat.add_zero]
  | inr g => rw [mx_right (Nat.add_le_add_left g b), Nat.add_assoc, Nat.add_sub_cancel' g]

theorem mx_swap (a b c d : Nat) : mx (mx a b) (mx c d) = mx (mx a c) (mx b d) := by
  have q (a b c d : Nat) : mx (mx a b) (mx c d) ≤ mx (mx a c) (mx b d) :=
    mx_le (mx_le (Nat.le_trans (le_left a c) (le_left _ _)) (Nat.le_trans (le_left b d) (le_right _ _)))
      (mx_le (Nat.le_trans (le_right a c) (le_left _ _)) (Nat.le_trans (le_right b d) (le_right _ _)))
  exact Nat.le_antisymm (q a b c d) (q a c b d)
theorem mx_assoc (a b c : Nat) : mx (mx a b) c = mx a (mx b c) :=
  Nat.le_antisymm
    (mx_le (mx_le (le_left _ _) (Nat.le_trans (le_left b c) (le_right _ _))) (Nat.le_trans (le_right b c) (le_right _ _)))
    (mx_le (Nat.le_trans (le_left a b) (le_left _ _)) (mx_le (Nat.le_trans (le_right a b) (le_left _ _)) (le_right _ _)))

/-- Job C2 as a fixed time against a moving one. -/
theorem C2_form (y u w h : Nat) : C2 y u w h = mx (mx (w + u) (4 + y)) (3 + mx u y + h) := by
  unfold C2 C1 B2 B1
  have e : mx (2 + h + 1 + u) (2 + h + 1 + y) = 3 + mx u y + h := by
    rw [show 2 + h + 1 + u = u + (3 + h) by lin_int [] [u, h] [], show 2 + h + 1 + y = y + (3 + h) by lin_int [] [y, h] [], ← mx_add]
    generalize mx u y = m; lin_int [] [m, h] []
  rw [mx_add, mx_add, mx_swap, e]

/-- Job C3 as a fixed time against a moving one. -/
theorem C3_form (x y z u v w h : Nat) : C3 x y z u v w h =
    mx (mx (4 + x + z) (mx (4 + y + z) (mx (w + u) (4 + y) + v))) (3 + mx (y + z) (mx u y + v) + h) := by
  unfold C3
  rw [C2_form]
  unfold B3 B2 B1
  have e : mx (2 + h + 1 + y + z) (3 + mx u y + h + v) = 3 + mx (y + z) (mx u y + v) + h := by
    generalize mx u y = m
    rw [show 2 + h + 1 + y + z = y + z + (3 + h) by lin_int [] [y, z, h] [], show 3 + m + h + v = m + v + (3 + h) by lin_int [] [m, v, h] [], ← mx_add]
    generalize mx (y + z) (m + v) = M; lin_int [] [M, h] []
  rw [mx_add _ _ z, mx_add _ _ y, mx_add _ _ z, mx_add _ _ v, mx_assoc, mx_swap (4 + y + z), e, ← mx_assoc]

/-- **The text amounts to two equations.** This holds for all costs. -/
theorem acts_iff (x y z u v w : Nat) :
    Acts x y z u v w ↔ w + u = 5 + mx u y ∧ x + z = 3 + mx (y + z) (mx u y + v) := by
  unfold Acts
  rw [C2_form, C2_form, C2_form, C3_form, C3_form, C3_form, ← and_assoc]
  have hy := le_right u y
  have m1 := le_left (y + z) (mx u y + v)
  have m2 := le_right (y + z) (mx u y + v)
  generalize mx (y + z) (mx u y + v) = M at *
  have s1 := switch (mx (w + u) (4 + y)) (3 + mx u y) (k := 2) (by decide)
  have s2 := switch (mx (4 + x + z) (mx (4 + y + z) (mx (w + u) (4 + y) + v))) (3 + M) (k := 4) (by decide)
  rw [s1, s2]
  generalize mx u y = m at *
  have big {a b c : Nat} (h : b < c) : mx a b = c ↔ a = c := by
    constructor
    · intro e
      cases mx_or a b with
      | inl q => exact q.symm.trans e
      | inr q => exact absurd (q.symm.trans e) (Nat.ne_of_lt h)
    · intro e; rw [e]; exact mx_left (Nat.le_of_lt h)
  rw [big (show 4 + y < 3 + m + 2 by lin_int [] [y, m] [hy])]
  constructor
  · intro ⟨e1, e2⟩
    have e1' : w + u = 5 + m := by lin_int [] [w, u, m] [e1]
    refine ⟨e1', ?_⟩
    rw [e1', mx_left (show 4 + y ≤ 5 + m by lin_int [] [y, m] [hy]), big] at e2
    · lin_int [] [x, z, M] [e2]
    · exact Nat.lt_of_le_of_lt (mx_le (c := 5 + M) (by lin_int [] [y, z, M] [m1]) (by lin_int [] [m, v, M] [m2]))
        (by lin_int [] [M] [])
  · intro ⟨e1, e2⟩
    refine ⟨by lin_int [] [w, u, m] [e1], ?_⟩
    rw [e1, mx_left (show 4 + y ≤ 5 + m by lin_int [] [y, m] [hy]), big]
    · lin_int [] [x, z, M] [e2]
    · exact Nat.lt_of_le_of_lt (mx_le (c := 5 + M) (by lin_int [] [y, z, M] [m1]) (by lin_int [] [m, v, M] [m2]))
        (by lin_int [] [M] [])

/-! ### Counting the tables -/

/-- Count the tables with costs `1..a` and release `0..b-1` that pass a test. -/
def tally (a b : Nat) (t : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Nat :=
  sum a fun x => sum a fun y => sum a fun z => sum a fun u => sum a fun v => sum b fun w =>
    bif t (x + 1) (y + 1) (z + 1) (u + 1) (v + 1) w then 1 else 0
/-- The text, as the two equations. -/
def story (x y z u v w : Nat) : Bool := Nat.beq (w + u) (5 + mx u y) && Nat.beq (x + z) (3 + mx (y + z) (mx u y + v))

theorem story_iff (x y z u v w : Nat) : story x y z u v w = true ↔ Acts x y z u v w := by
  rw [acts_iff]; unfold story
  constructor
  · intro h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
  · intro ⟨h1, h2⟩; rw [h1, h2, Nat.beq_refl, Nat.beq_refl]; rfl

/-- Costs from 1 to 6: 306 tables. -/
theorem count_six : tally 6 9 story = 306 := by decide +kernel
/-- **Costs from 1 to 4: twenty tables.** -/
theorem count_four : tally 4 9 story = 20 := by decide +kernel
/-- Asking also that C2 touches B2 at `+2`: ten. -/
theorem count_touch : tally 4 9 (fun x y z u v w => story x y z u v w && Nat.beq (C1 w 2 + u) (B2 2 + y)) = 10 := by decide +kernel
/-- Asking also that both paths to C3 meet at `+4`: four. -/
theorem count_both : tally 4 9 (fun x y z u v w => story x y z u v w && Nat.beq (C1 w 2 + u) (B2 2 + y) &&
    Nat.beq (B3 x y 4 + z) (C2 y u w 4 + v)) = 4 := by decide +kernel

/-- The four last tables are `(4, 1, z, 1, z, 5)`, one for each `z` from 1 to 4. -/
theorem four_tables : ∀ z, z < 4 → story 4 1 (z + 1) 1 (z + 1) 5 = true ∧
    C1 5 2 + 1 = B2 2 + 1 ∧ B3 4 1 4 + (z + 1) = C2 1 1 5 4 + (z + 1) := by decide +kernel

/-- **No bell tells the four apart.** For every `z` and every lift `h` each job moves by the same amount. -/
theorem same_motion (z h : Nat) : B2 h = 4 + (h - 1) ∧ B3 4 1 h = 8 + (h - 4) ∧ C1 5 h = 5 + (h - 2) ∧
    C2 1 1 5 h = 6 + (h - 2) ∧ C3 4 1 z 1 z 5 h = 8 + z + (h - 4) := by
  have b2 : B2 h = 4 + (h - 1) := by
    unfold B2 B1; rw [← moved 3 1 h]; congr 1; lin_int [] [h] []
  have c1 : C1 5 h = 5 + (h - 2) := by
    unfold C1 B1; rw [← moved 3 2 h]; congr 1; lin_int [] [h] []
  have c2 : C2 1 1 5 h = 6 + (h - 2) := by
    rw [C2_form]; exact moved 4 2 h
  have b3 : B3 4 1 h = 8 + (h - 4) := by
    unfold B3 B2 B1; rw [← moved 4 4 h, mx_add, ← mx_assoc]
    have : mx (4 + 4) (4 + 1) = 4 + 4 := rfl
    rw [this]; congr 1; lin_int [] [h] []
  refine ⟨b2, b3, c1, c2, ?_⟩
  rw [C3_form]
  have e1 : mx (4 + 4 + z) (mx (4 + 1 + z) (mx (5 + 1) (4 + 1) + z)) = 4 + z + 4 := by
    have : mx (5 + 1) (4 + 1) = 6 := rfl
    rw [this, mx_left]
    · lin_int [] [z] []
    · exact mx_le (by lin_int [] [z] []) (by lin_int [] [z] [])
  have e2 : 3 + mx (1 + z) (mx 1 1 + z) + h = 4 + z + h := by
    have : mx 1 1 = 1 := rfl
    rw [this, mx_left (Nat.le_refl _)]; lin_int [] [z, h] []
  rw [e1, e2, moved]; lin_int [] [z, (h - 4 : Nat)] []

/-- Only the starting time of the last job at rest, `8 + z`, tells them apart. -/
theorem last_start (z : Nat) : C3 4 1 z 1 z 5 0 = 8 + z := (same_motion z 0).2.2.2.2

/-- Every table on the list of twenty has `x = 4`, `y = 1`, `w = 5`. -/
theorem fixed_costs : tally 4 9 (fun x y z u v w => story x y z u v w && !(Nat.beq x 4 && Nat.beq y 1 && Nat.beq w 5)) = 0 := by
  decide +kernel
/-- They still differ in three independent directions, so exactly three linear equations hold for
all of them. The columns are the changes in `z`, `u`, `v` from the table `(4, 1, 1, 1, 1, 5)`. -/
theorem three_directions : story 4 1 1 1 1 5 = true ∧ story 4 1 4 1 1 5 = true ∧ story 4 1 4 4 1 5 = true ∧
    story 4 1 4 1 4 5 = true ∧ det 3 (fun i j => match i, j with
      | 0, 0 => 3 | 0, 1 => 0 | 0, _ => 0 | 1, 0 => 3 | 1, 1 => 3 | 1, _ => 0 | _, 0 => 3 | _, 1 => 0 | _, _ => 3) = 27 := by
  decide +kernel

end Eim1.Marionettes
