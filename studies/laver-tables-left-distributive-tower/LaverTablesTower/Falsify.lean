import LaverTablesTower.Algebra
import LaverTablesTower.Orders

/-!
# Rigidity and explicit failures
-/
namespace LaverTablesTower
namespace A
variable {m : Nat}

/-- Change the entry at row `a`, column `b` to `v`. -/
def mutate (a b v : A m) : A m → A m → A m := fun x y => if x = a ∧ y = b then v else mul x y

/-- Left distributivity alone. -/
def LD (op : A m → A m → A m) : Prop := ∀ x y z, op x (op y z) = op (op x y) (op x z)

instance (op : A m → A m → A m) : Decidable (LD op) :=
  inferInstanceAs (Decidable (∀ x y z, op x (op y z) = op (op x y) (op x z)))

/-- **Rigidity for every `m`**: a table with `a * 1 = a + 1` that differs from `A_m` anywhere
violates the distributive law, already on a triple `(a, b, 1)`. -/
theorem violates {op : A m → A m → A m} (hg : ∀ a, op a (cls m 1) = succ a) (h : op ≠ mul) :
    ∃ a b, op a (op b (cls m 1)) ≠ op (op a b) (op a (cls m 1)) := by
  apply Classical.byContradiction
  intro h1
  apply h
  apply IsRec.eq_mul
  refine ⟨fun a b => ?_, hg⟩
  have h2 : op a (op b (cls m 1)) = op (op a b) (op a (cls m 1)) :=
    Classical.byContradiction fun h3 => h1 ⟨a, b, h3⟩
  rwa [hg, hg] at h2

/-- **Single entries, every `m`**: changing one entry outside the column of `1` always destroys
left distributivity. -/
theorem mutate_not_LD {a b v : A m} (hb : b ≠ cls m 1) (hv : v ≠ mul a b) :
    ¬ LD (mutate a b v) := by
  intro h
  have hg : ∀ x, mutate a b v x (cls m 1) = succ x := by
    intro x; unfold mutate
    rw [ite_eq_right (fun h1 => hb h1.2.symm), mul_gen]
  have hne : mutate a b v ≠ mul := by
    intro h1
    have h2 := congrFun (congrFun h1 a) b
    unfold mutate at h2
    rw [ite_eq_left ⟨rfl, rfl⟩] at h2
    exact hv h2
  obtain ⟨x, y, h1⟩ := violates hg hne
  exact h1 (h x y _)

/-- The table `A_3`, three bits per entry. -/
def packed : Nat := 0xe38e38c30c30fa8fa8820820f18f18d10d10fac688

/-- Reading the packed table. -/
def tab3 (a b : A 3) : A 3 := cls 3 (packed >>> (3 * (8 * a.val + b.val)))

theorem mul_eq_tab3 : (mul : A 3 → A 3 → A 3) = tab3 := by
  have h : ∀ a b : A 3, mul a b = tab3 a b := by decide +kernel
  funext a b; exact h a b

/-- **Every single entry of `A_2`**, including the column of `1`. -/
theorem mutate_two (a b v : A 2) (hv : v ≠ mul a b) : ¬ LD (mutate a b v) := by
  by_cases hb : b = cls 2 1
  · subst hb; revert a v; decide +kernel
  · exact mutate_not_LD hb hv

/-- **Every single entry of `A_3`**, including the column of `1`. -/
theorem mutate_three (a b v : A 3) (hv : v ≠ mul a b) : ¬ LD (mutate a b v) := by
  by_cases hb : b = cls 3 1
  · subst hb; revert a v
    unfold mutate; rw [mul_eq_tab3]
    decide +kernel
  · exact mutate_not_LD hb hv

/-- In `A_1` the statement fails: two single changes in the column of `1` stay left
distributive.  They give the projection to the right factor and the constant `0`. -/
theorem mutate_one : ∀ a b v : A 1, v ≠ mul a b → (LD (mutate a b v) ↔ b = cls 1 1) := by
  decide +kernel

/-- Cyclic addition satisfies `a * 1 = a + 1`. -/
def cyc (a b : A m) : A m := cls m (a.val + b.val)

theorem cyc_gen (a : A m) : cyc a (cls m 1) = succ a := by
  apply Fin.ext; show (a.val + 1 % 2 ^ m) % 2 ^ m = (a.val + 1) % 2 ^ m
  rw [Nat.add_mod_mod]

/-- **Explicit triple `(1, 1, 1)`** on which cyclic addition fails, for every `m ≥ 1`. -/
theorem cyc_fails (h : 1 ≤ m) :
    cyc (cls m 1) (cyc (cls m 1) (cls m 1)) ≠
      cyc (cyc (cls m 1) (cls m 1)) (cyc (cls m 1) (cls m 1)) := by
  have c : ∀ a b, cyc (cls m a) (cls m b) = cls m (a + b) := by
    intro a b; apply Fin.ext
    show (a % 2 ^ m + b % 2 ^ m) % 2 ^ m = (a + b) % 2 ^ m
    rw [← Nat.add_mod]
  rw [c, c, c]
  intro h1
  have h2 : 3 % 2 ^ m = 4 % 2 ^ m := congrArg Fin.val h1
  have h3 : 2 ∣ 2 ^ m := by
    have := Nat.pow_dvd_pow 2 h; rwa [Nat.pow_one] at this
  have h4 := Nat.mod_mod_of_dvd 3 h3
  have h5 := Nat.mod_mod_of_dvd 4 h3
  rw [h2, h5] at h4
  exact absurd h4 (by decide)

/-- The row-constant table `a * b = a + 1`. -/
def flat (a _b : A m) : A m := succ a

/-- **Explicit triple `(0, 0, 0)`** on which the row-constant table fails, for every `m ≥ 1`. -/
theorem flat_fails (h : 1 ≤ m) :
    flat (cls m 0) (flat (cls m 0) (cls m 0)) ≠
      flat (flat (cls m 0) (cls m 0)) (flat (cls m 0) (cls m 0)) := by
  show succ (cls m 0) ≠ succ (succ (cls m 0))
  rw [succ_cls, succ_cls]
  intro h1
  have h2 : 1 % 2 ^ m = 2 % 2 ^ m := congrArg Fin.val h1
  have h3 : 2 ∣ 2 ^ m := by
    have := Nat.pow_dvd_pow 2 h; rwa [Nat.pow_one] at this
  have h4 := Nat.mod_mod_of_dvd 1 h3
  have h5 := Nat.mod_mod_of_dvd 2 h3
  rw [h2, h5] at h4
  exact absurd h4 (by decide)

end A

/-- No cyclic left-distributive table has order `3`, `5`, `6` or `7`. -/
theorem no_small_orders (N : Nat) (h : N = 3 ∨ N = 5 ∨ N = 6 ∨ N = 7) :
    ¬ ∃ op, CyclicLD N op := by
  rw [cyclicLD_exists_iff (by omega)]
  rintro ⟨m, hm⟩
  rcases Nat.lt_or_ge m 3 with h1 | h1
  · have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp at hm <;> omega
  · have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h1
    omega

end LaverTablesTower
