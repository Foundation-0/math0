import LaverTablesTower.Compose

/-!
# The algebra `A_m` on `Fin (2 ^ m)`: existence and uniqueness

The element `0` stands for `2 ^ m`.  Uniqueness needs only the values `a * 1 = a + 1` and the
one-step recurrence `a * (b + 1) = (a * b) * (a + 1)`, which is the case `c = 1` of left
distributivity.
-/
namespace LaverTablesTower

theorem laverMul_mod_left (m a b : Nat) : laverMul m (a % 2 ^ m) b = laverMul m a b := by
  unfold laverMul; rw [Nat.mod_mod]

theorem laverMul_mod_right (m a b : Nat) : laverMul m a (b % 2 ^ m) = laverMul m a b := by
  rw [laverMul_eq, laverMul_eq, Nat.mod_mod]

/-- The one-step recurrence. -/
theorem laverMul_succ (m a b : Nat) :
    laverMul m a (b + 1) = laverMul m (laverMul m a b) (a + 1) := by
  have h := laverMul_leftDistrib m a b 1
  rw [laverMul_one, laverMul_one, laverMul_mod_right, laverMul_mod_right] at h
  exact h

/-- Every entry of the row of `a` is `0` (that is, `2 ^ m`) or larger than `a`. -/
theorem laverMul_gt {m a : Nat} (ha : a < 2 ^ m) (b : Nat) :
    laverMul m a b = 0 ∨ a < laverMul m a b := by
  have hl := dot_le (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m)
  rw [laverMul_eq]
  rw [Nat.mod_eq_of_lt ha] at *
  generalize dot (2 ^ m - 1 - a) (2 ^ m - b % 2 ^ m) = d at *
  by_cases h : d = 0
  · left; rw [h, Nat.sub_zero, Nat.mod_self]
  · right; rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The carrier of the `m`-th table; `0` stands for `2 ^ m`. -/
abbrev A (m : Nat) := Fin (2 ^ m)

namespace A
variable {m : Nat}

/-- The class of a natural number. -/
def cls (m n : Nat) : A m := ⟨n % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

/-- The Laver operation. -/
def mul (a b : A m) : A m := ⟨laverMul m a.val b.val, laverMul_lt _ _ _⟩

/-- Cyclic successor. -/
def succ (a : A m) : A m := cls m (a.val + 1)

theorem cls_val (a : A m) : cls m a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem succ_cls (n : Nat) : succ (cls m n) = cls m (n + 1) := by
  apply Fin.ext; show (n % 2 ^ m + 1) % 2 ^ m = (n + 1) % 2 ^ m
  rw [Nat.mod_add_mod]

theorem mul_cls (a b : Nat) : mul (cls m a) (cls m b) = cls m (laverMul m a b) := by
  apply Fin.ext
  show laverMul m (a % 2 ^ m) (b % 2 ^ m) = laverMul m a b % 2 ^ m
  rw [laverMul_mod_left, laverMul_mod_right, Nat.mod_eq_of_lt (laverMul_lt _ _ _)]

/-- The defining laws of a Laver table: left distributivity and `a * 1 = a + 1`. -/
structure IsLaver (op : A m → A m → A m) : Prop where
  distrib : ∀ a b c, op a (op b c) = op (op a b) (op a c)
  gen : ∀ a, op a (cls m 1) = succ a

/-- The weaker one-step recurrence. -/
structure IsRec (op : A m → A m → A m) : Prop where
  step : ∀ a b, op a (succ b) = op (op a b) (succ a)
  gen : ∀ a, op a (cls m 1) = succ a

theorem IsLaver.isRec {op : A m → A m → A m} (h : IsLaver op) : IsRec op :=
  ⟨fun a b => by rw [← h.gen b, h.distrib, h.gen a], h.gen⟩

theorem mul_distrib (a b c : A m) : mul a (mul b c) = mul (mul a b) (mul a c) :=
  Fin.ext (laverMul_leftDistrib _ _ _ _)

theorem mul_gen (a : A m) : mul a (cls m 1) = succ a := by
  apply Fin.ext
  show laverMul m a.val (1 % 2 ^ m) = _
  rw [laverMul_mod_right, laverMul_one]; rfl

/-- **Existence**, for every `m`. -/
theorem mul_isLaver (m : Nat) : IsLaver (mul (m := m)) := ⟨mul_distrib, mul_gen⟩

/-- Every element is a positive multiple of the generator. -/
theorem exists_succ (b : A m) : ∃ n, b = cls m (n + 1) := by
  have hp := Nat.two_pow_pos m
  refine ⟨b.val + (2 ^ m - 1), Fin.ext ?_⟩
  show b.val = (b.val + (2 ^ m - 1) + 1) % 2 ^ m
  have : b.val + (2 ^ m - 1) + 1 = b.val + 2 ^ m := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

/-- The row of `0` is forced to be the identity. -/
theorem IsRec.zero_row {op : A m → A m → A m} (h : IsRec op) (b : A m) :
    op (cls m 0) b = b := by
  obtain ⟨n, rfl⟩ := exists_succ b
  induction n with
  | zero => rw [h.gen, succ_cls]
  | succ n ih => rw [← succ_cls, h.step, ih, succ_cls, h.gen]

/-- **Uniqueness from the one-step recurrence**, for every `m`. -/
theorem IsRec.eq_mul {op : A m → A m → A m} (h : IsRec op) : op = mul := by
  have key : ∀ x (a : A m), 2 ^ m - a.val = x → ∀ b, op a b = mul a b := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro a ha b
      by_cases h0 : a.val = 0
      · have e : a = cls m 0 := by rw [← cls_val a, h0]
        rw [e, h.zero_row, (mul_isLaver m).isRec.zero_row]
      · obtain ⟨n, rfl⟩ := exists_succ b
        induction n with
        | zero => rw [h.gen, mul_gen]
        | succ n ihn =>
          rw [← succ_cls, h.step, (mul_isLaver m).isRec.step, ihn]
          have hlt := (mul a (cls m (n + 1))).isLt
          rcases laverMul_gt a.isLt (cls m (n + 1)).val with h1 | h1
          · have e : mul a (cls m (n + 1)) = cls m 0 := by
              apply Fin.ext; show laverMul m _ _ = 0 % 2 ^ m; rw [h1, Nat.zero_mod]
            rw [e, h.zero_row, (mul_isLaver m).isRec.zero_row]
          · exact ih _ (by have : a.val < (mul a (cls m (n + 1))).val := h1; omega) _ rfl _
  funext a b; exact key _ a rfl b

/-- **Uniqueness**: every left-distributive operation with `a * 1 = a + 1` is the Laver table. -/
theorem IsLaver.eq_mul {op : A m → A m → A m} (h : IsLaver op) : op = mul := h.isRec.eq_mul

/-- **Existence and uniqueness**, for every `m`. -/
theorem exists_unique (m : Nat) :
    ∃ op : A m → A m → A m, IsLaver op ∧ ∀ op' : A m → A m → A m, IsLaver op' → op' = op :=
  ⟨mul, mul_isLaver m, fun _ h => h.eq_mul⟩

/-- The one-step recurrence already implies full left distributivity on `2 ^ m` elements. -/
theorem isLaver_iff_isRec (op : A m → A m → A m) : IsLaver op ↔ IsRec op :=
  ⟨IsLaver.isRec, fun h => by rw [h.eq_mul]; exact mul_isLaver m⟩

theorem zero_mul (b : A m) : mul (cls m 0) b = b := (mul_isLaver m).isRec.zero_row b

/-- `0`, that is `2 ^ m`, is right absorbing for every left factor. -/
theorem mul_zero (a : A m) : mul a (cls m 0) = cls m 0 := by
  apply Fin.ext; show laverMul m a.val (0 % 2 ^ m) = 0 % 2 ^ m
  rw [Nat.zero_mod, laverMul_zero_right]

end A
end LaverTablesTower
