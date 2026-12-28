import LaverTablesTower.Critical

/-!
# The tower of tables: reductions and sections
-/
namespace LaverTablesTower

/-- Reduction from any level `n ≥ m`. -/
theorem laverMul_reduce_le {m n : Nat} (h : m ≤ n) (a b : Nat) :
    laverMul n a b % 2 ^ m = laverMul m a b := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => exact Nat.mod_eq_of_lt (laverMul_lt _ _ _)
  | succ d ih =>
    rw [← ih (by omega), ← laverMul_succ_mod (m + d),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    rfl

namespace A

/-- The canonical reduction `A_n → A_m`, meant for `m ≤ n`. -/
def red (m : Nat) {n : Nat} (x : A n) : A m := cls m x.val

/-- **Homomorphism theorem**, for every `m ≤ n`. -/
theorem red_mul {m n : Nat} (h : m ≤ n) (a b : A n) :
    red m (mul a b) = mul (red m a) (red m b) := by
  apply Fin.ext
  show laverMul n a.val b.val % 2 ^ m = laverMul m (a.val % 2 ^ m) (b.val % 2 ^ m)
  rw [laverMul_reduce_le h, laverMul_mod_left, laverMul_mod_right]

/-- The one-step case `A_{m+1} → A_m`. -/
theorem red_mul_succ (m : Nat) (a b : A (m + 1)) :
    red m (mul a b) = mul (red m a) (red m b) := red_mul (by omega) a b

theorem red_surjective {m n : Nat} (h : m ≤ n) (a : A m) : ∃ x : A n, red m x = a := by
  have : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h
  exact ⟨⟨a.val, Nat.lt_of_lt_of_le a.isLt this⟩, cls_val a⟩

theorem red_red {l m n : Nat} (h : l ≤ m) (x : A n) : red l (red m x) = red l x :=
  Fin.ext (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h))

theorem red_gen {m n : Nat} (h : m ≤ n) : red m (cls n 1) = cls m 1 :=
  Fin.ext (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h))

/-- The reduction is the only homomorphism `A_n → A_m` that sends `1` to `1`. -/
theorem red_unique {m n : Nat} (h : m ≤ n) (f : A n → A m)
    (hf : ∀ a b, f (mul a b) = mul (f a) (f b)) (h1 : f (cls n 1) = cls m 1) : f = red m := by
  funext x
  obtain ⟨k, rfl⟩ := exists_succ x
  induction k with
  | zero => rw [h1]; exact (red_gen h).symm
  | succ k ih =>
    rw [← succ_cls, ← mul_gen, hf, red_mul h, ih, h1, red_gen h]

/-- The section `a ↦ a + 2 ^ m` on `1, …, 2 ^ m`; the element `0` goes to `0`. -/
def lift {m : Nat} (a : A m) : A (m + 1) :=
  if a.val = 0 then cls (m + 1) 0
  else ⟨2 ^ m + a.val, by have := a.isLt; rw [Nat.pow_succ]; omega⟩

theorem lift_val {m : Nat} (a : A m) :
    (lift a).val = if a.val = 0 then 0 else 2 ^ m + a.val := by
  unfold lift; split
  · exact Nat.zero_mod _
  · rfl

theorem red_lift {m : Nat} (a : A m) : red m (lift a) = a := by
  apply Fin.ext
  show (lift a).val % 2 ^ m = a.val
  rw [lift_val]; split
  · rename_i h; rw [h, Nat.zero_mod]
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]

/-- **The tower splits**: `A_m` embeds in `A_{m+1}` as a subalgebra, and `red m` undoes it. -/
theorem lift_mul {m : Nat} (a b : A m) : lift (mul a b) = mul (lift a) (lift b) := by
  by_cases h : a.val = 0
  · have e : a = cls m 0 := by rw [← cls_val a, h]
    have e2 : lift a = cls (m + 1) 0 := by unfold lift; exact ite_eq_left h
    rw [e2, zero_mul, e, zero_mul]
  · apply Fin.ext
    have hp := Nat.two_pow_pos m
    have ha := a.isLt
    have hb : (lift b).val % 2 ^ m = b.val := congrArg Fin.val (red_lift b)
    have hs : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have h1 : laverMul (m + 1) (lift a).val (lift b).val % 2 ^ m = laverMul m a.val b.val := by
      rw [laverMul_succ_mod, ← laverMul_mod_right, hb, ← laverMul_mod_left]
      have : (lift a).val % 2 ^ m = a.val := congrArg Fin.val (red_lift a)
      rw [this]
    have h2 := laverMul_gt (lift a).isLt (lift b).val
    have h3 := laverMul_lt (m + 1) (lift a).val (lift b).val
    rw [lift_val]
    show (if laverMul m a.val b.val = 0 then 0 else 2 ^ m + laverMul m a.val b.val) =
      laverMul (m + 1) (lift a).val (lift b).val
    have h4 : (lift a).val = 2 ^ m + a.val := by rw [lift_val, ite_eq_right h]
    rw [← h1]
    generalize laverMul (m + 1) (lift a).val (lift b).val = x at *
    rcases h2 with h2 | h2
    · rw [h2, Nat.zero_mod]; rfl
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
      omega

theorem lift_injective {m : Nat} {a b : A m} (h : lift a = lift b) : a = b := by
  rw [← red_lift a, h, red_lift]

/-- Reduction truncates the action on positions. -/
theorem act_red {m n : Nat} (h : m ≤ n) (a : A n) (k : Nat) :
    act (red m a) k = min (act a k) m := by
  have rc : ∀ t, red m (code n t) = code m t := by
    intro t; apply Fin.ext
    show (2 ^ n - 2 ^ min t n) % 2 ^ m = 2 ^ m - 2 ^ min t m
    have hp := Nat.two_pow_pos m
    obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
    rcases Nat.lt_or_ge t m with h1 | h1
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      have h2 : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 := Nat.two_pow_pos t
      have h4 := Nat.two_pow_pos d
      obtain ⟨e, he⟩ : ∃ e, 2 ^ d = e + 1 := ⟨2 ^ d - 1, by omega⟩
      have h5 : 2 ^ (m + d) - 2 ^ t = 2 ^ m * e + (2 ^ m - 2 ^ t) := by
        rw [Nat.pow_add, he, Nat.mul_add]; omega
      rw [h5, mul_add_mod_low (by omega)]
    · rw [Nat.min_eq_right h1, Nat.sub_self]
      apply Nat.mod_eq_zero_of_dvd
      exact Nat.dvd_sub (Nat.pow_dvd_pow 2 h) (Nat.pow_dvd_pow 2 (by omega))
  apply act_unique (Nat.min_le_right _ _)
  rw [← rc k, ← red_mul h, mul_code, rc]
  apply Fin.ext
  show 2 ^ m - 2 ^ min (act a k) m = 2 ^ m - 2 ^ min (min (act a k) m) m
  rw [Nat.min_eq_left (Nat.min_le_right (act a k) m)]

end A
end LaverTablesTower
