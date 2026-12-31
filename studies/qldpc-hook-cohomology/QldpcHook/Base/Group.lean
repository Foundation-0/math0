import QldpcHook.Base.Sums

/-!
# Finite groups

A finite group is a type with decidable equality, the group operations, and a duplicate-free list of
all its elements.  Nothing here assumes that the group is commutative.
-/

namespace QldpcHolonomy

/-- A finite group, with an explicit list of its elements. -/
class FinGrp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one
  elems : List G
  nodup : elems.Nodup
  complete : ∀ g, g ∈ elems

namespace FinGrp
variable {G : Type} [FinGrp G]

instance : Mul G := ⟨mul⟩

/-- The inverse in a finite group. -/
postfix:max "⁻¹ᵍ" => FinGrp.inv

theorem assoc (a b c : G) : a * b * c = a * (b * c) := mul_assoc a b c
theorem one_mul' (a : G) : one * a = a := one_mul a
theorem inv_mul' (a : G) : a⁻¹ᵍ * a = one := inv_mul a

theorem inv_mul_cancel (a b : G) : a⁻¹ᵍ * (a * b) = b := by
  rw [← assoc, inv_mul', one_mul']

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  rw [← inv_mul_cancel a b, h, inv_mul_cancel]

theorem mul_one' (a : G) : a * one = a := by
  apply mul_left_cancel (a := a⁻¹ᵍ)
  rw [inv_mul_cancel, inv_mul']

theorem mul_inv' (a : G) : a * a⁻¹ᵍ = one := by
  apply mul_left_cancel (a := a⁻¹ᵍ)
  rw [inv_mul_cancel, mul_one']

theorem mul_inv_cancel (a b : G) : a * (a⁻¹ᵍ * b) = b := by rw [← assoc, mul_inv', one_mul']
theorem mul_inv_cancel_right (a b : G) : a * b * b⁻¹ᵍ = a := by rw [assoc, mul_inv', mul_one']
theorem inv_mul_cancel_right (a b : G) : a * b⁻¹ᵍ * b = a := by rw [assoc, inv_mul', mul_one']

theorem mul_right_cancel {a b c : G} (h : a * c = b * c) : a = b := by
  rw [← mul_inv_cancel_right a c, h, mul_inv_cancel_right]

theorem eq_mul_inv_iff {a b c : G} : a = b * c⁻¹ᵍ ↔ a * c = b :=
  ⟨fun h => by rw [h, inv_mul_cancel_right], fun h => by rw [← h, mul_inv_cancel_right]⟩

theorem mul_inv_eq_iff {a b c : G} : a * b⁻¹ᵍ = c ↔ a = c * b :=
  ⟨fun h => by rw [← h, inv_mul_cancel_right], fun h => by rw [h, mul_inv_cancel_right]⟩

theorem eq_inv_mul_iff {a b c : G} : a = b⁻¹ᵍ * c ↔ b * a = c :=
  ⟨fun h => by rw [h, mul_inv_cancel], fun h => by rw [← h, inv_mul_cancel]⟩

theorem one_inv_mul (k : G) : one⁻¹ᵍ * k = k := by
  have h : one * (one⁻¹ᵍ * k) = k := mul_inv_cancel one k
  rwa [one_mul'] at h

/-- Summing over the group is unchanged by a bijective change of variable. -/
theorem sum_reindex (φ ψ : G → G) (h1 : ∀ g, ψ (φ g) = g) (h2 : ∀ g, φ (ψ g) = g) [DecidableEq G]
    (f : G → Nat) : sum (elems (G := G)) (fun g => f (φ g)) = sum elems f := by
  have e : ∀ g, f (φ g) = sum elems (fun q => ind (decide (q = φ g)) * f q) := fun g => by
    rw [sum_single nodup (complete (φ g)), decide_eq_true rfl]
    · exact (Nat.one_mul _).symm
    · intro b _ hb
      rw [ind_false fun h => hb (of_decide_eq_true h), Nat.zero_mul]
  rw [sum_ext e, sum_comm]
  refine sum_ext fun q => ?_
  rw [sum_single nodup (complete (ψ q)), h2, decide_eq_true rfl]
  · exact Nat.one_mul _
  · intro g _ hg
    rw [ind_false fun h => hg (by rw [of_decide_eq_true h, h1]), Nat.zero_mul]

theorem sum_mul_right [DecidableEq G] (c : G) (f : G → Nat) :
    sum (elems (G := G)) (fun g => f (g * c)) = sum elems f :=
  sum_reindex (fun g => g * c) (fun g => g * c⁻¹ᵍ) (fun g => mul_inv_cancel_right g c)
    (fun g => inv_mul_cancel_right g c) f

end FinGrp

/-! ## Cyclic groups -/

/-- The cyclic group of order `n + 1`: residues with addition modulo `n + 1`. -/
def Cyc (n : Nat) : Type := Fin (n + 1)

namespace Cyc

instance (n : Nat) : DecidableEq (Cyc n) := inferInstanceAs (DecidableEq (Fin (n + 1)))

/-- The class of a natural number. -/
def of (n a : Nat) : Cyc n := (⟨a % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1))

/-- The least residue of a class. -/
def val {n : Nat} (a : Cyc n) : Nat := Fin.val (n := n + 1) a

theorem ext {n : Nat} {a b : Cyc n} (h : a.val = b.val) : a = b := Fin.ext (n := n + 1) h

theorem val_lt {n : Nat} (a : Cyc n) : a.val < n + 1 := Fin.isLt (n := n + 1) a

theorem val_of (n a : Nat) : (of n a).val = a % (n + 1) := rfl

theorem of_val {n : Nat} (a : Cyc n) : of n a.val = a := ext (Nat.mod_eq_of_lt a.val_lt)

instance (n : Nat) : FinGrp (Cyc n) where
  mul a b := of n (a.val + b.val)
  one := of n 0
  inv a := of n (n + 1 - a.val)
  mul_assoc a b c := ext (by
    rw [val_of, val_of, val_of, val_of, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  one_mul a := ext (by rw [val_of, val_of, Nat.mod_add_mod, Nat.zero_add]; exact Nat.mod_eq_of_lt a.val_lt)
  inv_mul a := ext (by
    rw [val_of, val_of, val_of, Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.val_lt),
      Nat.mod_self, Nat.zero_mod])
  elems := fins (n + 1)
  nodup := nodup_fins _
  complete := mem_fins

theorem mul_of (n a b : Nat) : of n a * of n b = of n (a + b) := ext (by
  show ((of n a).val + (of n b).val) % (n + 1) = _
  rw [val_of, val_of, val_of, Nat.mod_add_mod, Nat.add_mod_mod])

theorem order (n : Nat) : (FinGrp.elems (G := Cyc n)).length = n + 1 := length_fins _

theorem of_inj {n a b : Nat} (ha : a < n + 1) (hb : b < n + 1) (h : of n a = of n b) : a = b := by
  have h := congrArg val h
  rwa [val_of, val_of, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

end Cyc

end QldpcHolonomy
