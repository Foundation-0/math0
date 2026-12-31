/-!
# Permutations and cycle containment

The definitions follow Definition 2.1 of arXiv:2612.29990 and the statement file in pull request
12709 of `google-deepmind/formal-conjectures`, with core Lean in place of Mathlib.
-/

namespace CycleWilf

/-- A permutation of `Fin n`: a map with a two-sided inverse. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

instance {n : Nat} : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.toFun⟩

variable {n : Nat}

theorem inj (π : Perm n) {x y : Fin n} (h : π x = π y) : x = y := by
  rw [← π.left_inv x, ← π.left_inv y, h]

/-- Two permutations with the same values are equal. -/
theorem ext {π ρ : Perm n} (h : ∀ x, π x = ρ x) : π = ρ := by
  obtain ⟨f, g, h1, h2⟩ := π
  obtain ⟨f', g', h1', h2'⟩ := ρ
  have e : f = f' := funext h
  subst e
  have e : g = g' := funext fun x => by
    have : f (g x) = f (g' x) := by rw [h2, h2']
    rw [← h1 (g x), this, h1]
  subst e
  rfl

/-- Composition: `(π * ρ) x = π (ρ x)`. -/
instance : Mul (Perm n) := ⟨fun π ρ =>
  ⟨fun x => π (ρ x), fun x => ρ.invFun (π.invFun x),
    fun x => by rw [π.left_inv, ρ.left_inv], fun x => by rw [ρ.right_inv, π.right_inv]⟩⟩

instance : Inv (Perm n) := ⟨fun π => ⟨π.invFun, π.toFun, π.right_inv, π.left_inv⟩⟩

theorem mul_apply (π ρ : Perm n) (x : Fin n) : (π * ρ) x = π (ρ x) := rfl

theorem inv_apply (π : Perm n) (x : Fin n) : π⁻¹ x = π.invFun x := rfl

end Perm

/-! ## Order reversal -/

/-- The order reversal `i ↦ n - 1 - i` on `Fin n`. -/
def rev {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - (i.val + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) (Nat.succ_pos _)⟩

/-- The defining property of `rev`: the two positions add up to `n - 1`. -/
theorem rev_add {n : Nat} (i : Fin n) : (rev i).val + (i.val + 1) = n :=
  Nat.sub_add_cancel i.isLt

theorem rev_rev {n : Nat} (i : Fin n) : rev (rev i) = i := by
  apply Fin.ext
  have h1 := rev_add i
  have h2 := rev_add (rev i)
  refine Nat.add_right_cancel (m := (rev i).val + 1) (h2.trans (h1.symm.trans ?_))
  rw [Nat.add_left_comm, Nat.add_comm (rev i).val 1, Nat.add_comm 1 (rev i).val]

theorem rev_lt {n : Nat} {i j : Fin n} (h : i < j) : rev j < rev i :=
  Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt h j.isLt) (Nat.succ_lt_succ h)

/-- Order reversal as a permutation. -/
def revPerm {n : Nat} : Perm n := ⟨rev, rev, rev_rev, rev_rev⟩

/-! ## Containment -/

/-- `iter f t x` applies `f` to `x` exactly `t` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => iter f t (f x)

/-- `f` is strictly increasing. -/
def StrictMono {k n : Nat} (f : Fin k → Fin n) : Prop := ∀ i j, i < j → f i < f j

/-- `π` cycle-contains `σ`. The map `f` picks the kept entries in increasing order. In the cycle
notation of `π`, the first kept entry met after `f i` must be `f (σ i)`. -/
def CycleContains {n k : Nat} (π : Perm n) (σ : Perm k) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i, ∃ t : Nat, 0 < t ∧ iter π t (f i) = f (σ i) ∧
    ∀ j : Nat, 0 < j → j < t → ¬ ∃ l, f l = iter π j (f i)

/-- Every permutation contains itself. -/
theorem keep_all {n : Nat} (π : Perm n) : CycleContains π π :=
  ⟨id, fun _ _ h => h, fun _ => ⟨1, Nat.one_pos, rfl, fun _ hj hlt =>
    absurd hlt (Nat.not_lt.mpr hj)⟩⟩

end CycleWilf
