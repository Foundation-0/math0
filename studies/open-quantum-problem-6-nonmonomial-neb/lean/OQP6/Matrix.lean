import OQP6.Defs

/-! # Elementary matrix algebra -/

set_option linter.unusedSectionVars false

namespace OQP6
open Lean.Grind PDStarRing
attribute [local instance] Semiring.natCast

universe u

section conj
variable {F : Type u} [PDStarRing F]

theorem conj_one : conj (1 : F) = 1 := by
  have h : conj (1 : F) * conj (conj 1) = conj (1 * conj 1) := (conj_mul _ _).symm
  rw [conj_conj, Semiring.one_mul, conj_conj, Semiring.mul_one] at h
  exact h

theorem conj_zero : conj (0 : F) = 0 := by
  have h : conj ((0 : F) + 0) = conj 0 + conj 0 := conj_add _ _
  rw [Semiring.add_zero] at h
  grind

theorem conj_neg (a : F) : conj (-a) = - conj a := by
  have h : conj (a + -a) = conj a + conj (-a) := conj_add _ _
  have e : a + -a = 0 := by grind
  rw [e, conj_zero] at h
  grind

theorem conj_natCast (n : Nat) : conj ((n : Nat) : F) = (n : F) := by
  induction n with
  | zero => rw [Semiring.natCast_zero, conj_zero]
  | succ n ih => rw [Semiring.natCast_succ, conj_add, ih, conj_one]

theorem conj_ite (p : Prop) [Decidable p] (a : F) :
    conj (if p then a else 0) = if p then conj a else 0 := by
  by_cases h : p <;> simp [h, conj_zero]

theorem conj_esum {α : Type} [Enum α] (f : α → F) :
    conj (esum f) = esum (fun a => conj (f a)) := esum_hom conj conj_zero conj_add f

theorem unit_ne_zero {a : F} (h : a * conj a = 1) : a ≠ 0 := by
  intro e
  rw [e, Semiring.zero_mul] at h
  exact one_ne_zero h.symm

theorem foldr_eq_lsum (l : List F) :
    l.foldr (fun a s => a * conj a + s) 0 = lsum l (fun a => a * conj a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, lsum, ih]

theorem definite' (l : List F) (h : lsum l (fun a => a * conj a) = 0) : ∀ a ∈ l, a = 0 :=
  definite l (by rw [foldr_eq_lsum, h])

end conj

namespace Mat
variable {ι : Type} [Enum ι] [DecidableEq ι] {F : Type u}

section ring
variable [CommRing F]

theorem mul_assoc (A B C : Mat ι F) : mul (mul A B) C = mul A (mul B C) := by
  funext i l
  simp only [mul]
  have e1 : ∀ k, esum (fun j => A i j * B j k) * C k l = esum (fun j => A i j * B j k * C k l) :=
    fun k => (esum_mul_right _ _).symm
  have e2 : ∀ j, A i j * esum (fun k => B j k * C k l) = esum (fun k => A i j * B j k * C k l) := by
    intro j
    rw [← esum_mul_left]
    exact esum_congr fun k => (Semiring.mul_assoc _ _ _).symm
  rw [esum_congr e1, esum_congr e2, esum_swap]

theorem one_mul (A : Mat ι F) : mul one A = A := by
  funext i k
  simp only [mul, one]
  refine Eq.trans (esum_congr ?_) (esum_ite' i (fun j => A j k))
  intro j
  by_cases h : i = j <;> simp [h] <;> grind

theorem mul_one (A : Mat ι F) : mul A one = A := by
  funext i k
  simp only [mul, one]
  refine Eq.trans (esum_congr ?_) (esum_ite k (fun j => A i j))
  intro j
  by_cases h : j = k <;> simp [h] <;> grind

theorem smul_mul (c : F) (A B : Mat ι F) : mul (smul c A) B = smul c (mul A B) := by
  funext i k
  simp only [mul, smul]
  rw [← esum_mul_left]
  exact esum_congr fun j => Semiring.mul_assoc _ _ _

theorem mul_smul (c : F) (A B : Mat ι F) : mul A (smul c B) = smul c (mul A B) := by
  funext i k
  simp only [mul, smul]
  rw [← esum_mul_left]
  exact esum_congr fun j => by grind

theorem smul_smul (c d : F) (A : Mat ι F) : smul c (smul d A) = smul (c * d) A := by
  funext i k
  simp only [smul]; grind

theorem one_smul (A : Mat ι F) : smul 1 A = A := by
  funext i k
  simp only [smul]; grind

theorem tr_smul (c : F) (A : Mat ι F) : tr (smul c A) = c * tr A := by
  simp only [tr, smul]; exact esum_mul_left _ _

theorem tr_mul_comm (A B : Mat ι F) : tr (mul A B) = tr (mul B A) := by
  simp only [tr, mul]
  rw [esum_swap]
  exact esum_congr fun i => esum_congr fun j => CommSemiring.mul_comm _ _

end ring

variable [PDStarRing F]

theorem ct_ct (A : Mat ι F) : ct (ct A) = A := by
  funext i j; exact conj_conj _

theorem ct_mul (A B : Mat ι F) : ct (mul A B) = mul (ct B) (ct A) := by
  funext i j
  simp only [ct, mul]
  rw [conj_esum]
  exact esum_congr fun k => by rw [conj_mul, CommSemiring.mul_comm]

theorem ct_smul (c : F) (A : Mat ι F) : ct (smul c A) = smul (conj c) (ct A) := by
  funext i j; exact conj_mul _ _

theorem ct_one : ct (one : Mat ι F) = one := by
  funext i j
  simp only [ct, one, conj_ite, conj_one]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

end Mat

section unitary
variable {ι : Type} [Enum ι] [DecidableEq ι] {F : Type u} [PDStarRing F]
open Mat

theorem IsUnitary.mul {A B : Mat ι F} (hA : IsUnitary A) (hB : IsUnitary B) :
    IsUnitary (Mat.mul A B) := by
  constructor
  · rw [ct_mul, Mat.mul_assoc, ← Mat.mul_assoc (ct A), hA.1, Mat.one_mul, hB.1]
  · rw [ct_mul, Mat.mul_assoc, ← Mat.mul_assoc B, hB.2, Mat.one_mul, hA.2]

theorem IsUnitary.ct {A : Mat ι F} (hA : IsUnitary A) : IsUnitary (Mat.ct A) := by
  constructor
  · rw [ct_ct]; exact hA.2
  · rw [ct_ct]; exact hA.1

theorem IsUnitary.smul {A : Mat ι F} (hA : IsUnitary A) {c : F} (hc : c * conj c = 1) :
    IsUnitary (Mat.smul c A) := by
  have hc' : conj c * c = 1 := by grind
  constructor
  · rw [ct_smul, smul_mul, mul_smul, smul_smul, hA.1, hc', one_smul]
  · rw [ct_smul, smul_mul, mul_smul, smul_smul, hA.2, hc, one_smul]

theorem isUnitary_one : IsUnitary (Mat.one : Mat ι F) := by
  constructor <;> rw [ct_one, Mat.one_mul]

end unitary

end OQP6
