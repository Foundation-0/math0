/-!
# Commutative rings and finite sums

A minimal commutative ring class, finite sums over `Fin n`, and the closure properties of a
subring predicate. Everything here uses only core Lean.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

/-- A commutative ring with the axioms used in this package. -/
class CRing (R : Type) extends Add R, Mul R, Neg R where
  zero : R
  one : R
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  neg_add : ∀ a : R, -a + a = zero
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, one * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c

instance (priority := low) {R : Type} [CRing R] : OfNat R 0 := ⟨CRing.zero⟩
instance (priority := low) {R : Type} [CRing R] : OfNat R 1 := ⟨CRing.one⟩

namespace CRing

variable {R : Type} [CRing R]

theorem zero_def : (CRing.zero : R) = 0 := rfl
theorem one_def : (CRing.one : R) = 1 := rfl

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm]; exact zero_add a

theorem zero_add' (a : R) : 0 + a = a := zero_add a

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm]; exact one_mul a

theorem one_mul' (a : R) : 1 * a = a := one_mul a

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem add_neg (a : R) : a + -a = 0 := by
  rw [add_comm]; exact neg_add a

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h2 : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← add_assoc, ← add_assoc, neg_add, zero_def, zero_add', zero_add'] at h2
  exact h2

theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← mul_add, add_zero, add_zero]

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm]; exact mul_zero a

theorem neg_eq_of_add {a b : R} (h : a + b = 0) : -a = b := by
  have h2 : -a + (a + b) = -a + 0 := by rw [h]
  rw [← add_assoc, neg_add, zero_def, zero_add', add_zero] at h2
  exact h2.symm

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply Eq.symm; apply neg_eq_of_add
  rw [← add_mul, add_neg, zero_mul]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : -(-a) = a := neg_eq_of_add (neg_add a)

theorem neg_zero : -(0 : R) = 0 := neg_eq_of_add (add_zero 0)

theorem neg_add_distrib (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add
  rw [add_assoc, add_left_comm b, add_neg, add_zero, add_neg]

/-- Rearranging a product of six factors into two triples. -/
theorem mul6 (x1 x2 x3 x4 x5 x6 : R) :
    x1 * x2 * x3 * x4 * x5 * x6 = x1 * x2 * x3 * (x4 * x5 * x6) := by
  simp only [mul_assoc]

end CRing

open CRing

/-- List lookup with a default, by structural recursion. Core `List.getD` is avoided because
its definition depends on `Classical.choice` in Lean 4.37.1. -/
def lget {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, n + 1, d => lget l n d

/-- `sumF n f` is the sum `f 0 + ... + f (n - 1)`. -/
def sumF {R : Type} [CRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + sumF n (fun i => f i.succ)

section Sums

variable {R : Type} [CRing R]

@[simp] theorem sumF_zero (f : Fin 0 → R) : sumF 0 f = 0 := rfl

theorem sumF_succ (n : Nat) (f : Fin (n + 1) → R) :
    sumF (n + 1) f = f 0 + sumF n (fun i => f i.succ) := rfl

theorem sumF_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : sumF n f = sumF n g := by
  have : f = g := funext h
  rw [this]

theorem sumF_add (n : Nat) (f g : Fin n → R) :
    sumF n (fun i => f i + g i) = sumF n f + sumF n g := by
  induction n with
  | zero => simp only [sumF_zero, add_zero]
  | succ n ih =>
    simp only [sumF_succ]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    simp only [add_assoc, add_left_comm (g 0)]

theorem mul_sumF (n : Nat) (c : R) (f : Fin n → R) :
    c * sumF n f = sumF n (fun i => c * f i) := by
  induction n with
  | zero => simp only [sumF_zero, mul_zero]
  | succ n ih =>
    simp only [sumF_succ]
    rw [mul_add, ih]

theorem sumF_mul (n : Nat) (c : R) (f : Fin n → R) :
    sumF n f * c = sumF n (fun i => f i * c) := by
  rw [mul_comm, mul_sumF]
  exact sumF_congr (fun i => mul_comm c (f i))

theorem sumF_const_zero (n : Nat) : sumF n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumF_succ, ih, add_zero]

theorem sumF_neg (n : Nat) (f : Fin n → R) : sumF n (fun i => -f i) = -sumF n f := by
  induction n with
  | zero => simp only [sumF_zero, neg_zero]
  | succ n ih => rw [sumF_succ, sumF_succ, ih, neg_add_distrib]

theorem sumF_comm (n m : Nat) (f : Fin n → Fin m → R) :
    sumF n (fun i => sumF m (fun j => f i j)) = sumF m (fun j => sumF n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumF_zero]; exact (sumF_const_zero m).symm
  | succ n ih =>
    rw [sumF_succ, ih (fun i j => f i.succ j)]
    rw [← sumF_add]
    rfl

/-- A sum of a function supported at one point. -/
theorem sumF_single (n : Nat) (j : Fin n) (f : Fin n → R) :
    sumF n (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [sumF_succ]
    cases j using Fin.cases with
    | zero =>
      have h : ∀ i : Fin n, ((if i.succ = (0 : Fin (n + 1)) then f i.succ else 0) : R) = 0 :=
        fun i => by simp only [Fin.succ_ne_zero, ↓reduceIte]
      rw [sumF_congr h, sumF_const_zero, add_zero]
      simp only [↓reduceIte]
    | succ j =>
      have h0 : ((if (0 : Fin (n + 1)) = j.succ then f 0 else 0) : R) = 0 := by
        simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte]
      have h : ∀ i : Fin n, ((if i.succ = j.succ then f i.succ else 0) : R)
          = (if i = j then f i.succ else 0) := fun i => by
        simp only [Fin.succ_inj]
      rw [h0, sumF_congr h, ih j (fun i => f i.succ), zero_add']

theorem sumF_single' (n : Nat) (j : Fin n) (f : Fin n → R) :
    sumF n (fun i => if j = i then f i else 0) = f j := by
  have h : ∀ i, ((if j = i then f i else 0) : R) = (if i = j then f i else 0) := fun i => by
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : ¬ j = i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte]
  rw [sumF_congr h, sumF_single]

end Sums

/-- A subring predicate: contains zero and is closed under addition and multiplication. -/
structure SubSemiring (R : Type) [CRing R] where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b : R}, mem a → mem b → mem (a + b)
  mul_mem : ∀ {a b : R}, mem a → mem b → mem (a * b)

theorem SubSemiring.mem_of_eq {R : Type} [CRing R] (S : SubSemiring R) {a b : R} (h : S.mem a)
    (e : a = b) : S.mem b := e ▸ h

theorem SubSemiring.sum_mem {R : Type} [CRing R] (S : SubSemiring R) :
    ∀ (n : Nat) (f : Fin n → R), (∀ i, S.mem (f i)) → S.mem (sumF n f)
  | 0, _, _ => S.zero_mem
  | n + 1, f, h => S.add_mem (h 0) (SubSemiring.sum_mem S n (fun i => f i.succ) (fun i => h i.succ))

end FmmRigidity
