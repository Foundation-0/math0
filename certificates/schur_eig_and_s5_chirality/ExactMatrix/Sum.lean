/-!
Finite sums over `Fin n` with values in a commutative ring.
-/

namespace ExactMatrix

open Lean.Grind

variable {K : Type} [CommRing K]

/-- `f 0 + f 1 + ... + f (n-1)`. -/
def sum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + sum fun i => f i.succ

theorem sum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : sum f = sum g :=
  congrArg sum (funext h)

theorem sum_zero : ∀ {n : Nat}, sum (fun _ : Fin n => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by simp only [sum]; rw [sum_zero]; grind

theorem sum_eq_zero {n : Nat} {f : Fin n → K} (h : ∀ i, f i = 0) : sum f = 0 :=
  (sum_congr h).trans sum_zero

theorem sum_add : ∀ {n : Nat} (f g : Fin n → K), sum (fun i => f i + g i) = sum f + sum g
  | 0, _, _ => by simp only [sum]; grind
  | _ + 1, f, g => by simp only [sum]; rw [sum_add]; grind

theorem sum_mul_left : ∀ {n : Nat} (c : K) (f : Fin n → K), sum (fun i => c * f i) = c * sum f
  | 0, _, _ => by simp only [sum]; grind
  | _ + 1, c, f => by simp only [sum]; rw [sum_mul_left]; grind

theorem sum_mul_right {n : Nat} (f : Fin n → K) (c : K) : sum (fun i => f i * c) = sum f * c := by
  rw [sum_congr (g := fun i => c * f i) fun i => by grind, sum_mul_left]; grind

theorem sum_sub {n : Nat} (f g : Fin n → K) : sum (fun i => f i - g i) = sum f - sum g := by
  rw [sum_congr (g := fun i => f i + (-1) * g i) fun i => by grind, sum_add, sum_mul_left]
  grind

theorem sum_comm : ∀ {n m : Nat} (f : Fin n → Fin m → K),
    sum (fun i => sum fun j => f i j) = sum fun j => sum fun i => f i j
  | 0, _, _ => by simp only [sum]; rw [sum_zero]
  | _ + 1, _, f => by simp only [sum]; rw [sum_comm, sum_add]

/-- Summing against an indicator picks out one term. -/
theorem sum_pick : ∀ {n : Nat} (k : Fin n) (f : Fin n → K),
    sum (fun i => if i = k then f i else 0) = f k
  | 0, k, _ => k.elim0
  | n + 1, k, f => by
      simp only [sum]
      refine Fin.cases ?_ (fun k' => ?_) k
      · rw [sum_eq_zero fun i => by simp [Fin.succ_ne_zero]]; simp only [ite_true]; grind
      · have h0 : (0 : Fin (n + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
        rw [← sum_pick k' (fun i => f i.succ), sum_congr (g := fun i => if i = k' then f i.succ else 0)
          fun i => by simp [Fin.succ_inj]]
        simp only [h0, ite_false]; grind

/-- A sum of an antisymmetric table with zero diagonal vanishes. No division by two is used. -/
theorem sum_antisymm : ∀ {n : Nat} (G : Fin n → Fin n → K), (∀ i, G i i = 0) →
    (∀ i j, G i j = -G j i) → sum (fun i => sum fun j => G i j) = 0
  | 0, _, _, _ => rfl
  | n + 1, G, h0, h => by
      simp only [sum]
      rw [sum_add, sum_antisymm (fun i j => G i.succ j.succ) (fun i => h0 _) (fun i j => h _ _), h0,
        sum_congr (g := fun i => (-1) * G i.succ 0) fun i => by have := h 0 i.succ; grind, sum_mul_left]
      grind

end ExactMatrix
