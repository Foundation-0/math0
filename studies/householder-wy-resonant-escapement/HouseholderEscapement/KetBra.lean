import Mathlib

/-!
# Ket-bra reassociation and its exact operation count

`∑ⱼ ⟪kⱼ, q⟫ vⱼ = (∑ⱼ vⱼ kⱼᴴ) q`. For `m` queries the two sides are the two association orders of
`V Kᴴ Q`. Both are written below as programs that count their own multiply-adds, so the counts
are theorems about the programs and not definitions.
-/

namespace HouseholderEscapement

open Matrix
open scoped InnerProductSpace

section Identity

/-- Reassociation in any inner product space over `ℝ` or `ℂ`. -/
theorem ket_bra_reassociation {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (v k : ι → E) (q : κ → E) (i : κ) :
    ∑ j, ⟪k j, q i⟫_𝕜 • v j = (∑ j, InnerProductSpace.rankOne 𝕜 (v j) (k j)) (q i) := by
  simp

/-- The same identity for coordinate vectors, with `vⱼ kⱼᴴ` as a matrix. -/
theorem ket_bra_reassociation_matrix {R d ι κ : Type*} [CommSemiring R] [StarRing R] [Fintype d]
    [Fintype ι] (v k : ι → d → R) (q : κ → d → R) (i : κ) :
    ∑ j, (star (k j) ⬝ᵥ q i) • v j = (∑ j, vecMulVec (v j) (star (k j))) *ᵥ q i := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_mulVec]
  ext a
  simp [mul_comm]

end Identity

section Count

/-- A value together with the number of multiply-adds spent computing it. -/
structure Counted (α : Type*) where
  /-- the computed value -/
  val : α
  /-- multiply-adds used so far -/
  cost : ℕ

namespace Counted

variable {α β R : Type*}

/-- Sequential composition: costs add. -/
def bind (x : Counted α) (f : α → Counted β) : Counted β :=
  ⟨(f x.val).val, x.cost + (f x.val).cost⟩

/-- Compute every entry of a finite table. -/
def tabulate {n : ℕ} (f : Fin n → Counted α) : Counted (Fin n → α) :=
  ⟨fun i => (f i).val, ∑ i, (f i).cost⟩

variable [NonUnitalNonAssocSemiring R]

/-- The only charged primitive: one multiply-add. -/
def mulAdd (acc x y : R) : Counted R := ⟨acc + x * y, 1⟩

/-- Inner loop `acc ← acc + xᵢ yᵢ`, starting from zero. -/
def dot : {n : ℕ} → (Fin n → R) → (Fin n → R) → Counted R
  | 0, _, _ => ⟨0, 0⟩
  | _ + 1, x, y =>
    (dot (fun i => x i.castSucc) (fun i => y i.castSucc)).bind
      fun acc => mulAdd acc (x (Fin.last _)) (y (Fin.last _))

theorem dot_val {n : ℕ} (x y : Fin n → R) : (dot x y).val = ∑ i, x i * y i := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

theorem dot_cost {n : ℕ} (x y : Fin n → R) : (dot x y).cost = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) (ih _ _)

/-- Schoolbook matrix product. -/
def matMul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    Counted (Matrix (Fin l) (Fin n) R) :=
  tabulate fun i => tabulate fun j => dot (A i) fun a => B a j

theorem matMul_val {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (matMul A B).val = A * B := by
  ext i j
  exact dot_val _ _

theorem matMul_cost {l m n : ℕ} (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (matMul A B).cost = l * n * m := by
  simp [matMul, tabulate, dot_cost, mul_assoc]

end Counted

variable {R : Type*} [CommSemiring R] [StarRing R] {d m n : ℕ}

/-- Pairwise evaluation: first all `m n` inner products `⟪kⱼ, qᵢ⟫`, then the combinations of the
`vⱼ`. The columns of `V`, `K`, `Q` are the `vⱼ`, `kⱼ`, `qᵢ`. -/
def pairwiseEval (V K : Matrix (Fin d) (Fin n) R) (Q : Matrix (Fin d) (Fin m) R) :
    Counted (Matrix (Fin d) (Fin m) R) :=
  (Counted.matMul Kᴴ Q).bind fun W => Counted.matMul V W

/-- Associative evaluation: first the `d × d` matrix `∑ⱼ vⱼ kⱼᴴ`, then its action on the `qᵢ`. -/
def associativeEval (V K : Matrix (Fin d) (Fin n) R) (Q : Matrix (Fin d) (Fin m) R) :
    Counted (Matrix (Fin d) (Fin m) R) :=
  (Counted.matMul V Kᴴ).bind fun M => Counted.matMul M Q

/-- Both programs return `i ↦ ∑ⱼ ⟪kⱼ, qᵢ⟫ vⱼ`; they use `m n (2 d)` and `n d² + m d²`
multiply-adds. -/
theorem ket_bra_operation_counts (V K : Matrix (Fin d) (Fin n) R)
    (Q : Matrix (Fin d) (Fin m) R) :
    (pairwiseEval V K Q).val = (associativeEval V K Q).val ∧
      (∀ a i, (pairwiseEval V K Q).val a i = ∑ j, (star (K.col j) ⬝ᵥ Q.col i) * V a j) ∧
      (pairwiseEval V K Q).cost = m * n * (2 * d) ∧
      (associativeEval V K Q).cost = n * d ^ 2 + m * d ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pairwiseEval, associativeEval, Counted.bind, Counted.matMul_val, Matrix.mul_assoc]
  · intro a i
    simp only [pairwiseEval, Counted.bind, Counted.matMul_val, Matrix.mul_apply (M := V)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl
  · simp only [pairwiseEval, Counted.bind, Counted.matMul_cost]
    ring
  · simp only [associativeEval, Counted.bind, Counted.matMul_cost]
    ring

/-- **Sharp crossover.** For `d ≥ 1` the associative form uses strictly fewer multiply-adds iff
`d (m + n) < 2 m n`, that is, iff `d` is below the harmonic mean of `m` and `n`. The two costs
agree exactly on the boundary. -/
theorem ket_bra_crossover (hd : 0 < d) (V K : Matrix (Fin d) (Fin n) R)
    (Q : Matrix (Fin d) (Fin m) R) :
    ((associativeEval V K Q).cost < (pairwiseEval V K Q).cost ↔ d * (m + n) < 2 * m * n) ∧
      ((associativeEval V K Q).cost = (pairwiseEval V K Q).cost ↔ d * (m + n) = 2 * m * n) := by
  obtain ⟨-, -, hp, ha⟩ := ket_bra_operation_counts V K Q
  rw [hp, ha, show n * d ^ 2 + m * d ^ 2 = d * (d * (m + n)) by ring,
    show m * n * (2 * d) = d * (2 * m * n) by ring]
  exact ⟨Nat.mul_lt_mul_left hd, Nat.mul_right_inj hd.ne'⟩

/-- For `m = n` the crossover is `d < n`. -/
theorem ket_bra_crossover_square (hd : 0 < d) (hn : 0 < n) (V K Q : Matrix (Fin d) (Fin n) R) :
    (associativeEval V K Q).cost < (pairwiseEval V K Q).cost ↔ d < n := by
  rw [(ket_bra_crossover hd V K Q).1, show d * (n + n) = 2 * n * d by ring]
  exact Nat.mul_lt_mul_left (by positivity)

/-- With `m` queries fixed: if `2 m ≤ d` the associative form never wins, and otherwise it wins
exactly for `n (2 m - d) > d m`. -/
theorem ket_bra_crossover_in_n (hd : 0 < d) (V K : Matrix (Fin d) (Fin n) R)
    (Q : Matrix (Fin d) (Fin m) R) :
    (associativeEval V K Q).cost < (pairwiseEval V K Q).cost ↔ d * m < n * (2 * m - d) := by
  rw [(ket_bra_crossover hd V K Q).1]
  rcases le_or_gt (2 * m) d with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [mul_zero, not_lt_zero, iff_false, not_lt]
    nlinarith [Nat.mul_le_mul_right n h]
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h
    rw [show 2 * m - d = c + 1 by omega, hc]
    constructor <;> intro _ <;> nlinarith

end Count

end HouseholderEscapement
