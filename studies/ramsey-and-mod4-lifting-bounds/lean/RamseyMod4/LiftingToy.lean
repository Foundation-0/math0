/-
  Non-vacuity instance for `RamseyMod4.Lifting` (a = b = c = 2), all facts kernel-checked.
  Binary term D = u ⊗ v ⊗ w with u = (1,0), v = w = (1,1); integer target
  T = [1,-1,-1,-1,-2,0,0,-2] (index (i*2+j)*2+k), so F - T = 2β with β = [0,1,1,1,1,0,0,1].
  Dual certificates λ (bitmasks over the 8 entries) for every parity pattern of a column p:
  p ≡ (0,0) ↦ 15, (1,0) ↦ 48, (0,1) ↦ 15, (1,1) ↦ 255.
  Theorem `toy_no_lift_one_extra`: no choice of perturbation (x,y,z) and no extra integer term
  with an even factor gives (u+2x)⊗(v+2y)⊗(w+2z) + extra = T on the box: rank 1 cannot be
  lifted with one additional mod-2-vanishing term (μ₁(D) = 2 here).
  Generated from trackB/toy_small.py output.
-/
import RamseyMod4.LiftingCore

namespace RamseyMod4.LiftingToy
open RamseyMod4.Lifting

def lst (L : List Int) (n : Nat) : Int := L.getD n 0
def tens (L : List Int) : Tensor := fun i j k => if i < 2 ∧ j < 2 ∧ k < 2 then lst L ((i * 2 + j) * 2 + k) else 0
def lamOf (m : Nat) : Tensor := fun i j k =>
  if i < 2 ∧ j < 2 ∧ k < 2 then (if (m >>> ((i * 2 + j) * 2 + k)) % 2 = 1 then 1 else 0) else 0

def base : Term := ⟨lst [1, 0], lst [1, 1], lst [1, 1]⟩
def Tt : Tensor := tens [1, -1, -1, -1, -2, 0, 0, -2]
def βt : Tensor := tens [0, 1, 1, 1, 1, 0, 0, 1]

theorem hbase_box : ∀ i, i < 2 → ∀ j, j < 2 → ∀ k, k < 2 →
    base.u i * base.v j * base.w k + 0 - Tt i j k = 2 * βt i j k := by decide +kernel

theorem hbase (δ : Term) : ∀ i j k, i < 2 → j < 2 → k < 2 →
    eval (baseL [⟨base, δ⟩]) i j k - Tt i j k = 2 * βt i j k := by
  intro i j k hi hj hk
  simp only [baseL, List.map_cons, List.map_nil, eval, LS, Term.ten, List.sum_cons, List.sum_nil]
  exact hbase_box i hi j hj k hk

theorem ker (m : Nat) (hm : m = 15 ∨ m = 48 ∨ m = 255) (δ : Term) :
    KerJT 2 2 2 (lamOf m) (baseL [⟨base, δ⟩]) := by
  simp only [baseL, List.map_cons, List.map_nil]
  unfold KerJT
  rcases hm with rfl | rfl | rfl <;> decide +kernel

theorem odd (m : Nat) (hm : m = 15 ∨ m = 48 ∨ m = 255) : ¬ 2 ∣ pair 2 2 2 (lamOf m) βt := by
  rcases hm with rfl | rfl | rfl <;> decide +kernel

/-- choose the certificate from the parity pattern of the column vector p -/
def pick (p : Nat → Int) : Nat :=
  if p 0 % 2 = 0 then (if p 1 % 2 = 0 then 15 else 15) else (if p 1 % 2 = 0 then 48 else 255)

theorem pick_cases (p : Nat → Int) : pick p = 15 ∨ pick p = 48 ∨ pick p = 255 := by
  unfold pick; split <;> split <;> simp

theorem ann (p : Nat → Int) : LeftAnn 2 2 2 (lamOf (pick p)) p := by
  intro j k hj hk
  have h0 : p 0 % 2 = 0 ∨ p 0 % 2 = 1 := by omega
  have h1 : p 1 % 2 = 0 ∨ p 1 % 2 = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;>
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
  simp [S, lamOf, pick, h0, h1] <;> omega

/-- **Non-vacuity theorem.** -/
theorem toy_no_lift_one_extra (δ : Term) (x : Term) (which : Nat) (hx : EvenFactor x which) :
    ¬ (∀ i j k, i < 2 → j < 2 → k < 2 →
        eval (liftedL [⟨base, δ⟩]) i j k + eval [x] i j k = Tt i j k) := by
  intro hlift
  apply lifting_lower_bound_mode1 2 2 2 [⟨base, δ⟩] [(x, which)] Tt βt (hbase δ)
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact hx)
    (by simpa using hlift)
  intro cols hc
  match cols, hc with
  | [p], _ =>
    exact { lam := lamOf (pick p), ker := ker _ (pick_cases p) δ, odd := odd _ (pick_cases p),
            ann := by
              intro q hq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rw [hq]; exact ann p }
  | [], h => simp at h
  | _ :: _ :: _, h => simp at h

/-- the rank-R (Δ = 0) obstruction for the same instance -/
theorem toy_no_lift_rank_one (δ : Term) :
    ¬ (∀ i j k, i < 2 → j < 2 → k < 2 → eval (liftedL [⟨base, δ⟩]) i j k = Tt i j k) := by
  intro h
  exact no_lift_rank_R 2 2 2 [⟨base, δ⟩] Tt βt (hbase δ) h
    { lam := lamOf 15, ker := ker 15 (Or.inl rfl) δ, odd := odd 15 (Or.inl rfl), ann := by simp }

end RamseyMod4.LiftingToy
