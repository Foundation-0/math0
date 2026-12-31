import StiefelSaturation.Saturation

/-!
# Two exact examples on two fair coins

`(X, S)` is uniform on `Bool × Bool`.
-/

namespace StiefelSaturation

open Finset Real FinDist

/-- The uniform distribution on `Bool × Bool`. -/
noncomputable def twoCoins : FinDist (Bool × Bool) where
  prob _ := 1 / 4
  nonneg _ := by norm_num
  sum_eq_one := by norm_num [Fintype.sum_prod_type]

/-- The first coin. -/
def coinX (ω : Bool × Bool) : Bool := ω.1
/-- The second coin. -/
def coinS (ω : Bool × Bool) : Bool := ω.2
/-- First action, `A₁ = S`. -/
def act₁ (ω : Bool × Bool) : Bool := coinS ω
/-- First observation, `O₁ = X xor S`. -/
def obs₁ (ω : Bool × Bool) : Bool := xor (coinX ω) (coinS ω)
/-- Second action, `A₂ = S`. -/
def act₂ (ω : Bool × Bool) : Bool := coinS ω

/-- If `X` and a bit `Y` are jointly uniform then `H(X | Y) = log 2`. -/
theorem condEntropy_of_uniform (Y : Bool × Bool → Bool)
    (h : ∀ p, twoCoins.law (fun ω => (coinX ω, Y ω)) p = 1 / 4) :
    twoCoins.condEntropy coinX Y = log 2 := by
  have hY : ∀ b, twoCoins.law Y b = 1 / 2 := fun b => by
    rw [← twoCoins.sum_law_pair_left coinX Y b]
    simp only [h, Fintype.sum_bool]
    norm_num
  have hl : log ((1 / 4 : ℝ) / (1 / 2)) = -log 2 := by
    rw [← log_inv]
    norm_num
  rw [condEntropy]
  simp only [h, hY, hl, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool]
  norm_num
  ring

theorem entropy_coinX : twoCoins.entropy coinX = log 2 := by
  have h : ∀ b, twoCoins.law coinX b = 1 / 2 := fun b => by
    cases b <;> norm_num [law, twoCoins, coinX, Fintype.sum_prod_type]
  have hl : log (1 / 2 : ℝ) = -log 2 := by rw [← log_inv, one_div]
  rw [entropy]
  simp only [h, hl, sum_const, card_univ, Fintype.card_bool]
  norm_num
  ring

theorem condEntropy_coinS : twoCoins.condEntropy coinX coinS = log 2 :=
  condEntropy_of_uniform _ fun p => by
    rcases p with ⟨_ | _, _ | _⟩ <;>
      norm_num [law, twoCoins, coinX, coinS, Fintype.sum_prod_type]

theorem condEntropy_obs₁ : twoCoins.condEntropy coinX obs₁ = log 2 :=
  condEntropy_of_uniform _ fun p => by
    rcases p with ⟨_ | _, _ | _⟩ <;>
      norm_num [law, twoCoins, coinX, coinS, obs₁, Fintype.sum_prod_type]

theorem coinX_eq_xor (ω : Bool × Bool) : coinX ω = xor (coinS ω) (obs₁ ω) := by
  rcases ω with ⟨_ | _, _ | _⟩ <;> rfl

/-- **Prefix-omission paradox.** With `A₁ = A₂ = S` and `O₁ = X xor S`:
the first step reveals `log 2`; the second action reveals nothing given the full prefix
`(A₁, O₁)`; but omitting `A₁` from the conditioning makes `A₂` appear to reveal `log 2 > 0`. -/
theorem prefix_omission_paradox :
    (∀ ω, twoCoins.prob ω = 1 / 4) ∧
    twoCoins.condMutualInfo coinX obs₁ act₁ = log 2 ∧
    twoCoins.condMutualInfo coinX act₂ (fun ω => (act₁ ω, obs₁ ω)) = 0 ∧
    twoCoins.condMutualInfo coinX act₂ obs₁ = log 2 ∧
    0 < log (2 : ℝ) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, log_pos one_lt_two⟩
  · rw [condMutualInfo, twoCoins.condEntropy_eq_zero_of_comp coinX (fun ω => (act₁ ω, obs₁ ω))
      (fun p => xor p.1 p.2) coinX_eq_xor, sub_zero]
    exact condEntropy_coinS
  · exact twoCoins.condMutualInfo_eq_zero_of_comp coinX (fun ω => (act₁ ω, obs₁ ω)) Prod.fst
  · rw [condMutualInfo, twoCoins.condEntropy_eq_zero_of_comp coinX (fun ω => (obs₁ ω, act₂ ω))
      (fun p => xor p.2 p.1) coinX_eq_xor, sub_zero]
    exact condEntropy_obs₁

/-- The involution `(a, b) ↦ (a, a xor b)` of `Bool × Bool`. -/
def shear : Bool × Bool ≃ Bool × Bool where
  toFun p := (p.1, xor p.1 p.2)
  invFun p := (p.1, xor p.1 p.2)
  left_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- `Y = (S, X xor S)`. -/
def fiberY (ω : Bool × Bool) : Bool × Bool := (coinS ω, xor (coinX ω) (coinS ω))

/-- **Bijections conserve information but not coordinate entropies.**
1. For every finite distribution and every bijection `f`, `H(X | f(Y)) = H(X | Y)` and
   `I(X; f(Y)) = I(X; Y)`.
2. For `Y = (S, X xor S)` and the involution `f(a, b) = (a, a xor b)` one has `f(Y) = (S, X)`, both
   mutual informations equal `log 2`, and yet the conditional entropy given the second coordinate
   drops from `log 2` to `0`. -/
theorem fiber_bijection_mi_conserved_coord_collapse.{u, v, w, x} :
    (∀ {Ω : Type u} {α : Type v} {β : Type w} {γ : Type x}
      [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype γ] [DecidableEq γ] (P : FinDist Ω) (X : Ω → α) (Y : Ω → β) (f : β ≃ γ),
      P.condEntropy X (fun ω => f (Y ω)) = P.condEntropy X Y ∧
      P.mutualInfo X (fun ω => f (Y ω)) = P.mutualInfo X Y) ∧
    (∀ p, shear (shear p) = p) ∧
    (∀ ω, shear (fiberY ω) = (coinS ω, coinX ω)) ∧
    twoCoins.mutualInfo coinX (fun ω => shear (fiberY ω)) = twoCoins.mutualInfo coinX fiberY ∧
    twoCoins.mutualInfo coinX fiberY = log 2 ∧
    twoCoins.condEntropy coinX (fun ω => (fiberY ω).2) = log 2 ∧
    twoCoins.condEntropy coinX (fun ω => (shear (fiberY ω)).2) = 0 := by
  have hf : ∀ ω, shear (fiberY ω) = (coinS ω, coinX ω) := fun ω => by
    rcases ω with ⟨_ | _, _ | _⟩ <;> rfl
  refine ⟨fun P X Y f => ⟨P.condEntropy_comp X Y f.injective, P.mutualInfo_comp X Y f.injective⟩,
    shear.left_inv, hf, twoCoins.mutualInfo_comp coinX fiberY shear.injective, ?_,
    condEntropy_obs₁, ?_⟩
  · rw [mutualInfo, twoCoins.condEntropy_eq_zero_of_comp coinX fiberY (fun p => xor p.1 p.2)
      coinX_eq_xor, sub_zero, entropy_coinX]
  · exact twoCoins.condEntropy_eq_zero_of_comp coinX _ id fun ω => by rw [hf]; rfl

end StiefelSaturation
