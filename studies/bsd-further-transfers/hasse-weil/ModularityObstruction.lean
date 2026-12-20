/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# An obstruction to the formal-conjectures modularity statement

The definitions through `modularityConjecture` are reproduced verbatim from
`FormalConjectures/Wikipedia/ModularityConjecture.lean` in formal-conjectures at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`:
https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/ModularityConjecture.lean#L40-L86

At level `N > 1`, the expansion at period `N` has zero first coefficient because the cusp
at infinity of `Gamma0 N` has width one. At level one, every weight-two cusp form is zero.
Thus the normalization conjunct of the reproduced statement is impossible.

The final lemmas establish the point count for a smooth reduction and show that literal
coefficient-wise reduction can change `ap` under rational rescaling, even at good primes.
-/
namespace ModularityConjecture

open Complex CongruenceSubgroup ModularFormClass ModularityConjecture UpperHalfPlane
open scoped Real ModularForm CongruenceSubgroup

/-- The `n`-th Fourier coefficient of a modular form (around the cusp at infinity). -/
noncomputable def modularFormAn (n : ℕ) {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : ℂ :=
  (qExpansion N f).coeff n

local notation:73 "a_[" n:0 "]" f:72 => modularFormAn n f

/-- We need to reduce a rational modulo `p`, in practice we won't be dividing by zero since the
conductor of the elliptic curve saves us. -/
def ratRed (q : ℚ) (p : ℕ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- The set of points on an elliptic curve over `ZMod n`. -/
def setOfPointsModN (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :=
  {P : ZMod n × ZMod n |
    let ⟨x, y⟩ := P
    y ^ 2 + ratRed E.a₁ n * x * y + ratRed E.a₃ n * y =
      x ^ 3 + ratRed E.a₂ n * x ^ 2 + ratRed E.a₄ n * x + ratRed E.a₆ n}

/-- The set of point `mod n` is finite. -/
instance apFintype (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ+) :
    Fintype (setOfPointsModN E p) := by
  rw [setOfPointsModN]
  apply Subtype.fintype _

/-- Note that normally this is written as `p + 1 - #E(𝔽ₚ)`, but since we don't have a point at
infinity on this affine curve we only have `p`. The trace is integer-valued and can be negative. -/
noncomputable def WeierstrassCurve.ap (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℤ :=
  (p : ℤ) - Cardinal.toNat (Cardinal.mk (setOfPointsModN E p))

/-- Since we don't have Hecke operators yet, we define this via the q-expansion coefficients. See
 Proposition 5.8.5 of [diamondshurman2005]. -/
def IsNormalisedEigenform {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : Prop :=
  a_[1]f = 1 ∧
  (∀ (m n : ℕ), m.Coprime n → a_[n * m]f = a_[n]f * a_[m]f) ∧
  (∀ (p r : ℕ), p.Prime → 2 ≤ r → (N : ZMod p) ≠ 0 →
    a_[p ^ r]f = a_[p]f * a_[p ^ (r - 1)]f - p ^ (k - 1) * a_[p ^ (r - 2)]f) ∧
  ∀ (p r : ℕ), p.Prime → 2 ≤ r → (N : ZMod p) = 0 → a_[p ^ r]f = (a_[p]f) ^ r

/-- See theorem 8.8.1 of [diamondshurman2005]. -/
def modularityConjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), IsNormalisedEigenform f ∧
    ∀ (p : ℕ), p.Prime → (N : ZMod p) ≠ 0 → a_[p]f = E.ap p

/-- A period-`N` expansion has zero coefficients at indices outside the multiples of `N`. -/
theorem wrongWidth {N : ℕ} (h : 0 < N) {k : ℤ} (f : CuspForm (Gamma0 N) k)
    {j : ℕ} (hj : ¬ N ∣ j) : modularFormAn j f = 0 := by
  let : NeZero N := ⟨h.ne'⟩
  let g := fun m : ℕ => N * m
  have hi : Function.Injective g := fun _ _ e => Nat.eq_of_mul_eq_mul_left h e
  let a := fun m => (qExpansion 1 f).coeff m
  let c := Function.extend g a (fun _ => (0 : ℂ))
  have per : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have perN : (N : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simpa using (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods.nsmul_mem per N
  have hs (z : ℍ) : HasSum (fun m => c m • Function.Periodic.qParam N z ^ m) (f z) := by
    have hq : Function.Periodic.qParam N z ^ N = Function.Periodic.qParam 1 z := by
      rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
      push_cast
      congr 1
      rw [div_one, ← mul_div_assoc, mul_div_cancel_left₀ _ (show (N : ℂ) ≠ 0 by exact_mod_cast h.ne')]
    refine (hi.hasSum_iff ?_).mp ?_
    · intro m hm
      simp only [c, Function.extend_apply' _ _ _ hm, zero_smul]
    · refine (ModularForm.hasSum_qExpansion f one_pos per z).congr_fun fun m => ?_
      simp only [Function.comp_apply, c, hi.extend_apply, g, pow_mul, hq, smul_eq_mul, a]
  have hn : ¬ ∃ m, g m = j := fun ⟨m,e⟩ => hj ⟨m,e.symm⟩
  exact (ModularFormClass.qExpansion_coeff_unique (by positivity) perN hs j).symm.trans
    (Function.extend_apply' _ _ _ hn)

/-- At every positive level, the period-`N` first coefficient of a weight-two cusp form is zero. -/
theorem first_zero {N : ℕ} (h : 0 < N) (f : CuspForm (Gamma0 N) 2) :
    modularFormAn 1 f = 0 := by
  by_cases h1 : N = 1
  · subst N
    have ht : Gamma0 1 = CongruenceSubgroup.Gamma 1 := by
      rw [Gamma_one_top, eq_top_iff]
      intro x _
      rw [Gamma0_mem]
      exact Subsingleton.elim _ _
    have hf : f = 0 := by
      revert f
      rw [ht, Gamma_one_coe_eq_SL]
      exact rank_zero_iff_forall_zero.mp
        (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
    rw [hf, modularFormAn]
    change (qExpansion (1 : ℕ) 0).coeff 1 = 0
    rw [qExpansion_zero, map_zero]
  exact wrongWidth h f (fun hd => h1 (Nat.eq_one_of_dvd_one hd))

/-- The reproduced formal-conjectures proposition is false for every rational elliptic curve. -/
theorem refute (E : WeierstrassCurve ℚ) [E.IsElliptic] : ¬ modularityConjecture E := by
  rintro ⟨N, f, hn, _⟩
  exact zero_ne_one ((first_zero N.pos f).symm.trans hn.1)

/-- Literal coefficient-wise reduction in the upstream definition. -/
def raw (E : WeierstrassCurve ℚ) (p : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨ratRed E.a₁ p, ratRed E.a₂ p, ratRed E.a₃ p, ratRed E.a₄ p, ratRed E.a₆ p⟩

theorem ap_of_smooth_raw (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ)
    [Fact p.Prime] [(raw E p).IsElliptic] :
    E.ap p = (p : ℤ) + 1 - Nat.card (raw E p).toAffine.Point := by
  have he : setOfPointsModN E p =
      {xy : ZMod p × ZMod p | (raw E p).toAffine.Equation xy.1 xy.2} := by
    ext ⟨x,y⟩
    exact ((raw E p).toAffine.equation_iff x y).symm
  have hc : Nat.card (raw E p).toAffine.Point = Nat.card (setOfPointsModN E p) + 1 := by
    rw [Nat.card_congr (raw E p).toAffine.pointEquiv, he]
    exact Finite.card_option (α := {xy : ZMod p × ZMod p // (raw E p).toAffine.Equation xy.1 xy.2})
  rw [hc]
  change (p : ℤ) - (Nat.card (setOfPointsModN E p) : ℤ) = _
  omega

/-- A good equation of discriminant 37 and two rescalings of it. -/
def example37 : WeierstrassCurve ℚ := ⟨0,0,1,-1,0⟩
instance : example37.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [example37, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def rescale (u : ℚˣ) : WeierstrassCurve.VariableChange ℚ := ⟨u,0,0,0⟩

private theorem finite_ap (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ+) :
    E.ap p = (p : ℤ) - Fintype.card (setOfPointsModN E p) := by
  change _ - (Nat.card (setOfPointsModN E p) : ℤ) = _
  rw [Nat.card_eq_fintype_card]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Rescaling the same elliptic curve changes the raw point count at 2 and 3. -/
theorem smallPrimes :
    let u := Units.mk0 (2 : ℚ) (by norm_num)
    let v := Units.mk0 (3 : ℚ) (by norm_num)
    example37.ap 2 = -2 ∧ (rescale u⁻¹ • example37).ap 2 = 0 ∧
      (rescale u • example37).ap 2 = 0 ∧
    example37.ap 3 = -3 ∧ (rescale v⁻¹ • example37).ap 3 = 0 ∧
      (rescale v • example37).ap 3 = 0 := by
  simp only [show (2 : ℕ) = ((2 : ℕ+) : ℕ) from rfl,
    show (3 : ℕ) = ((3 : ℕ+) : ℕ) from rfl, finite_ap]
  decide +kernel

theorem goodExamples :
    (raw example37 2).IsElliptic ∧ (raw example37 3).IsElliptic := by
  constructor <;> rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero] <;> decide +kernel

theorem ratRed_of_dvd {q : ℚ} {p : ℕ} [Fact p.Prime] (h : p ∣ q.den) :
    ratRed q p = 0 := by
  rw [ratRed, (ZMod.natCast_eq_zero_iff _ _).mpr h, inv_zero, mul_zero]

end ModularityConjecture
