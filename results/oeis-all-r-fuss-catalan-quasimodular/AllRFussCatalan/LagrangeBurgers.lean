/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import AllRFussCatalan.FPS


@[expose] public section

/-!
# Theorem 1: General Spectral-Gap Lagrange–Burgers Threshold Law

Over an arbitrary commutative `ℚ`-algebra `R`, given any formal power series
`Φ(u) = (1 - u)^{-1} + E(u)` with `E(u) ∈ u^g R[[u]]` (`g ≥ 2`), the one-parameter
Lagrange compositional flow `F_r = ℒ_r(Φ)` satisfying the fixed-point equation
`F_r(u) = Φ(u · F_r(u)^r)` is constructed structurally and shown to satisfy:

1. **Uniqueness & Group Law:** `ℒ_{r + s}(Φ) ≈ ℒ_r(ℒ_s(Φ))`.
2. **Exact Inviscid Burgers PDE:** For `U_r = log F_r`, via algebraic differentiation
   over the dual numbers `Dual R = R[ε]/(ε²)`, `∂_r U_r ≈ U_r · (u ∂_u U_r)`.
3. **Voiculescu S-Transform Shift:** If `Φ_0 = Φ_1 = 1` and `χ_r` is the compositional
   inverse of `F_r - 1`, then `χ_r(z) ≈ (1 + z)^{-r} χ_0(z)`.
4. **Zero-Laurent Lagrange–Bürmann Inversion:** For every `k ≥ 1` and `r ∈ ℚ`,
   `k · (ℒ_r Φ)_k = [u^{k-1}](Φ' · Φ^{rk})`.
5. **Zero-Division Binomial Expansion & Spectral-Gap Threshold Law:** Valid for ALL
   `r ∈ ℚ` (including `rk + 1 = 0`),
   `(ℒ_r Φ)_k = C_k^{(r+1)} · 1 + ∑_{j=1}^{⌊k/g⌋} c_j(rk) · [u^k]((1-u)^{-(rk+1-j)} E^j)`,
   yielding:
   - Zero-defect window (`k < g`): pure Fuss–Catalan `C_k^{(r+1)} · 1`;
   - Strictly linear universality window (`g ≤ k < 2g`): `C_k^{(r+1)} · 1 + [u^k]((1-u)^{-rk} E)`;
   - Sharp `m`-th harmonic onset at `k = m · g` (for `g = 3`: quadratic `+3r · e_3^2` at `k = 6`,
     vanishing uniquely at `r = 0`, and cubic `+ 3r(9r-1)/2 · e_3^3` at `k = 9`).
-/

namespace AllRFussCatalan

namespace LagrangeBurgers

variable {R : Type} [CommQAlg R]

theorem mul_X_zero (f : FPS R) : FPS.mul FPS.X f 0 = CommQAlg.zero :=
  FPS.mul_X_eq_shift f 0

theorem mul_X_succ (f : FPS R) (n : Nat) : FPS.mul FPS.X f (n + 1) = f n :=
  FPS.mul_X_eq_shift f (n + 1)

theorem rpowFPS_mul_base (r : RatQ) (f g : FPS R)
    (hf : f 0 = CommQAlg.one) (hg : g 0 = CommQAlg.one) :
    FPS.Eqv (FPS.rpowFPS r (FPS.mul f g)) (FPS.mul (FPS.rpowFPS r f) (FPS.rpowFPS r g)) := by
  have h1 := (FPS.rpowBase_smulQ r (FPS.mul f g)).symm
  have h2 := FPS.rpowBase_mul_base (CommQAlg.smulQ r CommQAlg.one) f g hf hg
  have h3 := FPS.mul_congr (FPS.rpowBase_smulQ r f) (FPS.rpowBase_smulQ r g)
  exact h1.trans (h2.trans h3)

theorem add_eq_congr {a b c d : R} (h1 : a = b) (h2 : c = d) :
    CommQAlg.add a c = CommQAlg.add b d := by
  rw [h1, h2]

theorem ratQ_add_left_comm (a b c : RatQ) : a + (b + c) = b + (a + c) := by
  rw [← RatQ.add_assoc, RatQ.add_comm a b, RatQ.add_assoc]

/-! ### 1. Coefficient Truncation Lemmas (`EqUpTo`) -/

/-- Two formal power series agree up to and including degree `k`. -/
def EqUpTo (k : Nat) (f g : FPS R) : Prop :=
  ∀ n : Nat, n ≤ k → f n = g n

omit [CommQAlg R] in
theorem eqUpTo_refl (k : Nat) (f : FPS R) : EqUpTo k f f := fun _ _ => rfl

omit [CommQAlg R] in
theorem eqUpTo_symm {k : Nat} {f g : FPS R} (h : EqUpTo k f g) : EqUpTo k g f :=
  fun n hn => (h n hn).symm

omit [CommQAlg R] in
theorem eqUpTo_trans {k : Nat} {f g h : FPS R} (h1 : EqUpTo k f g) (h2 : EqUpTo k g h) :
    EqUpTo k f h :=
  fun n hn => (h1 n hn).trans (h2 n hn)

omit [CommQAlg R] in
theorem eqUpTo_of_le {k₁ k₂ : Nat} {f g : FPS R} (hle : k₁ ≤ k₂) (h : EqUpTo k₂ f g) :
    EqUpTo k₁ f g :=
  fun n hn => h n (Nat.le_trans hn hle)

theorem eqUpTo_mul {k : Nat} {f₁ f₂ g₁ g₂ : FPS R}
    (hf : EqUpTo k f₁ f₂) (hg : EqUpTo k g₁ g₂) :
    EqUpTo k (FPS.mul f₁ g₁) (FPS.mul f₂ g₂) := by
  intro n hn
  apply CommQAlg.finSum_congr
  intro i hi
  have hi_le : i ≤ k := Nat.le_trans (Nat.le_of_lt_succ hi) hn
  have hni_le : n - i ≤ k := Nat.le_trans (Nat.sub_le n i) hn
  rw [hf i hi_le, hg (n - i) hni_le]

theorem eqUpTo_pow {k : Nat} {f g : FPS R} (h : EqUpTo k f g) (m : Nat) :
    EqUpTo k (FPS.pow f m) (FPS.pow g m) := by
  induction m with
  | zero => exact eqUpTo_refl k FPS.one
  | succ m ih => exact eqUpTo_mul h ih

theorem eqUpTo_smulR {k : Nat} (c : R) {f g : FPS R} (h : EqUpTo k f g) :
    EqUpTo k (FPS.smulR c f) (FPS.smulR c g) := by
  intro n hn
  exact congrArg (CommQAlg.mul c) (h n hn)

theorem eqUpTo_smulQ {k : Nat} (q : RatQ) {f g : FPS R} (h : EqUpTo k f g) :
    EqUpTo k (FPS.smulQ q f) (FPS.smulQ q g) := by
  intro n hn
  exact congrArg (CommQAlg.smulQ q) (h n hn)

theorem eqUpTo_deriv {k : Nat} {f g : FPS R} (h : EqUpTo (k + 1) f g) :
    EqUpTo k (FPS.deriv f) (FPS.deriv g) := by
  intro n hn
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) (f (n + 1)) =
      CommQAlg.smulQ (RatQ.ofNat (n + 1)) (g (n + 1))
  rw [h (n + 1) (Nat.succ_le_succ hn)]

theorem eqUpTo_invUnit {k : Nat} {f g : FPS R} (h : EqUpTo k f g) :
    EqUpTo k (FPS.invUnit f) (FPS.invUnit g) := by
  -- Prove by strong induction on `m` that `EqUpTo m (invUnit f) (invUnit g)` for `m ≤ k`.
  suffices hstrong : ∀ m : Nat, m ≤ k → EqUpTo m (FPS.invUnit f) (FPS.invUnit g) from
    hstrong k (Nat.le_refl k)
  intro m
  induction m with
  | zero =>
    intro _ n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    rw [FPS.invUnit_zero, FPS.invUnit_zero]
  | succ m ih =>
    intro hm n hn
    cases Nat.lt_or_eq_of_le hn with
    | inl hlt => exact ih (Nat.le_trans (Nat.le_succ m) hm) n (Nat.le_of_lt_succ hlt)
    | inr heq =>
      subst heq
      rw [FPS.invUnit_succ, FPS.invUnit_succ]
      apply congrArg CommQAlg.neg
      apply CommQAlg.finSum_congr
      intro j hj
      have hj_le : j ≤ m := Nat.le_of_lt_succ hj
      have hsub_le : (m + 1) - j ≤ k := Nat.le_trans (Nat.sub_le (m + 1) j) hm
      rw [h ((m + 1) - j) hsub_le, ih (Nat.le_trans (Nat.le_succ m) hm) j hj_le]

theorem eqUpTo_logFPS {k : Nat} {f g : FPS R} (h : EqUpTo k f g) :
    EqUpTo k (FPS.logFPS f) (FPS.logFPS g) := by
  intro n hn
  cases n with
  | zero => rfl
  | succ m =>
    change CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (m + 1))) (FPS.mul (FPS.deriv f) (FPS.invUnit f) m) =
        CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (m + 1))) (FPS.mul (FPS.deriv g) (FPS.invUnit g) m)
    apply congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (m + 1))))
    have hm1 : m + 1 ≤ k := hn
    have hd : EqUpTo m (FPS.deriv f) (FPS.deriv g) := eqUpTo_deriv (eqUpTo_of_le hm1 h)
    have hi : EqUpTo m (FPS.invUnit f) (FPS.invUnit g) :=
      eqUpTo_invUnit (eqUpTo_of_le (Nat.le_trans (Nat.le_succ m) hm1) h)
    exact eqUpTo_mul hd hi m (Nat.le_refl m)

theorem eqUpTo_expFPS {k : Nat} {f g : FPS R} (h : EqUpTo k f g) :
    EqUpTo k (FPS.expFPS f) (FPS.expFPS g) := by
  suffices hstrong : ∀ m : Nat, m ≤ k → EqUpTo m (FPS.expFPS f) (FPS.expFPS g) from
    hstrong k (Nat.le_refl k)
  intro m
  induction m with
  | zero =>
    intro _ n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    rw [FPS.expFPS_zero_at, FPS.expFPS_zero_at]
  | succ m ih =>
    intro hm n hn
    cases Nat.lt_or_eq_of_le hn with
    | inl hlt => exact ih (Nat.le_trans (Nat.le_succ m) hm) n (Nat.le_of_lt_succ hlt)
    | inr heq =>
      subst heq
      rw [FPS.expFPS_succ, FPS.expFPS_succ]
      apply congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (m + 1))))
      apply CommQAlg.finSum_congr
      intro i hi
      have hi_le : i ≤ m := Nat.le_of_lt_succ hi
      have hmi_le : m - i ≤ m := Nat.sub_le m i
      have hd : EqUpTo m (FPS.deriv f) (FPS.deriv g) := eqUpTo_deriv (eqUpTo_of_le hm h)
      rw [hd i hi_le, ih (Nat.le_trans (Nat.le_succ m) hm) (m - i) hmi_le]

theorem eqUpTo_rpowBase {k : Nat} (t : R) {f g : FPS R} (h : EqUpTo k f g) :
    EqUpTo k (FPS.rpowBase t f) (FPS.rpowBase t g) :=
  eqUpTo_expFPS (eqUpTo_smulR t (eqUpTo_logFPS h))

theorem eqUpTo_mul_X {k : Nat} {f g : FPS R} (h : EqUpTo k f g) :
    EqUpTo (k + 1) (FPS.mul FPS.X f) (FPS.mul FPS.X g) := by
  intro n hn
  cases n with
  | zero =>
    rw [mul_X_zero, mul_X_zero]
  | succ m =>
    rw [mul_X_succ, mul_X_succ]
    exact h m (Nat.le_of_succ_le_succ hn)

theorem eqUpTo_comp {k : Nat} (Φ : FPS R) {g₁ g₂ : FPS R} (h : EqUpTo k g₁ g₂) :
    EqUpTo k (FPS.comp Φ g₁) (FPS.comp Φ g₂) := by
  intro n hn
  apply CommQAlg.finSum_congr
  intro j _
  exact congrArg (CommQAlg.mul (Φ j)) (eqUpTo_pow h j n hn)

/-! ### 2. Structural Lagrange Compositional Flow `ℒ_t(Φ)` and Uniqueness -/

/-- Structurally recursive prefix of `ℒ_t(Φ)` satisfying `F ≈ Φ ∘ (X · F^t)`. -/
def lagrangeFlowPrefix (t : R) (Φ : FPS R) : Nat → FPS R
  | 0 => fun n => if n = 0 then CommQAlg.one else CommQAlg.zero
  | k + 1 =>
    let prev := lagrangeFlowPrefix t Φ k
    let W := FPS.mul FPS.X (FPS.rpowBase t prev)
    let nextVal := FPS.comp Φ W (k + 1)
    fun n => if n = k + 1 then nextVal else prev n

/-- The general ring-parameter Lagrange compositional flow `ℒ_t(Φ)` (`t ∈ R`). -/
def lagrangeFlowBase (t : R) (Φ : FPS R) (n : Nat) : R :=
  lagrangeFlowPrefix t Φ n n

/-- The rational-parameter Lagrange compositional flow `ℒ_r(Φ)` (`r ∈ ℚ`). -/
def lagrangeFlow (r : RatQ) (Φ : FPS R) : FPS R :=
  lagrangeFlowBase (CommQAlg.smulQ r CommQAlg.one) Φ

theorem lagrangeFlowPrefix_stable (t : R) (Φ : FPS R) :
    ∀ k n : Nat, n ≤ k → lagrangeFlowPrefix t Φ k n = lagrangeFlowPrefix t Φ n n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0; rfl
  | succ k ih =>
    intro n hn
    cases Nat.lt_or_eq_of_le hn with
    | inl hlt =>
      have hne : n ≠ k + 1 := Nat.ne_of_lt hlt
      change (if n = k + 1 then _ else lagrangeFlowPrefix t Φ k n) = _
      split
      · rename_i heq; exact False.elim (hne heq)
      · exact ih n (Nat.le_of_lt_succ hlt)
    | inr heq =>
      subst heq; rfl

theorem lagrangeFlowPrefix_eqUpTo (t : R) (Φ : FPS R) (k : Nat) :
    EqUpTo k (lagrangeFlowPrefix t Φ k) (lagrangeFlowBase t Φ) :=
  fun n hn => lagrangeFlowPrefix_stable t Φ k n hn

theorem lagrangeFlowBase_zero_at (t : R) (Φ : FPS R) :
    lagrangeFlowBase t Φ 0 = CommQAlg.one := rfl

theorem lagrangeFlow_zero_at (r : RatQ) (Φ : FPS R) :
    lagrangeFlow r Φ 0 = CommQAlg.one := rfl

/-- Fixed-point theorem: `ℒ_t(Φ) ≈ Φ ∘ (X · (ℒ_t(Φ))^t)` whenever `Φ 0 = 1`. -/
theorem lagrangeFlowBase_fixed (t : R) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlowBase t Φ)
      (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowBase t (lagrangeFlowBase t Φ)))) := by
  intro n
  cases n with
  | zero =>
    rw [lagrangeFlowBase_zero_at, FPS.comp_zero_at, hΦ0]
  | succ k =>
    change (if k + 1 = k + 1 then
        FPS.comp Φ (FPS.mul FPS.X (FPS.rpowBase t (lagrangeFlowPrefix t Φ k))) (k + 1)
      else lagrangeFlowPrefix t Φ k (k + 1)) = _
    split
    · have hup : EqUpTo (k + 1)
          (FPS.mul FPS.X (FPS.rpowBase t (lagrangeFlowPrefix t Φ k)))
          (FPS.mul FPS.X (FPS.rpowBase t (lagrangeFlowBase t Φ))) :=
        eqUpTo_mul_X (eqUpTo_rpowBase t (lagrangeFlowPrefix_eqUpTo t Φ k))
      exact eqUpTo_comp Φ hup (k + 1) (Nat.le_refl (k + 1))
    · rename_i hne; exact False.elim (hne rfl)

/-- Rational fixed-point theorem: `ℒ_r(Φ) ≈ Φ ∘ (X · (ℒ_r(Φ))^r)` whenever `Φ 0 = 1`. -/
theorem lagrangeFlow_fixed (r : RatQ) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlow r Φ)
      (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowFPS r (lagrangeFlow r Φ)))) := by
  have h1 := lagrangeFlowBase_fixed (CommQAlg.smulQ r CommQAlg.one) Φ hΦ0
  have h2 : FPS.Eqv (FPS.rpowBase (CommQAlg.smulQ r CommQAlg.one) (lagrangeFlow r Φ))
      (FPS.rpowFPS r (lagrangeFlow r Φ)) :=
    FPS.rpowBase_smulQ r (lagrangeFlow r Φ)
  exact h1.trans (FPS.comp_congr (FPS.Eqv.refl Φ) (FPS.mul_congr (FPS.Eqv.refl FPS.X) h2))

/-- Uniqueness of the Lagrange fixed point `F ≈ Φ ∘ (X · F^t)` with `F 0 = 1`. -/
theorem lagrangeFlowBase_unique (t : R) (Φ F : FPS R)
    (hF0 : F 0 = CommQAlg.one)
    (hfix : FPS.Eqv F (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowBase t F)))) :
    FPS.Eqv F (lagrangeFlowBase t Φ) := by
  have hΦ0 : Φ 0 = CommQAlg.one := by
    have h0 := hfix 0
    rw [FPS.comp_zero_at] at h0
    exact h0.symm.trans hF0
  have hGfix := lagrangeFlowBase_fixed t Φ hΦ0
  suffices hstrong : ∀ k : Nat, EqUpTo k F (lagrangeFlowBase t Φ) from
    fun n => hstrong n n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    rw [hF0, lagrangeFlowBase_zero_at]
  | succ k ih =>
    intro n hn
    cases Nat.lt_or_eq_of_le hn with
    | inl hlt => exact ih n (Nat.le_of_lt_succ hlt)
    | inr heq =>
      subst heq
      have hup : EqUpTo (k + 1)
          (FPS.mul FPS.X (FPS.rpowBase t F))
          (FPS.mul FPS.X (FPS.rpowBase t (lagrangeFlowBase t Φ))) :=
        eqUpTo_mul_X (eqUpTo_rpowBase t ih)
      exact (hfix (k + 1)).trans ((eqUpTo_comp Φ hup (k + 1) (Nat.le_refl (k + 1))).trans (hGfix (k + 1)).symm)

theorem lagrangeFlow_unique (r : RatQ) (Φ F : FPS R)
    (hF0 : F 0 = CommQAlg.one)
    (hfix : FPS.Eqv F (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowFPS r F)))) :
    FPS.Eqv F (lagrangeFlow r Φ) := by
  apply lagrangeFlowBase_unique (CommQAlg.smulQ r CommQAlg.one) Φ F hF0
  exact hfix.trans (FPS.comp_congr (FPS.Eqv.refl Φ)
    (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.rpowBase_smulQ r F).symm))

theorem lagrangeFlowBase_congr (t : R) {Φ₁ Φ₂ : FPS R}
    (hΦ : FPS.Eqv Φ₁ Φ₂) (hΦ1 : Φ₁ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlowBase t Φ₁) (lagrangeFlowBase t Φ₂) := by
  apply lagrangeFlowBase_unique t Φ₂ (lagrangeFlowBase t Φ₁) (lagrangeFlowBase_zero_at t Φ₁)
  exact (lagrangeFlowBase_fixed t Φ₁ hΦ1).trans (FPS.comp_congr hΦ (FPS.Eqv.refl _))

theorem lagrangeFlow_congr (r : RatQ) {Φ₁ Φ₂ : FPS R}
    (hΦ : FPS.Eqv Φ₁ Φ₂) (hΦ1 : Φ₁ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlow r Φ₁) (lagrangeFlow r Φ₂) :=
  lagrangeFlowBase_congr (CommQAlg.smulQ r CommQAlg.one) hΦ hΦ1

/-- Identity element of the flow: `ℒ_0(Φ) ≈ Φ` whenever `Φ 0 = 1`. -/
theorem lagrangeFlowBase_zero (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlowBase CommQAlg.zero Φ) Φ := by
  apply FPS.Eqv.symm
  apply lagrangeFlowBase_unique CommQAlg.zero Φ Φ hΦ0
  have h1 : FPS.Eqv (FPS.mul FPS.X (FPS.rpowBase CommQAlg.zero Φ)) FPS.X :=
    (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.rpowBase_zero Φ)).trans (FPS.mul_one FPS.X)
  exact (FPS.comp_X_right Φ).symm.trans (FPS.comp_congr (FPS.Eqv.refl Φ) h1.symm)

theorem lagrangeFlow_zero (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlow 0 Φ) Φ := by
  have hz : (CommQAlg.smulQ (0 : RatQ) (CommQAlg.one : R)) = CommQAlg.zero :=
    CommQAlg.zero_smulQ CommQAlg.one
  change FPS.Eqv (lagrangeFlowBase (CommQAlg.smulQ 0 CommQAlg.one) Φ) Φ
  rw [hz]
  exact lagrangeFlowBase_zero Φ hΦ0

/-! ### 3. Theorem 1(a): Group Law, Exact Inviscid Burgers PDE, & Voiculescu S-Transform -/

/-- **Theorem 1(a-i) — Compositional Group Law (general `t, s ∈ R`):**
    `ℒ_t(ℒ_s(Φ)) ≈ ℒ_{t + s}(Φ)` whenever `Φ 0 = 1`. -/
theorem lagrangeFlowBase_group (t s : R) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlowBase t (lagrangeFlowBase s Φ))
      (lagrangeFlowBase (CommQAlg.add t s) Φ) := by
  let H := lagrangeFlowBase s Φ
  let G := lagrangeFlowBase t H
  have hH0 : H 0 = CommQAlg.one := lagrangeFlowBase_zero_at s Φ
  have hG0 : G 0 = CommQAlg.one := lagrangeFlowBase_zero_at t H
  have hHfix : FPS.Eqv H (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowBase s H))) :=
    lagrangeFlowBase_fixed s Φ hΦ0
  have hGfix : FPS.Eqv G (FPS.comp H (FPS.mul FPS.X (FPS.rpowBase t G))) :=
    lagrangeFlowBase_fixed t H hH0
  let W := FPS.mul FPS.X (FPS.rpowBase t G)
  have hW0 : W 0 = CommQAlg.zero := mul_X_zero _
  have hXH0 : (FPS.mul FPS.X (FPS.rpowBase s H)) 0 = CommQAlg.zero := mul_X_zero _
  apply lagrangeFlowBase_unique (CommQAlg.add t s) Φ G hG0
  have hstep1 : FPS.Eqv G (FPS.comp (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowBase s H))) W) :=
    hGfix.trans (FPS.comp_congr hHfix (FPS.Eqv.refl W))
  have hstep2 : FPS.Eqv (FPS.comp (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowBase s H))) W)
      (FPS.comp Φ (FPS.comp (FPS.mul FPS.X (FPS.rpowBase s H)) W)) :=
    FPS.comp_assoc Φ (FPS.mul FPS.X (FPS.rpowBase s H)) W hXH0 hW0
  have harg1 : FPS.Eqv (FPS.comp (FPS.mul FPS.X (FPS.rpowBase s H)) W)
      (FPS.mul (FPS.comp FPS.X W) (FPS.comp (FPS.rpowBase s H) W)) :=
    FPS.comp_mul FPS.X (FPS.rpowBase s H) W hW0
  have harg2 : FPS.Eqv (FPS.comp (FPS.rpowBase s H) W) (FPS.rpowBase s G) :=
    (FPS.rpowBase_comp s H W hH0 hW0).symm.trans (FPS.rpowBase_congr s hGfix.symm (by
      rw [FPS.comp_zero_at]; exact hH0))
  have harg3 : FPS.Eqv (FPS.mul (FPS.comp FPS.X W) (FPS.comp (FPS.rpowBase s H) W))
      (FPS.mul FPS.X (FPS.rpowBase (CommQAlg.add t s) G)) := by
    have hmul1 : FPS.Eqv (FPS.mul (FPS.comp FPS.X W) (FPS.comp (FPS.rpowBase s H) W))
        (FPS.mul (FPS.mul FPS.X (FPS.rpowBase t G)) (FPS.rpowBase s G)) :=
      FPS.mul_congr (FPS.comp_X_left W hW0) harg2
    exact hmul1.trans ((FPS.mul_assoc FPS.X (FPS.rpowBase t G) (FPS.rpowBase s G)).trans
      (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.rpowBase_add t s G).symm))
  exact hstep1.trans (hstep2.trans (FPS.comp_congr (FPS.Eqv.refl Φ) (harg1.trans harg3)))

/-- **Theorem 1(a-i) — Rational Group Law:** `ℒ_r(ℒ_s(Φ)) ≈ ℒ_{r + s}(Φ)`. -/
theorem lagrangeFlow_group (r s : RatQ) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    FPS.Eqv (lagrangeFlow r (lagrangeFlow s Φ)) (lagrangeFlow (r + s) Φ) := by
  have h := lagrangeFlowBase_group (CommQAlg.smulQ r CommQAlg.one) (CommQAlg.smulQ s CommQAlg.one) Φ hΦ0
  have hadd : CommQAlg.add (CommQAlg.smulQ r (CommQAlg.one : R)) (CommQAlg.smulQ s CommQAlg.one) =
      CommQAlg.smulQ (r + s) CommQAlg.one :=
    (CommQAlg.add_smulQ r s CommQAlg.one).symm
  rw [hadd] at h
  exact h

/-- Helper: `FPS.smulR` of a dual number on a dual series: value and derivative parts. -/
theorem valFPS_smulR (c : Dual R) (F : FPS (Dual R)) :
    FPS.Eqv (Dual.valFPS (FPS.smulR c F)) (FPS.smulR c.val (Dual.valFPS F)) :=
  fun _ => rfl

theorem derFPS_smulR (c : Dual R) (F : FPS (Dual R)) :
    FPS.Eqv (Dual.derFPS (FPS.smulR c F))
      (FPS.add (FPS.smulR c.val (Dual.derFPS F)) (FPS.smulR c.der (Dual.valFPS F))) :=
  fun _ => rfl

theorem valFPS_X : FPS.Eqv (Dual.valFPS (FPS.X : FPS (Dual R))) (FPS.X : FPS R) := by
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    cases m <;> rfl

theorem derFPS_X : FPS.Eqv (Dual.derFPS (FPS.X : FPS (Dual R))) (FPS.zero : FPS R) := by
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    cases m <;> rfl

/-- Value projection of the dual Lagrange flow equals the base Lagrange flow. -/
theorem valFPS_lagrangeFlowBase_dual (r : R) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    FPS.Eqv (Dual.valFPS (lagrangeFlowBase (⟨r, CommQAlg.one⟩ : Dual R) (Dual.liftFPS Φ)))
      (lagrangeFlowBase r Φ) := by
  let td : Dual R := ⟨r, CommQAlg.one⟩
  let Fd := lagrangeFlowBase td (Dual.liftFPS Φ)
  have hΦd0 : Dual.liftFPS Φ 0 = CommQAlg.one := by
    change (⟨Φ 0, CommQAlg.zero⟩ : Dual R) = ⟨CommQAlg.one, CommQAlg.zero⟩
    rw [hΦ0]
  have hFd0 : Fd 0 = CommQAlg.one := lagrangeFlowBase_zero_at td (Dual.liftFPS Φ)
  have hFdfix : FPS.Eqv Fd (FPS.comp (Dual.liftFPS Φ) (FPS.mul FPS.X (FPS.rpowBase td Fd))) :=
    lagrangeFlowBase_fixed td (Dual.liftFPS Φ) hΦd0
  apply lagrangeFlowBase_unique r Φ (Dual.valFPS Fd) (congrArg Dual.val hFd0)
  have hval_fix : FPS.Eqv (Dual.valFPS Fd)
      (Dual.valFPS (FPS.comp (Dual.liftFPS Φ) (FPS.mul FPS.X (FPS.rpowBase td Fd)))) :=
    fun n => congrArg Dual.val (hFdfix n)
  have hval_rpow : FPS.Eqv (Dual.valFPS (FPS.rpowBase td Fd))
      (FPS.rpowBase r (Dual.valFPS Fd)) := by
    refine (Dual.valFPS_exp _).trans (FPS.expFPS_congr ?_)
    exact (valFPS_smulR td (FPS.logFPS Fd)).trans (FPS.smulR_congr r (Dual.valFPS_log Fd hFd0))
  have hval_W : FPS.Eqv (Dual.valFPS (FPS.mul FPS.X (FPS.rpowBase td Fd)))
      (FPS.mul FPS.X (FPS.rpowBase r (Dual.valFPS Fd))) :=
    (Dual.valFPS_mul _ _).trans (FPS.mul_congr valFPS_X hval_rpow)
  exact hval_fix.trans ((Dual.valFPS_comp_lift Φ _).trans (FPS.comp_congr (FPS.Eqv.refl Φ) hval_W))

/-- **Theorem 1(a-ii) — Exact Inviscid Burgers PDE (unconditional over ANY `CommQAlg R`):**
    Let `F_dual = ℒ_{r + ε}(Φ)` in `FPS (Dual R)`, `U = log(ℒ_r(Φ))`, and
    `∂_r U = Dual.derFPS (log F_dual)`. Then
    `∂_r U ≈ U · (u ∂_u U) = U · euler(U)`. -/
theorem lagrangeFlow_burgers_pde (r : R) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) :
    let Fdual := lagrangeFlowBase (⟨r, CommQAlg.one⟩ : Dual R) (Dual.liftFPS Φ)
    let U := FPS.logFPS (lagrangeFlowBase r Φ)
    FPS.Eqv (Dual.derFPS (FPS.logFPS Fdual)) (FPS.mul U (FPS.euler U)) := by
  intro Fdual U
  let td : Dual R := ⟨r, CommQAlg.one⟩
  let F := lagrangeFlowBase r Φ
  have hΦd0 : Dual.liftFPS Φ 0 = CommQAlg.one := by
    change (⟨Φ 0, CommQAlg.zero⟩ : Dual R) = ⟨CommQAlg.one, CommQAlg.zero⟩
    rw [hΦ0]
  have hFd0 : Fdual 0 = CommQAlg.one := lagrangeFlowBase_zero_at td (Dual.liftFPS Φ)
  have hF0 : F 0 = CommQAlg.one := lagrangeFlowBase_zero_at r Φ
  have hvalF : FPS.Eqv (Dual.valFPS Fdual) F := valFPS_lagrangeFlowBase_dual r Φ hΦ0
  have hFdfix : FPS.Eqv Fdual (FPS.comp (Dual.liftFPS Φ) (FPS.mul FPS.X (FPS.rpowBase td Fdual))) :=
    lagrangeFlowBase_fixed td (Dual.liftFPS Φ) hΦd0
  have hFfix : FPS.Eqv F (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowBase r F))) :=
    lagrangeFlowBase_fixed r Φ hΦ0
  let Wd := FPS.mul FPS.X (FPS.rpowBase td Fdual)
  let W := FPS.mul FPS.X (FPS.rpowBase r F)
  let dU := Dual.derFPS (FPS.logFPS Fdual)
  let A := FPS.mul (FPS.invUnit F) (FPS.mul (FPS.comp (FPS.deriv Φ) W) W)
  have hWd0 : Wd 0 = CommQAlg.zero := mul_X_zero _
  have hW0 : W 0 = CommQAlg.zero := mul_X_zero _
  have hval_log : FPS.Eqv (Dual.valFPS (FPS.logFPS Fdual)) U :=
    (Dual.valFPS_log Fdual hFd0).trans (FPS.logFPS_congr hvalF (congrArg Dual.val hFd0))
  have hval_rpow : FPS.Eqv (Dual.valFPS (FPS.rpowBase td Fdual)) (FPS.rpowBase r F) := by
    refine (Dual.valFPS_exp _).trans (FPS.expFPS_congr ?_)
    exact (valFPS_smulR td (FPS.logFPS Fdual)).trans (FPS.smulR_congr r hval_log)
  have hvalW : FPS.Eqv (Dual.valFPS Wd) W :=
    (Dual.valFPS_mul _ _).trans (FPS.mul_congr valFPS_X hval_rpow)
  -- Step 1: Compute `derFPS Wd ≈ W * (r · dU + U)`.
  have hder_arg : FPS.Eqv (Dual.derFPS (FPS.smulR td (FPS.logFPS Fdual)))
      (FPS.add (FPS.smulR r dU) U) := by
    refine (derFPS_smulR td (FPS.logFPS Fdual)).trans ?_
    refine FPS.add_congr (FPS.Eqv.refl _) ?_
    intro n
    change CommQAlg.mul CommQAlg.one (Dual.valFPS (FPS.logFPS Fdual) n) = U n
    rw [CommQAlg.one_mul]
    exact hval_log n
  have hder_arg0 : Dual.derFPS (FPS.smulR td (FPS.logFPS Fdual)) 0 = CommQAlg.zero := by
    have h0 := hder_arg 0
    have hdU0 : dU 0 = CommQAlg.zero := rfl
    have hU0 : U 0 = CommQAlg.zero := FPS.logFPS_zero_at F
    rw [h0]
    change CommQAlg.add (CommQAlg.mul r (dU 0)) (U 0) = CommQAlg.zero
    rw [hdU0, hU0, CommQAlg.mul_zero, CommQAlg.zero_add]
  have hder_rpow : FPS.Eqv (Dual.derFPS (FPS.rpowBase td Fdual))
      (FPS.mul (FPS.rpowBase r F) (FPS.add (FPS.smulR r dU) U)) := by
    refine (Dual.derFPS_exp _ hder_arg0).trans ?_
    have hexp_val : FPS.Eqv (FPS.expFPS (Dual.valFPS (FPS.smulR td (FPS.logFPS Fdual))))
        (FPS.rpowBase r F) :=
      FPS.expFPS_congr ((valFPS_smulR td _).trans (FPS.smulR_congr r hval_log))
    exact FPS.mul_congr hexp_val hder_arg
  have hderW : FPS.Eqv (Dual.derFPS Wd) (FPS.mul W (FPS.add (FPS.smulR r dU) U)) := by
    refine (Dual.derFPS_mul FPS.X (FPS.rpowBase td Fdual)).trans ?_
    have hterm2 : FPS.Eqv (FPS.mul (Dual.derFPS (FPS.X : FPS (Dual R))) (Dual.valFPS (FPS.rpowBase td Fdual)))
        FPS.zero :=
      (FPS.mul_congr derFPS_X (FPS.Eqv.refl _)).trans (FPS.zero_mul _)
    refine (FPS.add_congr (FPS.mul_congr valFPS_X hder_rpow) hterm2).trans ?_
    exact (FPS.add_zero _).trans (FPS.mul_assoc FPS.X (FPS.rpowBase r F) _).symm
  -- Step 2: Differentiate `Fdual ≈ comp (liftFPS Φ) Wd` w.r.t. ε, then multiply by `F⁻¹`.
  have hderF : FPS.Eqv (Dual.derFPS Fdual)
      (FPS.mul (FPS.mul (FPS.comp (FPS.deriv Φ) W) W) (FPS.add (FPS.smulR r dU) U)) := by
    have h1 : FPS.Eqv (Dual.derFPS Fdual) (Dual.derFPS (FPS.comp (Dual.liftFPS Φ) Wd)) :=
      fun n => congrArg Dual.der (hFdfix n)
    have h2 : FPS.Eqv (Dual.derFPS (FPS.comp (Dual.liftFPS Φ) Wd))
        (FPS.mul (FPS.comp (FPS.deriv Φ) W) (FPS.mul W (FPS.add (FPS.smulR r dU) U))) :=
      (Dual.derFPS_comp_lift Φ Wd hWd0).trans
        (FPS.mul_congr (FPS.comp_congr (FPS.Eqv.refl _) hvalW) hderW)
    exact h1.trans (h2.trans (FPS.mul_assoc _ _ _).symm)
  have hinv_eq : FPS.Eqv (FPS.invUnit (Dual.valFPS Fdual)) (FPS.invUnit F) := by
    apply FPS.eqv_of_unit_mul_eqv hF0
    have h1 : FPS.Eqv (FPS.mul F (FPS.invUnit (Dual.valFPS Fdual))) FPS.one :=
      (FPS.mul_congr hvalF.symm (FPS.Eqv.refl _)).trans (FPS.mul_invUnit _ (congrArg Dual.val hFd0))
    exact h1.trans (FPS.mul_invUnit F hF0).symm
  have hdU_eq1 : FPS.Eqv dU (FPS.mul A (FPS.add (FPS.smulR r dU) U)) := by
    refine (Dual.derFPS_log Fdual hFd0).trans ?_
    exact (FPS.mul_congr hinv_eq hderF).trans (FPS.mul_assoc _ _ _).symm
  -- Step 3: Rearrange to `(1 - r · A) · dU ≈ A · U`.
  let unitFactor := FPS.sub FPS.one (FPS.smulR r A)
  have hsmulR_mul : ∀ (f g : FPS R),
      FPS.Eqv (FPS.mul f (FPS.smulR r g)) (FPS.mul (FPS.smulR r f) g) := by
    intro f g n
    change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (CommQAlg.mul r (g (n - i)))) =
        CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.mul r (f i)) (g (n - i)))
    apply CommQAlg.finSum_congr
    intro i _
    rw [CommQAlg.mul_comm (f i), CommQAlg.mul_assoc, CommQAlg.mul_assoc, CommQAlg.mul_comm (g (n - i))]
  have hunit_mul : ∀ g : FPS R,
      FPS.Eqv (FPS.mul unitFactor g) (FPS.sub g (FPS.mul (FPS.smulR r A) g)) := by
    intro g
    refine (FPS.right_distrib FPS.one (FPS.neg (FPS.smulR r A)) g).trans ?_
    refine FPS.add_congr (FPS.one_mul g) ?_
    intro n
    change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.neg (FPS.smulR r A i)) (g (n - i))) =
        CommQAlg.neg (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (FPS.smulR r A i) (g (n - i))))
    rw [CommQAlg.neg_eq_smulQ, ← CommQAlg.finSum_smulQ]
    apply CommQAlg.finSum_congr
    intro i _
    rw [CommQAlg.neg_mul, CommQAlg.neg_eq_smulQ]
  have hLHS_dU' : FPS.Eqv (FPS.mul unitFactor dU) (FPS.mul A U) := by
    refine (hunit_mul dU).trans ?_
    have hexp : FPS.Eqv dU (FPS.add (FPS.mul (FPS.smulR r A) dU) (FPS.mul A U)) :=
      hdU_eq1.trans ((FPS.left_distrib A _ U).trans (FPS.add_congr (hsmulR_mul A dU) (FPS.Eqv.refl _)))
    intro n
    change CommQAlg.add (dU n) (CommQAlg.neg (FPS.mul (FPS.smulR r A) dU n)) = FPS.mul A U n
    rw [hexp n]
    change CommQAlg.add (CommQAlg.add (FPS.mul (FPS.smulR r A) dU n) (FPS.mul A U n))
        (CommQAlg.neg (FPS.mul (FPS.smulR r A) dU n)) = FPS.mul A U n
    rw [CommQAlg.add_comm (FPS.mul (FPS.smulR r A) dU n), CommQAlg.add_assoc,
        CommQAlg.add_neg, CommQAlg.add_zero]
  -- Step 4: Compute `euler U = X * deriv U` via `F ≈ comp Φ W` and `deriv_comp`.
  have heuler_W : FPS.Eqv (FPS.euler W) (FPS.mul W (FPS.add FPS.one (FPS.smulR r (FPS.euler U)))) := by
    have hE1 : FPS.Eqv (FPS.euler W) (FPS.mul FPS.X (FPS.deriv W)) := FPS.euler_eq_mul_X_deriv W
    have hdX : FPS.Eqv (FPS.deriv (FPS.X : FPS R)) FPS.one := by
      intro n
      cases n with
      | zero =>
        change CommQAlg.smulQ (RatQ.ofNat 1) CommQAlg.one = CommQAlg.one
        exact CommQAlg.one_smulQ CommQAlg.one
      | succ m =>
        change CommQAlg.smulQ (RatQ.ofNat (m + 2)) CommQAlg.zero = CommQAlg.zero
        exact CommQAlg.smulQ_zero _
    have hsmulR_deriv : FPS.Eqv (FPS.deriv (FPS.smulR r U)) (FPS.smulR r (FPS.deriv U)) := by
      intro n
      change CommQAlg.smulQ (RatQ.ofNat (n + 1)) (CommQAlg.mul r (U (n + 1))) =
          CommQAlg.mul r (CommQAlg.smulQ (RatQ.ofNat (n + 1)) (U (n + 1)))
      exact (CommQAlg.smulQ_mul_right _ _ _).symm
    have hd_rpow : FPS.Eqv (FPS.deriv (FPS.rpowBase r F))
        (FPS.mul (FPS.rpowBase r F) (FPS.smulR r (FPS.deriv U))) :=
      (FPS.deriv_expFPS _).trans
        ((FPS.mul_congr hsmulR_deriv (FPS.Eqv.refl _)).trans (FPS.mul_comm _ _))
    have hdW : FPS.Eqv (FPS.deriv W)
        (FPS.add (FPS.rpowBase r F) (FPS.mul W (FPS.smulR r (FPS.deriv U)))) := by
      refine (FPS.deriv_mul FPS.X (FPS.rpowBase r F)).trans ?_
      refine FPS.add_congr ((FPS.mul_congr hdX (FPS.Eqv.refl _)).trans (FPS.one_mul _)) ?_
      exact (FPS.mul_congr (FPS.Eqv.refl FPS.X) hd_rpow).trans (FPS.mul_assoc FPS.X (FPS.rpowBase r F) _).symm
    refine hE1.trans ((FPS.mul_congr (FPS.Eqv.refl FPS.X) hdW).trans ?_)
    refine (FPS.left_distrib FPS.X (FPS.rpowBase r F) _).trans ?_
    have hterm2 : FPS.Eqv (FPS.mul FPS.X (FPS.mul W (FPS.smulR r (FPS.deriv U))))
        (FPS.mul W (FPS.smulR r (FPS.euler U))) := by
      have hX_smul : FPS.Eqv (FPS.mul FPS.X (FPS.smulR r (FPS.deriv U))) (FPS.smulR r (FPS.euler U)) := by
        refine (hsmulR_mul FPS.X (FPS.deriv U)).trans ?_
        have hXr : FPS.Eqv (FPS.smulR r (FPS.X : FPS R)) (FPS.mul (FPS.const r) FPS.X) := by
          intro n
          change CommQAlg.mul r (FPS.X n) =
              CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (FPS.const r i) (FPS.X (n - i)))
          rw [CommQAlg.finSum_single (m := 0) (Nat.succ_pos n)]
          · rw [Nat.sub_zero]; rfl
          · intro j _ hne
            cases j with
            | zero => exact False.elim (hne rfl)
            | succ _ => exact CommQAlg.zero_mul _
        intro n
        have h2 : FPS.mul (FPS.smulR r FPS.X) (FPS.deriv U) n =
            CommQAlg.mul r (FPS.mul FPS.X (FPS.deriv U) n) := by
          change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.mul r (FPS.X i)) (FPS.deriv U (n - i))) =
              CommQAlg.mul r (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (FPS.X i) (FPS.deriv U (n - i))))
          rw [CommQAlg.mul_finSum]
          apply CommQAlg.finSum_congr
          intro i _
          exact CommQAlg.mul_assoc r _ _
        rw [h2]
        exact congrArg (CommQAlg.mul r) (FPS.euler_eq_mul_X_deriv U n).symm
      have hre : FPS.Eqv (FPS.mul FPS.X (FPS.mul W (FPS.smulR r (FPS.deriv U))))
          (FPS.mul W (FPS.mul FPS.X (FPS.smulR r (FPS.deriv U)))) :=
        (FPS.mul_assoc FPS.X W _).symm.trans
          ((FPS.mul_congr (FPS.mul_comm FPS.X W) (FPS.Eqv.refl _)).trans (FPS.mul_assoc W FPS.X _))
      exact hre.trans (FPS.mul_congr (FPS.Eqv.refl W) hX_smul)
    have hW1 : FPS.Eqv W (FPS.mul W FPS.one) := (FPS.mul_one W).symm
    exact (FPS.add_congr hW1 hterm2).trans (FPS.left_distrib W FPS.one _).symm
  have heuler_U_eq1 : FPS.Eqv (FPS.euler U) (FPS.mul A (FPS.add FPS.one (FPS.smulR r (FPS.euler U)))) := by
    have hEU : FPS.Eqv (FPS.euler U) (FPS.mul (FPS.invUnit F) (FPS.euler F)) := by
      refine (FPS.euler_eq_mul_X_deriv U).trans ?_
      refine (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.deriv_logFPS F)).trans ?_
      have hswap : FPS.Eqv (FPS.mul FPS.X (FPS.mul (FPS.deriv F) (FPS.invUnit F)))
          (FPS.mul (FPS.invUnit F) (FPS.mul FPS.X (FPS.deriv F))) :=
        (FPS.mul_assoc FPS.X (FPS.deriv F) (FPS.invUnit F)).symm.trans (FPS.mul_comm _ _)
      exact hswap.trans (FPS.mul_congr (FPS.Eqv.refl _) (FPS.euler_eq_mul_X_deriv F).symm)
    have hEF : FPS.Eqv (FPS.euler F)
        (FPS.mul (FPS.comp (FPS.deriv Φ) W) (FPS.euler W)) := by
      refine (FPS.euler_eq_mul_X_deriv F).trans ?_
      have hdF : FPS.Eqv (FPS.deriv F) (FPS.mul (FPS.comp (FPS.deriv Φ) W) (FPS.deriv W)) :=
        (FPS.deriv_congr hFfix).trans (FPS.deriv_comp Φ W hW0)
      refine (FPS.mul_congr (FPS.Eqv.refl FPS.X) hdF).trans ?_
      have hcomm : FPS.Eqv (FPS.mul FPS.X (FPS.mul (FPS.comp (FPS.deriv Φ) W) (FPS.deriv W)))
          (FPS.mul (FPS.comp (FPS.deriv Φ) W) (FPS.mul FPS.X (FPS.deriv W))) :=
        (FPS.mul_assoc FPS.X _ _).symm.trans
          ((FPS.mul_congr (FPS.mul_comm FPS.X _) (FPS.Eqv.refl _)).trans (FPS.mul_assoc _ FPS.X _))
      exact hcomm.trans (FPS.mul_congr (FPS.Eqv.refl _) (FPS.euler_eq_mul_X_deriv W).symm)
    refine hEU.trans ((FPS.mul_congr (FPS.Eqv.refl (FPS.invUnit F)) hEF).trans ?_)
    refine (FPS.mul_congr (FPS.Eqv.refl (FPS.invUnit F))
        (FPS.mul_congr (FPS.Eqv.refl _) heuler_W)).trans ?_
    exact (FPS.mul_congr (FPS.Eqv.refl _) (FPS.mul_assoc _ W _).symm).trans (FPS.mul_assoc _ _ _).symm
  -- Step 5: Rearrange to `(1 - r · A) · euler U ≈ A`, multiply by `U`, cancel unit `1 - r · A`!
  have hLHS_EU : FPS.Eqv (FPS.mul unitFactor (FPS.euler U)) A := by
    refine (hunit_mul (FPS.euler U)).trans ?_
    have hexp : FPS.Eqv (FPS.euler U) (FPS.add A (FPS.mul (FPS.smulR r A) (FPS.euler U))) :=
      heuler_U_eq1.trans ((FPS.left_distrib A FPS.one _).trans
        (FPS.add_congr (FPS.mul_one A) (hsmulR_mul A (FPS.euler U))))
    intro n
    change CommQAlg.add (FPS.euler U n) (CommQAlg.neg (FPS.mul (FPS.smulR r A) (FPS.euler U) n)) = A n
    rw [hexp n]
    change CommQAlg.add (CommQAlg.add (A n) (FPS.mul (FPS.smulR r A) (FPS.euler U) n))
        (CommQAlg.neg (FPS.mul (FPS.smulR r A) (FPS.euler U) n)) = A n
    rw [CommQAlg.add_assoc, CommQAlg.add_neg, CommQAlg.add_zero]
  have hunit0 : unitFactor 0 = CommQAlg.one := by
    have hA0 : A 0 = CommQAlg.zero := by
      dsimp only [A]
      rw [FPS.mul_zero_at, FPS.mul_zero_at, hW0, CommQAlg.mul_zero, CommQAlg.mul_zero]
    change CommQAlg.add CommQAlg.one (CommQAlg.neg (CommQAlg.mul r (A 0))) = CommQAlg.one
    rw [hA0, CommQAlg.mul_zero, CommQAlg.neg_eq_smulQ, CommQAlg.smulQ_zero, CommQAlg.add_zero]
  apply FPS.eqv_of_unit_mul_eqv hunit0
  have hRHS_mul : FPS.Eqv (FPS.mul unitFactor (FPS.mul U (FPS.euler U))) (FPS.mul A U) := by
    have h1 : FPS.Eqv (FPS.mul unitFactor (FPS.mul U (FPS.euler U)))
        (FPS.mul (FPS.mul unitFactor (FPS.euler U)) U) :=
      (FPS.mul_congr (FPS.Eqv.refl unitFactor) (FPS.mul_comm U (FPS.euler U))).trans
        (FPS.mul_assoc unitFactor (FPS.euler U) U).symm
    exact h1.trans (FPS.mul_congr hLHS_EU (FPS.Eqv.refl U))
  exact hLHS_dU'.trans hRHS_mul.symm

/-! ### 4. Compositional Inverse & Voiculescu S-Transform Shift (Theorem 1a-iii) -/

/-- For `g 0 = 0`, `pow g j (k + 1)` depends only on `g 0, ..., g k` whenever `j ≥ 2`. -/
theorem pow_ge_two_eqUpTo {k : Nat} {g₁ g₂ : FPS R}
    (hg1 : g₁ 0 = CommQAlg.zero) (hg2 : g₂ 0 = CommQAlg.zero)
    (h : EqUpTo k g₁ g₂) :
    ∀ j : Nat, 2 ≤ j → FPS.pow g₁ j (k + 1) = FPS.pow g₂ j (k + 1) := by
  have hmul_zero : ∀ {a b : FPS R} {a' b' : FPS R},
      a 0 = CommQAlg.zero → a' 0 = CommQAlg.zero →
      b 0 = CommQAlg.zero → b' 0 = CommQAlg.zero →
      EqUpTo k a a' → EqUpTo k b b' →
      FPS.mul a b (k + 1) = FPS.mul a' b' (k + 1) := by
    intro a b a' b' ha ha' hb hb' haeq hbeq
    change CommQAlg.finSum (k + 2) (fun i => CommQAlg.mul (a i) (b ((k + 1) - i))) =
        CommQAlg.finSum (k + 2) (fun i => CommQAlg.mul (a' i) (b' ((k + 1) - i)))
    apply CommQAlg.finSum_congr
    intro i hi
    cases i with
    | zero => rw [ha, ha', CommQAlg.zero_mul, CommQAlg.zero_mul]
    | succ m =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt =>
        have hm_le : m + 1 ≤ k := Nat.le_of_lt_succ hlt
        have hsub_le : (k + 1) - (m + 1) ≤ k := by
          rw [Nat.succ_sub_succ]; exact Nat.sub_le k m
        rw [haeq (m + 1) hm_le, hbeq ((k + 1) - (m + 1)) hsub_le]
      | inr heq =>
        rw [heq, Nat.sub_self, hb, hb', CommQAlg.mul_zero, CommQAlg.mul_zero]
  intro j hj
  cases j with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hj)
  | succ j1 =>
    cases j1 with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hj))
    | succ m =>
      -- `j = m + 2`: `pow g (m + 2) = mul g (pow g (m + 1))`.
      have hp1 : FPS.pow g₁ (m + 1) 0 = CommQAlg.zero :=
        FPS.pow_vanishes_of_zero hg1 (m + 1) 0 (Nat.succ_pos m)
      have hp2 : FPS.pow g₂ (m + 1) 0 = CommQAlg.zero :=
        FPS.pow_vanishes_of_zero hg2 (m + 1) 0 (Nat.succ_pos m)
      exact hmul_zero hg1 hg2 hp1 hp2 h (eqUpTo_pow h (m + 1))

/-- Left-cancellation for composition: if `f 0 = 0`, `f 1 = 1`, `g₁ 0 = g₂ 0 = 0`,
    and `comp f g₁ ≈ comp f g₂`, then `g₁ ≈ g₂`. -/
theorem comp_left_cancel {f g₁ g₂ : FPS R}
    (hf0 : f 0 = CommQAlg.zero) (hf1 : f 1 = CommQAlg.one)
    (hg1 : g₁ 0 = CommQAlg.zero) (hg2 : g₂ 0 = CommQAlg.zero)
    (heq : FPS.Eqv (FPS.comp f g₁) (FPS.comp f g₂)) :
    FPS.Eqv g₁ g₂ := by
  suffices hstrong : ∀ k : Nat, EqUpTo k g₁ g₂ from fun n => hstrong n n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0; rw [hg1, hg2]
  | succ k ih =>
    intro n hn
    cases Nat.lt_or_eq_of_le hn with
    | inl hlt => exact ih n (Nat.le_of_lt_succ hlt)
    | inr hnk =>
      subst hnk
      have hc := heq (k + 1)
      -- Split `comp f g (k + 1)` into `j = 0`, `j = 1`, and `j ≥ 2`!
      have hdecomp : ∀ g : FPS R, g 0 = CommQAlg.zero →
          FPS.comp f g (k + 1) =
            CommQAlg.add (g (k + 1))
              (CommQAlg.finSum k (fun m => CommQAlg.mul (f (m + 2)) (FPS.pow g (m + 2) (k + 1)))) := by
        intro g hg0
        change CommQAlg.finSum (k + 2) (fun j => CommQAlg.mul (f j) (FPS.pow g j (k + 1))) = _
        have h2k : 2 + k = k + 2 := Nat.add_comm 2 k
        rw [← h2k, CommQAlg.finSum_split 2 k]
        have h01 : CommQAlg.finSum 2 (fun j => CommQAlg.mul (f j) (FPS.pow g j (k + 1))) = g (k + 1) := by
          rw [CommQAlg.finSum_succ 1, CommQAlg.finSum_succ 0, CommQAlg.finSum_zero, CommQAlg.zero_add]
          rw [hf0, CommQAlg.zero_mul, CommQAlg.zero_add, hf1, CommQAlg.one_mul]
          exact FPS.pow_one g (k + 1)
        rw [h01]
        apply congrArg (CommQAlg.add (g (k + 1)))
        apply CommQAlg.finSum_congr
        intro m _
        rw [Nat.add_comm 2 m]
      rw [hdecomp g₁ hg1, hdecomp g₂ hg2] at hc
      have htail :
          CommQAlg.finSum k (fun m => CommQAlg.mul (f (m + 2)) (FPS.pow g₁ (m + 2) (k + 1))) =
          CommQAlg.finSum k (fun m => CommQAlg.mul (f (m + 2)) (FPS.pow g₂ (m + 2) (k + 1))) := by
        apply CommQAlg.finSum_congr
        intro m _
        exact congrArg (CommQAlg.mul (f (m + 2)))
          (pow_ge_two_eqUpTo hg1 hg2 ih (m + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
      rw [htail, CommQAlg.add_comm (g₁ (k + 1)), CommQAlg.add_comm (g₂ (k + 1))] at hc
      exact CommQAlg.add_left_cancel hc

/-- If `f 0 = 0, f 1 = 1, g 0 = 0` and `comp f g ≈ X`, then `comp g f ≈ X`. -/
theorem comp_right_inv_of_left_inv {f g : FPS R}
    (hf0 : f 0 = CommQAlg.zero) (hf1 : f 1 = CommQAlg.one) (hg0 : g 0 = CommQAlg.zero)
    (hl : FPS.Eqv (FPS.comp f g) FPS.X) :
    FPS.Eqv (FPS.comp g f) FPS.X := by
  have hgf0 : FPS.comp g f 0 = CommQAlg.zero := by rw [FPS.comp_zero_at]; exact hg0
  apply comp_left_cancel hf0 hf1 hgf0 rfl
  exact (FPS.comp_assoc f g f hg0 hf0).symm.trans
    ((FPS.comp_congr hl (FPS.Eqv.refl f)).trans ((FPS.comp_X_left f hf0).trans (FPS.comp_X_right f).symm))

/-- Structural prefix for the compositional inverse of `f` (`f 0 = 0, f 1 = 1`). -/
def compInvPrefix (f : FPS R) : Nat → FPS R
  | 0 => FPS.zero
  | 1 => FPS.X
  | k + 2 =>
    let prev := compInvPrefix f (k + 1)
    let nextVal := CommQAlg.neg (FPS.comp f prev (k + 2))
    fun n => if n = k + 2 then nextVal else prev n

/-- Compositional inverse `f^{⟨-1⟩}` for `f 0 = 0, f 1 = 1`. -/
def compInv (f : FPS R) (n : Nat) : R :=
  compInvPrefix f n n

theorem compInvPrefix_stable (f : FPS R) :
    ∀ k n : Nat, n ≤ k → compInvPrefix f k n = compInvPrefix f n n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro n hn
      cases n with
      | zero => rfl
      | succ m =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hn)
        subst hm0; rfl
    | succ m =>
      intro n hn
      cases Nat.lt_or_eq_of_le hn with
      | inl hlt =>
        have hne : n ≠ m + 2 := Nat.ne_of_lt hlt
        change (if n = m + 2 then _ else compInvPrefix f (m + 1) n) = _
        split
        · rename_i heq; exact False.elim (hne heq)
        · exact ih n (Nat.le_of_lt_succ hlt)
      | inr heq =>
        subst heq; rfl

theorem compInvPrefix_above_zero (f : FPS R) :
    ∀ k n : Nat, k < n → compInvPrefix f k n = CommQAlg.zero := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro n hn
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero 1 hn)
      | succ m =>
        cases m with
        | zero => exact False.elim (Nat.lt_irrefl 1 hn)
        | succ _ => rfl
    | succ m =>
      intro n hn
      have hne : n ≠ m + 2 := Nat.ne_of_gt hn
      change (if n = m + 2 then _ else compInvPrefix f (m + 1) n) = CommQAlg.zero
      split
      · rename_i heq; exact False.elim (hne heq)
      · exact ih n (Nat.lt_trans (Nat.lt_succ_self (m + 1)) hn)

theorem compInv_zero_at (f : FPS R) : compInv f 0 = CommQAlg.zero := rfl

theorem compInv_one_at (f : FPS R) : compInv f 1 = CommQAlg.one := rfl

/-- `comp f (compInv f) ≈ X` whenever `f 0 = 0` and `f 1 = 1`. -/
theorem comp_compInv (f : FPS R) (hf0 : f 0 = CommQAlg.zero) (hf1 : f 1 = CommQAlg.one) :
    FPS.Eqv (FPS.comp f (compInv f)) FPS.X := by
  intro n
  cases n with
  | zero =>
    rw [FPS.comp_zero_at, hf0]; rfl
  | succ m =>
    cases m with
    | zero =>
      change CommQAlg.finSum 2 (fun j => CommQAlg.mul (f j) (FPS.pow (compInv f) j 1)) = CommQAlg.one
      rw [CommQAlg.finSum_succ 1, CommQAlg.finSum_succ 0, CommQAlg.finSum_zero, CommQAlg.zero_add]
      rw [hf0, CommQAlg.zero_mul, CommQAlg.zero_add, hf1, CommQAlg.one_mul]
      rw [FPS.pow_one (compInv f) 1, compInv_one_at]
    | succ k =>
      let prev := compInvPrefix f (k + 1)
      have hprev0 : prev 0 = CommQAlg.zero := by
        dsimp only [prev]
        rw [compInvPrefix_stable f (k + 1) 0 (Nat.zero_le _)]; rfl
      have hprev_above : prev (k + 2) = CommQAlg.zero :=
        compInvPrefix_above_zero f (k + 1) (k + 2) (Nat.lt_succ_self (k + 1))
      have hup : EqUpTo (k + 1) prev (compInv f) :=
        fun i hi => compInvPrefix_stable f (k + 1) i hi
      have hdecomp : ∀ g : FPS R, g 0 = CommQAlg.zero →
          FPS.comp f g (k + 2) =
            CommQAlg.add (g (k + 2))
              (CommQAlg.finSum (k + 1) (fun j => CommQAlg.mul (f (j + 2)) (FPS.pow g (j + 2) (k + 2)))) := by
        intro g hg0
        change CommQAlg.finSum (k + 3) (fun j => CommQAlg.mul (f j) (FPS.pow g j (k + 2))) = _
        have h2k : 2 + (k + 1) = k + 3 := Nat.add_comm 2 (k + 1)
        rw [← h2k, CommQAlg.finSum_split 2 (k + 1)]
        have h01 : CommQAlg.finSum 2 (fun j => CommQAlg.mul (f j) (FPS.pow g j (k + 2))) = g (k + 2) := by
          rw [CommQAlg.finSum_succ 1, CommQAlg.finSum_succ 0, CommQAlg.finSum_zero, CommQAlg.zero_add]
          rw [hf0, CommQAlg.zero_mul, CommQAlg.zero_add, hf1, CommQAlg.one_mul]
          exact FPS.pow_one g (k + 2)
        rw [h01]
        apply congrArg (CommQAlg.add (g (k + 2)))
        apply CommQAlg.finSum_congr
        intro j _
        rw [Nat.add_comm 2 j]
      have hval : compInv f (k + 2) = CommQAlg.neg (FPS.comp f prev (k + 2)) := by
        change (if k + 2 = k + 2 then CommQAlg.neg (FPS.comp f prev (k + 2)) else prev (k + 2)) = _
        split
        · rfl
        · rename_i hne; exact False.elim (hne rfl)
      have htail :
          CommQAlg.finSum (k + 1) (fun j => CommQAlg.mul (f (j + 2)) (FPS.pow (compInv f) (j + 2) (k + 2))) =
          CommQAlg.finSum (k + 1) (fun j => CommQAlg.mul (f (j + 2)) (FPS.pow prev (j + 2) (k + 2))) := by
        apply CommQAlg.finSum_congr
        intro j _
        exact congrArg (CommQAlg.mul (f (j + 2)))
          (pow_ge_two_eqUpTo (compInv_zero_at f) hprev0 (eqUpTo_symm hup) (j + 2)
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))))
      change FPS.comp f (compInv f) (k + 2) = CommQAlg.zero
      rw [hdecomp (compInv f) (compInv_zero_at f), hval, htail]
      rw [hdecomp prev hprev0, hprev_above, CommQAlg.zero_add]
      exact CommQAlg.neg_add _

/-- **Theorem 1(a-iii) — Voiculescu S-Transform Shift Law:**
    If `Φ 0 = 1` and `Φ 1 = 1`, let `M_r = ℒ_r(Φ) - 1` and `χ_r = compInv M_r`.
    Then `χ_r(z) ≈ (1 + z)^{-r} · χ_0(z)` (equivalently `χ_r(z) · (1 + z)^r ≈ χ_0(z)`). -/
theorem voiculescu_S_transform_shift (r : RatQ) (Φ : FPS R)
    (hΦ0 : Φ 0 = CommQAlg.one) (hΦ1 : Φ 1 = CommQAlg.one) :
    let χ_r := compInv (FPS.sub (lagrangeFlow r Φ) FPS.one)
    let χ_0 := compInv (FPS.sub Φ FPS.one)
    FPS.Eqv χ_r (FPS.mul (FPS.rpowFPS (-r) (FPS.add FPS.one FPS.X)) χ_0) := by
  intro χ_r χ_0
  let F := lagrangeFlow r Φ
  let M0 := FPS.sub Φ FPS.one
  let Mr := FPS.sub F FPS.one
  have hF0 : F 0 = CommQAlg.one := lagrangeFlow_zero_at r Φ
  have hFfix : FPS.Eqv F (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowFPS r F))) :=
    lagrangeFlow_fixed r Φ hΦ0
  have hM0_0 : M0 0 = CommQAlg.zero := by
    change CommQAlg.add (Φ 0) (CommQAlg.neg CommQAlg.one) = CommQAlg.zero
    rw [hΦ0, CommQAlg.add_neg]
  have hM0_1 : M0 1 = CommQAlg.one := by
    change CommQAlg.add (Φ 1) (CommQAlg.neg CommQAlg.zero) = CommQAlg.one
    rw [hΦ1, CommQAlg.neg_eq_smulQ, CommQAlg.smulQ_zero, CommQAlg.add_zero]
  have hMr_0 : Mr 0 = CommQAlg.zero := by
    change CommQAlg.add (F 0) (CommQAlg.neg CommQAlg.one) = CommQAlg.zero
    rw [hF0, CommQAlg.add_neg]
  have hF1 : F 1 = CommQAlg.one := by
    have h1 := hFfix 1
    have hW0 : (FPS.mul FPS.X (FPS.rpowFPS r F)) 0 = CommQAlg.zero := mul_X_zero _
    have hW1 : (FPS.mul FPS.X (FPS.rpowFPS r F)) 1 = CommQAlg.one := by
      rw [mul_X_succ, FPS.rpowFPS_zero_at]
    have hcomp1 : FPS.comp Φ (FPS.mul FPS.X (FPS.rpowFPS r F)) 1 = Φ 1 := by
      change CommQAlg.finSum 2 (fun j => CommQAlg.mul (Φ j) (FPS.pow (FPS.mul FPS.X (FPS.rpowFPS r F)) j 1)) = Φ 1
      rw [CommQAlg.finSum_succ 1, CommQAlg.finSum_succ 0, CommQAlg.finSum_zero, CommQAlg.zero_add]
      have hp0 : FPS.pow (FPS.mul FPS.X (FPS.rpowFPS r F)) 0 1 = CommQAlg.zero := rfl
      rw [hp0, CommQAlg.mul_zero, CommQAlg.zero_add, FPS.pow_one _ 1, hW1, CommQAlg.mul_one]
    exact h1.trans (hcomp1.trans hΦ1)
  have hMr_1 : Mr 1 = CommQAlg.one := by
    change CommQAlg.add (F 1) (CommQAlg.neg CommQAlg.zero) = CommQAlg.one
    rw [hF1, CommQAlg.neg_eq_smulQ, CommQAlg.smulQ_zero, CommQAlg.add_zero]
  have hχr_inv : FPS.Eqv (FPS.comp Mr χ_r) FPS.X := comp_compInv Mr hMr_0 hMr_1
  have hχ0_inv : FPS.Eqv (FPS.comp M0 χ_0) FPS.X := comp_compInv M0 hM0_0 hM0_1
  have hχr_0 : χ_r 0 = CommQAlg.zero := compInv_zero_at Mr
  have hχ0_0 : χ_0 0 = CommQAlg.zero := compInv_zero_at M0
  -- First show `comp F χ_r ≈ 1 + X`:
  have hF_comp_χr : FPS.Eqv (FPS.comp F χ_r) (FPS.add FPS.one FPS.X) := by
    have hsub : FPS.Eqv (FPS.comp Mr χ_r) (FPS.sub (FPS.comp F χ_r) FPS.one) :=
      (FPS.comp_add F (FPS.neg FPS.one) χ_r).trans
        (FPS.add_congr (FPS.Eqv.refl _)
          ((FPS.comp_congr (by intro n; exact CommQAlg.neg_eq_smulQ (FPS.one n)) (FPS.Eqv.refl χ_r)).trans
            ((FPS.comp_smulQ (-1) FPS.one χ_r).trans
              ((FPS.smulQ_congr (-1) (FPS.comp_one χ_r)).trans
                (by intro n; exact (CommQAlg.neg_eq_smulQ (FPS.one n)).symm)))))
    intro n
    have hn := (hsub.symm.trans hχr_inv) n
    change CommQAlg.add (FPS.comp F χ_r n) (CommQAlg.neg (FPS.one n)) = FPS.X n at hn
    calc
      FPS.comp F χ_r n
          = CommQAlg.add (FPS.comp F χ_r n) CommQAlg.zero := (CommQAlg.add_zero _).symm
      _ = CommQAlg.add (FPS.comp F χ_r n) (CommQAlg.add (CommQAlg.neg (FPS.one n)) (FPS.one n)) := by
            rw [CommQAlg.neg_add]
      _ = CommQAlg.add (CommQAlg.add (FPS.comp F χ_r n) (CommQAlg.neg (FPS.one n))) (FPS.one n) :=
            (CommQAlg.add_assoc _ _ _).symm
      _ = CommQAlg.add (FPS.X n) (FPS.one n) := by rw [hn]
      _ = CommQAlg.add (FPS.one n) (FPS.X n) := CommQAlg.add_comm _ _
  -- Next show `comp M0 (χ_r · (1 + X)^r) ≈ X`:
  let Y := FPS.mul χ_r (FPS.rpowFPS r (FPS.add FPS.one FPS.X))
  have hY0 : Y 0 = CommQAlg.zero := by
    dsimp only [Y]; rw [FPS.mul_zero_at, hχr_0, CommQAlg.zero_mul]
  have hcomp_W_χr : FPS.Eqv (FPS.comp (FPS.mul FPS.X (FPS.rpowFPS r F)) χ_r) Y := by
    refine (FPS.comp_mul FPS.X (FPS.rpowFPS r F) χ_r hχr_0).trans ?_
    refine FPS.mul_congr (FPS.comp_X_left χ_r hχr_0) ?_
    exact (FPS.rpowFPS_comp r F χ_r hF0 hχr_0).symm.trans
      (FPS.rpowFPS_congr r hF_comp_χr (by rw [FPS.comp_zero_at]; exact hF0))
  have hΦ_comp_Y : FPS.Eqv (FPS.comp Φ Y) (FPS.add FPS.one FPS.X) := by
    have h1 : FPS.Eqv (FPS.comp F χ_r) (FPS.comp (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowFPS r F))) χ_r) :=
      FPS.comp_congr hFfix (FPS.Eqv.refl χ_r)
    have h2 : FPS.Eqv (FPS.comp (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowFPS r F))) χ_r)
        (FPS.comp Φ Y) :=
      (FPS.comp_assoc Φ _ χ_r (mul_X_zero _) hχr_0).trans
        (FPS.comp_congr (FPS.Eqv.refl Φ) hcomp_W_χr)
    exact (h1.trans h2).symm.trans hF_comp_χr
  have hM0_Y : FPS.Eqv (FPS.comp M0 Y) FPS.X := by
    have hsub : FPS.Eqv (FPS.comp M0 Y) (FPS.sub (FPS.comp Φ Y) FPS.one) :=
      (FPS.comp_add Φ (FPS.neg FPS.one) Y).trans
        (FPS.add_congr (FPS.Eqv.refl _)
          ((FPS.comp_congr (by intro n; exact CommQAlg.neg_eq_smulQ (FPS.one n)) (FPS.Eqv.refl Y)).trans
            ((FPS.comp_smulQ (-1) FPS.one Y).trans
              ((FPS.smulQ_congr (-1) (FPS.comp_one Y)).trans
                (by intro n; exact (CommQAlg.neg_eq_smulQ (FPS.one n)).symm)))))
    refine hsub.trans ((FPS.sub_congr hΦ_comp_Y (FPS.Eqv.refl FPS.one)).trans ?_)
    intro n
    change CommQAlg.add (CommQAlg.add (FPS.one n) (FPS.X n)) (CommQAlg.neg (FPS.one n)) = FPS.X n
    rw [CommQAlg.add_comm (FPS.one n), CommQAlg.add_assoc, CommQAlg.add_neg, CommQAlg.add_zero]
  -- By left-cancellation on `M0`, `Y ≈ χ_0`:
  have hY_eq_χ0 : FPS.Eqv Y χ_0 :=
    comp_left_cancel hM0_0 hM0_1 hY0 hχ0_0 (hM0_Y.trans hχ0_inv.symm)
  -- Multiply both sides by `(1 + X)^{-r}`:
  have hcancel : FPS.Eqv (FPS.mul (FPS.rpowFPS (-r) (FPS.add (FPS.one : FPS R) FPS.X))
      (FPS.rpowFPS r (FPS.add (FPS.one : FPS R) FPS.X))) (FPS.one : FPS R) := by
    have h := FPS.rpowFPS_add (-r) r (FPS.add (FPS.one : FPS R) FPS.X)
    rw [RatQ.add_comm (-r) r, RatQ.add_neg_cancel] at h
    exact h.symm.trans (FPS.rpowFPS_zero _)
  have h1 : FPS.Eqv (FPS.mul FPS.one χ_r)
      (FPS.mul (FPS.rpowFPS (-r) (FPS.add FPS.one FPS.X)) Y) :=
    ((FPS.mul_congr hcancel.symm (FPS.Eqv.refl χ_r)).trans (FPS.mul_assoc _ _ _)).trans
      (FPS.mul_congr (FPS.Eqv.refl _) (FPS.mul_comm _ χ_r))
  exact (FPS.one_mul χ_r).symm.trans (h1.trans (FPS.mul_congr (FPS.Eqv.refl _) hY_eq_χ0))

/-! ### 5. Zero-Laurent Lagrange–Bürmann Inversion Theorem -/

/-- Power of `invUnit` cancels `pow`: `pow U m * pow (invUnit U) m ≈ 1`. -/
theorem pow_mul_pow_invUnit (U : FPS R) (hU0 : U 0 = CommQAlg.one) (m : Nat) :
    FPS.Eqv (FPS.mul (FPS.pow U m) (FPS.pow (FPS.invUnit U) m)) FPS.one := by
  induction m with
  | zero => exact FPS.one_mul FPS.one
  | succ m ih =>
    change FPS.Eqv (FPS.mul (FPS.mul U (FPS.pow U m)) (FPS.mul (FPS.invUnit U) (FPS.pow (FPS.invUnit U) m))) FPS.one
    have hrearr :
        FPS.Eqv (FPS.mul (FPS.mul U (FPS.pow U m)) (FPS.mul (FPS.invUnit U) (FPS.pow (FPS.invUnit U) m)))
          (FPS.mul (FPS.mul U (FPS.invUnit U)) (FPS.mul (FPS.pow U m) (FPS.pow (FPS.invUnit U) m))) := by
      have h1 := FPS.mul_assoc U (FPS.pow U m) (FPS.mul (FPS.invUnit U) (FPS.pow (FPS.invUnit U) m))
      have h2 := (FPS.mul_assoc (FPS.pow U m) (FPS.invUnit U) (FPS.pow (FPS.invUnit U) m)).symm
      have h3 := FPS.mul_congr (FPS.mul_comm (FPS.pow U m) (FPS.invUnit U))
          (FPS.Eqv.refl (FPS.pow (FPS.invUnit U) m))
      have h4 := FPS.mul_assoc (FPS.invUnit U) (FPS.pow U m) (FPS.pow (FPS.invUnit U) m)
      have h5 := (FPS.mul_assoc U (FPS.invUnit U) (FPS.mul (FPS.pow U m) (FPS.pow (FPS.invUnit U) m))).symm
      exact h1.trans ((FPS.mul_congr (FPS.Eqv.refl U) (h2.trans (h3.trans h4))).trans h5)
    exact hrearr.trans ((FPS.mul_congr (FPS.mul_invUnit U hU0) ih).trans (FPS.one_mul FPS.one))

/-- Derivative of `pow (invUnit U) d`:
    `d · (deriv U * invUnit U) * pow (invUnit U) d + deriv (pow (invUnit U) d) ≈ 0`. -/
theorem deriv_pow_invUnit (U : FPS R) (hU0 : U 0 = CommQAlg.one) (d : Nat) :
    FPS.Eqv
      (FPS.add
        (FPS.smulQ (RatQ.ofNat d) (FPS.mul (FPS.mul (FPS.deriv U) (FPS.invUnit U)) (FPS.pow (FPS.invUnit U) d)))
        (FPS.deriv (FPS.pow (FPS.invUnit U) d)))
      FPS.zero := by
  cases d with
  | zero =>
    intro n
    change CommQAlg.add (CommQAlg.smulQ 0 _) (FPS.deriv FPS.one n) = CommQAlg.zero
    rw [CommQAlg.zero_smulQ, CommQAlg.zero_add]
    exact FPS.deriv_const CommQAlg.one n
  | succ m =>
    let V := FPS.pow (FPS.invUnit U) (m + 1)
    have hprod : FPS.Eqv (FPS.mul (FPS.pow U (m + 1)) V) FPS.one := pow_mul_pow_invUnit U hU0 (m + 1)
    have hdiff : FPS.Eqv
        (FPS.add (FPS.mul (FPS.deriv (FPS.pow U (m + 1))) V)
                 (FPS.mul (FPS.pow U (m + 1)) (FPS.deriv V)))
        FPS.zero :=
      (FPS.deriv_mul (FPS.pow U (m + 1)) V).symm.trans
        ((FPS.deriv_congr hprod).trans (FPS.deriv_const CommQAlg.one))
    -- Multiply by `V = (invUnit U)^{m+1}`!
    have hmulV : FPS.Eqv
        (FPS.mul V (FPS.add (FPS.mul (FPS.deriv (FPS.pow U (m + 1))) V)
                            (FPS.mul (FPS.pow U (m + 1)) (FPS.deriv V))))
        FPS.zero :=
      (FPS.mul_congr (FPS.Eqv.refl V) hdiff).trans (FPS.mul_zero V)
    have hdist : FPS.Eqv
        (FPS.add (FPS.mul V (FPS.mul (FPS.deriv (FPS.pow U (m + 1))) V))
                 (FPS.mul V (FPS.mul (FPS.pow U (m + 1)) (FPS.deriv V))))
        FPS.zero :=
      (FPS.left_distrib V _ _).symm.trans hmulV
    -- Simplify term 2: `V * (U^{m+1} * V') ≈ V'`.
    have hterm2 : FPS.Eqv (FPS.mul V (FPS.mul (FPS.pow U (m + 1)) (FPS.deriv V))) (FPS.deriv V) := by
      have h1 := (FPS.mul_assoc V (FPS.pow U (m + 1)) (FPS.deriv V)).symm
      have h2 := FPS.mul_congr ((FPS.mul_comm V _).trans hprod) (FPS.Eqv.refl (FPS.deriv V))
      exact h1.trans (h2.trans (FPS.one_mul (FPS.deriv V)))
    -- Simplify term 1: `V * ((m+1) * U^m * U' * V) ≈ (m+1) * (U' * U⁻¹) * V`.
    have hterm1 : FPS.Eqv (FPS.mul V (FPS.mul (FPS.deriv (FPS.pow U (m + 1))) V))
        (FPS.smulQ (RatQ.ofNat (m + 1)) (FPS.mul (FPS.mul (FPS.deriv U) (FPS.invUnit U)) V)) := by
      have hdp : FPS.Eqv (FPS.deriv (FPS.pow U (m + 1)))
          (FPS.smulQ (RatQ.ofNat (m + 1)) (FPS.mul (FPS.pow U m) (FPS.deriv U))) :=
        FPS.deriv_pow U m
      have hV_split : FPS.Eqv V (FPS.mul (FPS.invUnit U) (FPS.pow (FPS.invUnit U) m)) := FPS.Eqv.refl _
      have hVU : FPS.Eqv (FPS.mul V (FPS.pow U m)) (FPS.invUnit U) := by
        have h1 := FPS.mul_assoc (FPS.invUnit U) (FPS.pow (FPS.invUnit U) m) (FPS.pow U m)
        have h2 := FPS.mul_congr (FPS.Eqv.refl (FPS.invUnit U))
          ((FPS.mul_comm _ _).trans (pow_mul_pow_invUnit U hU0 m))
        exact h1.trans (h2.trans (FPS.mul_one (FPS.invUnit U)))
      refine (FPS.mul_congr (FPS.Eqv.refl V) (FPS.mul_congr hdp (FPS.Eqv.refl V))).trans ?_
      refine (FPS.mul_congr (FPS.Eqv.refl V) (FPS.smulQ_mul_left _ _ _)).trans ?_
      refine (FPS.smulQ_mul_right _ _ _).trans (FPS.smulQ_congr _ ?_)
      have hre1 : FPS.Eqv (FPS.mul V (FPS.mul (FPS.mul (FPS.pow U m) (FPS.deriv U)) V))
          (FPS.mul (FPS.mul (FPS.mul V (FPS.pow U m)) (FPS.deriv U)) V) :=
        ((FPS.mul_assoc V _ V).symm).trans
          (FPS.mul_congr (FPS.mul_assoc V (FPS.pow U m) (FPS.deriv U)).symm (FPS.Eqv.refl V))
      exact hre1.trans (FPS.mul_congr ((FPS.mul_congr hVU (FPS.Eqv.refl (FPS.deriv U))).trans (FPS.mul_comm _ _)) (FPS.Eqv.refl V))
    exact (FPS.add_congr hterm1.symm hterm2.symm).trans hdist

/-- Shifting by `X^p` shifts coefficients cleanly: `mul (pow X p) f (p + d) = f d`. -/
theorem mul_pow_X_add (p d : Nat) (f : FPS R) :
    FPS.mul (FPS.pow FPS.X p) f (p + d) = f d := by
  change CommQAlg.finSum (p + d + 1) (fun i => CommQAlg.mul (FPS.pow FPS.X p i) (f ((p + d) - i))) = f d
  have hp_lt : p < p + d + 1 := Nat.lt_succ_of_le (Nat.le_add_right p d)
  rw [CommQAlg.finSum_single hp_lt]
  · rw [FPS.pow_X_coeff p p]
    split
    · rw [Nat.add_sub_cancel_left, CommQAlg.one_mul]
    · rename_i hne; exact False.elim (hne rfl)
  · intro j _ hne
    rw [FPS.pow_X_coeff p j]
    split
    · rename_i heq; exact False.elim (hne heq)
    · exact CommQAlg.zero_mul _

/-- Power of a product: `pow (mul a b) n ≈ mul (pow a n) (pow b n)`. -/
theorem pow_mul_fps (a b : FPS R) (n : Nat) :
    FPS.Eqv (FPS.pow (FPS.mul a b) n) (FPS.mul (FPS.pow a n) (FPS.pow b n)) := by
  induction n with
  | zero => exact (FPS.one_mul FPS.one).symm
  | succ n ih =>
    change FPS.Eqv (FPS.mul (FPS.mul a b) (FPS.pow (FPS.mul a b) n))
      (FPS.mul (FPS.mul a (FPS.pow a n)) (FPS.mul b (FPS.pow b n)))
    refine (FPS.mul_congr (FPS.Eqv.refl _) ih).trans ?_
    have h1 := FPS.mul_assoc a b (FPS.mul (FPS.pow a n) (FPS.pow b n))
    have h2 := (FPS.mul_assoc b (FPS.pow a n) (FPS.pow b n)).symm
    have h3 := FPS.mul_congr (FPS.mul_comm b (FPS.pow a n)) (FPS.Eqv.refl (FPS.pow b n))
    have h4 := FPS.mul_assoc (FPS.pow a n) b (FPS.pow b n)
    have h5 := (FPS.mul_assoc a (FPS.pow a n) (FPS.mul b (FPS.pow b n))).symm
    exact h1.trans ((FPS.mul_congr (FPS.Eqv.refl a) (h2.trans (h3.trans h4))).trans h5)

/-- **Zero-Laurent Lagrange–Bürmann Inversion Theorem:**
    Let `U 0 = 1`, `G = X · U`, and `F ≈ A ∘ G`. Then for every `m : Nat` (`k = m + 1 ≥ 1`):
    `(m + 1) · A (m + 1) = [u^m](deriv F · (invUnit U)^{m + 1})`. -/
theorem lagrange_burmann_inv {F U A : FPS R}
    (hU0 : U 0 = CommQAlg.one)
    (hcomp : FPS.Eqv F (FPS.comp A (FPS.mul FPS.X U))) (m : Nat) :
    CommQAlg.smulQ (RatQ.ofNat (m + 1)) (A (m + 1)) =
      FPS.mul (FPS.deriv F) (FPS.pow (FPS.invUnit U) (m + 1)) m := by
  let G := FPS.mul FPS.X U
  let Inv := FPS.invUnit U
  have hG0 : G 0 = CommQAlg.zero := mul_X_zero U
  -- Step 1: Expand `deriv F` on degrees `≤ m` as a finite sum over `n = 0..m+1`:
  have hdF_sum : ∀ i : Nat, i ≤ m →
      FPS.deriv F i =
        CommQAlg.finSum (m + 2) (fun n => CommQAlg.mul (A n) (FPS.deriv (FPS.pow G n) i)) := by
    intro i hi
    have h1 : FPS.deriv F i = CommQAlg.smulQ (RatQ.ofNat (i + 1)) (FPS.comp A G (i + 1)) := by
      change CommQAlg.smulQ (RatQ.ofNat (i + 1)) (F (i + 1)) = _
      rw [hcomp (i + 1)]
    rw [h1, FPS.comp_eq_finSum_ge A G hG0 (Nat.succ_le_succ (Nat.succ_le_succ hi)), ← CommQAlg.finSum_smulQ]
    apply CommQAlg.finSum_congr
    intro n _
    exact (CommQAlg.smulQ_mul_right _ _ _).symm
  -- Step 2: Swap finite sums in `mul (deriv F) (pow Inv (m + 1)) m`:
  have hswap : FPS.mul (FPS.deriv F) (FPS.pow Inv (m + 1)) m =
      CommQAlg.finSum (m + 2) (fun n =>
        CommQAlg.mul (A n) (FPS.mul (FPS.deriv (FPS.pow G n)) (FPS.pow Inv (m + 1)) m)) := by
    change CommQAlg.finSum (m + 1) (fun i => CommQAlg.mul (FPS.deriv F i) (FPS.pow Inv (m + 1) (m - i))) = _
    have hstep1 : CommQAlg.finSum (m + 1) (fun i => CommQAlg.mul (FPS.deriv F i) (FPS.pow Inv (m + 1) (m - i))) =
        CommQAlg.finSum (m + 1) (fun i =>
          CommQAlg.finSum (m + 2) (fun n =>
            CommQAlg.mul (A n) (CommQAlg.mul (FPS.deriv (FPS.pow G n) i) (FPS.pow Inv (m + 1) (m - i))))) := by
      apply CommQAlg.finSum_congr
      intro i hi
      rw [hdF_sum i (Nat.le_of_lt_succ hi), CommQAlg.finSum_mul]
      apply CommQAlg.finSum_congr
      intro n _
      exact CommQAlg.mul_assoc _ _ _
    rw [hstep1, CommQAlg.finSum_swap]
    apply CommQAlg.finSum_congr
    intro n _
    rw [← CommQAlg.mul_finSum]
    rfl
  rw [hswap]
  -- Step 3: Evaluate `T n = mul (deriv (pow G n)) (pow Inv (m + 1)) m` for `0 ≤ n ≤ m + 1`!
  -- First compute `deriv G * Inv ≈ 1 + X * (deriv U * Inv)`.
  have hdG : FPS.Eqv (FPS.deriv G) (FPS.add U (FPS.mul FPS.X (FPS.deriv U))) := by
    have hdX : FPS.Eqv (FPS.deriv (FPS.X : FPS R)) FPS.one := by
      intro k
      cases k with
      | zero => exact CommQAlg.one_smulQ CommQAlg.one
      | succ _ => exact CommQAlg.smulQ_zero _
    exact (FPS.deriv_mul FPS.X U).trans
      (FPS.add_congr ((FPS.mul_congr hdX (FPS.Eqv.refl U)).trans (FPS.one_mul U)) (FPS.Eqv.refl _))
  have hdG_inv : FPS.Eqv (FPS.mul (FPS.deriv G) Inv)
      (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) := by
    refine (FPS.mul_congr hdG (FPS.Eqv.refl Inv)).trans ?_
    refine (FPS.right_distrib U (FPS.mul FPS.X (FPS.deriv U)) Inv).trans ?_
    exact FPS.add_congr (FPS.mul_invUnit U hU0) (FPS.mul_assoc FPS.X (FPS.deriv U) Inv)
  -- For any `p : Nat`, `n = p + 1 ≤ m + 1`, let `d = m - p`:
  -- `deriv (pow G (p + 1)) * pow Inv (m + 1) ≈ (p + 1) • (pow X p * ((1 + X * (U' * Inv)) * pow Inv d))`.
  have hterm_form : ∀ (p d : Nat), p + d = m →
      FPS.Eqv (FPS.mul (FPS.deriv (FPS.pow G (p + 1))) (FPS.pow Inv (m + 1)))
        (FPS.smulQ (RatQ.ofNat (p + 1))
          (FPS.mul (FPS.pow FPS.X p)
            (FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) (FPS.pow Inv d)))) := by
    intro p d hpd
    have hsplit : p + 1 + d = m + 1 := by rw [Nat.add_right_comm, hpd]
    have hInv_split : FPS.Eqv (FPS.pow Inv (m + 1))
        (FPS.mul (FPS.pow Inv p) (FPS.mul Inv (FPS.pow Inv d))) := by
      rw [← hsplit]
      have h1 : FPS.Eqv (FPS.pow Inv (p + 1)) (FPS.mul (FPS.pow Inv p) Inv) :=
        FPS.mul_comm Inv (FPS.pow Inv p)
      exact (FPS.pow_add Inv (p + 1) d).trans
        ((FPS.mul_congr h1 (FPS.Eqv.refl _)).trans (FPS.mul_assoc (FPS.pow Inv p) Inv (FPS.pow Inv d)))
    refine (FPS.mul_congr (FPS.deriv_pow G p) hInv_split).trans ?_
    refine (FPS.smulQ_mul_left (RatQ.ofNat (p + 1)) _ _).trans (FPS.smulQ_congr _ ?_)
    have hGp : FPS.Eqv (FPS.pow G p) (FPS.mul (FPS.pow FPS.X p) (FPS.pow U p)) :=
      pow_mul_fps FPS.X U p
    refine (FPS.mul_congr (FPS.mul_congr hGp (FPS.Eqv.refl (FPS.deriv G))) (FPS.Eqv.refl _)).trans ?_
    -- Reassociate: `((X^p * U^p) * G') * (Inv^p * (Inv * Inv^d)) ≈ X^p * ((G' * Inv) * Inv^d)`:
    have hre1 : FPS.Eqv
        (FPS.mul (FPS.mul (FPS.mul (FPS.pow FPS.X p) (FPS.pow U p)) (FPS.deriv G))
                 (FPS.mul (FPS.pow Inv p) (FPS.mul Inv (FPS.pow Inv d))))
        (FPS.mul (FPS.pow FPS.X p)
          (FPS.mul (FPS.mul (FPS.pow U p) (FPS.pow Inv p))
                   (FPS.mul (FPS.deriv G) (FPS.mul Inv (FPS.pow Inv d))))) := by
      have s1 := FPS.mul_assoc (FPS.pow FPS.X p) (FPS.pow U p) (FPS.deriv G)
      have s2 := FPS.mul_assoc (FPS.pow FPS.X p) (FPS.mul (FPS.pow U p) (FPS.deriv G))
        (FPS.mul (FPS.pow Inv p) (FPS.mul Inv (FPS.pow Inv d)))
      refine (FPS.mul_congr s1 (FPS.Eqv.refl _)).trans (s2.trans (FPS.mul_congr (FPS.Eqv.refl _) ?_))
      have s3 := FPS.mul_assoc (FPS.pow U p) (FPS.deriv G) (FPS.mul (FPS.pow Inv p) (FPS.mul Inv (FPS.pow Inv d)))
      have s4 := (FPS.mul_assoc (FPS.deriv G) (FPS.pow Inv p) (FPS.mul Inv (FPS.pow Inv d))).symm
      have s5 := FPS.mul_congr (FPS.mul_comm (FPS.deriv G) (FPS.pow Inv p))
        (FPS.Eqv.refl (FPS.mul Inv (FPS.pow Inv d)))
      have s6 := FPS.mul_assoc (FPS.pow Inv p) (FPS.deriv G) (FPS.mul Inv (FPS.pow Inv d))
      have s7 := (FPS.mul_assoc (FPS.pow U p) (FPS.pow Inv p)
        (FPS.mul (FPS.deriv G) (FPS.mul Inv (FPS.pow Inv d)))).symm
      exact s3.trans ((FPS.mul_congr (FPS.Eqv.refl _) (s4.trans (s5.trans s6))).trans s7)
    refine hre1.trans (FPS.mul_congr (FPS.Eqv.refl (FPS.pow FPS.X p)) ?_)
    have hcancel := pow_mul_pow_invUnit U hU0 p
    refine (FPS.mul_congr hcancel (FPS.Eqv.refl _)).trans ((FPS.one_mul _).trans ?_)
    exact (FPS.mul_assoc (FPS.deriv G) Inv (FPS.pow Inv d)).symm.trans
      (FPS.mul_congr hdG_inv (FPS.Eqv.refl (FPS.pow Inv d)))
  -- Apply `finSum_single` at `n = m + 1`:
  rw [CommQAlg.finSum_single (m := m + 1) (Nat.lt_succ_self (m + 1))]
  · -- Case `n = m + 1` (`p = m, d = 0`):
    have hform := hterm_form m 0 (Nat.add_zero m) m
    rw [hform]
    have hcoeff : FPS.mul (FPS.pow FPS.X m)
        (FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) (FPS.pow Inv 0)) m =
        CommQAlg.one := by
      have h0 := mul_pow_X_add m 0
        (FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) (FPS.pow Inv 0))
      rw [Nat.add_zero] at h0
      rw [h0, FPS.mul_zero_at]
      change CommQAlg.mul (CommQAlg.add CommQAlg.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv) 0)) CommQAlg.one =
          CommQAlg.one
      rw [mul_X_zero, CommQAlg.add_zero, CommQAlg.one_mul]
    change CommQAlg.smulQ (RatQ.ofNat (m + 1)) (A (m + 1)) =
        CommQAlg.mul (A (m + 1)) (CommQAlg.smulQ (RatQ.ofNat (m + 1)) _)
    rw [hcoeff, CommQAlg.smulQ_mul_right, CommQAlg.mul_one]
  · -- Case `n < m + 2` and `n ≠ m + 1`, so `n = 0` or `n = p + 1` with `p < m`:
    intro n hn hne
    cases n with
    | zero =>
      have hd0 : FPS.mul (FPS.deriv (FPS.pow G 0)) (FPS.pow Inv (m + 1)) m = CommQAlg.zero := by
        exact ((FPS.mul_congr (FPS.deriv_const CommQAlg.one) (FPS.Eqv.refl _)).trans (FPS.zero_mul _)) m
      rw [hd0, CommQAlg.mul_zero]
    | succ p =>
      have hp_lt : p < m := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with
        | inl hlt => exact Nat.lt_of_succ_lt_succ hlt
        | inr heq => exact False.elim (hne heq)
      have hpd : p + (m - p) = m := Nat.add_sub_of_le (Nat.le_of_lt hp_lt)
      have hd_pos : 0 < m - p := Nat.sub_pos_of_lt hp_lt
      let d := m - p
      let V := FPS.pow Inv d
      have hform := hterm_form p d hpd m
      -- Compute `[u^m] (pow X p * ((1 + X * (U' * Inv)) * V)) = ((1 + X * (U' * Inv)) * V) d`!
      have hshift : FPS.mul (FPS.pow FPS.X p)
          (FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) V) m =
          FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) V d := by
        have h1 := mul_pow_X_add p d (FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) V)
        rw [hpd] at h1
        exact h1
      -- Show `d • ((1 + X * (U' * Inv)) * V) d = 0` via `deriv_pow_invUnit`:
      have hV_zero : FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) V d = CommQAlg.zero := by
        have hdist : FPS.Eqv
            (FPS.mul (FPS.add FPS.one (FPS.mul FPS.X (FPS.mul (FPS.deriv U) Inv))) V)
            (FPS.add V (FPS.mul FPS.X (FPS.mul (FPS.mul (FPS.deriv U) Inv) V))) :=
          (FPS.right_distrib FPS.one _ V).trans
            (FPS.add_congr (FPS.one_mul V) (FPS.mul_assoc FPS.X _ V))
        rw [hdist d]
        -- Multiply by `d > 0` and cancel via `inv d`!
        have hd_mul : CommQAlg.smulQ (RatQ.ofNat d)
            (CommQAlg.add (V d) (FPS.mul FPS.X (FPS.mul (FPS.mul (FPS.deriv U) Inv) V) d)) =
            CommQAlg.zero := by
          rw [CommQAlg.smulQ_add]
          have h1 : CommQAlg.smulQ (RatQ.ofNat d) (V d) = FPS.mul FPS.X (FPS.deriv V) d := by
            exact (FPS.euler_eq_mul_X_deriv V d)
          have h2 : CommQAlg.smulQ (RatQ.ofNat d)
              (FPS.mul FPS.X (FPS.mul (FPS.mul (FPS.deriv U) Inv) V) d) =
              FPS.mul FPS.X (FPS.smulQ (RatQ.ofNat d) (FPS.mul (FPS.mul (FPS.deriv U) Inv) V)) d := by
            exact (FPS.smulQ_mul_right (RatQ.ofNat d) FPS.X _ d).symm
          rw [h1, h2]
          have hadd := (FPS.left_distrib FPS.X (FPS.deriv V)
            (FPS.smulQ (RatQ.ofNat d) (FPS.mul (FPS.mul (FPS.deriv U) Inv) V)) d).symm
          change FPS.add (FPS.mul FPS.X (FPS.deriv V))
              (FPS.mul FPS.X (FPS.smulQ (RatQ.ofNat d) (FPS.mul (FPS.mul (FPS.deriv U) Inv) V))) d = CommQAlg.zero
          rw [hadd]
          have hsum0 : FPS.Eqv
              (FPS.add (FPS.deriv V) (FPS.smulQ (RatQ.ofNat d) (FPS.mul (FPS.mul (FPS.deriv U) Inv) V)))
              FPS.zero :=
            (FPS.add_comm _ _).trans (deriv_pow_invUnit U hU0 d)
          exact ((FPS.mul_congr (FPS.Eqv.refl FPS.X) hsum0).trans (FPS.mul_zero FPS.X)) d
        have hcancel := congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat d))) hd_mul
        rw [← CommQAlg.mul_smulQ, RatQ.ofNat_inv_mul d hd_pos, CommQAlg.one_smulQ, CommQAlg.smulQ_zero] at hcancel
        exact hcancel
      rw [hform]
      change CommQAlg.mul (A (p + 1)) (CommQAlg.smulQ (RatQ.ofNat (p + 1)) _) = CommQAlg.zero
      rw [hshift, hV_zero, CommQAlg.smulQ_zero, CommQAlg.mul_zero]

/-- **Lagrange–Bürmann Inversion for the Flow `ℒ_r(Φ)`:**
    For ANY `r ∈ ℚ`, ANY `Φ` with `Φ 0 = 1`, and ANY `m : Nat` (`k = m + 1 ≥ 1`):
    `(m + 1) · (ℒ_r Φ)(m + 1) = [u^m](Φ' · Φ^{r(m+1)})`. -/
theorem lagrangeFlow_coeff_burmann (r : RatQ) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlg.one) (m : Nat) :
    CommQAlg.smulQ (RatQ.ofNat (m + 1)) (lagrangeFlow r Φ (m + 1)) =
      FPS.mul (FPS.deriv Φ) (FPS.rpowFPS (r * RatQ.ofNat (m + 1)) Φ) m := by
  let F := lagrangeFlow r Φ
  let W := FPS.mul FPS.X (FPS.rpowFPS r F)
  let U := FPS.rpowFPS (-r) Φ
  let G := FPS.mul FPS.X U
  have hF0 : F 0 = CommQAlg.one := lagrangeFlow_zero_at r Φ
  have hU0 : U 0 = CommQAlg.one := FPS.rpowFPS_zero_at (-r) Φ
  have hW0 : W 0 = CommQAlg.zero := mul_X_zero _
  have hG0 : G 0 = CommQAlg.zero := mul_X_zero _
  have hG1 : G 1 = CommQAlg.one := by dsimp only [G]; rw [mul_X_succ, hU0]
  have hFfix : FPS.Eqv F (FPS.comp Φ W) := lagrangeFlow_fixed r Φ hΦ0
  -- Show `comp G W ≈ X`:
  have hGW : FPS.Eqv (FPS.comp G W) FPS.X := by
    refine (FPS.comp_mul FPS.X U W hW0).trans ?_
    have hUW : FPS.Eqv (FPS.comp U W) (FPS.rpowFPS (-r) F) :=
      (FPS.rpowFPS_comp (-r) Φ W hΦ0 hW0).symm.trans
        (FPS.rpowFPS_congr (-r) hFfix.symm (by rw [FPS.comp_zero_at]; exact hΦ0))
    refine (FPS.mul_congr (FPS.comp_X_left W hW0) hUW).trans ?_
    refine (FPS.mul_assoc FPS.X (FPS.rpowFPS r F) (FPS.rpowFPS (-r) F)).trans ?_
    exact (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.rpowFPS_neg_cancel r F)).trans (FPS.mul_one FPS.X)
  -- Therefore `comp W G ≈ X` and `comp F G ≈ Φ`:
  have hWG : FPS.Eqv (FPS.comp W G) FPS.X := comp_right_inv_of_left_inv hG0 hG1 hW0 hGW
  have hFG : FPS.Eqv Φ (FPS.comp F G) :=
    ((FPS.comp_X_right Φ).symm.trans (FPS.comp_congr (FPS.Eqv.refl Φ) hWG.symm)).trans
      ((FPS.comp_assoc Φ W G hW0 hG0).symm.trans (FPS.comp_congr hFfix.symm (FPS.Eqv.refl G)))
  -- Apply `lagrange_burmann_inv`:
  have hLB := lagrange_burmann_inv hU0 hFG m
  -- Identify `invUnit U ≈ rpowFPS r Φ` and `pow (invUnit U) (m + 1) ≈ rpowFPS (r * (m + 1)) Φ`:
  have hinvU : FPS.Eqv (FPS.invUnit U) (FPS.rpowFPS r Φ) := by
    apply FPS.eqv_of_unit_mul_eqv hU0
    have hprod : FPS.Eqv (FPS.mul U (FPS.rpowFPS r Φ)) FPS.one :=
      (FPS.mul_comm U _).trans (FPS.rpowFPS_neg_cancel r Φ)
    exact (FPS.mul_invUnit U hU0).trans hprod.symm
  have hpow_invU : FPS.Eqv (FPS.pow (FPS.invUnit U) (m + 1))
      (FPS.rpowFPS (r * RatQ.ofNat (m + 1)) Φ) := by
    refine (FPS.pow_congr hinvU (m + 1)).trans ?_
    have h1 := (FPS.rpowFPS_nat (FPS.rpowFPS r Φ) (FPS.rpowFPS_zero_at r Φ) (m + 1)).symm
    have h2 := FPS.rpowFPS_mul_exp (RatQ.ofNat (m + 1)) r Φ
    rw [RatQ.mul_comm (RatQ.ofNat (m + 1)) r] at h2
    exact h1.trans h2
  exact hLB.trans (FPS.mul_congr (FPS.Eqv.refl (FPS.deriv Φ)) hpow_invU m)

/-! ### 6. Zero-Division Binomial Expansion & Spectral-Gap Threshold Law (Theorem 1b & 1c) -/

/-- Exact power series `(1 + u)^a = ∑_{k ≥ 0} C(a, k) u^k`. -/
def oneAddPow (a : RatQ) : FPS R := fun k =>
  CommQAlg.smulQ (binomQ a k) CommQAlg.one

theorem oneAddPow_zero_at (a : RatQ) : oneAddPow (R := R) a 0 = CommQAlg.one := by
  change CommQAlg.smulQ (1 * RatQ.inv (RatQ.ofNat 1)) CommQAlg.one = CommQAlg.one
  have h1 : (1 : RatQ) * RatQ.inv (RatQ.ofNat 1) = 1 := by decide
  rw [h1, CommQAlg.one_smulQ]

/-- `(1 + X) · (oneAddPow a)' ≈ a · oneAddPow a`. -/
theorem oneAdd_mul_deriv_oneAddPow (a : RatQ) :
    FPS.Eqv (FPS.mul (FPS.add FPS.one FPS.X) (FPS.deriv (oneAddPow (R := R) a)))
      (FPS.smulQ a (oneAddPow (R := R) a)) := by
  intro k
  have hX1 : FPS.Eqv (FPS.mul (FPS.add FPS.one FPS.X) (FPS.deriv (oneAddPow (R := R) a)))
      (FPS.add (FPS.deriv (oneAddPow (R := R) a)) (FPS.mul FPS.X (FPS.deriv (oneAddPow (R := R) a)))) :=
    (FPS.right_distrib FPS.one FPS.X _).trans (FPS.add_congr (FPS.one_mul _) (FPS.Eqv.refl _))
  rw [hX1 k]
  cases k with
  | zero =>
    change CommQAlg.add (FPS.deriv (oneAddPow (R := R) a) 0)
        (FPS.mul FPS.X (FPS.deriv (oneAddPow (R := R) a)) 0) = _
    rw [mul_X_zero, CommQAlg.add_zero]
    change CommQAlg.smulQ (RatQ.ofNat 1) (CommQAlg.smulQ (binomQ a 1) CommQAlg.one) =
        CommQAlg.smulQ a (oneAddPow (R := R) a 0)
    rw [← CommQAlg.mul_smulQ, binomQ_succ_mul a 0, oneAddPow_zero_at]
    have h0 : binomQ a 0 * (a - RatQ.ofNat 0) = a := by
      have hb0 : binomQ a 0 = 1 := by
        change 1 * RatQ.inv (RatQ.ofNat 1) = 1; decide
      have ha0 : a - RatQ.ofNat 0 = a := by
        change a + (-0) = a; rw [RatQ.neg_zero, RatQ.add_zero]
      rw [hb0, ha0, RatQ.one_mul]
    rw [h0]
  | succ m =>
    change CommQAlg.add (FPS.deriv (oneAddPow (R := R) a) (m + 1))
        (FPS.mul FPS.X (FPS.deriv (oneAddPow (R := R) a)) (m + 1)) = _
    rw [mul_X_succ]
    change CommQAlg.add
        (CommQAlg.smulQ (RatQ.ofNat (m + 2)) (CommQAlg.smulQ (binomQ a (m + 2)) CommQAlg.one))
        (CommQAlg.smulQ (RatQ.ofNat (m + 1)) (CommQAlg.smulQ (binomQ a (m + 1)) CommQAlg.one)) =
        CommQAlg.smulQ a (CommQAlg.smulQ (binomQ a (m + 1)) CommQAlg.one)
    rw [← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ,
        ← CommQAlg.add_smulQ, binomQ_succ_mul a (m + 1)]
    have hq : binomQ a (m + 1) * (a - RatQ.ofNat (m + 1)) + RatQ.ofNat (m + 1) * binomQ a (m + 1) =
        a * binomQ a (m + 1) := by
      rw [RatQ.mul_comm (RatQ.ofNat (m + 1)), ← RatQ.left_distrib]
      have hsub : (a - RatQ.ofNat (m + 1)) + RatQ.ofNat (m + 1) = a := by
        change (a + (-RatQ.ofNat (m + 1))) + RatQ.ofNat (m + 1) = a
        rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
      rw [hsub, RatQ.mul_comm]
    rw [hq]

/-- Generalized Binomial Theorem for `(1 + X)^a`: `rpowFPS a (1 + X) ≈ oneAddPow a`. -/
theorem rpowFPS_oneAdd_eq (a : RatQ) :
    FPS.Eqv (FPS.rpowFPS a (FPS.add FPS.one FPS.X)) (oneAddPow (R := R) a) := by
  let P := FPS.add (FPS.one : FPS R) FPS.X
  have hP0 : P 0 = CommQAlg.one := by
    change CommQAlg.add CommQAlg.one CommQAlg.zero = CommQAlg.one
    exact CommQAlg.add_zero _
  have hdP : FPS.Eqv (FPS.deriv P) FPS.one := by
    intro n
    have h1 := FPS.deriv_add (FPS.one : FPS R) FPS.X n
    rw [h1]
    change CommQAlg.add (FPS.deriv (FPS.const (CommQAlg.one : R)) n) (FPS.deriv FPS.X n) = FPS.one n
    have h0 : FPS.deriv (FPS.const (CommQAlg.one : R)) n = CommQAlg.zero :=
      FPS.deriv_const (CommQAlg.one : R) n
    rw [h0, CommQAlg.zero_add]
    cases n with
    | zero => exact CommQAlg.one_smulQ CommQAlg.one
    | succ _ => exact CommQAlg.smulQ_zero _
  have hd_logP : FPS.Eqv (FPS.deriv (FPS.logFPS P)) (FPS.invUnit P) :=
    (FPS.deriv_logFPS P).trans ((FPS.mul_congr hdP (FPS.Eqv.refl _)).trans (FPS.one_mul _))
  apply FPS.ode_linear_unique (h := FPS.smulQ a (FPS.invUnit P))
  · rw [FPS.rpowFPS_zero_at, oneAddPow_zero_at]
  · exact (FPS.deriv_expFPS _).trans
      (FPS.mul_congr ((FPS.deriv_smulQ a _).trans (FPS.smulQ_congr a hd_logP)) (FPS.Eqv.refl _))
  · apply FPS.eqv_of_unit_mul_eqv hP0
    have hR : FPS.Eqv (FPS.mul P (FPS.mul (FPS.smulQ a (FPS.invUnit P)) (oneAddPow (R := R) a)))
        (FPS.smulQ a (oneAddPow (R := R) a)) := by
      refine (FPS.mul_congr (FPS.Eqv.refl P) (FPS.smulQ_mul_left a _ _)).trans ?_
      refine (FPS.smulQ_mul_right a _ _).trans (FPS.smulQ_congr a ?_)
      exact (FPS.mul_assoc P (FPS.invUnit P) _).symm.trans
        ((FPS.mul_congr (FPS.mul_invUnit P hP0) (FPS.Eqv.refl _)).trans (FPS.one_mul _))
    exact (oneAdd_mul_deriv_oneAddPow a).trans hR.symm

/-- **Generalized Binomial Expansion of `((1 - u)^{-1} + E(u))^a`:**
    For `E 0 = 0`, `Φ = (1 - u)^{-1} + E`, any `a ∈ ℚ`, and any `n, N` with `n + 1 ≤ N`:
    `(Φ^a)_n = ∑_{j=0}^{N-1} C(a, j) · [(1 - u)^{-(a - j)} · E^j]_n`. -/
theorem rpowFPS_oneSubInv_add_coeff (a : RatQ) (E : FPS R) (hE0 : E 0 = CommQAlg.zero)
    {n N : Nat} (hN : n + 1 ≤ N) :
    FPS.rpowFPS a (FPS.add (FPS.oneSubInvPow 1) E) n =
      CommQAlg.finSum N (fun j =>
        CommQAlg.smulQ (binomQ a j)
          (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E j) n)) := by
  let oneSub := FPS.sub (FPS.one : FPS R) FPS.X
  let H := FPS.mul oneSub E
  have h10 : FPS.oneSubInvPow (R := R) 1 0 = CommQAlg.one := FPS.oneSubInvPow_zero_at 1
  have hH0 : H 0 = CommQAlg.zero := by
    dsimp only [H]; rw [FPS.mul_zero_at, hE0, CommQAlg.mul_zero]
  have h1H0 : (FPS.add FPS.one H) 0 = CommQAlg.one := by
    change CommQAlg.add CommQAlg.one (H 0) = CommQAlg.one
    rw [hH0, CommQAlg.add_zero]
  -- Factor `Φ = (1 - u)^{-1} · (1 + (1 - u) E)`:
  have hprod1 : FPS.Eqv (FPS.mul (FPS.oneSubInvPow (R := R) 1) oneSub) FPS.one := by
    have h0 : (1 : RatQ) = 0 + 1 := (RatQ.zero_add 1).symm
    refine (FPS.mul_comm _ _).trans ?_
    rw [h0]; exact (FPS.oneSub_mul_oneSubInvPow 0).trans FPS.oneSubInvPow_zero
  have hfactor : FPS.Eqv (FPS.add (FPS.oneSubInvPow (R := R) 1) E)
      (FPS.mul (FPS.oneSubInvPow 1) (FPS.add FPS.one H)) := by
    apply FPS.Eqv.symm
    refine (FPS.left_distrib (FPS.oneSubInvPow 1) FPS.one H).trans ?_
    refine FPS.add_congr (FPS.mul_one _) ?_
    exact (FPS.mul_assoc (FPS.oneSubInvPow 1) oneSub E).symm.trans
      ((FPS.mul_congr hprod1 (FPS.Eqv.refl E)).trans (FPS.one_mul E))
  have hΦ0 : (FPS.add (FPS.oneSubInvPow (R := R) 1) E) 0 = CommQAlg.one := by
    change CommQAlg.add (FPS.oneSubInvPow 1 0) (E 0) = CommQAlg.one
    rw [h10, hE0, CommQAlg.add_zero]
  -- Raise to power `a`:
  have hrpow : FPS.Eqv (FPS.rpowFPS a (FPS.add (FPS.oneSubInvPow 1) E))
      (FPS.mul (FPS.oneSubInvPow a) (FPS.comp (oneAddPow a) H)) := by
    have h1 := FPS.rpowFPS_congr a hfactor hΦ0
    have h2 := rpowFPS_mul_base a (FPS.oneSubInvPow 1) (FPS.add FPS.one H) h10 h1H0
    have h3 : FPS.Eqv (FPS.rpowFPS a (FPS.add FPS.one H)) (FPS.comp (oneAddPow a) H) := by
      have hc : FPS.Eqv (FPS.add FPS.one H) (FPS.comp (FPS.add FPS.one FPS.X) H) :=
        ((FPS.comp_add FPS.one FPS.X H).trans
          (FPS.add_congr (FPS.comp_one H) (FPS.comp_X_left H hH0))).symm
      exact (FPS.rpowFPS_congr a hc h1H0).trans
        ((FPS.rpowFPS_comp a (FPS.add FPS.one FPS.X) H (by
            change CommQAlg.add CommQAlg.one CommQAlg.zero = CommQAlg.one; exact CommQAlg.add_zero _) hH0).trans
          (FPS.comp_congr (rpowFPS_oneAdd_eq a) (FPS.Eqv.refl H)))
    exact h1.trans (h2.trans (FPS.mul_congr (FPS.rpowFPS_oneSubInv_eq a) h3))
  rw [hrpow n]
  -- Expand `mul (oneSubInvPow a) (comp (oneAddPow a) H) n` via `comp_eq_finSum_ge` and swap!
  have hmul_comp : FPS.mul (FPS.oneSubInvPow a) (FPS.comp (oneAddPow a) H) n =
      CommQAlg.finSum N (fun j =>
        CommQAlg.smulQ (binomQ a j)
          (FPS.mul (FPS.oneSubInvPow a) (FPS.pow H j) n)) := by
    change CommQAlg.finSum (n + 1) (fun i =>
        CommQAlg.mul (FPS.oneSubInvPow a i) (FPS.comp (oneAddPow a) H (n - i))) = _
    have hstep : CommQAlg.finSum (n + 1) (fun i =>
        CommQAlg.mul (FPS.oneSubInvPow a i) (FPS.comp (oneAddPow a) H (n - i))) =
        CommQAlg.finSum (n + 1) (fun i =>
          CommQAlg.finSum N (fun j =>
            CommQAlg.smulQ (binomQ a j)
              (CommQAlg.mul (FPS.oneSubInvPow a i) (FPS.pow H j (n - i))))) := by
      apply CommQAlg.finSum_congr
      intro i _
      have hni : (n - i) + 1 ≤ N := Nat.le_trans (Nat.succ_le_succ (Nat.sub_le n i)) hN
      rw [FPS.comp_eq_finSum_ge (oneAddPow a) H hH0 hni, CommQAlg.mul_finSum]
      apply CommQAlg.finSum_congr
      intro j _
      change CommQAlg.mul (FPS.oneSubInvPow a i)
          (CommQAlg.mul (CommQAlg.smulQ (binomQ a j) CommQAlg.one) (FPS.pow H j (n - i))) = _
      rw [CommQAlg.smulQ_mul_left, CommQAlg.one_mul, CommQAlg.smulQ_mul_right]
    rw [hstep, CommQAlg.finSum_swap]
    apply CommQAlg.finSum_congr
    intro j _
    rw [CommQAlg.finSum_smulQ]
    rfl
  rw [hmul_comp]
  apply CommQAlg.finSum_congr
  intro j _
  apply congrArg (CommQAlg.smulQ (binomQ a j))
  -- Finally identify `oneSubInvPow a * (oneSub * E)^j ≈ oneSubInvPow (a - j) * E^j`:
  have hpow_oneSub : ∀ m : Nat, ∀ x : RatQ,
      FPS.Eqv (FPS.mul (FPS.oneSubInvPow (R := R) x) (FPS.pow oneSub m))
        (FPS.oneSubInvPow (x - RatQ.ofNat m)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have hx0 : x - RatQ.ofNat 0 = x := by
        change x + (-0) = x; rw [RatQ.neg_zero, RatQ.add_zero]
      rw [hx0]; exact FPS.mul_one _
    | succ m ih =>
      intro x
      have hstep1 : FPS.Eqv (FPS.mul (FPS.oneSubInvPow (R := R) x) (FPS.pow oneSub (m + 1)))
          (FPS.mul (FPS.mul (FPS.oneSubInvPow x) oneSub) (FPS.pow oneSub m)) :=
        (FPS.mul_assoc _ oneSub (FPS.pow oneSub m)).symm
      have hx_sub1 : x = (x - 1) + 1 := by
        change x = (x + (-1)) + 1; rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
      have hmul1 : FPS.Eqv (FPS.mul (FPS.oneSubInvPow (R := R) x) oneSub)
          (FPS.oneSubInvPow (x - 1)) := by
        refine (FPS.mul_comm _ _).trans ?_
        conv => lhs; rw [hx_sub1]
        exact FPS.oneSub_mul_oneSubInvPow (x - 1)
      have hx_eq : (x - 1) - RatQ.ofNat m = x - RatQ.ofNat (m + 1) := by
        have hm1 : RatQ.ofNat (m + 1) = 1 + RatQ.ofNat m := by
          rw [Nat.add_comm]; exact RatQ.ofNat_add 1 m
        rw [hm1]
        change (x + (-1)) + (-RatQ.ofNat m) = x + (-(1 + RatQ.ofNat m))
        have hneg : -(1 + RatQ.ofNat m) = (-1) + (-RatQ.ofNat m) := by
          have hadd : (1 + RatQ.ofNat m) + ((-1) + (-RatQ.ofNat m)) = 0 := by
            calc
              (1 + RatQ.ofNat m) + ((-1) + (-RatQ.ofNat m))
                  = (1 + (-1)) + (RatQ.ofNat m + (-RatQ.ofNat m)) := by
                    simp only [RatQ.add_assoc, ratQ_add_left_comm]
              _ = 0 + 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel]
              _ = 0 := RatQ.zero_add 0
          calc
            -(1 + RatQ.ofNat m)
                = -(1 + RatQ.ofNat m) + 0 := (RatQ.add_zero _).symm
            _ = -(1 + RatQ.ofNat m) + ((1 + RatQ.ofNat m) + ((-1) + (-RatQ.ofNat m))) := by rw [hadd]
            _ = (-(1 + RatQ.ofNat m) + (1 + RatQ.ofNat m)) + ((-1) + (-RatQ.ofNat m)) := (RatQ.add_assoc _ _ _).symm
            _ = 0 + ((-1) + (-RatQ.ofNat m)) := by rw [RatQ.neg_add_cancel]
            _ = (-1) + (-RatQ.ofNat m) := RatQ.zero_add _
        rw [hneg, RatQ.add_assoc]
      exact (hstep1.trans ((FPS.mul_congr hmul1 (FPS.Eqv.refl _)).trans (ih (x - 1)))).trans
        (by rw [hx_eq]; exact FPS.Eqv.refl _)
  have hHpow : FPS.Eqv (FPS.mul (FPS.oneSubInvPow a) (FPS.pow H j))
      (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E j)) := by
    refine (FPS.mul_congr (FPS.Eqv.refl _) (pow_mul_fps oneSub E j)).trans ?_
    exact (FPS.mul_assoc _ _ _).symm.trans (FPS.mul_congr (hpow_oneSub j a) (FPS.Eqv.refl _))
  exact hHpow n

/-- **Theorem 1(b) — Zero-Division Binomial Lagrange–Burgers Expansion:**
    For ANY commutative `ℚ`-algebra `R`, ANY `E : FPS R` with `E 0 = 0`, ANY `r ∈ ℚ`,
    and ANY `k ≥ 1`, let `Φ = (1 - u)^{-1} + E`. Then:
    `(ℒ_r Φ)_k = C_k^{(r+1)} · 1 + ∑_{j=0}^{k-1} c_{j+1}(rk) · [u^k]((1 - u)^{-(rk - j)} E^{j+1})`.
    Valid unconditionally for ALL `r ∈ ℚ`, including poles `rk + 1 = 0`! -/
theorem lagrangeFlow_binomial_expansion (r : RatQ) (E : FPS R) (hE0 : E 0 = CommQAlg.zero) (m : Nat) :
    let k := m + 1
    let a := r * RatQ.ofNat k
    let Φ := FPS.add (FPS.oneSubInvPow 1) E
    lagrangeFlow r Φ k =
      CommQAlg.add
        (CommQAlg.smulQ (fussCatalan r k) CommQAlg.one)
        (CommQAlg.finSum k (fun j =>
          CommQAlg.smulQ (lagrangeWeight a (j + 1))
            (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k))) := by
  intro k a Φ
  have hΦ0 : Φ 0 = CommQAlg.one := by
    change CommQAlg.add (FPS.oneSubInvPow 1 0) (E 0) = CommQAlg.one
    rw [FPS.oneSubInvPow_zero_at, hE0, CommQAlg.add_zero]
  -- Multiply both sides by `k = m + 1 > 0`!
  suffices hk : CommQAlg.smulQ (RatQ.ofNat k) (lagrangeFlow r Φ k) =
      CommQAlg.smulQ (RatQ.ofNat k)
        (CommQAlg.add
          (CommQAlg.smulQ (fussCatalan r k) CommQAlg.one)
          (CommQAlg.finSum k (fun j =>
            CommQAlg.smulQ (lagrangeWeight a (j + 1))
              (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k)))) by
    have hinv := congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat k))) hk
    rw [← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ,
        RatQ.ofNat_inv_mul k (Nat.succ_pos m), CommQAlg.one_smulQ, CommQAlg.one_smulQ] at hinv
    exact hinv
  -- LHS by Lagrange–Bürmann is `[u^m](Φ' · Φ^a)`:
  rw [lagrangeFlow_coeff_burmann r Φ hΦ0 m]
  -- Compute RHS = `[u^m]((1 - u)^{-(a + 2)}) + [u^m](deriv S)` where `S = ∑_{j=0}^{k-1} c_{j+1}(a) (1-u)^{-(a-j)} E^{j+1}`:
  have hRHS1 : CommQAlg.smulQ (RatQ.ofNat k) (CommQAlg.smulQ (fussCatalan r k) (CommQAlg.one : R)) =
      FPS.oneSubInvPow (R := R) (a + 2) m := by
    rw [← CommQAlg.mul_smulQ, fussCatalan_eq_negBinom r m, ← RatQ.mul_assoc,
        RatQ.ofNat_mul_inv (m + 1) (Nat.succ_pos m), RatQ.one_mul]
    rfl
  -- Termwise derivative of each summand `j`:
  have hterm_deriv : ∀ j : Nat,
      CommQAlg.smulQ (RatQ.ofNat k)
        (CommQAlg.smulQ (lagrangeWeight a (j + 1))
          (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k)) =
      CommQAlg.add
        (CommQAlg.smulQ (binomQ a (j + 1))
          (FPS.mul (FPS.oneSubInvPow ((a - RatQ.ofNat j) + 1)) (FPS.pow E (j + 1)) m))
        (CommQAlg.smulQ (binomQ a j)
          (FPS.mul (FPS.deriv E) (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E j)) m)) := by
    intro j
    have h1 : CommQAlg.smulQ (RatQ.ofNat k)
        (CommQAlg.smulQ (lagrangeWeight a (j + 1))
          (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k)) =
        CommQAlg.smulQ (lagrangeWeight a (j + 1))
          (FPS.deriv (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1))) m) := by
      rw [← CommQAlg.mul_smulQ, RatQ.mul_comm, CommQAlg.mul_smulQ]
      rfl
    rw [h1, FPS.deriv_mul _ _ m]
    change CommQAlg.smulQ (lagrangeWeight a (j + 1)) (CommQAlg.add _ _) = _
    rw [CommQAlg.smulQ_add]
    apply add_eq_congr
    · -- First term: `c_{j+1}(a) * ((a - j) * (1-u)^{-(a-j+1)} * E^{j+1}) = C(a, j+1) * ...`
      rw [(FPS.mul_congr (FPS.deriv_oneSubInvPow (a - RatQ.ofNat j)) (FPS.Eqv.refl _)) m,
          FPS.smulQ_mul_left _ _ _ m]
      change CommQAlg.smulQ (lagrangeWeight a (j + 1))
          (CommQAlg.smulQ (a - RatQ.ofNat j)
            (FPS.mul (FPS.oneSubInvPow ((a - RatQ.ofNat j) + 1)) (FPS.pow E (j + 1)) m)) = _
      rw [← CommQAlg.mul_smulQ, RatQ.mul_comm, lagrangeWeight_mul_rem a j]
    · -- Second term: `c_{j+1}(a) * ((1-u)^{-(a-j)} * ((j+1) * E^j * E')) = C(a, j) * (E' * ((1-u)^{-(a-j)} * E^j))`
      rw [(FPS.mul_congr (FPS.Eqv.refl _) (FPS.deriv_pow E j)) m,
          FPS.smulQ_mul_right _ _ _ m]
      change CommQAlg.smulQ (lagrangeWeight a (j + 1))
          (CommQAlg.smulQ (RatQ.ofNat (j + 1))
            (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.mul (FPS.pow E j) (FPS.deriv E)) m)) = _
      rw [← CommQAlg.mul_smulQ, RatQ.mul_comm, lagrangeWeight_mul_index a j]
      apply congrArg (CommQAlg.smulQ (binomQ a j))
      exact ((FPS.mul_assoc _ _ _).symm.trans (FPS.mul_comm _ (FPS.deriv E))) m
  -- Combine RHS sums!
  rw [CommQAlg.smulQ_add, hRHS1, ← CommQAlg.finSum_smulQ]
  have hsum_split :
      CommQAlg.finSum k (fun j => CommQAlg.smulQ (RatQ.ofNat k)
        (CommQAlg.smulQ (lagrangeWeight a (j + 1))
          (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k))) =
      CommQAlg.add
        (CommQAlg.finSum k (fun j =>
          CommQAlg.smulQ (binomQ a (j + 1))
            (FPS.mul (FPS.oneSubInvPow ((a - RatQ.ofNat j) + 1)) (FPS.pow E (j + 1)) m)))
        (CommQAlg.finSum k (fun j =>
          CommQAlg.smulQ (binomQ a j)
            (FPS.mul (FPS.deriv E) (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E j)) m))) := by
    rw [← CommQAlg.finSum_add]
    exact CommQAlg.finSum_congr (fun j _ => hterm_deriv j)
  rw [hsum_split, ← CommQAlg.add_assoc]
  -- Now expand LHS: `Φ' = (1-u)^{-2} + E'`, so `mul Φ' (Φ^a) m = mul (1-u)^{-2} (Φ^a) m + mul E' (Φ^a) m`!
  have hdΦ : FPS.Eqv (FPS.deriv Φ) (FPS.add (FPS.oneSubInvPow 2) (FPS.deriv E)) := by
    refine (FPS.deriv_add (FPS.oneSubInvPow 1) E).trans (FPS.add_congr ?_ (FPS.Eqv.refl _))
    refine (FPS.deriv_oneSubInvPow 1).trans ?_
    intro n
    have h12 : (1 : RatQ) + 1 = 2 := by decide
    change CommQAlg.smulQ 1 (FPS.oneSubInvPow (1 + 1) n) = FPS.oneSubInvPow 2 n
    rw [h12, CommQAlg.one_smulQ]
  rw [((FPS.mul_congr hdΦ (FPS.Eqv.refl _)).trans (FPS.right_distrib _ _ _)) m]
  apply add_eq_congr
  · -- First part: `mul (1-u)^{-2} (Φ^a) m = (1-u)^{-(a+2)} m + ∑_{j=0}^{m} C(a, j+1) [(1-u)^{-(a-j+1)} E^{j+1}] m`!
    -- Expand `mul (1-u)^{-2} (Φ^a) m` using `rpowFPS_oneSubInv_add_coeff` with `N = k + 1 = m + 2`:
    have hexp1 : FPS.mul (FPS.oneSubInvPow 2) (FPS.rpowFPS a Φ) m =
        CommQAlg.finSum (m + 2) (fun j =>
          CommQAlg.smulQ (binomQ a j)
            (FPS.mul (FPS.oneSubInvPow ((a - RatQ.ofNat j) + 2)) (FPS.pow E j) m)) := by
      change CommQAlg.finSum (m + 1) (fun i =>
          CommQAlg.mul (FPS.oneSubInvPow 2 i) (FPS.rpowFPS a Φ (m - i))) = _
      have hstep : CommQAlg.finSum (m + 1) (fun i =>
          CommQAlg.mul (FPS.oneSubInvPow 2 i) (FPS.rpowFPS a Φ (m - i))) =
          CommQAlg.finSum (m + 1) (fun i =>
            CommQAlg.finSum (m + 2) (fun j =>
              CommQAlg.smulQ (binomQ a j)
                (CommQAlg.mul (FPS.oneSubInvPow 2 i)
                  (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E j) (m - i))))) := by
        apply CommQAlg.finSum_congr
        intro i _
        have hmi : (m - i) + 1 ≤ m + 2 := Nat.le_trans (Nat.succ_le_succ (Nat.sub_le m i)) (Nat.le_succ (m + 1))
        rw [rpowFPS_oneSubInv_add_coeff a E hE0 hmi, CommQAlg.mul_finSum]
        apply CommQAlg.finSum_congr
        intro j _
        exact CommQAlg.smulQ_mul_right (binomQ a j) _ _
      rw [hstep, CommQAlg.finSum_swap]
      apply CommQAlg.finSum_congr
      intro j _
      rw [CommQAlg.finSum_smulQ]
      apply congrArg (CommQAlg.smulQ (binomQ a j))
      have hcomb : FPS.Eqv
          (FPS.mul (FPS.oneSubInvPow 2) (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E j)))
          (FPS.mul (FPS.oneSubInvPow ((a - RatQ.ofNat j) + 2)) (FPS.pow E j)) := by
        refine (FPS.mul_assoc _ _ _).symm.trans (FPS.mul_congr ?_ (FPS.Eqv.refl _))
        rw [RatQ.add_comm (a - RatQ.ofNat j) 2]
        exact FPS.oneSubInvPow_add (R := R) 2 (a - RatQ.ofNat j)
      exact hcomb m
    rw [hexp1]
    -- Split `j = 0` from `j = 1 .. m+1` via `finSum_split 1 (m + 1)`:
    have h1k : 1 + k = m + 2 := Nat.add_comm 1 (m + 1)
    rw [← h1k, CommQAlg.finSum_split 1 k]
    apply add_eq_congr
    · -- `j = 0` term:
      rw [CommQAlg.finSum_succ 0, CommQAlg.finSum_zero, CommQAlg.zero_add]
      have hb0 : binomQ a 0 = 1 := by change 1 * RatQ.inv (RatQ.ofNat 1) = 1; decide
      have ha0 : a - RatQ.ofNat 0 = a := by change a + (-0) = a; rw [RatQ.neg_zero, RatQ.add_zero]
      rw [hb0, ha0, CommQAlg.one_smulQ]
      exact FPS.mul_one (FPS.oneSubInvPow (a + 2)) m
    · -- `j = 1 + i` (`i = 0 .. m`): `(a - (i + 1)) + 2 = (a - i) + 1`!
      apply CommQAlg.finSum_congr
      intro i _
      have hi1 : 1 + i = i + 1 := Nat.add_comm 1 i
      rw [hi1]
      have hexp_eq : (a - RatQ.ofNat (i + 1)) + 2 = (a - RatQ.ofNat i) + 1 := by
        have h1i : RatQ.ofNat (i + 1) = RatQ.ofNat i + 1 := RatQ.ofNat_add i 1
        rw [h1i]
        have hneg : -(RatQ.ofNat i + 1) = (-RatQ.ofNat i) + (-1) := by
          have hadd : (RatQ.ofNat i + 1) + ((-RatQ.ofNat i) + (-1)) = 0 := by
            calc
              (RatQ.ofNat i + 1) + ((-RatQ.ofNat i) + (-1))
                  = (RatQ.ofNat i + (-RatQ.ofNat i)) + (1 + (-1)) := by
                    simp only [RatQ.add_assoc, ratQ_add_left_comm]
              _ = 0 + 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel]
              _ = 0 := RatQ.zero_add 0
          calc
            -(RatQ.ofNat i + 1) = -(RatQ.ofNat i + 1) + 0 := (RatQ.add_zero _).symm
            _ = -(RatQ.ofNat i + 1) + ((RatQ.ofNat i + 1) + ((-RatQ.ofNat i) + (-1))) := by rw [hadd]
            _ = (-(RatQ.ofNat i + 1) + (RatQ.ofNat i + 1)) + ((-RatQ.ofNat i) + (-1)) := (RatQ.add_assoc _ _ _).symm
            _ = 0 + ((-RatQ.ofNat i) + (-1)) := by rw [RatQ.neg_add_cancel]
            _ = (-RatQ.ofNat i) + (-1) := RatQ.zero_add _
        have h21 : (2 : RatQ) = 1 + 1 := by decide
        change (a + (-(RatQ.ofNat i + 1))) + 2 = (a + (-RatQ.ofNat i)) + 1
        rw [hneg, h21]
        calc
          (a + ((-RatQ.ofNat i) + (-1))) + (1 + 1)
              = (a + (-RatQ.ofNat i)) + (((-1) + 1) + 1) := by simp only [RatQ.add_assoc]
          _ = (a + (-RatQ.ofNat i)) + (0 + 1) := by rw [RatQ.neg_add_cancel]
          _ = (a + (-RatQ.ofNat i)) + 1 := by rw [RatQ.zero_add]
      rw [hexp_eq]
  · -- Second part: `mul E' (Φ^a) m = ∑_{j=0}^{m} C(a, j) [E' * ((1-u)^{-(a-j)} E^j)] m`!
    change CommQAlg.finSum (m + 1) (fun i =>
        CommQAlg.mul (FPS.deriv E i) (FPS.rpowFPS a Φ (m - i))) = _
    have hstep : CommQAlg.finSum (m + 1) (fun i =>
        CommQAlg.mul (FPS.deriv E i) (FPS.rpowFPS a Φ (m - i))) =
        CommQAlg.finSum (m + 1) (fun i =>
          CommQAlg.finSum k (fun j =>
            CommQAlg.smulQ (binomQ a j)
              (CommQAlg.mul (FPS.deriv E i)
                (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E j) (m - i))))) := by
      apply CommQAlg.finSum_congr
      intro i _
      have hmi : (m - i) + 1 ≤ k := Nat.succ_le_succ (Nat.sub_le m i)
      rw [rpowFPS_oneSubInv_add_coeff a E hE0 hmi, CommQAlg.mul_finSum]
      apply CommQAlg.finSum_congr
      intro j _
      exact CommQAlg.smulQ_mul_right (binomQ a j) _ _
    rw [hstep, CommQAlg.finSum_swap]
    apply CommQAlg.finSum_congr
    intro j _
    rw [CommQAlg.finSum_smulQ]
    rfl

/-- Helper: if `VanishesBelow g E`, then `mul f (pow E j) k = 0` whenever `k < j * g`. -/
theorem mul_pow_vanishes_of_gap {g : Nat} {E : FPS R} (hE : FPS.VanishesBelow g E)
    (f : FPS R) (j k : Nat) (hkg : k < j * g) :
    FPS.mul f (FPS.pow E j) k = CommQAlg.zero := by
  have hpow : FPS.VanishesBelow (j * g) (FPS.pow E j) := FPS.vanishesBelow_pow hE j
  have h0 : FPS.VanishesBelow 0 f := fun _ h => False.elim (Nat.not_lt_zero _ h)
  have hmul : FPS.VanishesBelow (0 + j * g) (FPS.mul f (FPS.pow E j)) :=
    FPS.vanishesBelow_mul h0 hpow
  rw [Nat.zero_add] at hmul
  exact hmul k hkg

/-- **Theorem 1(b-trunc) — Truncated Spectral-Gap Sum (summing only `j = 1 .. ⌊k / g⌋`):**
    If `VanishesBelow g E` with `g ≥ 1`, then all terms with `j + 1 > k / g` vanish! -/
theorem lagrangeFlow_gap_truncated (r : RatQ) (g : Nat) (hg : 1 ≤ g)
    (E : FPS R) (hE : FPS.VanishesBelow g E) (m : Nat) :
    let k := m + 1
    let a := r * RatQ.ofNat k
    let Φ := FPS.add (FPS.oneSubInvPow 1) E
    lagrangeFlow r Φ k =
      CommQAlg.add
        (CommQAlg.smulQ (fussCatalan r k) CommQAlg.one)
        (CommQAlg.finSum (k / g) (fun j =>
          CommQAlg.smulQ (lagrangeWeight a (j + 1))
            (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k))) := by
  intro k a Φ
  have hE0 : E 0 = CommQAlg.zero := hE 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
  rw [lagrangeFlow_binomial_expansion r E hE0 m]
  apply congrArg (CommQAlg.add (CommQAlg.smulQ (fussCatalan r k) CommQAlg.one))
  -- Split `finSum k` at `k / g` (since `k / g ≤ k` for `g ≥ 1`):
  have hle : k / g ≤ k := Nat.div_le_self k g
  have hsplit : k / g + (k - k / g) = k := Nat.add_sub_of_le hle
  change CommQAlg.finSum k (fun j =>
      CommQAlg.smulQ (lagrangeWeight a (j + 1))
        (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k)) =
    CommQAlg.finSum (k / g) (fun j =>
      CommQAlg.smulQ (lagrangeWeight a (j + 1))
        (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k))
  have hsp := CommQAlg.finSum_split (k / g) (k - k / g) (fun j =>
      CommQAlg.smulQ (lagrangeWeight a (j + 1))
        (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat j)) (FPS.pow E (j + 1)) k))
  rw [hsplit] at hsp
  have htail : CommQAlg.finSum (k - k / g) (fun i =>
      CommQAlg.smulQ (lagrangeWeight a ((k / g + i) + 1))
        (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat (k / g + i))) (FPS.pow E ((k / g + i) + 1)) k)) =
      CommQAlg.zero := by
    have hzero_fn : ∀ i : Nat, i < k - k / g →
        CommQAlg.smulQ (lagrangeWeight a ((k / g + i) + 1))
          (FPS.mul (FPS.oneSubInvPow (a - RatQ.ofNat (k / g + i))) (FPS.pow E ((k / g + i) + 1)) k) =
        CommQAlg.zero := by
      intro i _
      have hg0 : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one hg
      have hdiv_lt : k < (k / g + 1) * g := by
        have hdm := Nat.div_add_mod k g
        have hmod : k % g < g := Nat.mod_lt k hg0
        calc
          k = g * (k / g) + k % g := hdm.symm
          _ < g * (k / g) + g := Nat.add_lt_add_left hmod (g * (k / g))
          _ = (k / g) * g + 1 * g := by rw [Nat.mul_comm g (k / g), Nat.one_mul]
          _ = (k / g + 1) * g := (Nat.add_mul (k / g) 1 g).symm
      have hmul_le : (k / g + 1) * g ≤ (k / g + i + 1) * g :=
        Nat.mul_le_mul_right g (Nat.succ_le_succ (Nat.le_add_right (k / g) i))
      have hkg : k < (k / g + i + 1) * g := Nat.lt_of_lt_of_le hdiv_lt hmul_le
      rw [mul_pow_vanishes_of_gap hE _ (k / g + i + 1) k hkg, CommQAlg.smulQ_zero]
    exact (CommQAlg.finSum_congr hzero_fn).trans (CommQAlg.finSum_zero_fn _)
  rw [hsp, htail, CommQAlg.add_zero]

/-- **Theorem 1(c-i) — Zero-Defect Window (`1 ≤ k < g`):**
    Pure Fuss–Catalan numbers: `(ℒ_r Φ)_k = C_k^{(r+1)} · 1`. -/
theorem lagrangeFlow_zero_defect_window (r : RatQ) {g : Nat} (hg : 1 ≤ g)
    (E : FPS R) (hE : FPS.VanishesBelow g E) {m : Nat} (hkg : m + 1 < g) :
    lagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) E) (m + 1) =
      CommQAlg.smulQ (fussCatalan r (m + 1)) CommQAlg.one := by
  rw [lagrangeFlow_gap_truncated r g hg E hE m]
  have hdiv0 : (m + 1) / g = 0 := Nat.div_eq_of_lt hkg
  rw [hdiv0, CommQAlg.finSum_zero, CommQAlg.add_zero]

/-- **Theorem 1(c-ii) — Strictly Linear Universality Window (`g ≤ k < 2g`):**
    `(ℒ_r Φ)_k = C_k^{(r+1)} · 1 + [u^k]((1 - u)^{-rk} · E)`. -/
theorem lagrangeFlow_linear_window (r : RatQ) {g : Nat} (hg : 1 ≤ g)
    (E : FPS R) (hE : FPS.VanishesBelow g E) {m : Nat}
    (hlo : g ≤ m + 1) (hhi : m + 1 < 2 * g) :
    lagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) E) (m + 1) =
      CommQAlg.add
        (CommQAlg.smulQ (fussCatalan r (m + 1)) CommQAlg.one)
        (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat (m + 1))) E (m + 1)) := by
  rw [lagrangeFlow_gap_truncated r g hg E hE m]
  have hg0 : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one hg
  have hdiv1 : (m + 1) / g = 1 := by
    have hge1 : 1 ≤ (m + 1) / g := by
      rw [Nat.le_div_iff_mul_le hg0, Nat.one_mul]; exact hlo
    have hlt2 : (m + 1) / g < 2 := by
      rw [Nat.div_lt_iff_lt_mul hg0]; exact hhi
    cases Nat.lt_or_eq_of_le hge1 with
    | inl h1lt =>
      exact False.elim (Nat.not_lt.mpr (Nat.succ_le_of_lt h1lt) hlt2)
    | inr h1eq => exact h1eq.symm
  rw [hdiv1, CommQAlg.finSum_succ 0, CommQAlg.finSum_zero, CommQAlg.zero_add]
  have hc1 : lagrangeWeight (r * RatQ.ofNat (m + 1)) 1 = 1 := by
    change 1 * RatQ.inv (RatQ.ofNat 1) = 1; decide
  have ha0 : r * RatQ.ofNat (m + 1) - RatQ.ofNat 0 = r * RatQ.ofNat (m + 1) := by
    change r * RatQ.ofNat (m + 1) + (-0) = r * RatQ.ofNat (m + 1)
    rw [RatQ.neg_zero, RatQ.add_zero]
  rw [hc1, ha0, CommQAlg.one_smulQ]
  exact congrArg (CommQAlg.add _) (FPS.mul_congr (FPS.Eqv.refl _) (FPS.pow_one E) (m + 1))

/-- Leading coefficient of `pow E j` at `j * g` when `VanishesBelow g E`:
    `pow E j (j * g) = CommQAlg.pow (E g) j`. -/
theorem pow_leading_coeff {g : Nat} {E : FPS R} (hE : FPS.VanishesBelow g E) (j : Nat) :
    FPS.pow E j (j * g) = CommQAlg.pow (E g) j := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]; rfl
  | succ j ih =>
    have hmul : (j + 1) * g = g + j * g := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul]
    change CommQAlg.finSum (g + j * g + 1)
        (fun i => CommQAlg.mul (E i) (FPS.pow E j ((g + j * g) - i))) =
      CommQAlg.mul (E g) (CommQAlg.pow (E g) j)
    have hg_lt : g < g + j * g + 1 := Nat.lt_succ_of_le (Nat.le_add_right g (j * g))
    rw [CommQAlg.finSum_single hg_lt]
    · rw [Nat.add_sub_cancel_left, ih]
    · intro i hi hne
      cases Nat.lt_or_gt_of_ne hne with
      | inl hilt =>
        rw [hE i hilt, CommQAlg.zero_mul]
      | inr higt =>
        have hsub_lt : (g + j * g) - i < j * g := by
          have hi_ge : g + 1 ≤ i := higt
          have h1 : (g + j * g) - i ≤ (g + j * g) - (g + 1) := Nat.sub_le_sub_left hi_ge (g + j * g)
          have h2 : (g + j * g) - (g + 1) < j * g := by
            cases hjg : j * g with
            | zero =>
              have hcon : i < g + 1 := by
                have hhi := hi; rw [hjg, Nat.add_zero] at hhi; exact hhi
              exact False.elim (Nat.not_lt.mpr hi_ge hcon)
            | succ t =>
              have heq : (g + (t + 1)) - (g + 1) = t := by
                rw [← Nat.add_assoc, Nat.add_comm g t, Nat.add_assoc, Nat.add_sub_cancel]
              rw [heq]
              exact Nat.lt_succ_self t
          exact Nat.lt_of_le_of_lt h1 h2
        rw [FPS.vanishesBelow_pow hE j _ hsub_lt, CommQAlg.mul_zero]

/-- Leading coefficient of `mul f (pow E j)` at `j * g` when `f 0 = 1` and `VanishesBelow g E`:
    `mul f (pow E j) (j * g) = CommQAlg.pow (E g) j`. -/
theorem mul_pow_leading_coeff {g : Nat} {E f : FPS R}
    (hE : FPS.VanishesBelow g E) (hf0 : f 0 = CommQAlg.one) (j : Nat) :
    FPS.mul f (FPS.pow E j) (j * g) = CommQAlg.pow (E g) j := by
  change CommQAlg.finSum (j * g + 1) (fun i => CommQAlg.mul (f i) (FPS.pow E j (j * g - i))) = _
  rw [CommQAlg.finSum_single (m := 0) (Nat.succ_pos (j * g))]
  · rw [Nat.sub_zero, hf0, CommQAlg.one_mul, pow_leading_coeff hE j]
  · intro i hi hne
    have hipos : 0 < i := Nat.pos_of_ne_zero hne
    cases hjg : j * g with
    | zero =>
      rw [hjg] at hi
      exact False.elim (hne (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)))
    | succ t =>
      have hsub : Nat.succ t - i < j * g := by
        rw [hjg]; exact Nat.sub_lt (Nat.succ_pos t) hipos
      rw [FPS.vanishesBelow_pow hE j (Nat.succ t - i) hsub, CommQAlg.mul_zero]

/-- **Theorem 1(c-iii) — Exact Quadratic Onset at `k = 2g`:**
    `(ℒ_r Φ)_{2g} = C_{2g}^{(r+1)} · 1 + [u^{2g}]((1 - u)^{-2rg} E) + (g · r) · (E g)^2`. -/
theorem lagrangeFlow_quadratic_onset (r : RatQ) {g : Nat} (hg : 1 ≤ g)
    (E : FPS R) (hE : FPS.VanishesBelow g E) :
    let k := 2 * g
    lagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) E) k =
      CommQAlg.add
        (CommQAlg.add
          (CommQAlg.smulQ (fussCatalan r k) CommQAlg.one)
          (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat k)) E k))
        (CommQAlg.smulQ (RatQ.ofNat g * r) (CommQAlg.mul (E g) (E g))) := by
  intro k
  have hk_pos : 0 < k := by
    have hg0 : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one hg
    exact Nat.mul_pos (Nat.succ_pos 1) hg0
  have hkm : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
  have hdiv2 : k / g = 2 := by
    have hg0 : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one hg
    exact Nat.mul_div_cancel 2 hg0
  have hmain := lagrangeFlow_gap_truncated r g hg E hE (k - 1)
  dsimp only at hmain
  rw [hkm, hdiv2] at hmain
  rw [hmain, CommQAlg.finSum_succ 1, CommQAlg.finSum_succ 0, CommQAlg.finSum_zero, CommQAlg.zero_add,
      ← CommQAlg.add_assoc]
  apply add_eq_congr
  · apply congrArg (CommQAlg.add _)
    have hc1 : lagrangeWeight (r * RatQ.ofNat k) 1 = 1 := by
      change 1 * RatQ.inv (RatQ.ofNat 1) = 1; decide
    have ha0 : r * RatQ.ofNat k - RatQ.ofNat 0 = r * RatQ.ofNat k := by
      change r * RatQ.ofNat k + (-0) = r * RatQ.ofNat k; rw [RatQ.neg_zero, RatQ.add_zero]
    rw [hc1, ha0, CommQAlg.one_smulQ]
    exact FPS.mul_congr (FPS.Eqv.refl _) (FPS.pow_one E) k
  · -- Quadratic term `j = 1`: `c_2(2gr) = (2gr)/2 = g * r`, coefficient is `(E g)^2`!
    have hcoeff : FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat k - RatQ.ofNat 1)) (FPS.pow E 2) (2 * g) =
        CommQAlg.mul (E g) (E g) := by
      have h := mul_pow_leading_coeff hE (FPS.oneSubInvPow_zero_at (r * RatQ.ofNat k - RatQ.ofNat 1)) 2
      exact h.trans (by
        change CommQAlg.mul (E g) (CommQAlg.mul (E g) CommQAlg.one) = CommQAlg.mul (E g) (E g)
        rw [CommQAlg.mul_one])
    have hc2 : lagrangeWeight (r * RatQ.ofNat (2 * g)) 2 = RatQ.ofNat g * r := by
      change (1 * (r * RatQ.ofNat (2 * g) - RatQ.ofNat 0)) * RatQ.inv (RatQ.ofNat 2) = RatQ.ofNat g * r
      have h2g : RatQ.ofNat (2 * g) = RatQ.ofNat 2 * RatQ.ofNat g := RatQ.ofNat_mul 2 g
      have hsub0 : r * RatQ.ofNat (2 * g) - RatQ.ofNat 0 = r * RatQ.ofNat (2 * g) := by
        change r * RatQ.ofNat (2 * g) + (-0) = r * RatQ.ofNat (2 * g); rw [RatQ.neg_zero, RatQ.add_zero]
      rw [hsub0, RatQ.one_mul, h2g]
      calc
        r * (RatQ.ofNat 2 * RatQ.ofNat g) * RatQ.inv (RatQ.ofNat 2)
            = (RatQ.ofNat 2 * RatQ.inv (RatQ.ofNat 2)) * (RatQ.ofNat g * r) := by
              simp only [RatQ.mul_assoc, RatQ.mul_comm]
        _ = 1 * (RatQ.ofNat g * r) := by rw [RatQ.ofNat_mul_inv 2 (Nat.succ_pos 1)]
        _ = RatQ.ofNat g * r := RatQ.one_mul _
    rw [hcoeff, hc2]

/-- **Corollary (Gap `g = 3`, `k = 6`):** The Burgers quadratic harmonic is `+3r · e_3^2`,
    which vanishes over `ℚ` if and only if `r = 0`! -/
theorem lagrangeFlow_gap3_k6 (r : RatQ) (E : FPS R) (hE : FPS.VanishesBelow 3 E) :
    lagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) E) 6 =
      CommQAlg.add
        (CommQAlg.add
          (CommQAlg.smulQ (fussCatalan r 6) CommQAlg.one)
          (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 6)) E 6))
        (CommQAlg.smulQ (RatQ.ofNat 3 * r) (CommQAlg.mul (E 3) (E 3))) :=
  lagrangeFlow_quadratic_onset r (Nat.succ_le_succ (Nat.zero_le 2)) E hE

theorem gap3_quadratic_coeff_eq_zero_iff (r : RatQ) :
    RatQ.ofNat 3 * r = 0 ↔ r = 0 := by
  constructor
  · intro h
    have hinv := congrArg (fun z => RatQ.inv (RatQ.ofNat 3) * z) h
    rw [← RatQ.mul_assoc, RatQ.ofNat_inv_mul 3 (Nat.succ_pos 2), RatQ.one_mul, RatQ.mul_zero] at hinv
    exact hinv
  · intro h; rw [h, RatQ.mul_zero]

/-- **Theorem 1(c-iv) — Exact Cubic Harmonic Onset at `g = 3, k = 9`:**
    The cubic coefficient of `(E 3)^3` in `(ℒ_r Φ)_9` is `c_3(9r) = 3r(9r - 1) / 2`. -/
theorem lagrangeFlow_gap3_k9 (r : RatQ) (E : FPS R) (hE : FPS.VanishesBelow 3 E) :
    let Φ := FPS.add (FPS.oneSubInvPow 1) E
    lagrangeFlow r Φ 9 =
      CommQAlg.add
        (CommQAlg.add
          (CommQAlg.add
            (CommQAlg.smulQ (fussCatalan r 9) CommQAlg.one)
            (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 9)) E 9))
          (CommQAlg.smulQ (lagrangeWeight (r * RatQ.ofNat 9) 2)
            (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 9 - 1)) (FPS.pow E 2) 9)))
        (CommQAlg.smulQ (RatQ.ofFrac 3 2 * r * (RatQ.ofNat 9 * r - 1))
          (CommQAlg.pow (E 3) 3)) := by
  intro Φ
  have hmain := lagrangeFlow_gap_truncated r 3 (Nat.succ_le_succ (Nat.zero_le 2)) E hE 8
  have hdiv3 : 9 / 3 = 3 := rfl
  change lagrangeFlow r Φ 9 = _
  rw [hmain]
  rw [hdiv3, CommQAlg.finSum_succ 2, CommQAlg.finSum_succ 1, CommQAlg.finSum_succ 0,
      CommQAlg.finSum_zero, CommQAlg.zero_add, ← CommQAlg.add_assoc, ← CommQAlg.add_assoc]
  apply add_eq_congr
  · apply add_eq_congr
    · apply congrArg (CommQAlg.add _)
      have hc1 : lagrangeWeight (r * RatQ.ofNat 9) 1 = 1 := by
        change 1 * RatQ.inv (RatQ.ofNat 1) = 1; decide
      have ha0 : r * RatQ.ofNat 9 - RatQ.ofNat 0 = r * RatQ.ofNat 9 := by
        change r * RatQ.ofNat 9 + (-0) = r * RatQ.ofNat 9; rw [RatQ.neg_zero, RatQ.add_zero]
      rw [hc1, ha0, CommQAlg.one_smulQ]
      exact FPS.mul_congr (FPS.Eqv.refl _) (FPS.pow_one E) 9
    · rfl
  · -- Cubic term `j = 2`: `c_3(9r) = (9r)(9r - 1)/6 = (3/2) r (9r - 1)` and coefficient is `(E 3)^3`!
    have hcoeff : FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 9 - RatQ.ofNat 2)) (FPS.pow E 3) 9 =
        CommQAlg.pow (E 3) 3 :=
      mul_pow_leading_coeff hE (FPS.oneSubInvPow_zero_at _) 3
    have hc3 : lagrangeWeight (r * RatQ.ofNat 9) 3 = RatQ.ofFrac 3 2 * r * (RatQ.ofNat 9 * r - 1) := by
      change (1 * (r * RatQ.ofNat 9 - RatQ.ofNat 0) * (r * RatQ.ofNat 9 - RatQ.ofNat 1)) *
          RatQ.inv (RatQ.ofNat 6) = RatQ.ofFrac 3 2 * r * (RatQ.ofNat 9 * r - 1)
      have hsub0 : r * RatQ.ofNat 9 - RatQ.ofNat 0 = r * RatQ.ofNat 9 := by
        change r * RatQ.ofNat 9 + (-0) = r * RatQ.ofNat 9; rw [RatQ.neg_zero, RatQ.add_zero]
      have h96 : RatQ.ofNat 9 * RatQ.inv (RatQ.ofNat 6) = RatQ.ofFrac 3 2 := by decide
      rw [hsub0, RatQ.one_mul, RatQ.mul_comm r (RatQ.ofNat 9)]
      calc
        (RatQ.ofNat 9 * r * (RatQ.ofNat 9 * r - RatQ.ofNat 1)) * RatQ.inv (RatQ.ofNat 6)
            = (RatQ.ofNat 9 * RatQ.inv (RatQ.ofNat 6)) * r * (RatQ.ofNat 9 * r - 1) := by
              have h1 : RatQ.ofNat 1 = 1 := rfl
              rw [h1]
              simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
        _ = RatQ.ofFrac 3 2 * r * (RatQ.ofNat 9 * r - 1) := by rw [h96]
    rw [hcoeff, hc3]

end LagrangeBurgers

end AllRFussCatalan

end
