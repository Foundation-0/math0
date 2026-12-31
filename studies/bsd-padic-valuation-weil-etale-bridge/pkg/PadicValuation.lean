import Init

/-!
# Exact p-adic valuations and the BSD quotient splitting

Pure-`Init` formalization of the exact valuation algebra behind the strong BSD
quotient for ranks `r ≥ 2`.  Nothing here uses Mathlib: the valuation is defined
by structural recursion on an explicit fuel counter, so every concrete instance
is kernel-decidable, and every identity is proved from `Init` lemmas only.

Notation (matching the stage reports): for a prime `p`,
`B_p = v_p(∏ c_ℓ) − 2·v_p(|tors|)`, `x_p = v_p(|Ш|)` and the arithmetic target is
`v_p(A) = B_p + x_p` where `A = |Ш|·∏c_ℓ/|tors|²`.
-/

namespace BsdValuationBridge

/-! ## 1. The valuation function -/

/-- Fuel-bounded valuation core: `vpGo p fuel m` counts how many times `p`
divides `m`, at most `fuel` times.  Structural recursion on `fuel` makes every
concrete value computable by `decide`. -/
def vpGo (p fuel m : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 => if p ∣ m then vpGo p fuel (m / p) + 1 else 0

/-- The p-adic valuation of `m` (convention: `vp p 0 = 0`).  The fuel `m + 1`
always suffices because each division at least halves `m` when `2 ≤ p`. -/
def vp (p m : Nat) : Nat := vpGo p (m + 1) m

theorem vpGo_zero (p m : Nat) : vpGo p 0 m = 0 := rfl

theorem vpGo_succ (p fuel m : Nat) :
    vpGo p (fuel + 1) m = if p ∣ m then vpGo p fuel (m / p) + 1 else 0 := rfl

theorem vp_eq (p m : Nat) : vp p m = vpGo p (m + 1) m := rfl

/-! ### Specification: `p ^ vp p m ∣ m` -/

theorem vpGo_spec (p m fuel : Nat) (hp : 2 ≤ p) (hm : 0 < m) :
    p ^ vpGo p fuel m ∣ m := by
  induction fuel generalizing m with
  | zero => rw [vpGo_zero, Nat.pow_zero]; exact Nat.one_dvd _
  | succ fuel ih =>
    rw [vpGo_succ]
    split
    · next hdiv =>
      have hm' : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdiv) (by omega)
      have h := ih (m / p) hm'
      rw [Nat.pow_succ]
      have hgoal : p ^ vpGo p fuel (m / p) * p ∣ (m / p) * p :=
        Nat.mul_dvd_mul h (Nat.dvd_refl p)
      rwa [Nat.div_mul_cancel hdiv] at hgoal
    · next hnd => simp

theorem vp_spec (p m : Nat) (hp : 2 ≤ p) (hm : 0 < m) : p ^ vp p m ∣ m := by
  rw [vp_eq]
  exact vpGo_spec p m (m + 1) hp hm

/-! ### Maximality: `p ^ (vp p m + 1) ∤ m` (needs enough fuel) -/

theorem vpGo_max (p m fuel : Nat) (hp : 2 ≤ p) (hm : 0 < m) (hfuel : m ≤ fuel) :
    ¬ p ^ (vpGo p fuel m + 1) ∣ m := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    rw [vpGo_succ]
    split
    · next hdiv =>
      have hpm : p ≤ m := Nat.le_of_dvd hm hdiv
      have hm' : 0 < m / p := Nat.div_pos hpm (by omega)
      have hle : m / p ≤ fuel := by
        by_cases hf : 1 ≤ fuel
        · have hhalf : m / p ≤ m / 2 := Nat.div_le_div_left (by omega) (by omega)
          omega
        · have hm1 : m ≤ 1 := by omega
          omega
      intro hbad
      rw [Nat.pow_succ] at hbad
      have hbad' : p ^ (vpGo p fuel (m / p) + 1) * p ∣ (m / p) * p := by
        rwa [Nat.div_mul_cancel hdiv]
      have hbad'' : p * p ^ (vpGo p fuel (m / p) + 1) ∣ p * (m / p) := by
        simpa [Nat.mul_comm] using hbad'
      have hcancel : p ^ (vpGo p fuel (m / p) + 1) ∣ m / p :=
        Nat.dvd_of_mul_dvd_mul_left (by omega) hbad''
      exact ih (m / p) hm' hle hcancel
    · next hnd =>
      simp
      intro h1
      exact hnd h1

theorem vp_max (p m : Nat) (hp : 2 ≤ p) (hm : 0 < m) : ¬ p ^ (vp p m + 1) ∣ m := by
  rw [vp_eq]
  exact vpGo_max p m (m + 1) hp hm (by omega)

/-- Any power dividing `m` is bounded by the valuation. -/
theorem le_vp_of_dvd (p m k : Nat) (hp : 2 ≤ p) (hm : 0 < m) (h : p ^ k ∣ m) :
    k ≤ vp p m := by
  apply Nat.le_of_not_gt
  intro hlt
  have hk : vp p m + 1 ≤ k := by omega
  have hpow : p ^ (vp p m + 1) ∣ p ^ k := Nat.pow_dvd_pow p hk
  exact vp_max p m hp hm (Nat.dvd_trans hpow h)

/-! ### Multiplicativity under Euclid's property -/

/-- Euclid's property, taken as an explicit hypothesis (Pure `Init` has no
`Nat.Prime`): `p` is prime in the sense that `p ∣ a*b` forces `p ∣ a` or `p ∣ b`. -/
def Euclid (p : Nat) : Prop := ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Strip the maximal `p`-power from `a`: `a = p^(vp p a) * a'` with `p ∤ a'`. -/
theorem strip_factor (p a : Nat) (hp : 2 ≤ p) (ha : 0 < a) :
    ∃ a' : Nat, a = p ^ vp p a * a' ∧ ¬ p ∣ a' := by
  refine ⟨a / p ^ vp p a, (Nat.mul_div_cancel' (vp_spec p a hp ha)).symm, ?_⟩
  intro hpa
  have heq : a = p ^ vp p a * (a / p ^ vp p a) :=
    (Nat.mul_div_cancel' (vp_spec p a hp ha)).symm
  have hs : p ^ vp p a * p ∣ p ^ vp p a * (a / p ^ vp p a) :=
    Nat.mul_dvd_mul (Nat.dvd_refl _) hpa
  rw [← heq] at hs
  have hs' : p ^ (vp p a + 1) ∣ a := by
    rw [Nat.pow_succ]
    exact hs
  exact vp_max p a hp ha hs'

/-- Overdivision is impossible: if `a = p^e * a'` with `p ∤ a'` and
`b = p^f * b'` with `p ∤ b'`, then `p^(e+f+1) ∤ a*b` (uses Euclid's property). -/
theorem no_overdivide (p a b a' b' e f : Nat) (hp : 2 ≤ p) (hE : Euclid p)
    (ha : a = p ^ e * a') (hb : b = p ^ f * b')
    (hna' : ¬ p ∣ a') (hnb' : ¬ p ∣ b')
    (hdiv : p ^ (e + f + 1) ∣ a * b) : False := by
  rw [ha, hb] at hdiv
  have hshape : p ^ e * a' * (p ^ f * b') = p ^ (e + f) * (a' * b') := by
    rw [Nat.pow_add]
    ac_rfl
  rw [hshape] at hdiv
  rw [Nat.pow_succ] at hdiv
  have hcancel : p ∣ a' * b' :=
    (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega))).mp hdiv
  rcases hE _ _ hcancel with (h | h)
  · exact hna' h
  · exact hnb' h

theorem vp_mul (p a b : Nat) (hp : 2 ≤ p) (hE : Euclid p) (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hle : vp p a + vp p b ≤ vp p (a * b) := by
    have h1 : p ^ vp p a ∣ a := vp_spec p a hp ha
    have h2 : p ^ vp p b ∣ b := vp_spec p b hp hb
    have h12 : p ^ (vp p a + vp p b) ∣ a * b := by
      rw [Nat.pow_add]
      exact Nat.mul_dvd_mul h1 h2
    exact le_vp_of_dvd p (a * b) (vp p a + vp p b) hp hab h12
  have hge : vp p (a * b) ≤ vp p a + vp p b := by
    apply Nat.le_of_not_gt
    intro hlt
    have hgpos : vp p a + vp p b + 1 ≤ vp p (a * b) := by omega
    have hpow : p ^ (vp p a + vp p b + 1) ∣ p ^ vp p (a * b) :=
      Nat.pow_dvd_pow p hgpos
    have hdiv : p ^ (vp p a + vp p b + 1) ∣ a * b :=
      Nat.dvd_trans hpow (vp_spec p (a * b) hp hab)
    rcases strip_factor p a hp ha with ⟨a', ha_eq, hna'⟩
    rcases strip_factor p b hp hb with ⟨b', hb_eq, hnb'⟩
    exact no_overdivide p a b a' b' (vp p a) (vp p b) hp hE ha_eq hb_eq hna' hnb' hdiv
  omega

/-- Valuation of a pure power. -/
theorem vp_pow (p e : Nat) (hp : 2 ≤ p) (_he : 0 < e) : vp p (p ^ e) = e := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro hlt
    have hle : e + 1 ≤ vp p (p ^ e) := by omega
    have hdiv : p ^ (e + 1) ∣ p ^ e :=
      Nat.dvd_trans (Nat.pow_dvd_pow p hle) (vp_spec p (p ^ e) hp (Nat.pow_pos (by omega)))
    rw [Nat.pow_succ] at hdiv
    have hdiv' : p ^ e * p ∣ p ^ e * 1 := by
      rw [Nat.mul_one]
      exact hdiv
    have hc : p ∣ 1 := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega))).mp hdiv'
    have hp1 : p ≤ 1 := Nat.le_of_dvd (by decide) hc
    omega
  · exact le_vp_of_dvd p (p ^ e) e hp (Nat.pow_pos (by omega)) (Nat.dvd_refl _)

theorem vp_eq_zero_of_not_dvd (p m : Nat) (h : ¬ p ∣ m) : vp p m = 0 := by
  rw [vp_eq, vpGo_succ]
  simp [h]

/-! ### 2. Decided concrete valuations (kernel-computed) -/

section Decided

example : vp 2 12 = 2 := by decide
example : vp 2 14724 = 2 := by decide
example : vp 3 14724 = 2 := by decide
example : vp 409 14724 = 1 := by decide
example : vp 2 1003686 = 1 := by decide
example : vp 3 1003686 = 1 := by decide
example : vp 409 1003686 = 2 := by decide
example : vp 2 5040 = 4 := by decide
example : vp 3 5040 = 2 := by decide
example : vp 5 5040 = 1 := by decide
example : vp 7 5040 = 1 := by decide
example : vp 11 5040 = 0 := by decide
example : vp 2 16 = 4 := by decide
example : vp 3 9 = 2 := by decide
example : vp 5 25 = 2 := by decide
example : vp 7 49 = 2 := by decide
example : vp 2 389 = 0 := by decide
example : vp 2 433 = 0 := by decide
example : vp 2 5077 = 0 := by decide

end Decided

/-! ## 3. The valuation splitting of the BSD quotient (Theorem D(V), sharp form)

All statements are over `Int` exponents, which is where the exact identities
live (valuations of quotients may be negative, e.g. the rank-2 isogeny pair of
conductor 2454 whose second model carries a genuine denominator 2). -/

/-- **Parity law (P).**  Since `x_p = v_p(|Ш|)` is even (Cassels–Tate square
order) and `2t` is even, the valuation `q = x + c − 2t` of the quotient has the
same parity as the total Tamagawa valuation `c`: `q ≡ c (mod 2)`.  This is the
testable parity constraint any proof of rationality `(R)` must satisfy. -/
theorem parity_law (q x c t : Int) (hx : x % 2 = 0) (h : q = x + c - 2 * t) :
    q % 2 = c % 2 := by
  rw [h]
  omega

/-- **Selmer–Sha–torsion rank identity (R-p).**  From the descent sequence
`0 → E(Q)/pE(Q) → Sel_p → Ш[p] → 0`: `s = r + t + σ` with `σ = dim Ш[p]`;
combined with Cassels–Tate evenness of `σ`, the Selmer rank excess over
`r + t` is even. -/
theorem selmer_rank_identity (s r t σ : Int) (h : s = r + t + σ) (hσ : σ % 2 = 0) :
    (s - r - t) % 2 = 0 := by
  rw [h]
  omega

/-- **Denominator bound.**  The negative part of the quotient valuation is
bounded by the torsion cost: if `q = x + c − 2t` with `x ≥ 0` and `c ≥ 0`, then
`q ≥ −2t`. -/
theorem denominator_bound (q x c t : Int) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : q = x + c - 2 * t) : -2 * t ≤ q := by
  rw [h]
  omega

/-- **Conductor-2454 isogeny pair, exact arithmetic exponents at 2.**
Model A: `C = 4`, `t = 2` gives `B₂ = v₂(C) − 2·v₂(t) = 2 − 2 = 0`.
Model B: `C = 2`, `t = 2` gives `B₂ = 1 − 2 = −1`: a genuine denominator 2
under strong BSD.  All inputs are the decided valuations above. -/
theorem conductor2454_modelA_v2 : (0 : Int) = (vp 2 4 : Int) - 2 * (vp 2 2 : Int) := by
  decide

theorem conductor2454_modelB_v2 : (-1 : Int) = (vp 2 2 : Int) - 2 * (vp 2 2 : Int) := by
  decide

/-- The five tested models have arithmetic `v₂` exponents `0, 0, 0, −1, 0`
(389a1, 433a1, 2454A, 2454B, 5077a1), each of the form `B₂ + x₂` with `x₂ = 0`
(certified 2-descent) and `B₂ = v₂(C) − 2·v₂(t)` from the decided table.
Tamagawa products: `C = 1, 1, 4, 2, 1`; torsion orders: `t = 1, 1, 2, 2, 1`. -/
theorem five_models_v2_exponents :
    ((vp 2 1 : Int) - 2 * (vp 2 1 : Int) = 0) ∧
    ((vp 2 1 : Int) - 2 * (vp 2 1 : Int) = 0) ∧
    ((vp 2 4 : Int) - 2 * (vp 2 2 : Int) = 0) ∧
    ((vp 2 2 : Int) - 2 * (vp 2 2 : Int) = -1) ∧
    ((vp 2 1 : Int) - 2 * (vp 2 1 : Int) = 0) := by
  decide

end BsdValuationBridge
