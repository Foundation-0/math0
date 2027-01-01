import Sub74ProjectiveAbc
import MahlerWaring

/-!
# The Waring threshold with the abc constant of the sub-7.375 study

`MahlerWaring.lean` proves `WaringIdeal k` for `k ≥ 2 ^ (2 ^ e + 6)` from abc at slope `4/3`
with constant `exp (2 ^ 2 ^ e)`. Upstream `Theorems.abc_explicit` gives `e = 113`
(`MahlerWaringBridge.lean`). The sibling study `sub-7-5-rational-abc-and-threshold-decoupling`
proves a general lemma, `Sub74ProjectiveAbc.projective_abc_of_Bexp`, whose arithmetic side
conditions are met at `n = 2` by `(l, r, B_exp, E) = (13, 1191, 43, 86)`. That gives `e = 86`.

The witness was pointed out in review by the author of that study. This file checks it and
composes. It is exactly as strong as the sibling lemma, which rests on upstream abc-lean.
-/

open UniqueFactorizationMonoid

namespace PostAbc

/-- A logarithmic abc bound with additive constant `D` gives the shape of
`Theorems.abc_explicit` with constant `exp D`. Stated for an arbitrary real `D` so that no
tactic is ever asked to look inside a double exponential. -/
theorem abcExplicitShape_of_log {n : ℕ} {D : ℝ}
    (h : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + D) :
    AbcExplicitShape n D := by
  intro a b c ha hb coprime add_eq
  have hlog := h a b c ha hb coprime add_eq
  have hc : (0 : ℝ) < (c : ℝ) := by
    have : 0 < c := by omega
    exact_mod_cast this
  have hR : (0 : ℝ) < ((radical (a * b * c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (radical_ne_zero (a := a * b * c))
  rw [Real.rpow_def_of_pos hR, ← Real.exp_add]
  calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hc).symm
    _ ≤ Real.exp (D + Real.log ((radical (a * b * c) : ℕ) : ℝ) * (1 + 1 / ((n : ℝ) + 1))) := by
        apply Real.exp_le_exp.mpr
        linarith

/-- abc at slope `4/3` with additive constant `2 ^ 2 ^ 86`, in logarithmic form: the sibling
lemma at `(n, l, r, B_exp, E) = (2, 13, 1191, 43, 86)`. -/
theorem abc_log_le_n2 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / (((2 : ℕ) : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) +
      2 ^ 2 ^ 86 :=
  Sub74ProjectiveAbc.projective_abc_of_Bexp (n := 2) (l := 13) (r := 1191) (B_exp := 43) (E := 86)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

/-- The same in the shape of `Theorems.abc_explicit`. -/
theorem abcExplicitShape_two_86 : AbcExplicitShape 2 ((2 : ℝ) ^ 2 ^ 86) :=
  abcExplicitShape_of_log fun _ _ _ ha hb coprime add_eq => abc_log_le_n2 ha hb coprime add_eq

/-- **Waring's ideal condition for `k ≥ 2 ^ (2 ^ 86 + 6)`**, relative to the sibling study. -/
theorem waringIdeal_of_sub75 {k : ℕ} (hk : 2 ^ (2 ^ 86 + 6) ≤ k) : WaringIdeal k :=
  waringIdeal_of_doubleExp (e := 86) (by norm_num) abcExplicitShape_two_86 hk

end PostAbc

#print axioms PostAbc.abcExplicitShape_of_log
#print axioms PostAbc.abc_log_le_n2
#print axioms PostAbc.abcExplicitShape_two_86
#print axioms PostAbc.waringIdeal_of_sub75
