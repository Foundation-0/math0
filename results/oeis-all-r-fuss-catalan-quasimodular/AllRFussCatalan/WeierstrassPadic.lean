/-
Copyright (c) 2026 Foundation-0 / math0 contributors.
Released under Apache 2.0 license.

Weierstrass–Eisenstein Exponential Identity, Closed Non-Recursive Master Formula,
All-Primes `p ≥ 5` Modulo-`p²` Cusp-Form Congruence, and Verified Exact Witnesses.

All theorems in this file are proved strictly in Pure-`Init` Lean 4.36.0
under default kernel limits (zero `Mathlib`, zero `sorry`, zero `native_decide`,
zero `set_option maxRecDepth`, axioms strictly `[]` or `[propext]`).
-/
import AllRFussCatalan.ColumnsK1ToK8

namespace AllRFussCatalan
namespace WeierstrassPadic

open Quasimodular
open Columns

/-! ### 0. Elementary Helpers on `Nat`, `Int`, `RatQ`, and `QMod` -/

private def qLit (n : Int) (d : Nat) (hd : 0 < d := by decide)
    (hg : myGcd n.natAbs d = 1 := by decide) : RatQ := ⟨n, d, hd, hg⟩

private theorem nat_two_mul_mod (m : Nat) : (2 * m) % 2 = 0 :=
  Nat.mul_mod_right 2 m

private theorem nat_two_mul_div (m : Nat) : (2 * m) / 2 = m :=
  Nat.mul_div_right m (by decide)

private theorem nat_two_mul_add_one_mod (m : Nat) : (2 * m + 1) % 2 = 1 := by
  rw [Nat.add_mod, Nat.mul_mod_right]

private theorem nat_two_mul_add_one_mod_ne (m : Nat) : (2 * m + 1) % 2 ≠ 0 := by
  rw [nat_two_mul_add_one_mod]; decide

private theorem nat_two_mul_add_one_div (m : Nat) : (2 * m + 1) / 2 = m := by
  have h1 : (2 * m + 1) / 2 = (1 + 2 * m) / 2 := by rw [Nat.add_comm]
  rw [h1, Nat.add_mul_div_left 1 m (by decide)]; exact Nat.zero_add m

private theorem nat_mod_two_eq_one_of_ne_zero {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  cases hm : n % 2 with
  | zero => exact False.elim (h hm)
  | succ k =>
    cases k with
    | zero => rfl
    | succ j =>
      rw [hm] at hlt
      exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

private theorem nat_eq_two_mul_div_of_even {n : Nat} (h : n % 2 = 0) : n = 2 * (n / 2) := by
  have hd := Nat.div_add_mod n 2
  rw [h, Nat.add_zero] at hd
  exact hd.symm

private theorem nat_eq_two_mul_div_add_one_of_odd {n : Nat} (h : n % 2 ≠ 0) : n = 2 * (n / 2) + 1 := by
  have hd := Nat.div_add_mod n 2
  rw [nat_mod_two_eq_one_of_ne_zero h] at hd
  exact hd.symm

private theorem nat_succ_div_two_of_even {k : Nat} (h : (k + 1) % 2 = 0) :
    (k + 1) / 2 = k / 2 + 1 := by
  by_cases hk : k % 2 = 0
  · have heq := nat_eq_two_mul_div_of_even hk
    have hbad : (k + 1) % 2 ≠ 0 := by rw [heq]; exact nat_two_mul_add_one_mod_ne (k / 2)
    exact False.elim (hbad h)
  · have heq := nat_eq_two_mul_div_add_one_of_odd hk
    have hk1 : k + 1 = 2 * (k / 2 + 1) := by
      calc k + 1 = (2 * (k / 2) + 1) + 1 := by rw [← heq]
        _ = 2 * (k / 2) + 2 := Nat.add_assoc _ 1 1
        _ = 2 * (k / 2 + 1) := (Nat.mul_succ 2 (k / 2)).symm
    rw [hk1, nat_two_mul_div]

private theorem nat_succ_div_two_of_odd {k : Nat} (h : (k + 1) % 2 ≠ 0) :
    (k + 1) / 2 = k / 2 := by
  by_cases hk : k % 2 = 0
  · have heq := nat_eq_two_mul_div_of_even hk
    have hk1 : k + 1 = 2 * (k / 2) + 1 := congrArg (· + 1) heq
    rw [hk1, nat_two_mul_add_one_div]
  · have heq := nat_eq_two_mul_div_add_one_of_odd hk
    have hk1 : k + 1 = 2 * (k / 2 + 1) := by
      calc k + 1 = (2 * (k / 2) + 1) + 1 := by rw [← heq]
        _ = 2 * (k / 2) + 2 := Nat.add_assoc _ 1 1
        _ = 2 * (k / 2 + 1) := (Nat.mul_succ 2 (k / 2)).symm
    have hbad : (k + 1) % 2 = 0 := by rw [hk1]; exact nat_two_mul_mod _
    exact False.elim (h hbad)

private theorem nat_add_two_le_of_lt_sub_three {i k N : Nat} (hk : k ≤ N + 1) (h4 : 4 ≤ k)
    (hi : i < k - 3) : i + 2 ≤ N := by
  have hle1 : i + 1 ≤ k - 3 := hi
  have hle2 : (i + 1) + 3 ≤ (k - 3) + 3 := Nat.add_le_add_right hle1 3
  rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) h4)] at hle2
  have hle3 : (i + 2) + 1 ≤ (i + 1) + 3 := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) i
  exact Nat.le_of_succ_le_succ (Nat.le_trans hle3 (Nat.le_trans hle2 hk))

private theorem nat_sub_add_two_le {i k N : Nat} (hk : k ≤ N + 1) : k - (i + 2) ≤ N := by
  have h1 : k - (i + 2) ≤ k - 1 := Nat.sub_le_sub_left (Nat.succ_le_succ (Nat.zero_le _)) k
  have h2 : k - 1 ≤ (N + 1) - 1 := Nat.sub_le_sub_right hk 1
  rw [Nat.add_sub_cancel] at h2
  exact Nat.le_trans h1 h2

private theorem nat_add_two_le_of_lt_sub_three_self {i k : Nat} (h4 : 4 ≤ k)
    (hi : i < k - 3) : i + 2 ≤ k := by
  have h1 : (i + 1) + 3 ≤ (k - 3) + 3 := Nat.add_le_add_right hi 3
  rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) h4)] at h1
  have h2 : i + 2 ≤ (i + 1) + 3 := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) i
  exact Nat.le_trans h2 h1

private theorem nat_le_of_not_le_succ {n N : Nat} (hn : n ≤ N + 1) (h : ¬ (n ≤ N)) : n = N + 1 :=
  (Nat.lt_or_eq_of_le hn).resolve_left (fun hlt => h (Nat.le_of_lt_succ hlt))

private theorem int_ofNat_pos_of_pos {d : Nat} (hd : 0 < d) : (d : Int) > 0 :=
  Int.ofNat_lt.mpr hd

private theorem int_ofNat_ne_zero_of_pos {d : Nat} (hd : 0 < d) : (d : Int) ≠ 0 :=
  Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd)

private theorem ratQ_ofNat_sub_ofNat (a b : Nat) (h : b ≤ a) :
    RatQ.ofNat (a - b) = RatQ.ofNat a - RatQ.ofNat b := by
  have hadd : RatQ.ofNat (a - b) + RatQ.ofNat b = RatQ.ofNat a := by
    rw [← RatQ.ofNat_add, Nat.sub_add_cancel h]
  calc
    RatQ.ofNat (a - b) = RatQ.ofNat (a - b) + (RatQ.ofNat b + (-RatQ.ofNat b)) := by
      rw [RatQ.add_neg_cancel, RatQ.add_zero]
    _ = (RatQ.ofNat (a - b) + RatQ.ofNat b) + (-RatQ.ofNat b) := by
      rw [RatQ.add_assoc]
    _ = RatQ.ofNat a - RatQ.ofNat b := by rw [hadd]; rfl

private theorem ratQ_smulQ_eq_zero_of_ne_zero {q : RatQ} {x : QMod}
    (hq : q ≠ 0) (hx : QMod.smulQ q x = QMod.zero) : x = QMod.zero := by
  have h1 : QMod.smulQ (RatQ.inv q) (QMod.smulQ q x) = QMod.smulQ (RatQ.inv q) QMod.zero :=
    congrArg (QMod.smulQ (RatQ.inv q)) hx
  rw [← QMod.mul_smulQ, RatQ.inv_mul_cancel q hq, QMod.one_smulQ, QMod.smulQ_zero] at h1
  exact h1

private theorem ratQ_ofInt_ne_zero {z : Int} (hz : z ≠ 0) : RatQ.ofInt z ≠ 0 := by
  intro h
  have hnum : (RatQ.ofInt z).num = (0 : RatQ).num := congrArg RatQ.num h
  exact hz hnum

private theorem qmod_smulQ_neg (q : RatQ) (a : QMod) :
    QMod.smulQ (-q) a = QMod.neg (QMod.smulQ q a) := CommQAlg.smulQ_neg q a

private theorem qmod_neg_eq_smulQ (a : QMod) :
    QMod.neg a = QMod.smulQ (-1) a := CommQAlg.neg_eq_smulQ a

private theorem qmod_neg_neg (a : QMod) :
    QMod.neg (QMod.neg a) = a := CommQAlg.neg_neg a

private theorem qmod_add_neg (a : QMod) :
    QMod.add a (QMod.neg a) = QMod.zero := CommQAlg.add_neg a

private theorem qmod_neg_add (a : QMod) :
    QMod.add (QMod.neg a) a = QMod.zero := CommQAlg.neg_add a

private theorem fps_smulQ_eq {q1 q2 : RatQ} (hq : q1 = q2) (A : FPS QMod) :
    FPS.Eqv (FPS.smulQ q1 A) (FPS.smulQ q2 A) := fun n => by
  change QMod.smulQ q1 (A n) = QMod.smulQ q2 (A n); rw [hq]

private theorem ratQ_ofFrac_eq_mul_inv (n : Int) (d : Nat) (hd : 0 < d) :
    RatQ.ofFrac n d = RatQ.ofInt n * RatQ.inv (RatQ.ofNat d) := by
  apply RatQ.ext_equiv
  have h1 := RatQ.mkNorm_cross n d hd
  have hof : RatQ.ofFrac n d = RatQ.mkNorm n d hd := by
    unfold RatQ.ofFrac; simp [hd]
  rw [hof]
  have hmul := RatQ.mul_cross (RatQ.ofInt n) (RatQ.inv (RatQ.ofNat d))
  have hinv : RatQ.inv (RatQ.ofNat d) = RatQ.mkNorm 1 d hd := by
    unfold RatQ.inv RatQ.ofNat RatQ.ofInt
    dsimp only
    have hpos : (d : Int) > 0 := int_ofNat_pos_of_pos hd
    have hne : (d : Int) ≠ 0 := int_ofNat_ne_zero_of_pos hd
    rw [dite_eq_right hne, dite_eq_left hpos]
    rfl
  rw [hinv] at hmul
  have hinv_c := RatQ.mkNorm_cross 1 d hd
  have hden_pos : 0 < (RatQ.mkNorm 1 d hd).den := (RatQ.mkNorm 1 d hd).den_pos
  have hmul_den_pos : 0 < (RatQ.ofInt n * RatQ.mkNorm 1 d hd).den :=
    (RatQ.ofInt n * RatQ.mkNorm 1 d hd).den_pos
  have hcross1 : (RatQ.ofInt n * RatQ.mkNorm 1 d hd).num * (d : Int) =
      n * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) := by
    have hmul' : (RatQ.ofInt n * RatQ.mkNorm 1 d hd).num * ((RatQ.mkNorm 1 d hd).den : Int) =
        n * (RatQ.mkNorm 1 d hd).num * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) := by
      simpa [RatQ.ofInt] using hmul
    have hstep : (RatQ.ofInt n * RatQ.mkNorm 1 d hd).num * (d : Int) * ((RatQ.mkNorm 1 d hd).den : Int) =
        n * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) * ((RatQ.mkNorm 1 d hd).den : Int) := by
      calc
        (RatQ.ofInt n * RatQ.mkNorm 1 d hd).num * (d : Int) * ((RatQ.mkNorm 1 d hd).den : Int)
            = (RatQ.ofInt n * RatQ.mkNorm 1 d hd).num * ((RatQ.mkNorm 1 d hd).den : Int) * (d : Int) := by
              rw [Int.mul_right_comm]
        _ = n * (RatQ.mkNorm 1 d hd).num * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) * (d : Int) := by
              rw [hmul']
        _ = n * ((RatQ.mkNorm 1 d hd).num * (d : Int)) * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) := by
              rw [Int.mul_right_comm (n * _), Int.mul_assoc n]
        _ = n * (1 * ((RatQ.mkNorm 1 d hd).den : Int)) * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) := by
              rw [hinv_c]
        _ = n * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) * ((RatQ.mkNorm 1 d hd).den : Int) := by
              rw [Int.one_mul, Int.mul_right_comm]
    have hden_ne : ((RatQ.mkNorm 1 d hd).den : Int) ≠ 0 := int_ofNat_ne_zero_of_pos hden_pos
    exact Int.eq_of_mul_eq_mul_right hden_ne hstep
  have hstep2 : (RatQ.mkNorm n d hd).num * ((RatQ.ofInt n * RatQ.inv (RatQ.ofNat d)).den : Int) * (d : Int) =
      (RatQ.ofInt n * RatQ.inv (RatQ.ofNat d)).num * ((RatQ.mkNorm n d hd).den : Int) * (d : Int) := by
    rw [hinv]
    calc
      (RatQ.mkNorm n d hd).num * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) * (d : Int)
          = ((RatQ.mkNorm n d hd).num * (d : Int)) * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) := by
            rw [Int.mul_right_comm]
      _ = (n * ((RatQ.mkNorm n d hd).den : Int)) * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int) := by
            rw [h1]
      _ = (n * ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).den : Int)) * ((RatQ.mkNorm n d hd).den : Int) := by
            rw [Int.mul_right_comm]
      _ = ((RatQ.ofInt n * RatQ.mkNorm 1 d hd).num * (d : Int)) * ((RatQ.mkNorm n d hd).den : Int) := by
            rw [← hcross1]
      _ = (RatQ.ofInt n * RatQ.mkNorm 1 d hd).num * ((RatQ.mkNorm n d hd).den : Int) * (d : Int) := by
            rw [Int.mul_right_comm]
  have hd_ne : (d : Int) ≠ 0 := int_ofNat_ne_zero_of_pos hd
  exact Int.eq_of_mul_eq_mul_right hd_ne hstep2

/-- A quasimodular form `f ∈ ℚ[E₂, E₄, E₆]` is holomorphic (`f ∈ ℚ[E₄, E₆]`) if every
    nonzero monomial has `E₂`-exponent `0`. -/
def IsHolomorphic (f : QMod) : Prop :=
  ∀ a b c : Nat, QMod.coeff f (a, b, c) ≠ 0 → a = 0

theorem isHolomorphic_zero : IsHolomorphic QMod.zero := fun _ _ _ h => False.elim (h rfl)

theorem isHolomorphic_one : IsHolomorphic QMod.one := fun a b c h => by
  rw [QMod.coeff_one] at h
  split at h
  · rename_i heq; exact (Prod.mk.inj heq).1.symm
  · exact False.elim (h rfl)

theorem isHolomorphic_E4 : IsHolomorphic QMod.E4 := fun a b c h => by
  have hE4 : QMod.E4 = QMod.mono (0, 1, 0) 1 := rfl
  rw [hE4, QMod.coeff_mono] at h
  split at h
  · rename_i heq; exact (Prod.mk.inj heq).1.symm
  · exact False.elim (h rfl)

theorem isHolomorphic_E6 : IsHolomorphic QMod.E6 := fun a b c h => by
  have hE6 : QMod.E6 = QMod.mono (0, 0, 1) 1 := rfl
  rw [hE6, QMod.coeff_mono] at h
  split at h
  · rename_i heq; exact (Prod.mk.inj heq).1.symm
  · exact False.elim (h rfl)

theorem isHolomorphic_mono (b c : Nat) (q : RatQ) : IsHolomorphic (QMod.mono (0, b, c) q) :=
  fun a b' c' h => by
    rw [QMod.coeff_mono] at h
    split at h
    · rename_i heq; exact (Prod.mk.inj heq).1.symm
    · exact False.elim (h rfl)

theorem isHolomorphic_add {f g : QMod} (hf : IsHolomorphic f) (hg : IsHolomorphic g) :
    IsHolomorphic (QMod.add f g) := fun a b c h => by
  rw [QMod.coeff_add] at h
  by_cases h1 : QMod.coeff f (a, b, c) = 0
  · rw [h1, RatQ.zero_add] at h; exact hg a b c h
  · exact hf a b c h1

theorem isHolomorphic_neg {f : QMod} (hf : IsHolomorphic f) :
    IsHolomorphic (QMod.neg f) := fun a b c h => by
  rw [QMod.coeff_neg] at h
  apply hf a b c
  intro hz; rw [hz, RatQ.neg_zero] at h; exact h rfl

theorem isHolomorphic_sub {f g : QMod} (hf : IsHolomorphic f) (hg : IsHolomorphic g) :
    IsHolomorphic (QMod.sub f g) := isHolomorphic_add hf (isHolomorphic_neg hg)

theorem isHolomorphic_smulQ (q : RatQ) {f : QMod} (hf : IsHolomorphic f) :
    IsHolomorphic (QMod.smulQ q f) := fun a b c h => by
  rw [QMod.coeff_smulQ] at h
  apply hf a b c
  intro hz; rw [hz, RatQ.mul_zero] at h; exact h rfl

theorem isHolomorphic_finSum (n : Nat) (f : Nat → QMod) (hf : ∀ i, i < n → IsHolomorphic (f i)) :
    IsHolomorphic (CommQAlg.finSum n f) := by
  induction n with
  | zero => exact isHolomorphic_zero
  | succ k ih =>
    apply isHolomorphic_add
    · exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    · exact hf k (Nat.lt_succ_self k)

private theorem finSum_eq_zero_of_all_zero_rat (n : Nat) (f : Nat → RatQ)
    (h : ∀ i, i < n → f i = 0) : CommQAlg.finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change CommQAlg.finSum k f + f k = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), RatQ.add_zero]

theorem isHolomorphic_mul {f g : QMod} (hf : IsHolomorphic f) (hg : IsHolomorphic g) :
    IsHolomorphic (QMod.mul f g) := fun a b c h => by
  rw [QMod.coeff_mul] at h
  cases a with
  | zero => rfl
  | succ a' =>
    exfalso
    apply h
    unfold tripleConv
    apply finSum_eq_zero_of_all_zero_rat
    intro i hi
    apply finSum_eq_zero_of_all_zero_rat
    intro j _
    apply finSum_eq_zero_of_all_zero_rat
    intro k _
    cases i with
    | zero =>
      have hne : a' + 1 - 0 ≠ 0 := Nat.succ_ne_zero a'
      have hcz : QMod.coeff g (a' + 1 - 0, b - j, c - k) = 0 := by
        by_cases hz : QMod.coeff g (a' + 1 - 0, b - j, c - k) = 0
        · exact hz
        · exact False.elim (hne (hg _ _ _ hz))
      rw [hcz, RatQ.mul_zero]
    | succ i' =>
      have hne : i' + 1 ≠ 0 := Nat.succ_ne_zero i'
      have hcz : QMod.coeff f (i' + 1, j, k) = 0 := by
        by_cases hz : QMod.coeff f (i' + 1, j, k) = 0
        · exact hz
        · exact False.elim (hne (hf _ _ _ hz))
      rw [hcz, RatQ.zero_mul]

/-! ### 1. Pure-`Init` All-Orders Weierstrass–Eisenstein Exponential Identity -/

/-- Prefix table for the algebraic Weierstrass `℘`-coefficients `d_m ∈ ℚ[E₄, E₆]_{2m}`:
    `d_0 = d_1 = 0`, `d_2 = (1/240) E₄`, `d_3 = (-1/6048) E₆`, and for `m ≥ 4`,
    `d_m = (3 / ((2m+1)(m-3))) ∑_{j=2}^{m-2} d_j d_{m-j}`. -/
private def weierstrassDPrefix : Nat → (Nat → QMod)
  | 0 => fun _ => QMod.zero
  | n + 1 =>
    let prev := weierstrassDPrefix n
    let m := n + 1
    let val : QMod :=
      if m = 1 then QMod.zero
      else if m = 2 then QMod.smulQ (RatQ.ofFrac 1 240) QMod.E4
      else if m = 3 then QMod.smulQ (RatQ.ofFrac (-1) 6048) QMod.E6
      else
        QMod.smulQ (RatQ.ofFrac 3 ((2 * m + 1) * (m - 3)))
          (CommQAlg.finSum (m - 3) (fun i => QMod.mul (prev (i + 2)) (prev (m - (i + 2)))))
    fun k => if k = m then val else prev k

/-- Algebraic Weierstrass coefficients `d_m ∈ ℚ[E₄, E₆]_{2m}` (`℘(z) = z⁻² + ∑_{m≥2} d_m z^{2m-2}`). -/
def weierstrassD (m : Nat) : QMod := weierstrassDPrefix m m

private theorem weierstrassDPrefix_eq_of_le {k n : Nat} (h : k ≤ n) :
    weierstrassDPrefix n k = weierstrassD k := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk; rfl
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · have hle : k ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hkn)
      change (if k = n + 1 then _ else weierstrassDPrefix n k) = weierstrassD k
      split
      · rename_i hc; exact False.elim (hkn hc)
      · exact ih hle

theorem weierstrassD_0 : weierstrassD 0 = QMod.zero := rfl
theorem weierstrassD_1 : weierstrassD 1 = QMod.zero := rfl
theorem weierstrassD_2 : weierstrassD 2 = QMod.smulQ (RatQ.ofFrac 1 240) QMod.E4 := rfl
theorem weierstrassD_3 : weierstrassD 3 = QMod.smulQ (RatQ.ofFrac (-1) 6048) QMod.E6 := rfl

theorem weierstrassD_rec (m : Nat) (hm : 4 ≤ m) :
    weierstrassD m =
      QMod.smulQ (RatQ.ofFrac 3 ((2 * m + 1) * (m - 3)))
        (CommQAlg.finSum (m - 3) (fun i => QMod.mul (weierstrassD (i + 2)) (weierstrassD (m - (i + 2))))) := by
  cases m with
  | zero => exact False.elim (Nat.not_le_of_gt (by decide : 0 < 4) hm)
  | succ n =>
    have h1 : n + 1 ≠ 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 4) hm)
    have h2 : n + 1 ≠ 2 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 4) hm)
    have h3 : n + 1 ≠ 3 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 3 < 4) hm)
    change (if n + 1 = n + 1 then
      (if n + 1 = 1 then QMod.zero
       else if n + 1 = 2 then QMod.smulQ (RatQ.ofFrac 1 240) QMod.E4
       else if n + 1 = 3 then QMod.smulQ (RatQ.ofFrac (-1) 6048) QMod.E6
       else QMod.smulQ (RatQ.ofFrac 3 ((2 * (n + 1) + 1) * (n + 1 - 3)))
         (CommQAlg.finSum (n + 1 - 3) (fun i =>
           QMod.mul (weierstrassDPrefix n (i + 2)) (weierstrassDPrefix n (n + 1 - (i + 2))))))
      else weierstrassDPrefix n (n + 1)) = _
    simp only [ite_true, h1, h2, h3, ite_false]
    apply congrArg (QMod.smulQ _)
    apply CommQAlg.finSum_congr
    intro i hi
    have hle1 : i + 2 ≤ n := nat_add_two_le_of_lt_sub_three (Nat.le_refl (n + 1)) hm hi
    have hle2 : n + 1 - (i + 2) ≤ n := nat_sub_add_two_le (Nat.le_refl (n + 1))
    rw [weierstrassDPrefix_eq_of_le hle1, weierstrassDPrefix_eq_of_le hle2]

theorem weierstrassD_isHomog (m : Nat) : QMod.isHomog (2 * m) (weierstrassD m) := by
  have hstrong : ∀ N k, k ≤ N → QMod.isHomog (2 * k) (weierstrassD k) := by
    intro N
    induction N with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0; exact QMod.isHomog_zero 0
    | succ N ih =>
      intro k hk
      by_cases h4 : 4 ≤ k
      · rw [weierstrassD_rec k h4]
        apply QMod.isHomog_smulQ
        apply QMod.isHomog_finSum
        intro i hi
        have h1 : i + 2 ≤ N := nat_add_two_le_of_lt_sub_three hk h4 hi
        have h2 : k - (i + 2) ≤ N := nat_sub_add_two_le hk
        have hsum : 2 * (i + 2) + 2 * (k - (i + 2)) = 2 * k := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (nat_add_two_le_of_lt_sub_three_self h4 hi)]
        rw [← hsum]
        exact QMod.isHomog_mul (ih (i + 2) h1) (ih (k - (i + 2)) h2)
      · match k with
        | 0 => exact QMod.isHomog_zero 0
        | 1 => exact QMod.isHomog_zero 2
        | 2 => rw [weierstrassD_2]; exact QMod.isHomog_smulQ _ QMod.isHomog_E4
        | 3 => rw [weierstrassD_3]; exact QMod.isHomog_smulQ _ QMod.isHomog_E6
        | n + 4 => exact False.elim (h4 (Nat.le_add_left 4 n))
  exact hstrong m m (Nat.le_refl m)

theorem weierstrassD_isHolomorphic (m : Nat) : IsHolomorphic (weierstrassD m) := by
  have hstrong : ∀ N k, k ≤ N → IsHolomorphic (weierstrassD k) := by
    intro N
    induction N with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0; exact isHolomorphic_zero
    | succ N ih =>
      intro k hk
      by_cases h4 : 4 ≤ k
      · rw [weierstrassD_rec k h4]
        apply isHolomorphic_smulQ
        apply isHolomorphic_finSum
        intro i hi
        exact isHolomorphic_mul
          (ih (i + 2) (nat_add_two_le_of_lt_sub_three hk h4 hi))
          (ih (k - (i + 2)) (nat_sub_add_two_le hk))
      · match k with
        | 0 => exact isHolomorphic_zero
        | 1 => exact isHolomorphic_zero
        | 2 => rw [weierstrassD_2]; exact isHolomorphic_smulQ _ isHolomorphic_E4
        | 3 => rw [weierstrassD_3]; exact isHolomorphic_smulQ _ isHolomorphic_E6
        | n + 4 => exact False.elim (h4 (Nat.le_add_left 4 n))
  exact hstrong m m (Nat.le_refl m)

/-- The exact Weierstrass–Eisenstein logarithm series `L(w) = ∑_{m≥1} L_m w^m ∈ QMod[[w]]`,
    with `L_0 = 0`, `L_1 = (1/24) E₂`, and `L_m = -d_m / (2m (2m - 1))` for `m ≥ 2`.
    This equals `∑_{m≥1} (B_{2m} / (2m (2m)!)) E_{2m} w^m`. -/
def weierstrassLog : FPS QMod
  | 0 => QMod.zero
  | 1 => QMod.smulQ (RatQ.ofFrac 1 24) QMod.E2
  | m + 2 =>
      QMod.smulQ (RatQ.ofFrac (-1) ((2 * (m + 2)) * (2 * (m + 2) - 1))) (weierstrassD (m + 2))

theorem weierstrassLog_zero_at : weierstrassLog 0 = QMod.zero := rfl

theorem isWeightGraded_weierstrassLog : IsWeightGraded weierstrassLog := by
  intro m
  match m with
  | 0 => exact QMod.isHomog_zero 0
  | 1 => exact QMod.isHomog_smulQ _ QMod.isHomog_E2
  | m + 2 => exact QMod.isHomog_smulQ _ (weierstrassD_isHomog (m + 2))

theorem weierstrassLog_isHolomorphic_ge2 (m : Nat) (hm : 2 ≤ m) :
    IsHolomorphic (weierstrassLog m) := by
  match m with
  | 0 => exact False.elim (Nat.not_le_of_gt (by decide : 0 < 2) hm)
  | 1 => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) hm)
  | k + 2 => exact isHolomorphic_smulQ _ (weierstrassD_isHolomorphic (k + 2))

/-! #### Coefficientwise Ramanujan Derivation `θ` and Weight-Shift Operator `D_k = euler - k·id` on `FPS QMod` -/

/-- Coefficientwise action of Ramanujan's `θ = q d/dq` on `FPS QMod`. -/
def thetaFPS (F : FPS QMod) : FPS QMod := fun n => QMod.theta (F n)

theorem thetaFPS_congr {F G : FPS QMod} (h : FPS.Eqv F G) :
    FPS.Eqv (thetaFPS F) (thetaFPS G) := fun n => congrArg QMod.theta (h n)

theorem thetaFPS_zero : FPS.Eqv (thetaFPS (FPS.zero : FPS QMod)) FPS.zero := fun _ => rfl

theorem thetaFPS_one : FPS.Eqv (thetaFPS (FPS.one : FPS QMod)) FPS.zero := fun n => by
  cases n with
  | zero => exact (by decide : QMod.theta QMod.one = QMod.zero)
  | succ _ => rfl

theorem thetaFPS_add (F G : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.add F G)) (FPS.add (thetaFPS F) (thetaFPS G)) := fun n =>
  QMod.theta_add (F n) (G n)

theorem thetaFPS_neg (F : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.neg F)) (FPS.neg (thetaFPS F)) := fun n => by
  change QMod.theta (QMod.neg (F n)) = QMod.neg (QMod.theta (F n))
  have h : QMod.neg (F n) = QMod.smulQ (-1) (F n) := CommQAlg.neg_eq_smulQ (F n)
  have h2 : QMod.neg (QMod.theta (F n)) = QMod.smulQ (-1) (QMod.theta (F n)) :=
    CommQAlg.neg_eq_smulQ (QMod.theta (F n))
  rw [h, QMod.theta_smulQ, h2]

theorem thetaFPS_sub (F G : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.sub F G)) (FPS.sub (thetaFPS F) (thetaFPS G)) :=
  (thetaFPS_add F (FPS.neg G)).trans (FPS.add_congr (FPS.Eqv.refl _) (thetaFPS_neg G))

theorem thetaFPS_smulQ (q : RatQ) (F : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.smulQ q F)) (FPS.smulQ q (thetaFPS F)) := fun n =>
  QMod.theta_smulQ q (F n)

theorem thetaFPS_shift (F : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.shift F)) (FPS.shift (thetaFPS F)) := fun n => by
  cases n with
  | zero => rfl
  | succ _ => rfl

theorem thetaFPS_deriv (F : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.deriv F)) (FPS.deriv (thetaFPS F)) := fun n =>
  QMod.theta_smulQ (RatQ.ofNat (n + 1)) (F (n + 1))

theorem thetaFPS_euler (F : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.euler F)) (FPS.euler (thetaFPS F)) := fun n =>
  QMod.theta_smulQ (RatQ.ofNat n) (F n)

private theorem theta_finSum (n : Nat) (f : Nat → QMod) :
    QMod.theta (CommQAlg.finSum n f) = CommQAlg.finSum n (fun i => QMod.theta (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change QMod.theta (QMod.add (CommQAlg.finSum k f) (f k)) =
      QMod.add (CommQAlg.finSum k (fun i => QMod.theta (f i))) (QMod.theta (f k))
    rw [QMod.theta_add, ih]

theorem thetaFPS_mul (F G : FPS QMod) :
    FPS.Eqv (thetaFPS (FPS.mul F G))
      (FPS.add (FPS.mul (thetaFPS F) G) (FPS.mul F (thetaFPS G))) := fun n => by
  change QMod.theta (CommQAlg.finSum (n + 1) (fun i => QMod.mul (F i) (G (n - i)))) =
    QMod.add (CommQAlg.finSum (n + 1) (fun i => QMod.mul (QMod.theta (F i)) (G (n - i))))
      (CommQAlg.finSum (n + 1) (fun i => QMod.mul (F i) (QMod.theta (G (n - i)))))
  rw [theta_finSum]
  have hadd : CommQAlg.finSum (n + 1) (fun i => QMod.add (QMod.mul (QMod.theta (F i)) (G (n - i)))
        (QMod.mul (F i) (QMod.theta (G (n - i))))) =
      QMod.add (CommQAlg.finSum (n + 1) (fun i => QMod.mul (QMod.theta (F i)) (G (n - i))))
        (CommQAlg.finSum (n + 1) (fun i => QMod.mul (F i) (QMod.theta (G (n - i))))) :=
    CommQAlg.finSum_add (n + 1) _ _
  rw [← hadd]
  apply CommQAlg.finSum_congr
  intro i _
  exact QMod.theta_mul (F i) (G (n - i))

theorem thetaFPS_expFPS (A : FPS QMod) (hA0 : A 0 = QMod.zero) :
    FPS.Eqv (thetaFPS (FPS.expFPS A)) (FPS.mul (thetaFPS A) (FPS.expFPS A)) := by
  let E := FPS.expFPS A
  have hd : FPS.Eqv (FPS.deriv (thetaFPS E))
      (FPS.add (FPS.mul (FPS.deriv (thetaFPS A)) E) (FPS.mul (FPS.deriv A) (thetaFPS E))) := by
    have h1 := (thetaFPS_deriv E).symm
    have h2 := thetaFPS_congr (FPS.deriv_expFPS A)
    have h3 := thetaFPS_mul (FPS.deriv A) E
    have h4 : FPS.Eqv
        (FPS.add (FPS.mul (thetaFPS (FPS.deriv A)) E) (FPS.mul (FPS.deriv A) (thetaFPS E)))
        (FPS.add (FPS.mul (FPS.deriv (thetaFPS A)) E) (FPS.mul (FPS.deriv A) (thetaFPS E))) :=
      FPS.add_congr (FPS.mul_congr (thetaFPS_deriv A) (FPS.Eqv.refl E))
        (FPS.Eqv.refl (FPS.mul (FPS.deriv A) (thetaFPS E)))
    exact h1.trans (h2.trans (h3.trans h4))
  have hprod_d : FPS.Eqv (FPS.deriv (FPS.mul (thetaFPS A) E))
      (FPS.add (FPS.mul (FPS.deriv (thetaFPS A)) E)
        (FPS.mul (FPS.deriv A) (FPS.mul (thetaFPS A) E))) := by
    have h1 := FPS.deriv_mul (thetaFPS A) E
    have h2 := FPS.mul_congr (FPS.Eqv.refl (thetaFPS A)) (FPS.deriv_expFPS A)
    have h3 := FPS.mul_left_comm (thetaFPS A) (FPS.deriv A) E
    exact h1.trans (FPS.add_congr (FPS.Eqv.refl _) (h2.trans h3))
  let Y := FPS.sub (thetaFPS E) (FPS.mul (thetaFPS A) E)
  have hY0 : Y 0 = QMod.zero := by
    change QMod.add (QMod.theta (E 0)) (QMod.neg (QMod.mul (QMod.theta (A 0)) (E 0))) = QMod.zero
    have hE0 : E 0 = QMod.one := FPS.expFPS_zero_at A
    rw [hE0, hA0]
    have hth1 : QMod.theta QMod.one = QMod.zero := by decide
    have hth0 : QMod.theta QMod.zero = QMod.zero := rfl
    have hneg0 : QMod.neg QMod.zero = QMod.zero := rfl
    rw [hth1, hth0, QMod.zero_mul, hneg0, QMod.add_zero]
  have hYd : FPS.Eqv (FPS.deriv Y) (FPS.mul (FPS.deriv A) Y) := by
    have h1 := FPS.deriv_sub (thetaFPS E) (FPS.mul (thetaFPS A) E)
    have h2 := FPS.sub_congr hd hprod_d
    have h3 : FPS.Eqv
        (FPS.sub (FPS.add (FPS.mul (FPS.deriv (thetaFPS A)) E) (FPS.mul (FPS.deriv A) (thetaFPS E)))
          (FPS.add (FPS.mul (FPS.deriv (thetaFPS A)) E) (FPS.mul (FPS.deriv A) (FPS.mul (thetaFPS A) E))))
        (FPS.sub (FPS.mul (FPS.deriv A) (thetaFPS E)) (FPS.mul (FPS.deriv A) (FPS.mul (thetaFPS A) E))) := fun n => by
      let u := FPS.mul (FPS.deriv (thetaFPS A)) E n
      let v := FPS.mul (FPS.deriv A) (thetaFPS E) n
      let w := FPS.mul (FPS.deriv A) (FPS.mul (thetaFPS A) E) n
      change QMod.add (QMod.add u v) (QMod.neg (QMod.add u w)) = QMod.add v (QMod.neg w)
      have hna : QMod.add u (QMod.neg u) = QMod.zero := CommQAlg.add_neg u
      calc
        QMod.add (QMod.add u v) (QMod.neg (QMod.add u w))
            = QMod.add (QMod.add u v) (QMod.add (QMod.neg u) (QMod.neg w)) := by
              rw [QMod.neg_add_distrib]
        _ = QMod.add (QMod.add u (QMod.neg u)) (QMod.add v (QMod.neg w)) := by
              rw [QMod.add_assoc u v, ← QMod.add_assoc v (QMod.neg u), QMod.add_comm v (QMod.neg u),
                  QMod.add_assoc (QMod.neg u) v, ← QMod.add_assoc u (QMod.neg u)]
        _ = QMod.add v (QMod.neg w) := by rw [hna, QMod.zero_add]
    have h4 : FPS.Eqv
        (FPS.sub (FPS.mul (FPS.deriv A) (thetaFPS E)) (FPS.mul (FPS.deriv A) (FPS.mul (thetaFPS A) E)))
        (FPS.mul (FPS.deriv A) Y) :=
      ((FPS.mul_neg (FPS.deriv A) (FPS.mul (thetaFPS A) E)).symm |>
        FPS.add_congr (FPS.Eqv.refl _)).trans
        (FPS.left_distrib (FPS.deriv A) (thetaFPS E) (FPS.neg (FPS.mul (thetaFPS A) E))).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hYzero : FPS.Eqv Y FPS.zero :=
    FPS.ode_linear_unique hY0 hYd (FPS.deriv_zero.trans (FPS.mul_zero (FPS.deriv A)).symm)
  exact FPS.eqv_of_sub_eqv_zero hYzero

/-! #### Weight-Shift Operator `D_k(F) := euler(F) - k·F` -/

/-- Shifted Euler operator `D_k(F) := euler(F) - k · F`, with `(D_k F)_n = (n - k) F_n`. -/
def shiftOp (k : Nat) (F : FPS QMod) : FPS QMod :=
  FPS.sub (FPS.euler F) (FPS.smulQ (RatQ.ofNat k) F)

theorem shiftOp_coeff (k : Nat) (F : FPS QMod) (n : Nat) :
    shiftOp k F n = QMod.smulQ (RatQ.ofNat n - RatQ.ofNat k) (F n) := by
  change QMod.add (QMod.smulQ (RatQ.ofNat n) (F n))
      (QMod.neg (QMod.smulQ (RatQ.ofNat k) (F n))) = _
  have hneg : QMod.neg (QMod.smulQ (RatQ.ofNat k) (F n)) =
      QMod.smulQ (-(RatQ.ofNat k)) (F n) := (CommQAlg.smulQ_neg (RatQ.ofNat k) (F n)).symm
  rw [hneg, ← QMod.add_smulQ]
  rfl

theorem shiftOp_congr (k : Nat) {F G : FPS QMod} (h : FPS.Eqv F G) :
    FPS.Eqv (shiftOp k F) (shiftOp k G) := fun n => by
  rw [shiftOp_coeff, shiftOp_coeff, h n]

theorem shiftOp_add (k : Nat) (F G : FPS QMod) :
    FPS.Eqv (shiftOp k (FPS.add F G)) (FPS.add (shiftOp k F) (shiftOp k G)) := fun n => by
  change shiftOp k (FPS.add F G) n = QMod.add (shiftOp k F n) (shiftOp k G n)
  rw [shiftOp_coeff, shiftOp_coeff, shiftOp_coeff]
  exact QMod.smulQ_add _ (F n) (G n)

theorem shiftOp_neg (k : Nat) (F : FPS QMod) :
    FPS.Eqv (shiftOp k (FPS.neg F)) (FPS.neg (shiftOp k F)) := fun n => by
  change shiftOp k (FPS.neg F) n = QMod.neg (shiftOp k F n)
  rw [shiftOp_coeff, shiftOp_coeff]
  have h1 : QMod.neg (F n) = QMod.smulQ (-1) (F n) := CommQAlg.neg_eq_smulQ (F n)
  have h2 : QMod.neg (QMod.smulQ (RatQ.ofNat n - RatQ.ofNat k) (F n)) =
      QMod.smulQ (-1) (QMod.smulQ (RatQ.ofNat n - RatQ.ofNat k) (F n)) :=
    CommQAlg.neg_eq_smulQ _
  change QMod.smulQ (RatQ.ofNat n - RatQ.ofNat k) (QMod.neg (F n)) =
    QMod.neg (QMod.smulQ (RatQ.ofNat n - RatQ.ofNat k) (F n))
  rw [h1, h2, ← QMod.mul_smulQ, ← QMod.mul_smulQ, RatQ.mul_comm]

theorem shiftOp_sub (k : Nat) (F G : FPS QMod) :
    FPS.Eqv (shiftOp k (FPS.sub F G)) (FPS.sub (shiftOp k F) (shiftOp k G)) :=
  (shiftOp_add k F (FPS.neg G)).trans (FPS.add_congr (FPS.Eqv.refl _) (shiftOp_neg k G))

theorem shiftOp_smulQ (k : Nat) (q : RatQ) (F : FPS QMod) :
    FPS.Eqv (shiftOp k (FPS.smulQ q F)) (FPS.smulQ q (shiftOp k F)) := fun n => by
  rw [shiftOp_coeff]
  change QMod.smulQ _ (QMod.smulQ q (F n)) = QMod.smulQ q (shiftOp k F n)
  rw [shiftOp_coeff, ← QMod.mul_smulQ, ← QMod.mul_smulQ, RatQ.mul_comm]

theorem shiftOp_mul (a b : Nat) (F G : FPS QMod) :
    FPS.Eqv (shiftOp (a + b) (FPS.mul F G))
      (FPS.add (FPS.mul (shiftOp a F) G) (FPS.mul F (shiftOp b G))) := by
  intro n
  have h1 := FPS.euler_mul F G n
  change QMod.add (FPS.euler (FPS.mul F G) n)
      (QMod.neg (QMod.smulQ (RatQ.ofNat (a + b)) (FPS.mul F G n))) =
    QMod.add (FPS.mul (shiftOp a F) G n) (FPS.mul F (shiftOp b G) n)
  rw [h1, RatQ.ofNat_add, QMod.add_smulQ, QMod.neg_add_distrib]
  have hL : FPS.mul (shiftOp a F) G n =
      QMod.add (FPS.mul (FPS.euler F) G n) (QMod.neg (QMod.smulQ (RatQ.ofNat a) (FPS.mul F G n))) := by
    have ha := FPS.right_distrib (FPS.euler F) (FPS.neg (FPS.smulQ (RatQ.ofNat a) F)) G n
    have hb := FPS.neg_mul (FPS.smulQ (RatQ.ofNat a) F) G n
    have hc := FPS.smulQ_mul_left (RatQ.ofNat a) F G n
    exact ha.trans (congrArg (QMod.add _) (hb.trans (congrArg QMod.neg hc)))
  have hR : FPS.mul F (shiftOp b G) n =
      QMod.add (FPS.mul F (FPS.euler G) n) (QMod.neg (QMod.smulQ (RatQ.ofNat b) (FPS.mul F G n))) := by
    have ha := FPS.left_distrib F (FPS.euler G) (FPS.neg (FPS.smulQ (RatQ.ofNat b) G)) n
    have hb := FPS.mul_neg F (FPS.smulQ (RatQ.ofNat b) G) n
    have hc := FPS.smulQ_mul_right (RatQ.ofNat b) F G n
    exact ha.trans (congrArg (QMod.add _) (hb.trans (congrArg QMod.neg hc)))
  rw [hL, hR]
  let x1 := FPS.mul (FPS.euler F) G n
  let x2 := FPS.mul F (FPS.euler G) n
  let y1 := QMod.neg (QMod.smulQ (RatQ.ofNat a) (FPS.mul F G n))
  let y2 := QMod.neg (QMod.smulQ (RatQ.ofNat b) (FPS.mul F G n))
  change QMod.add (QMod.add x1 x2) (QMod.add y1 y2) = QMod.add (QMod.add x1 y1) (QMod.add x2 y2)
  calc
    QMod.add (QMod.add x1 x2) (QMod.add y1 y2)
        = QMod.add x1 (QMod.add x2 (QMod.add y1 y2)) := QMod.add_assoc _ _ _
    _ = QMod.add x1 (QMod.add (QMod.add y1 x2) y2) := by
          rw [← QMod.add_assoc x2 y1 y2, QMod.add_comm x2 y1]
    _ = QMod.add x1 (QMod.add y1 (QMod.add x2 y2)) := by rw [QMod.add_assoc y1 x2 y2]
    _ = QMod.add (QMod.add x1 y1) (QMod.add x2 y2) := (QMod.add_assoc _ _ _).symm

theorem shiftOp_thetaFPS (k : Nat) (F : FPS QMod) :
    FPS.Eqv (shiftOp k (thetaFPS F)) (thetaFPS (shiftOp k F)) := fun n => by
  rw [shiftOp_coeff]
  change QMod.smulQ _ (QMod.theta (F n)) = QMod.theta (shiftOp k F n)
  rw [shiftOp_coeff, QMod.theta_smulQ]

/-- Shift-by-2 (`t² · F`) on `FPS QMod`. -/
def shift2 (F : FPS QMod) : FPS QMod := FPS.shift (FPS.shift F)

theorem shift2_coeff (F : FPS QMod) (n : Nat) :
    shift2 F n = if n < 2 then QMod.zero else F (n - 2) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => rfl

theorem shiftOp_shift2 (k : Nat) (F : FPS QMod) :
    FPS.Eqv (shiftOp (k + 2) (shift2 F)) (shift2 (shiftOp k F)) := fun n => by
  match n with
  | 0 =>
    rw [shiftOp_coeff, shift2_coeff, shift2_coeff]
    exact QMod.smulQ_zero _
  | 1 =>
    rw [shiftOp_coeff, shift2_coeff, shift2_coeff]
    exact QMod.smulQ_zero _
  | m + 2 =>
    rw [shiftOp_coeff]
    change QMod.smulQ (RatQ.ofNat (m + 2) - RatQ.ofNat (k + 2)) (F m) = shiftOp k F m
    rw [shiftOp_coeff]
    have hdiff : RatQ.ofNat (m + 2) - RatQ.ofNat (k + 2) = RatQ.ofNat m - RatQ.ofNat k := by
      rw [RatQ.ofNat_add m 2, RatQ.ofNat_add k 2]
      change (RatQ.ofNat m + RatQ.ofNat 2) + (-(RatQ.ofNat k + RatQ.ofNat 2)) =
        RatQ.ofNat m + (-RatQ.ofNat k)
      have hneg : -(RatQ.ofNat k + RatQ.ofNat 2) = (-RatQ.ofNat k) + (-RatQ.ofNat 2) := by
        apply RatQ.ext_equiv
        have h := CommQAlg.neg_add_distrib (R := RatQ) (RatQ.ofNat k) (RatQ.ofNat 2)
        have h' : -(RatQ.ofNat k + RatQ.ofNat 2) = (-RatQ.ofNat k) + (-RatQ.ofNat 2) := h
        rw [h']
      rw [hneg, RatQ.add_assoc, ← RatQ.add_assoc (RatQ.ofNat 2),
          RatQ.add_comm (RatQ.ofNat 2) (-RatQ.ofNat k), RatQ.add_assoc (-RatQ.ofNat k),
          RatQ.add_neg_cancel, RatQ.add_zero]
    rw [hdiff]

theorem shift2_mul_left (F G : FPS QMod) :
    FPS.Eqv (FPS.mul (shift2 F) G) (shift2 (FPS.mul F G)) := by
  have h1 : FPS.Eqv (shift2 F) (FPS.mul FPS.X (FPS.mul FPS.X F)) :=
    (FPS.mul_X_eq_shift (FPS.shift F)).symm.trans
      (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.mul_X_eq_shift F).symm)
  have h2 : FPS.Eqv (FPS.mul (shift2 F) G) (FPS.mul FPS.X (FPS.mul FPS.X (FPS.mul F G))) :=
    (FPS.mul_congr h1 (FPS.Eqv.refl G)).trans
      ((FPS.mul_assoc FPS.X (FPS.mul FPS.X F) G).trans
        (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.mul_assoc FPS.X F G)))
  have h3 : FPS.Eqv (FPS.mul FPS.X (FPS.mul FPS.X (FPS.mul F G))) (shift2 (FPS.mul F G)) :=
    (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.mul_X_eq_shift (FPS.mul F G))).trans
      (FPS.mul_X_eq_shift (FPS.shift (FPS.mul F G)))
  exact h2.trans h3

theorem shift2_mul_right (F G : FPS QMod) :
    FPS.Eqv (FPS.mul F (shift2 G)) (shift2 (FPS.mul F G)) :=
  (FPS.mul_comm F (shift2 G)).trans
    ((shift2_mul_left G F).trans (fun n => by
      rw [shift2_coeff, shift2_coeff]
      split
      · rfl
      · exact FPS.mul_comm G F (n - 2)))

theorem shift2_const (c : QMod) :
    FPS.Eqv (shift2 (FPS.const c)) (fun n => if n = 2 then c else QMod.zero) := fun n => by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 => rfl

/-! #### Algebraic Helper Lemmas on `FPS QMod` -/

private theorem fps_smulQ_add (q : RatQ) (F G : FPS QMod) :
    FPS.Eqv (FPS.smulQ q (FPS.add F G)) (FPS.add (FPS.smulQ q F) (FPS.smulQ q G)) := fun n =>
  QMod.smulQ_add q (F n) (G n)

private theorem fps_smulQ_sub (q : RatQ) (F G : FPS QMod) :
    FPS.Eqv (FPS.smulQ q (FPS.sub F G)) (FPS.sub (FPS.smulQ q F) (FPS.smulQ q G)) := fun n => by
  change QMod.smulQ q (QMod.add (F n) (QMod.neg (G n))) =
    QMod.add (QMod.smulQ q (F n)) (QMod.neg (QMod.smulQ q (G n)))
  rw [QMod.smulQ_add]
  have h1 : QMod.neg (G n) = QMod.smulQ (-1) (G n) := CommQAlg.neg_eq_smulQ (G n)
  have h2 : QMod.neg (QMod.smulQ q (G n)) = QMod.smulQ (-1) (QMod.smulQ q (G n)) :=
    CommQAlg.neg_eq_smulQ _
  rw [h1, h2, ← QMod.mul_smulQ, ← QMod.mul_smulQ, RatQ.mul_comm]

private theorem fps_add_smulQ (p q : RatQ) (F : FPS QMod) :
    FPS.Eqv (FPS.add (FPS.smulQ p F) (FPS.smulQ q F)) (FPS.smulQ (p + q) F) := fun n =>
  (QMod.add_smulQ p q (F n)).symm

private theorem fps_mul_smulQ (p q : RatQ) (F : FPS QMod) :
    FPS.Eqv (FPS.smulQ p (FPS.smulQ q F)) (FPS.smulQ (p * q) F) := fun n =>
  (QMod.mul_smulQ p q (F n)).symm

private theorem fps_smulQ_zero (q : RatQ) :
    FPS.Eqv (FPS.smulQ q (FPS.zero : FPS QMod)) FPS.zero := fun _ => QMod.smulQ_zero q

private theorem fps_zero_smulQ (F : FPS QMod) :
    FPS.Eqv (FPS.smulQ 0 F) FPS.zero := fun n => QMod.zero_smulQ (F n)

private theorem fps_one_smulQ (F : FPS QMod) :
    FPS.Eqv (FPS.smulQ 1 F) F := fun n => QMod.one_smulQ (F n)

private theorem fps_neg_eq_smulQ (F : FPS QMod) :
    FPS.Eqv (FPS.neg F) (FPS.smulQ (-1) F) := fun n => CommQAlg.neg_eq_smulQ (F n)

private theorem fps_sub_eq_add_smulQ (F G : FPS QMod) :
    FPS.Eqv (FPS.sub F G) (FPS.add F (FPS.smulQ (-1) G)) :=
  FPS.add_congr (FPS.Eqv.refl F) (fps_neg_eq_smulQ G)

private theorem fps_shift2_congr {F G : FPS QMod} (h : FPS.Eqv F G) :
    FPS.Eqv (shift2 F) (shift2 G) := fun n => by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => exact h k

private theorem fps_shift2_add (F G : FPS QMod) :
    FPS.Eqv (shift2 (FPS.add F G)) (FPS.add (shift2 F) (shift2 G)) := fun n => by
  match n with
  | 0 => exact (QMod.add_zero QMod.zero).symm
  | 1 => exact (QMod.add_zero QMod.zero).symm
  | k + 2 => rfl

private theorem fps_shift2_neg (F : FPS QMod) :
    FPS.Eqv (shift2 (FPS.neg F)) (FPS.neg (shift2 F)) := fun n => by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => rfl

private theorem fps_shift2_sub (F G : FPS QMod) :
    FPS.Eqv (shift2 (FPS.sub F G)) (FPS.sub (shift2 F) (shift2 G)) :=
  (fps_shift2_add F (FPS.neg G)).trans (FPS.add_congr (FPS.Eqv.refl _) (fps_shift2_neg G))

private theorem fps_shift2_smulQ (q : RatQ) (F : FPS QMod) :
    FPS.Eqv (shift2 (FPS.smulQ q F)) (FPS.smulQ q (shift2 F)) := fun n => by
  match n with
  | 0 => exact (QMod.smulQ_zero q).symm
  | 1 => exact (QMod.smulQ_zero q).symm
  | k + 2 => rfl

private theorem fps_theta_shift2 (F : FPS QMod) :
    FPS.Eqv (thetaFPS (shift2 F)) (shift2 (thetaFPS F)) :=
  (thetaFPS_shift (FPS.shift F)).trans (fun n => by
    cases n with
    | zero => rfl
    | succ k => exact thetaFPS_shift F k)

private theorem fps_const_mul_const (a b : QMod) :
    FPS.Eqv (FPS.mul (FPS.const a) (FPS.const b)) (FPS.const (QMod.mul a b)) := fun n => by
  cases n with
  | zero => exact QMod.zero_add _
  | succ k =>
    change CommQAlg.finSum (k + 2) (fun i => QMod.mul (FPS.const a i) (FPS.const b (k + 1 - i))) = QMod.zero
    have h0 : ∀ i, i < k + 2 → QMod.mul (FPS.const a i) (FPS.const b (k + 1 - i)) = QMod.zero := by
      intro i hi
      cases i with
      | zero =>
        change QMod.mul a (FPS.const b (k + 1)) = QMod.zero
        exact QMod.mul_zero a
      | succ j =>
        change QMod.mul QMod.zero _ = QMod.zero
        exact QMod.zero_mul _
    exact (CommQAlg.finSum_congr h0).trans (CommQAlg.finSum_zero_fn (k + 2))

private theorem shiftOp_const_zero (c : QMod) :
    FPS.Eqv (shiftOp 0 (FPS.const c)) FPS.zero := fun n => by
  rw [shiftOp_coeff]
  cases n with
  | zero =>
    have h0 : RatQ.ofNat 0 - RatQ.ofNat 0 = 0 := by decide
    rw [h0]; exact QMod.zero_smulQ _
  | succ k => exact QMod.smulQ_zero _

private theorem shiftOp_shift2_const (c : QMod) :
    FPS.Eqv (shiftOp 2 (shift2 (FPS.const c))) FPS.zero :=
  (shiftOp_shift2 0 (FPS.const c)).trans
    ((fps_shift2_congr (shiftOp_const_zero c)).trans (fun n => by
      match n with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl))

private theorem shiftOp_shift4_const (c : QMod) :
    FPS.Eqv (shiftOp 4 (shift2 (shift2 (FPS.const c)))) FPS.zero :=
  (shiftOp_shift2 2 (shift2 (FPS.const c))).trans
    ((fps_shift2_congr (shiftOp_shift2_const c)).trans (fun n => by
      match n with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl))

private theorem shiftOp_shift6_const (c : QMod) :
    FPS.Eqv (shiftOp 6 (shift2 (shift2 (shift2 (FPS.const c))))) FPS.zero :=
  (shiftOp_shift2 4 (shift2 (shift2 (FPS.const c)))).trans
    ((fps_shift2_congr (shiftOp_shift4_const c)).trans (fun n => by
      match n with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl))

/-! #### 6-Step Pure-`Init` Proof of `H_qm(w) = exp(weierstrassLog(w))` -/

private def g2QM : QMod := QMod.smulQ (RatQ.ofFrac 1 12) QMod.E4
private def g3QM : QMod := QMod.smulQ (RatQ.ofFrac (-1) 216) QMod.E6

private theorem theta_g2QM :
    QMod.theta g2QM =
      QMod.add (QMod.smulQ (RatQ.ofFrac 1 3) (QMod.mul QMod.E2 g2QM)) (QMod.smulQ 6 g3QM) := by
  decide

private theorem theta_g3QM :
    QMod.theta g3QM =
      QMod.add (QMod.smulQ (RatQ.ofFrac 1 2) (QMod.mul QMod.E2 g3QM))
        (QMod.smulQ (RatQ.ofFrac 1 3) (QMod.mul g2QM g2QM)) := by
  decide

private def U_ser : FPS QMod := FPS.add FPS.one (embedEven weierstrassD)
private def V_ser : FPS QMod := shiftOp 2 U_ser
private def Leven_ser : FPS QMod := embedEven weierstrassLog
private def G_ser : FPS QMod := FPS.add FPS.one (FPS.euler Leven_ser)
private def E2t2 : FPS QMod := shift2 (FPS.const QMod.E2)
private def g2t4 : FPS QMod := shift2 (shift2 (FPS.const g2QM))
private def g3t6 : FPS QMod := shift2 (shift2 (shift2 (FPS.const g3QM)))
private def Q12_ser : FPS QMod := FPS.sub (FPS.smulQ 12 (FPS.mul U_ser U_ser)) g2t4

private theorem U_ser_even (m : Nat) :
    U_ser (2 * m) = if m = 0 then QMod.one else weierstrassD m := by
  cases m with
  | zero =>
    change QMod.add QMod.one (embedEven weierstrassD 0) = QMod.one
    change QMod.add QMod.one QMod.zero = QMod.one
    exact QMod.add_zero QMod.one
  | succ k =>
    change QMod.add QMod.zero (embedEven weierstrassD (2 * (k + 1))) = weierstrassD (k + 1)
    rw [QMod.zero_add]
    unfold embedEven
    have hmod : (2 * (k + 1)) % 2 = 0 := nat_two_mul_mod (k + 1)
    have hdiv : (2 * (k + 1)) / 2 = k + 1 := nat_two_mul_div (k + 1)
    simp only [hmod, ↓reduceIte, hdiv]

private theorem U_ser_odd (m : Nat) : U_ser (2 * m + 1) = QMod.zero := by
  change QMod.add QMod.zero (embedEven weierstrassD (2 * m + 1)) = QMod.zero
  rw [QMod.zero_add]
  unfold embedEven
  have hmod : (2 * m + 1) % 2 ≠ 0 := nat_two_mul_add_one_mod_ne m
  simp only [hmod, ↓reduceIte]

private theorem U_ser_0 : U_ser 0 = QMod.one := U_ser_even 0
private theorem U_ser_2 : U_ser 2 = QMod.zero := U_ser_even 1
private theorem U_ser_4 : U_ser 4 = weierstrassD 2 := U_ser_even 2
private theorem U_ser_6 : U_ser 6 = weierstrassD 3 := U_ser_even 3

private theorem U_ser_sq_even (m : Nat) :
    FPS.mul U_ser U_ser (2 * m) =
      CommQAlg.finSum (m + 1) (fun j => QMod.mul (U_ser (2 * j)) (U_ser (2 * (m - j)))) := by
  have hUeq : FPS.Eqv U_ser (embedEven (fun j => if j = 0 then QMod.one else weierstrassD j)) := by
    intro n
    by_cases hev : n % 2 = 0
    · have hn : n = 2 * (n / 2) := nat_eq_two_mul_div_of_even hev
      rw [hn, U_ser_even (n / 2)]
      unfold embedEven
      have hmod : (2 * (n / 2)) % 2 = 0 := nat_two_mul_mod (n / 2)
      have hdiv : (2 * (n / 2)) / 2 = n / 2 := nat_two_mul_div (n / 2)
      simp only [hmod, ↓reduceIte, hdiv]
    · have hn : n = 2 * (n / 2) + 1 := nat_eq_two_mul_div_add_one_of_odd hev
      rw [hn, U_ser_odd (n / 2)]
      unfold embedEven
      have hmod : (2 * (n / 2) + 1) % 2 ≠ 0 := nat_two_mul_add_one_mod_ne (n / 2)
      simp only [hmod, ↓reduceIte]
  let A : FPS QMod := fun j => if j = 0 then QMod.one else weierstrassD j
  have hmul := (FPS.mul_congr hUeq hUeq (2 * m)).trans ((embedEven_mul A A (2 * m)).symm)
  rw [hmul]
  unfold embedEven
  have hmod : (2 * m) % 2 = 0 := nat_two_mul_mod m
  have hdiv : (2 * m) / 2 = m := nat_two_mul_div m
  simp only [hmod, ↓reduceIte, hdiv]
  change CommQAlg.finSum (m + 1) (fun j => QMod.mul (A j) (A (m - j))) = _
  apply CommQAlg.finSum_congr
  intro j _
  rw [U_ser_even j, U_ser_even (m - j)]

private theorem U_ser_sq_odd (m : Nat) : FPS.mul U_ser U_ser (2 * m + 1) = QMod.zero := by
  have hUeq : FPS.Eqv U_ser (embedEven (fun j => if j = 0 then QMod.one else weierstrassD j)) := by
    intro n
    by_cases hev : n % 2 = 0
    · have hn : n = 2 * (n / 2) := nat_eq_two_mul_div_of_even hev
      rw [hn, U_ser_even (n / 2)]
      unfold embedEven
      have hmod : (2 * (n / 2)) % 2 = 0 := nat_two_mul_mod (n / 2)
      have hdiv : (2 * (n / 2)) / 2 = n / 2 := nat_two_mul_div (n / 2)
      simp only [hmod, ↓reduceIte, hdiv]
    · have hn : n = 2 * (n / 2) + 1 := nat_eq_two_mul_div_add_one_of_odd hev
      rw [hn, U_ser_odd (n / 2)]
      unfold embedEven
      have hmod : (2 * (n / 2) + 1) % 2 ≠ 0 := nat_two_mul_add_one_mod_ne (n / 2)
      simp only [hmod, ↓reduceIte]
  let A : FPS QMod := fun j => if j = 0 then QMod.one else weierstrassD j
  have hmul := (FPS.mul_congr hUeq hUeq (2 * m + 1)).trans ((embedEven_mul A A (2 * m + 1)).symm)
  rw [hmul]
  unfold embedEven
  have hmod : (2 * m + 1) % 2 ≠ 0 := nat_two_mul_add_one_mod_ne m
  simp only [hmod, ↓reduceIte]

/-- Step 1: `D₃(V) = 6 U² - (1/2) g₂ t⁴` (equivalent to the Weierstrass recursion for `d_m`). -/
private theorem step1_D3_V :
    FPS.Eqv (shiftOp 3 V_ser)
      (FPS.sub (FPS.smulQ 6 (FPS.mul U_ser U_ser)) (FPS.smulQ (RatQ.ofFrac 1 2) g2t4)) := by
  intro n
  by_cases hev : n % 2 = 0
  · have hn : n = 2 * (n / 2) := nat_eq_two_mul_div_of_even hev
    rw [hn]
    generalize n / 2 = m
    rw [shiftOp_coeff, show V_ser (2 * m) = shiftOp 2 U_ser (2 * m) from rfl, shiftOp_coeff,
        ← QMod.mul_smulQ]
    match m with
    | 0 =>
      change QMod.smulQ _ (U_ser 0) =
        QMod.add (QMod.smulQ 6 (FPS.mul U_ser U_ser (2 * 0)))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) (g2t4 0)))
      rw [U_ser_0, U_ser_sq_even 0]
      change QMod.smulQ _ QMod.one = QMod.add (QMod.smulQ 6 (QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 0)))) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) QMod.zero))
      rw [U_ser_0]; decide
    | 1 =>
      change QMod.smulQ _ (U_ser 2) =
        QMod.add (QMod.smulQ 6 (FPS.mul U_ser U_ser (2 * 1)))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) (g2t4 2)))
      rw [U_ser_2, U_ser_sq_even 1]
      change QMod.smulQ _ QMod.zero =
        QMod.add (QMod.smulQ 6 (QMod.add (QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 2))) (QMod.mul (U_ser 2) (U_ser 0))))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) QMod.zero))
      rw [U_ser_0, U_ser_2]; decide
    | 2 =>
      change QMod.smulQ _ (U_ser 4) =
        QMod.add (QMod.smulQ 6 (FPS.mul U_ser U_ser (2 * 2)))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) (g2t4 4)))
      rw [U_ser_4, weierstrassD_2, U_ser_sq_even 2]
      change QMod.smulQ _ _ =
        QMod.add (QMod.smulQ 6 (QMod.add (QMod.add (QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 4))) (QMod.mul (U_ser 2) (U_ser 2))) (QMod.mul (U_ser 4) (U_ser 0))))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) g2QM))
      rw [U_ser_0, U_ser_2, U_ser_4, weierstrassD_2]; decide
    | 3 =>
      change QMod.smulQ _ (U_ser 6) =
        QMod.add (QMod.smulQ 6 (FPS.mul U_ser U_ser (2 * 3)))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) (g2t4 6)))
      rw [U_ser_6, weierstrassD_3, U_ser_sq_even 3]
      change QMod.smulQ _ _ =
        QMod.add (QMod.smulQ 6 (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 6))) (QMod.mul (U_ser 2) (U_ser 4))) (QMod.mul (U_ser 4) (U_ser 2))) (QMod.mul (U_ser 6) (U_ser 0))))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) QMod.zero))
      rw [U_ser_0, U_ser_2, U_ser_4, U_ser_6, weierstrassD_2, weierstrassD_3]; decide
    | k + 4 =>
      have hm4 : 4 ≤ k + 4 := Nat.le_add_left 4 k
      have hgt : g2t4 (2 * (k + 4)) = QMod.zero := by
        unfold g2t4
        rw [shift2_coeff]
        have h2k8 : 2 * (k + 4) = 2 * k + 8 := Nat.mul_add 2 k 4
        have h1 : ¬ (2 * (k + 4) < 2) := Nat.not_lt.mpr (by rw [h2k8]; exact Nat.le_trans (by decide : 2 ≤ 8) (Nat.le_add_left 8 (2 * k)))
        simp only [h1, ↓reduceIte]
        rw [shift2_coeff]
        have hsub1 : 2 * (k + 4) - 2 = 2 * k + 6 := by rw [h2k8]; rfl
        have h2 : ¬ (2 * (k + 4) - 2 < 2) := Nat.not_lt.mpr (by rw [hsub1]; exact Nat.le_trans (by decide : 2 ≤ 6) (Nat.le_add_left 6 (2 * k)))
        simp only [h2, ↓reduceIte]
        have h3 : 2 * (k + 4) - 2 - 2 = 2 * k + 4 := by rw [hsub1]; rfl
        rw [h3]; rfl
      change QMod.smulQ _ (U_ser (2 * (k + 4))) =
        QMod.add (QMod.smulQ 6 (FPS.mul U_ser U_ser (2 * (k + 4))))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) (g2t4 (2 * (k + 4)))))
      rw [hgt, QMod.smulQ_zero, show QMod.neg QMod.zero = QMod.zero from rfl, QMod.add_zero]
      have hk4ne : k + 4 ≠ 0 := Nat.succ_ne_zero (k + 3)
      rw [U_ser_even (k + 4)]
      simp only [hk4ne, ↓reduceIte]
      rw [U_ser_sq_even (k + 4)]
      -- Split `finSum (k + 5)` into `j = 0`, `j = 1`, `j = 2..k+2`, `j = k+3`, `j = k+4`:
      have hsplit : CommQAlg.finSum (k + 5) (fun j => QMod.mul (U_ser (2 * j)) (U_ser (2 * (k + 4 - j)))) =
          QMod.add (QMod.smulQ 2 (weierstrassD (k + 4)))
            (CommQAlg.finSum (k + 1) (fun i => QMod.mul (weierstrassD (i + 2)) (weierstrassD (k + 4 - (i + 2))))) := by
        -- Peel top two terms (`j = k + 4`, `j = k + 3`) and bottom two terms (`j = 0`, `j = 1`):
        change QMod.add
            (QMod.add
              (CommQAlg.finSum (k + 3) (fun j => QMod.mul (U_ser (2 * j)) (U_ser (2 * (k + 4 - j)))))
              (QMod.mul (U_ser (2 * (k + 3))) (U_ser (2 * (k + 4 - (k + 3))))))
            (QMod.mul (U_ser (2 * (k + 4))) (U_ser (2 * (k + 4 - (k + 4))))) = _
        have htop1 : QMod.mul (U_ser (2 * (k + 3))) (U_ser (2 * (k + 4 - (k + 3)))) = QMod.zero := by
          have : k + 4 - (k + 3) = 1 := Nat.add_sub_cancel_left (k + 3) 1
          rw [this, U_ser_2, QMod.mul_zero]
        have htop2 : QMod.mul (U_ser (2 * (k + 4))) (U_ser (2 * (k + 4 - (k + 4)))) = weierstrassD (k + 4) := by
          have : k + 4 - (k + 4) = 0 := Nat.sub_self (k + 4)
          rw [this, U_ser_0, QMod.mul_one, U_ser_even (k + 4)]
          simp only [hk4ne, ↓reduceIte]
        rw [htop1, QMod.add_zero, htop2]
        -- Shift lower index by 2: `finSum (n + 2) f = f 0 + f 1 + finSum n (fun i => f (i + 2))`
        have hshift2 : ∀ (n : Nat) (f : Nat → QMod),
            CommQAlg.finSum (n + 2) f =
              QMod.add (QMod.add (f 0) (f 1)) (CommQAlg.finSum n (fun i => f (i + 2))) := by
          intro n f
          induction n with
          | zero =>
            change QMod.add (QMod.add QMod.zero (f 0)) (f 1) = QMod.add (QMod.add (f 0) (f 1)) QMod.zero
            rw [QMod.zero_add, QMod.add_zero]
          | succ n' ih =>
            change QMod.add (CommQAlg.finSum (n' + 2) f) (f (n' + 2)) =
              QMod.add (QMod.add (f 0) (f 1)) (QMod.add (CommQAlg.finSum n' (fun i => f (i + 2))) (f (n' + 2)))
            rw [ih, QMod.add_assoc]
        rw [hshift2 (k + 1)]
        have hbot0 : QMod.mul (U_ser (2 * 0)) (U_ser (2 * (k + 4 - 0))) = weierstrassD (k + 4) := by
          rw [U_ser_0, QMod.one_mul, Nat.sub_zero, U_ser_even (k + 4)]
          simp only [hk4ne, ↓reduceIte]
        have hbot1 : QMod.mul (U_ser (2 * 1)) (U_ser (2 * (k + 4 - 1))) = QMod.zero := by
          rw [U_ser_2, QMod.zero_mul]
        rw [hbot0, hbot1, QMod.add_zero]
        have hmid : CommQAlg.finSum (k + 1) (fun i => QMod.mul (U_ser (2 * (i + 2))) (U_ser (2 * (k + 4 - (i + 2))))) =
            CommQAlg.finSum (k + 1) (fun i => QMod.mul (weierstrassD (i + 2)) (weierstrassD (k + 4 - (i + 2)))) := by
          apply CommQAlg.finSum_congr
          intro i hi
          rw [U_ser_even (i + 2), U_ser_even (k + 4 - (i + 2))]
          have hne1 : i + 2 ≠ 0 := Nat.succ_ne_zero (i + 1)
          have hne2 : k + 4 - (i + 2) ≠ 0 := by
            have hlt : i + 2 < k + 4 := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 2) (Nat.le_succ (k + 3))
            exact Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
          simp only [hne1, hne2, ↓reduceIte]
        rw [hmid]
        have h2d : QMod.add (weierstrassD (k + 4)) (weierstrassD (k + 4)) = QMod.smulQ 2 (weierstrassD (k + 4)) := by
          have h2eq : (2 : RatQ) = 1 + 1 := by decide
          rw [h2eq, QMod.add_smulQ, QMod.one_smulQ]
        rw [QMod.add_comm (weierstrassD (k + 4)), QMod.add_assoc, h2d, QMod.add_comm]
      rw [hsplit, QMod.smulQ_add, ← QMod.mul_smulQ]
      -- Now use `weierstrassD_rec`: `((2m+1)(m-3)) * d_m = 3 * S`, so `6 * S = 2(2m+1)(m-3) d_m`!
      let m := k + 4
      have hrec := weierstrassD_rec m hm4
      have hm_sub : m - 3 = k + 1 := rfl
      have hden_pos : 0 < (2 * m + 1) * (m - 3) := by
        have h1 : 0 < 2 * m + 1 := Nat.succ_pos (2 * m)
        have h2 : 0 < m - 3 := by rw [hm_sub]; exact Nat.succ_pos k
        exact Nat.mul_pos h1 h2
      have hden_ne : RatQ.ofNat ((2 * m + 1) * (m - 3)) ≠ 0 := RatQ.ofNat_ne_zero hden_pos
      have h3ne : (3 : RatQ) ≠ 0 := by decide
      have hS : QMod.smulQ 6
          (CommQAlg.finSum (k + 1) (fun i => QMod.mul (weierstrassD (i + 2)) (weierstrassD (k + 4 - (i + 2))))) =
          QMod.smulQ (RatQ.ofNat (2 * ((2 * m + 1) * (m - 3)))) (weierstrassD m) := by
        have hmul_rec := congrArg (QMod.smulQ (RatQ.ofNat (2 * ((2 * m + 1) * (m - 3))))) hrec
        rw [← QMod.mul_smulQ] at hmul_rec
        have hcoef : RatQ.ofNat (2 * ((2 * m + 1) * (m - 3))) * RatQ.ofFrac 3 ((2 * m + 1) * (m - 3)) = 6 := by
          rw [ratQ_ofFrac_eq_mul_inv 3 ((2 * m + 1) * (m - 3)) hden_pos,
              RatQ.ofNat_mul 2, RatQ.mul_comm (RatQ.ofInt 3), ← RatQ.mul_assoc,
              RatQ.mul_assoc (RatQ.ofNat 2), RatQ.ofNat_mul_inv _ hden_pos, RatQ.mul_one]
          decide
        rw [hcoef, hm_sub] at hmul_rec
        exact hmul_rec.symm
      rw [hS, ← QMod.add_smulQ]
      apply congrArg (fun q => QMod.smulQ q (weierstrassD m))
      -- Pure rational arithmetic: `(2m - 3)(2m - 2) = 12 + 2(2m + 1)(m - 3)`!
      have hrat : (RatQ.ofNat (2 * m) - RatQ.ofNat 3) * (RatQ.ofNat (2 * m) - RatQ.ofNat 2) =
          6 * 2 + RatQ.ofNat (2 * ((2 * m + 1) * (m - 3))) := by
        have h2m_eq : 2 * m = 2 * k + 8 := Nat.mul_add 2 k 4
        have h3le : 3 ≤ 2 * m := by rw [h2m_eq]; exact Nat.le_trans (by decide : 3 ≤ 8) (Nat.le_add_left 8 (2 * k))
        have h2le : 2 ≤ 2 * m := Nat.le_trans (by decide : 2 ≤ 3) h3le
        rw [← ratQ_ofNat_sub_ofNat (2 * m) 3 h3le,
            ← ratQ_ofNat_sub_ofNat (2 * m) 2 h2le,
            ← RatQ.ofNat_mul, show (6 : RatQ) * 2 = RatQ.ofNat 12 by decide,
            ← RatQ.ofNat_add]
        apply congrArg RatQ.ofNat
        have h1 : 2 * m - 3 = 2 * k + 5 := by rw [h2m_eq]; rfl
        have h2 : 2 * m - 2 = 2 * k + 6 := by rw [h2m_eq]; rfl
        have h3 : 2 * m + 1 = 2 * k + 9 := by rw [h2m_eq]
        have h4 : m - 3 = k + 1 := rfl
        rw [h1, h2, h3, h4]
        have h4kk : (2 * k) * (2 * k) = 4 * (k * k) := by
          calc
            (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
            _ = 2 * (2 * (k * k)) := by rw [Nat.mul_left_comm k 2 k]
            _ = 4 * (k * k) := by rw [← Nat.mul_assoc]
        have h22kk : 2 * ((2 * k) * k) = 4 * (k * k) := by
          calc
            2 * ((2 * k) * k) = 2 * (2 * (k * k)) := by rw [Nat.mul_assoc 2 k k]
            _ = 4 * (k * k) := by rw [← Nat.mul_assoc]
        have hL : (2 * k + 5) * (2 * k + 6) = 4 * (k * k) + 22 * k + 30 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h4kk,
              show 2 * k * 6 = 12 * k by rw [Nat.mul_right_comm],
              show 5 * (2 * k) = 10 * k by rw [← Nat.mul_assoc],
              show 5 * 6 = 30 by decide]
          calc
            4 * (k * k) + 12 * k + (10 * k + 30)
                = 4 * (k * k) + (12 * k + 10 * k) + 30 := by ac_rfl
            _ = 4 * (k * k) + 22 * k + 30 := by rw [← Nat.add_mul]
        have hR : 12 + 2 * ((2 * k + 9) * (k + 1)) = 4 * (k * k) + 22 * k + 30 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, h22kk,
              Nat.mul_one, Nat.mul_one,
              show 2 * (2 * k) = 4 * k by rw [← Nat.mul_assoc],
              show 2 * (9 * k) = 18 * k by rw [← Nat.mul_assoc],
              show 2 * 9 = 18 by decide]
          calc
            12 + (4 * (k * k) + 4 * k + (18 * k + 18))
                = 4 * (k * k) + (4 * k + 18 * k) + (12 + 18) := by ac_rfl
            _ = 4 * (k * k) + 22 * k + 30 := by rw [← Nat.add_mul]
        exact hL.trans hR.symm
      exact hrat
  · have hn : n = 2 * (n / 2) + 1 := nat_eq_two_mul_div_add_one_of_odd hev
    rw [hn]
    generalize n / 2 = m
    rw [shiftOp_coeff, show V_ser (2 * m + 1) = shiftOp 2 U_ser (2 * m + 1) from rfl,
        shiftOp_coeff, U_ser_odd m, QMod.smulQ_zero, QMod.smulQ_zero]
    have hg0 : g2t4 (2 * m + 1) = QMod.zero := by
      unfold g2t4
      match m with
      | 0 => rfl
      | 1 => rfl
      | k + 2 =>
        rw [shift2_coeff, shift2_coeff]
        have heq : 2 * (k + 2) + 1 = 2 * k + 5 := by rw [Nat.mul_add 2 k 2]
        have h1 : ¬ (2 * (k + 2) + 1 < 2) := Nat.not_lt.mpr (by rw [heq]; exact Nat.le_trans (by decide : 2 ≤ 5) (Nat.le_add_left 5 (2 * k)))
        have hsub1 : 2 * (k + 2) + 1 - 2 = 2 * k + 3 := by rw [heq]; rfl
        have h2 : ¬ (2 * (k + 2) + 1 - 2 < 2) := Nat.not_lt.mpr (by rw [hsub1]; exact Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left 3 (2 * k)))
        simp only [h1, h2, ↓reduceIte]
        have h3 : 2 * (k + 2) + 1 - 2 - 2 = 2 * k + 1 := by rw [hsub1]; rfl
        rw [h3]; rfl
    change QMod.zero = QMod.add (QMod.smulQ 6 (FPS.mul U_ser U_ser (2 * m + 1)))
      (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) (g2t4 (2 * m + 1))))
    rw [U_ser_sq_odd m, hg0, QMod.smulQ_zero, QMod.smulQ_zero]
    rfl

private theorem shiftOp_eq_zero_of_all_ne {k : Nat} {W : FPS QMod}
    (hD : FPS.Eqv (shiftOp k W) FPS.zero) (hk : W k = QMod.zero) : FPS.Eqv W FPS.zero := by
  intro n
  by_cases hnk : n = k
  · subst hnk; exact hk
  · have h := hD n
    rw [shiftOp_coeff] at h
    have hne : RatQ.ofNat n - RatQ.ofNat k ≠ 0 := by
      intro hz
      have heq : RatQ.ofNat n = RatQ.ofNat k := by
        calc
          RatQ.ofNat n = (RatQ.ofNat n - RatQ.ofNat k) + RatQ.ofNat k := by
            change RatQ.ofNat n = (RatQ.ofNat n + (-RatQ.ofNat k)) + RatQ.ofNat k
            rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
          _ = 0 + RatQ.ofNat k := by rw [hz]
          _ = RatQ.ofNat k := RatQ.zero_add _
      have hnum : (RatQ.ofNat n).num = (RatQ.ofNat k).num := congrArg RatQ.num heq
      have : n = k := Int.ofNat.inj hnum
      exact hnk this
    exact ratQ_smulQ_eq_zero_of_ne_zero hne h

/-- Step 2: Weierstrass cubic ODE `V² = 4 U³ - g₂ t⁴ U - g₃ t⁶` in `FPS QMod`. -/
private theorem step2_weierstrass_ode :
    FPS.Eqv (FPS.mul V_ser V_ser)
      (FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)) g3t6) := by
  let RHS := FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)) g3t6
  let W := FPS.sub (FPS.mul V_ser V_ser) RHS
  apply FPS.eqv_of_sub_eqv_zero
  apply shiftOp_eq_zero_of_all_ne (k := 6)
  · -- Show `D₆(V²) = D₆(RHS) = V · (12 U² - g₂ t⁴)`:
    have hLV : FPS.Eqv (shiftOp 6 (FPS.mul V_ser V_ser))
        (FPS.mul V_ser Q12_ser) := by
      have h1 := shiftOp_mul 3 3 V_ser V_ser
      have h2 : FPS.Eqv (FPS.add (FPS.mul (shiftOp 3 V_ser) V_ser) (FPS.mul V_ser (shiftOp 3 V_ser)))
          (FPS.smulQ 2 (FPS.mul V_ser (shiftOp 3 V_ser))) := fun n => by
        change QMod.add (FPS.mul (shiftOp 3 V_ser) V_ser n) (FPS.mul V_ser (shiftOp 3 V_ser) n) =
          QMod.smulQ 2 (FPS.mul V_ser (shiftOp 3 V_ser) n)
        rw [FPS.mul_comm (shiftOp 3 V_ser) V_ser n]
        have h2q : (2 : RatQ) = 1 + 1 := by decide
        rw [h2q, QMod.add_smulQ, QMod.one_smulQ]
      have h3 := FPS.smulQ_congr 2 (FPS.mul_congr (FPS.Eqv.refl V_ser) step1_D3_V)
      have h4 : FPS.Eqv
          (FPS.smulQ 2 (FPS.mul V_ser (FPS.sub (FPS.smulQ 6 (FPS.mul U_ser U_ser)) (FPS.smulQ (RatQ.ofFrac 1 2) g2t4))))
          (FPS.mul V_ser Q12_ser) := by
        refine (FPS.smulQ_mul_right 2 V_ser _).symm.trans ?_
        apply FPS.mul_congr (FPS.Eqv.refl V_ser)
        refine (fps_smulQ_sub 2 _ _).trans ?_
        apply FPS.sub_congr
        · exact (fps_mul_smulQ 2 6 _).trans (fps_smulQ_eq (by decide : (2 : RatQ) * 6 = 12) _)
        · exact (fps_mul_smulQ 2 (RatQ.ofFrac 1 2) _).trans
            ((fps_smulQ_eq (by decide : (2 : RatQ) * RatQ.ofFrac 1 2 = 1) _).trans
              (fps_one_smulQ g2t4))
      exact h1.trans (h2.trans (h3.trans h4))
    have hD6_U3 : FPS.Eqv (shiftOp 6 (FPS.mul U_ser (FPS.mul U_ser U_ser)))
        (FPS.smulQ 3 (FPS.mul V_ser (FPS.mul U_ser U_ser))) := by
      have h1 := shiftOp_mul 2 4 U_ser (FPS.mul U_ser U_ser)
      have h2 := shiftOp_mul 2 2 U_ser U_ser
      have h2' : FPS.Eqv (shiftOp 4 (FPS.mul U_ser U_ser)) (FPS.smulQ 2 (FPS.mul V_ser U_ser)) :=
        h2.trans (fun n => by
          change QMod.add (FPS.mul V_ser U_ser n) (FPS.mul U_ser V_ser n) =
            QMod.smulQ 2 (FPS.mul V_ser U_ser n)
          rw [FPS.mul_comm U_ser V_ser n]
          have h2q : (2 : RatQ) = 1 + 1 := by decide
          rw [h2q, QMod.add_smulQ, QMod.one_smulQ])
      have h3 : FPS.Eqv (FPS.mul U_ser (shiftOp 4 (FPS.mul U_ser U_ser)))
          (FPS.smulQ 2 (FPS.mul V_ser (FPS.mul U_ser U_ser))) :=
        (FPS.mul_congr (FPS.Eqv.refl U_ser) h2').trans
          ((FPS.smulQ_mul_right 2 U_ser (FPS.mul V_ser U_ser)).trans
            (FPS.smulQ_congr 2 (FPS.mul_left_comm U_ser V_ser U_ser)))
      refine h1.trans ((FPS.add_congr (FPS.Eqv.refl _) h3).trans (fun n => ?_))
      change QMod.add (FPS.mul V_ser (FPS.mul U_ser U_ser) n)
          (QMod.smulQ 2 (FPS.mul V_ser (FPS.mul U_ser U_ser) n)) =
        QMod.smulQ 3 (FPS.mul V_ser (FPS.mul U_ser U_ser) n)
      have h3q : (3 : RatQ) = 1 + 2 := by decide
      rw [h3q, QMod.add_smulQ, QMod.one_smulQ]
    have hD6_g2U : FPS.Eqv (shiftOp 6 (FPS.mul g2t4 U_ser)) (FPS.mul V_ser g2t4) := by
      have h1 := shiftOp_mul 4 2 g2t4 U_ser
      have h2 := FPS.mul_congr (shiftOp_shift4_const g2QM) (FPS.Eqv.refl U_ser)
      exact h1.trans ((FPS.add_congr (h2.trans (FPS.zero_mul U_ser)) (FPS.Eqv.refl _)).trans
        ((FPS.zero_add _).trans (FPS.mul_comm g2t4 V_ser)))
    have hRR : FPS.Eqv (shiftOp 6 RHS) (FPS.mul V_ser Q12_ser) := by
      have h1 := shiftOp_sub 6 (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)) g3t6
      have h2 := shiftOp_sub 6 (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)
      have h3 := (shiftOp_smulQ 6 4 _).trans
        ((FPS.smulQ_congr 4 hD6_U3).trans
          ((fps_mul_smulQ 4 3 _).trans
            (fps_smulQ_eq (by decide : (4 : RatQ) * 3 = 12) _)))
      have h4 : FPS.Eqv (FPS.sub (FPS.smulQ 12 (FPS.mul V_ser (FPS.mul U_ser U_ser))) (FPS.mul V_ser g2t4))
          (FPS.mul V_ser Q12_ser) := by
        have ha : FPS.Eqv (FPS.smulQ 12 (FPS.mul V_ser (FPS.mul U_ser U_ser)))
            (FPS.mul V_ser (FPS.smulQ 12 (FPS.mul U_ser U_ser))) :=
          (FPS.smulQ_mul_right 12 V_ser (FPS.mul U_ser U_ser)).symm
        have hb : FPS.Eqv (FPS.neg (FPS.mul V_ser g2t4)) (FPS.mul V_ser (FPS.neg g2t4)) :=
          (FPS.mul_neg V_ser g2t4).symm
        exact (FPS.add_congr ha hb).trans (FPS.left_distrib V_ser _ _).symm
      have hsub0 : FPS.Eqv (FPS.sub (FPS.mul V_ser Q12_ser) FPS.zero) (FPS.mul V_ser Q12_ser) := fun n => by
        change QMod.add _ (QMod.neg QMod.zero) = _
        exact QMod.add_zero _
      exact h1.trans ((FPS.sub_congr (h2.trans ((FPS.sub_congr h3 hD6_g2U).trans h4)) (shiftOp_shift6_const g3QM)).trans hsub0)
    exact (shiftOp_sub 6 (FPS.mul V_ser V_ser) RHS).trans
      ((FPS.sub_congr hLV hRR).trans (FPS.sub_self (FPS.mul V_ser Q12_ser)))
  · -- Check coefficient `n = 6` directly by finite evaluation (`W 6 = 0`):
    have hV0 : V_ser 0 = QMod.smulQ (-2) QMod.one := by
      rw [show V_ser 0 = shiftOp 2 U_ser 0 from rfl, shiftOp_coeff, U_ser_0]; decide
    have hV1 : V_ser 1 = QMod.zero := by
      rw [show V_ser 1 = shiftOp 2 U_ser 1 from rfl, shiftOp_coeff, U_ser_odd 0]; exact QMod.smulQ_zero _
    have hV2 : V_ser 2 = QMod.zero := by
      rw [show V_ser 2 = shiftOp 2 U_ser 2 from rfl, shiftOp_coeff, U_ser_2]; exact QMod.smulQ_zero _
    have hV3 : V_ser 3 = QMod.zero := by
      rw [show V_ser 3 = shiftOp 2 U_ser 3 from rfl, shiftOp_coeff, U_ser_odd 1]; exact QMod.smulQ_zero _
    have hV4 : V_ser 4 = QMod.smulQ 2 (weierstrassD 2) := by
      rw [show V_ser 4 = shiftOp 2 U_ser 4 from rfl, shiftOp_coeff, U_ser_4]; decide
    have hV5 : V_ser 5 = QMod.zero := by
      rw [show V_ser 5 = shiftOp 2 U_ser 5 from rfl, shiftOp_coeff, U_ser_odd 2]; exact QMod.smulQ_zero _
    have hV6 : V_ser 6 = QMod.smulQ 4 (weierstrassD 3) := by
      rw [show V_ser 6 = shiftOp 2 U_ser 6 from rfl, shiftOp_coeff, U_ser_6]; decide
    have hV2_6 : FPS.mul V_ser V_ser 6 = QMod.smulQ (-16) (weierstrassD 3) := by
      change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero
        (QMod.mul (V_ser 0) (V_ser 6))) (QMod.mul (V_ser 1) (V_ser 5)))
        (QMod.mul (V_ser 2) (V_ser 4))) (QMod.mul (V_ser 3) (V_ser 3)))
        (QMod.mul (V_ser 4) (V_ser 2))) (QMod.mul (V_ser 5) (V_ser 1)))
        (QMod.mul (V_ser 6) (V_ser 0)) = _
      rw [hV0, hV1, hV2, hV3, hV4, hV5, hV6, weierstrassD_2, weierstrassD_3]; decide
    have hU2_0 : FPS.mul U_ser U_ser 0 = QMod.one := by
      rw [U_ser_sq_even 0]; change QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 0)) = _
      rw [U_ser_0]; decide
    have hU2_1 : FPS.mul U_ser U_ser 1 = QMod.zero := U_ser_sq_odd 0
    have hU2_2 : FPS.mul U_ser U_ser 2 = QMod.zero := by
      rw [U_ser_sq_even 1]
      change QMod.add (QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 2))) (QMod.mul (U_ser 2) (U_ser 0)) = _
      rw [U_ser_0, U_ser_2]; decide
    have hU2_3 : FPS.mul U_ser U_ser 3 = QMod.zero := U_ser_sq_odd 1
    have hU2_4 : FPS.mul U_ser U_ser 4 = QMod.smulQ 2 (weierstrassD 2) := by
      rw [U_ser_sq_even 2]
      change QMod.add (QMod.add (QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 4))) (QMod.mul (U_ser 2) (U_ser 2))) (QMod.mul (U_ser 4) (U_ser 0)) = _
      rw [U_ser_0, U_ser_2, U_ser_4, weierstrassD_2]; decide
    have hU2_5 : FPS.mul U_ser U_ser 5 = QMod.zero := U_ser_sq_odd 2
    have hU2_6 : FPS.mul U_ser U_ser 6 = QMod.smulQ 2 (weierstrassD 3) := by
      rw [U_ser_sq_even 3]
      change QMod.add (QMod.add (QMod.add (QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 6))) (QMod.mul (U_ser 2) (U_ser 4))) (QMod.mul (U_ser 4) (U_ser 2))) (QMod.mul (U_ser 6) (U_ser 0)) = _
      rw [U_ser_0, U_ser_2, U_ser_4, U_ser_6, weierstrassD_2, weierstrassD_3]; decide
    have hU3_6 : FPS.mul U_ser (FPS.mul U_ser U_ser) 6 = QMod.smulQ 3 (weierstrassD 3) := by
      change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero
        (QMod.mul (U_ser 0) (FPS.mul U_ser U_ser 6))) (QMod.mul (U_ser 1) (FPS.mul U_ser U_ser 5)))
        (QMod.mul (U_ser 2) (FPS.mul U_ser U_ser 4))) (QMod.mul (U_ser 3) (FPS.mul U_ser U_ser 3)))
        (QMod.mul (U_ser 4) (FPS.mul U_ser U_ser 2))) (QMod.mul (U_ser 5) (FPS.mul U_ser U_ser 1)))
        (QMod.mul (U_ser 6) (FPS.mul U_ser U_ser 0)) = _
      rw [U_ser_0, U_ser_odd 0, U_ser_2, U_ser_odd 1, U_ser_4, U_ser_odd 2, U_ser_6,
          hU2_0, hU2_1, hU2_2, hU2_3, hU2_4, hU2_5, hU2_6, weierstrassD_2, weierstrassD_3]; decide
    have hg2U_6 : FPS.mul g2t4 U_ser 6 = QMod.zero := by
      have hmul := (shift2_mul_left (shift2 (FPS.const g2QM)) U_ser 6).trans
        (fps_shift2_congr (shift2_mul_left (FPS.const g2QM) U_ser) 6)
      change FPS.mul (shift2 (shift2 (FPS.const g2QM))) U_ser 6 = QMod.zero
      rw [hmul, shift2_coeff, shift2_coeff]
      have hc := FPS.const_mul g2QM U_ser 2
      rw [hc]
      change QMod.mul g2QM (U_ser 2) = QMod.zero
      rw [U_ser_2, QMod.mul_zero]
    have hg3_6 : g3t6 6 = g3QM := rfl
    change QMod.add (FPS.mul V_ser V_ser 6)
      (QMod.neg (QMod.add (QMod.add (QMod.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser) 6))
        (QMod.neg (FPS.mul g2t4 U_ser 6))) (QMod.neg (g3t6 6)))) = QMod.zero
    rw [hV2_6, hU3_6, hg2U_6, hg3_6, weierstrassD_3]
    decide

/-- Step 3: `D₁(G) = (1/12) E₂ t² - U`. -/
private theorem step3_D1_G :
    FPS.Eqv (shiftOp 1 G_ser) (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 12) E2t2) U_ser) := by
  intro n
  by_cases hev : n % 2 = 0
  · have hn : n = 2 * (n / 2) := nat_eq_two_mul_div_of_even hev
    rw [hn]
    generalize n / 2 = m
    rw [shiftOp_coeff]
    match m with
    | 0 =>
      have hG0 : G_ser 0 = QMod.one := by
        change QMod.add QMod.one (QMod.smulQ (RatQ.ofNat 0) (Leven_ser 0)) = QMod.one
        rw [show RatQ.ofNat 0 = 0 from rfl, QMod.zero_smulQ, QMod.add_zero]
      rw [hG0]
      change QMod.smulQ (RatQ.ofNat 0 - RatQ.ofNat 1) QMod.one =
        QMod.add (QMod.smulQ (RatQ.ofFrac 1 12) QMod.zero) (QMod.neg (U_ser 0))
      rw [U_ser_0]; decide
    | 1 =>
      have hG2 : G_ser 2 = QMod.smulQ (RatQ.ofFrac 1 12) QMod.E2 := by
        change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 2) (weierstrassLog 1)) = _
        rw [QMod.zero_add]; unfold weierstrassLog; decide
      rw [hG2]
      change QMod.smulQ (RatQ.ofNat 2 - RatQ.ofNat 1) _ =
        QMod.add (QMod.smulQ (RatQ.ofFrac 1 12) QMod.E2) (QMod.neg (U_ser 2))
      rw [U_ser_2]; decide
    | k + 2 =>
      have hGm : G_ser (2 * (k + 2)) = QMod.smulQ (RatQ.ofNat (2 * (k + 2))) (weierstrassLog (k + 2)) := by
        change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat (2 * (k + 2))) (embedEven weierstrassLog (2 * (k + 2)))) = _
        rw [QMod.zero_add]
        unfold embedEven
        have hmod : (2 * (k + 2)) % 2 = 0 := nat_two_mul_mod (k + 2)
        have hdiv : (2 * (k + 2)) / 2 = k + 2 := nat_two_mul_div (k + 2)
        simp only [hmod, ↓reduceIte, hdiv]
      have hE0 : E2t2 (2 * (k + 2)) = QMod.zero := by
        unfold E2t2
        rw [shift2_coeff]
        have heq : 2 * (k + 2) = 2 * k + 4 := Nat.mul_add 2 k 2
        have h1 : ¬ (2 * (k + 2) < 2) := Nat.not_lt.mpr (by rw [heq]; exact Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_left 4 (2 * k)))
        simp only [h1, ↓reduceIte]
        have h2 : 2 * (k + 2) - 2 = 2 * k + 2 := by rw [heq]; rfl
        rw [h2]; rfl
      rw [hGm, ← QMod.mul_smulQ]
      change QMod.smulQ _ (weierstrassLog (k + 2)) =
        QMod.add (QMod.smulQ (RatQ.ofFrac 1 12) (E2t2 (2 * (k + 2)))) (QMod.neg (U_ser (2 * (k + 2))))
      have hk2ne : k + 2 ≠ 0 := Nat.succ_ne_zero (k + 1)
      rw [hE0, QMod.smulQ_zero, QMod.zero_add, U_ser_even (k + 2)]
      simp only [hk2ne, ↓reduceIte]
      unfold weierstrassLog
      rw [← QMod.mul_smulQ, qmod_neg_eq_smulQ]
      apply congrArg (fun q => QMod.smulQ q (weierstrassD (k + 2)))
      let a := 2 * (k + 2)
      have ha_eq : a = 2 * k + 4 := Nat.mul_add 2 k 2
      have ha1 : 1 ≤ a := by rw [ha_eq]; exact Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_add_left 4 (2 * k))
      have ha_pos : 0 < a := ha1
      have ha_sub_pos : 0 < a - 1 := by rw [ha_eq]; exact Nat.succ_pos (2 * k + 2)
      have hden_pos : 0 < a * (a - 1) := Nat.mul_pos ha_pos ha_sub_pos
      rw [← ratQ_ofNat_sub_ofNat a 1 ha1, ← RatQ.ofNat_mul (a - 1) a, Nat.mul_comm (a - 1) a,
          ratQ_ofFrac_eq_mul_inv (-1) (a * (a - 1)) hden_pos,
          RatQ.mul_comm (RatQ.ofInt (-1)), ← RatQ.mul_assoc,
          RatQ.ofNat_mul_inv _ hden_pos, RatQ.one_mul]
      rfl
  · have hn : n = 2 * (n / 2) + 1 := nat_eq_two_mul_div_add_one_of_odd hev
    rw [hn]
    generalize n / 2 = m
    have hGm : G_ser (2 * m + 1) = QMod.zero := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat (2 * m + 1)) (embedEven weierstrassLog (2 * m + 1))) = QMod.zero
      rw [QMod.zero_add]
      unfold embedEven
      have hmod : (2 * m + 1) % 2 ≠ 0 := nat_two_mul_add_one_mod_ne m
      simp only [hmod, ↓reduceIte]
      exact QMod.smulQ_zero _
    have hE0 : E2t2 (2 * m + 1) = QMod.zero := by
      unfold E2t2
      match m with
      | 0 => rfl
      | k + 1 =>
        rw [shift2_coeff]
        have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by rw [Nat.mul_succ 2 k]
        have h1 : ¬ (2 * (k + 1) + 1 < 2) := Nat.not_lt.mpr (by rw [heq]; exact Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left 3 (2 * k)))
        simp only [h1, ↓reduceIte]
        have h2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by rw [heq]; rfl
        rw [h2]; rfl
    rw [shiftOp_coeff, hGm, QMod.smulQ_zero]
    change QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 1 12) (E2t2 (2 * m + 1)))
      (QMod.neg (U_ser (2 * m + 1)))
    rw [hE0, U_ser_odd m, QMod.smulQ_zero]
    rfl

/-! #### Step 4: `F̃ = 2 t² θU - 4 U² - 2 G V - (1/3) E₂ t² U + (2/3) g₂ t⁴ ≈ 0` -/

private def F_A1 : FPS QMod := FPS.smulQ 2 (shift2 (thetaFPS U_ser))
private def F_A2 : FPS QMod := FPS.smulQ (-2) (FPS.mul G_ser V_ser)
private def F_A3 : FPS QMod :=
  FPS.add (FPS.smulQ (-4) (FPS.mul U_ser U_ser))
    (FPS.add (FPS.smulQ (RatQ.ofFrac (-1) 3) (FPS.mul E2t2 U_ser))
      (FPS.smulQ (RatQ.ofFrac 2 3) g2t4))
private def F_tilde : FPS QMod := FPS.add F_A1 (FPS.add F_A2 F_A3)

private theorem thetaFPS_g2t4 :
    FPS.Eqv (FPS.smulQ 2 (shift2 (thetaFPS g2t4)))
      (FPS.add (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul E2t2 g2t4)) (FPS.smulQ 12 g3t6)) := by
  have h1 : FPS.Eqv (thetaFPS g2t4) (shift2 (shift2 (FPS.const (QMod.theta g2QM)))) :=
    (fps_theta_shift2 _).trans (fps_shift2_congr ((fps_theta_shift2 _).trans (fps_shift2_congr (fun n => by
      cases n with
      | zero => rfl
      | succ _ =>
        have htz : QMod.theta QMod.zero = QMod.zero := by decide
        exact htz))))
  have h2 : FPS.Eqv (FPS.mul E2t2 g2t4) (shift2 (shift2 (shift2 (FPS.const (QMod.mul QMod.E2 g2QM))))) :=
    (shift2_mul_left (FPS.const QMod.E2) g2t4).trans
      (fps_shift2_congr ((shift2_mul_right _ (shift2 (FPS.const g2QM))).trans
        (fps_shift2_congr ((shift2_mul_right _ (FPS.const g2QM)).trans
          (fps_shift2_congr (fps_const_mul_const QMod.E2 g2QM))))))
  intro n
  have hL := (FPS.smulQ_congr 2 (fps_shift2_congr h1) n)
  rw [hL]
  have hR := FPS.add_congr (FPS.smulQ_congr (RatQ.ofFrac 2 3) h2) (FPS.Eqv.refl (FPS.smulQ 12 g3t6)) n
  rw [hR]
  match n with
  | 0 => exact (by decide : QMod.smulQ 2 QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero) (QMod.smulQ 12 QMod.zero))
  | 1 => exact (by decide : QMod.smulQ 2 QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero) (QMod.smulQ 12 QMod.zero))
  | 2 => exact (by decide : QMod.smulQ 2 QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero) (QMod.smulQ 12 QMod.zero))
  | 3 => exact (by decide : QMod.smulQ 2 QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero) (QMod.smulQ 12 QMod.zero))
  | 4 => exact (by decide : QMod.smulQ 2 QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero) (QMod.smulQ 12 QMod.zero))
  | 5 => exact (by decide : QMod.smulQ 2 QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero) (QMod.smulQ 12 QMod.zero))
  | 6 =>
    change QMod.smulQ 2 (QMod.theta g2QM) =
      QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) (QMod.mul QMod.E2 g2QM)) (QMod.smulQ 12 g3QM)
    rw [theta_g2QM]; decide
  | k + 7 =>
    change QMod.smulQ 2 QMod.zero = QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero) (QMod.smulQ 12 QMod.zero)
    decide

private theorem thetaFPS_g3t6 :
    FPS.Eqv (FPS.smulQ 2 (shift2 (thetaFPS g3t6)))
      (FPS.add (FPS.mul E2t2 g3t6) (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul g2t4 g2t4))) := by
  have h1 : FPS.Eqv (thetaFPS g3t6) (shift2 (shift2 (shift2 (FPS.const (QMod.theta g3QM))))) :=
    (fps_theta_shift2 _).trans (fps_shift2_congr ((fps_theta_shift2 _).trans
      (fps_shift2_congr ((fps_theta_shift2 _).trans (fps_shift2_congr (fun n => by
        cases n with
        | zero => rfl
        | succ _ =>
          have htz : QMod.theta QMod.zero = QMod.zero := by decide
          exact htz))))))
  have h2 : FPS.Eqv (FPS.mul E2t2 g3t6)
      (shift2 (shift2 (shift2 (shift2 (FPS.const (QMod.mul QMod.E2 g3QM)))))) :=
    (shift2_mul_left (FPS.const QMod.E2) g3t6).trans
      (fps_shift2_congr ((shift2_mul_right _ _).trans
        (fps_shift2_congr ((shift2_mul_right _ _).trans
          (fps_shift2_congr ((shift2_mul_right _ _).trans
            (fps_shift2_congr (fps_const_mul_const QMod.E2 g3QM))))))))
  have h3 : FPS.Eqv (FPS.mul g2t4 g2t4)
      (shift2 (shift2 (shift2 (shift2 (FPS.const (QMod.mul g2QM g2QM)))))) :=
    (shift2_mul_left _ g2t4).trans
      (fps_shift2_congr ((shift2_mul_left _ g2t4).trans
        (fps_shift2_congr ((shift2_mul_right _ _).trans
          (fps_shift2_congr ((shift2_mul_right _ _).trans
            (fps_shift2_congr (fps_const_mul_const g2QM g2QM))))))))
  intro n
  have hL := FPS.smulQ_congr 2 (fps_shift2_congr h1) n
  have hR := FPS.add_congr h2 (FPS.smulQ_congr (RatQ.ofFrac 2 3) h3) n
  rw [hL, hR]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    change QMod.smulQ 2 QMod.zero = QMod.add QMod.zero (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero)
    decide
  | 8 =>
    change QMod.smulQ 2 (QMod.theta g3QM) =
      QMod.add (QMod.mul QMod.E2 g3QM) (QMod.smulQ (RatQ.ofFrac 2 3) (QMod.mul g2QM g2QM))
    rw [theta_g3QM]; decide
  | k + 9 =>
    change QMod.smulQ 2 QMod.zero = QMod.add QMod.zero (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero)
    decide

private theorem step4_block_A1 :
    FPS.Eqv (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A1))
      (FPS.sub (FPS.sub (FPS.mul Q12_ser F_A1)
          (FPS.mul (FPS.add (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul E2t2 g2t4)) (FPS.smulQ 12 g3t6)) U_ser))
        (FPS.add (FPS.mul E2t2 g3t6) (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul g2t4 g2t4)))) := by
  -- `D₄(F_A1) = 2 t² θV`
  have hD : FPS.Eqv (shiftOp 4 F_A1) (FPS.smulQ 2 (shift2 (thetaFPS V_ser))) :=
    (shiftOp_smulQ 4 2 _).trans
      (FPS.smulQ_congr 2 ((shiftOp_shift2 2 _).trans
        (fps_shift2_congr (shiftOp_thetaFPS 2 U_ser))))
  -- Differentiate `V² = 4 U³ - g₂t⁴ U - g₃t⁶` with `thetaFPS`:
  have hthV2 : FPS.Eqv (thetaFPS (FPS.mul V_ser V_ser))
      (FPS.smulQ 2 (FPS.mul V_ser (thetaFPS V_ser))) :=
    (thetaFPS_mul V_ser V_ser).trans (fun n => by
      change QMod.add (FPS.mul (thetaFPS V_ser) V_ser n) (FPS.mul V_ser (thetaFPS V_ser) n) =
        QMod.smulQ 2 (FPS.mul V_ser (thetaFPS V_ser) n)
      rw [FPS.mul_comm (thetaFPS V_ser) V_ser n]
      have h2q : (2 : RatQ) = 1 + 1 := by decide
      rw [h2q, QMod.add_smulQ, QMod.one_smulQ])
  have hthU3 : FPS.Eqv (thetaFPS (FPS.mul U_ser (FPS.mul U_ser U_ser)))
      (FPS.smulQ 3 (FPS.mul (FPS.mul U_ser U_ser) (thetaFPS U_ser))) := by
    have h1 := thetaFPS_mul U_ser (FPS.mul U_ser U_ser)
    have h2 : FPS.Eqv (thetaFPS (FPS.mul U_ser U_ser))
        (FPS.smulQ 2 (FPS.mul U_ser (thetaFPS U_ser))) :=
      (thetaFPS_mul U_ser U_ser).trans (fun n => by
        change QMod.add (FPS.mul (thetaFPS U_ser) U_ser n) (FPS.mul U_ser (thetaFPS U_ser) n) =
          QMod.smulQ 2 (FPS.mul U_ser (thetaFPS U_ser) n)
        rw [FPS.mul_comm (thetaFPS U_ser) U_ser n]
        have h2q : (2 : RatQ) = 1 + 1 := by decide
        rw [h2q, QMod.add_smulQ, QMod.one_smulQ])
    have h3 : FPS.Eqv (FPS.mul U_ser (thetaFPS (FPS.mul U_ser U_ser)))
        (FPS.smulQ 2 (FPS.mul (FPS.mul U_ser U_ser) (thetaFPS U_ser))) :=
      (FPS.mul_congr (FPS.Eqv.refl U_ser) h2).trans
        ((FPS.smulQ_mul_right 2 U_ser _).trans
          (FPS.smulQ_congr 2 (FPS.mul_assoc U_ser U_ser (thetaFPS U_ser)).symm))
    refine h1.trans ((FPS.add_congr (FPS.mul_comm (thetaFPS U_ser) (FPS.mul U_ser U_ser)) h3).trans (fun n => ?_))
    have h3q : (3 : RatQ) = 1 + 2 := by decide
    change QMod.add _ (QMod.smulQ 2 _) = QMod.smulQ 3 _
    rw [h3q, QMod.add_smulQ, QMod.one_smulQ]
  have hth_ode : FPS.Eqv (FPS.smulQ 2 (FPS.mul V_ser (thetaFPS V_ser)))
      (FPS.sub (FPS.sub (FPS.mul Q12_ser (thetaFPS U_ser)) (FPS.mul (thetaFPS g2t4) U_ser))
        (thetaFPS g3t6)) := by
    have h1 := hthV2.symm.trans (thetaFPS_congr step2_weierstrass_ode)
    have h2 := (thetaFPS_sub _ g3t6).trans
      (FPS.sub_congr ((thetaFPS_sub _ _).trans
        (FPS.sub_congr ((thetaFPS_smulQ 4 _).trans
          ((FPS.smulQ_congr 4 hthU3).trans
            ((fps_mul_smulQ 4 3 _).trans
              (fps_smulQ_eq (by decide : (4 : RatQ) * 3 = 12) _))))
          (thetaFPS_mul g2t4 U_ser)))
        (FPS.Eqv.refl _))
    -- Rearrange `12 U² θU - (θ(g₂t⁴) U + g₂t⁴ θU) = (12 U² - g₂t⁴) θU - θ(g₂t⁴) U`:
    have h3 : FPS.Eqv
        (FPS.sub (FPS.smulQ 12 (FPS.mul (FPS.mul U_ser U_ser) (thetaFPS U_ser)))
          (FPS.add (FPS.mul (thetaFPS g2t4) U_ser) (FPS.mul g2t4 (thetaFPS U_ser))))
        (FPS.sub (FPS.mul Q12_ser (thetaFPS U_ser)) (FPS.mul (thetaFPS g2t4) U_ser)) := by
      have hq : FPS.Eqv (FPS.mul Q12_ser (thetaFPS U_ser))
          (FPS.sub (FPS.smulQ 12 (FPS.mul (FPS.mul U_ser U_ser) (thetaFPS U_ser)))
            (FPS.mul g2t4 (thetaFPS U_ser))) :=
        (FPS.right_distrib _ _ _).trans
          (FPS.add_congr (FPS.smulQ_mul_left 12 (FPS.mul U_ser U_ser) (thetaFPS U_ser))
            (FPS.neg_mul g2t4 (thetaFPS U_ser)))
      intro n
      change QMod.add (FPS.smulQ 12 (FPS.mul (FPS.mul U_ser U_ser) (thetaFPS U_ser)) n)
          (QMod.neg (QMod.add (FPS.mul (thetaFPS g2t4) U_ser n) (FPS.mul g2t4 (thetaFPS U_ser) n))) =
        QMod.add (FPS.mul Q12_ser (thetaFPS U_ser) n) (QMod.neg (FPS.mul (thetaFPS g2t4) U_ser n))
      rw [hq n]
      let x := FPS.smulQ 12 (FPS.mul (FPS.mul U_ser U_ser) (thetaFPS U_ser)) n
      let y := FPS.mul (thetaFPS g2t4) U_ser n
      let z := FPS.mul g2t4 (thetaFPS U_ser) n
      change QMod.add x (QMod.neg (QMod.add y z)) = QMod.add (QMod.add x (QMod.neg z)) (QMod.neg y)
      rw [QMod.neg_add_distrib, QMod.add_comm (QMod.neg y) (QMod.neg z), QMod.add_assoc]
    exact h1.trans (h2.trans (FPS.sub_congr h3 (FPS.Eqv.refl _)))
  -- Multiply `hth_ode` by `2 t²`:
  have hLHS : FPS.Eqv (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A1))
      (FPS.smulQ 2 (shift2 (FPS.smulQ 2 (FPS.mul V_ser (thetaFPS V_ser))))) := by
    refine (FPS.mul_congr (FPS.Eqv.refl _) hD).trans ?_
    refine (FPS.smulQ_mul_left 2 V_ser _).trans ?_
    refine FPS.smulQ_congr 2 ?_
    refine (FPS.smulQ_mul_right 2 V_ser _).trans ?_
    exact (FPS.smulQ_congr 2 (shift2_mul_right V_ser (thetaFPS V_ser))).trans
      (fps_shift2_smulQ 2 (FPS.mul V_ser (thetaFPS V_ser))).symm
  refine hLHS.trans ((FPS.smulQ_congr 2 (fps_shift2_congr hth_ode)).trans ?_)
  refine ((FPS.smulQ_congr 2 (fps_shift2_sub _ _)).trans (fps_smulQ_sub 2 _ _)).trans ?_
  apply FPS.sub_congr
  · refine ((FPS.smulQ_congr 2 (fps_shift2_sub _ _)).trans (fps_smulQ_sub 2 _ _)).trans ?_
    apply FPS.sub_congr
    · exact ((FPS.smulQ_congr 2 (shift2_mul_right Q12_ser (thetaFPS U_ser)).symm).trans
        (FPS.smulQ_mul_right 2 Q12_ser _).symm)
    · exact ((FPS.smulQ_congr 2 (shift2_mul_left (thetaFPS g2t4) U_ser).symm).trans
        ((FPS.smulQ_mul_left 2 _ U_ser).symm.trans (FPS.mul_congr thetaFPS_g2t4 (FPS.Eqv.refl U_ser))))
  · exact thetaFPS_g3t6

private theorem step4_block_A2 :
    FPS.Eqv (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A2))
      (FPS.add (FPS.mul Q12_ser F_A2)
        (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul V_ser V_ser)))
          (FPS.smulQ (RatQ.ofFrac 1 3) (FPS.mul E2t2 (FPS.mul V_ser V_ser))))) := by
  have hD : FPS.Eqv (shiftOp 4 F_A2)
      (FPS.add (FPS.smulQ (-1) (FPS.mul Q12_ser G_ser))
        (FPS.sub (FPS.smulQ 2 (FPS.mul U_ser V_ser)) (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 V_ser)))) := by
    have h1 : FPS.Eqv (shiftOp 4 F_A2)
        (FPS.smulQ (-2) (FPS.add (FPS.mul (shiftOp 1 G_ser) V_ser) (FPS.mul G_ser (shiftOp 3 V_ser)))) :=
      (shiftOp_smulQ 4 (-2) (FPS.mul G_ser V_ser)).trans
        (FPS.smulQ_congr (-2) (shiftOp_mul 1 3 G_ser V_ser))
    have hG_part : FPS.Eqv (FPS.smulQ (-2) (FPS.mul (shiftOp 1 G_ser) V_ser))
        (FPS.sub (FPS.smulQ 2 (FPS.mul U_ser V_ser)) (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 V_ser))) := by
      refine (FPS.smulQ_congr (-2) (FPS.mul_congr step3_D1_G (FPS.Eqv.refl V_ser))).trans ?_
      have hd := FPS.right_distrib (FPS.smulQ (RatQ.ofFrac 1 12) E2t2) (FPS.neg U_ser) V_ser
      refine (FPS.smulQ_congr (-2) (hd.trans (FPS.add_congr (FPS.smulQ_mul_left _ _ _) (FPS.neg_mul _ _)))).trans ?_
      refine (fps_smulQ_sub (-2) _ _).trans ?_
      intro n
      have h1q : (-2 : RatQ) * RatQ.ofFrac 1 12 = -(RatQ.ofFrac 1 6) := by decide
      have h2q : -((-2 : RatQ)) = 2 := by decide
      change QMod.add (QMod.smulQ (-2) (QMod.smulQ (RatQ.ofFrac 1 12) (FPS.mul E2t2 V_ser n)))
          (QMod.neg (QMod.smulQ (-2) (FPS.mul U_ser V_ser n))) =
        QMod.add (QMod.smulQ 2 (FPS.mul U_ser V_ser n))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 V_ser n)))
      rw [← QMod.mul_smulQ, h1q, qmod_smulQ_neg, ← qmod_smulQ_neg (-2), h2q, QMod.add_comm]
    have hV_part : FPS.Eqv (FPS.smulQ (-2) (FPS.mul G_ser (shiftOp 3 V_ser)))
        (FPS.smulQ (-1) (FPS.mul Q12_ser G_ser)) := by
      refine (FPS.smulQ_congr (-2) (FPS.mul_congr (FPS.Eqv.refl G_ser) step1_D3_V)).trans ?_
      refine (FPS.smulQ_mul_right (-2) G_ser _).symm.trans ?_
      have hq : FPS.Eqv (FPS.smulQ (-2) (FPS.sub (FPS.smulQ 6 (FPS.mul U_ser U_ser)) (FPS.smulQ (RatQ.ofFrac 1 2) g2t4)))
          (FPS.smulQ (-1) Q12_ser) := by
        refine (fps_smulQ_sub (-2) _ _).trans ?_
        refine (FPS.sub_congr ((fps_mul_smulQ (-2) 6 _).trans (fps_smulQ_eq (by decide : (-2 : RatQ) * 6 = (-1) * 12) _))
          ((fps_mul_smulQ (-2) (RatQ.ofFrac 1 2) _).trans (fps_smulQ_eq (by decide : (-2 : RatQ) * RatQ.ofFrac 1 2 = -1) _))).trans ?_
        exact (FPS.sub_congr (fps_mul_smulQ (-1) 12 _).symm (FPS.Eqv.refl _)).trans (fps_smulQ_sub (-1) _ _).symm
      exact (FPS.mul_congr (FPS.Eqv.refl G_ser) hq).trans
        ((FPS.smulQ_mul_right (-1) G_ser Q12_ser).trans (FPS.smulQ_congr (-1) (FPS.mul_comm G_ser Q12_ser)))
    exact h1.trans ((fps_smulQ_add (-2) _ _).trans
      ((FPS.add_comm _ _).trans (FPS.add_congr hV_part hG_part)))
  refine (FPS.mul_congr (FPS.Eqv.refl _) hD).trans ?_
  refine (FPS.left_distrib _ _ _).trans ?_
  apply FPS.add_congr
  · -- `(2 V) * (-1 * (Q12 * G)) = Q12 * (-2 * (G * V))`
    refine (FPS.smulQ_mul_left 2 V_ser _).trans ?_
    refine (FPS.smulQ_congr 2 (FPS.smulQ_mul_right (-1) V_ser _)).trans ?_
    refine (fps_mul_smulQ 2 (-1) _).trans ?_
    refine ((fps_smulQ_eq (by decide : (2 : RatQ) * (-1) = -2) _).trans
      (FPS.smulQ_congr (-2) ((FPS.mul_left_comm V_ser Q12_ser G_ser).trans
        (FPS.mul_congr (FPS.Eqv.refl Q12_ser) (FPS.mul_comm V_ser G_ser))))).trans ?_
    exact (FPS.smulQ_mul_right (-2) Q12_ser (FPS.mul G_ser V_ser)).symm
  · -- `(2 V) * (2 U V - (1/6) E2t2 V) = 4 U V² - (1/3) E2t2 V²`
    refine (FPS.left_distrib _ _ _).trans ?_
    refine FPS.add_congr ?_ ?_
    · exact (FPS.smulQ_mul_left 2 V_ser _).trans
        ((FPS.smulQ_congr 2 (FPS.smulQ_mul_right 2 V_ser _)).trans
          ((fps_mul_smulQ 2 2 _).trans
            ((fps_smulQ_eq (by decide : (2 : RatQ) * 2 = 4) _).trans
              (FPS.smulQ_congr 4 (FPS.mul_left_comm V_ser U_ser V_ser)))))
    · refine (FPS.mul_neg _ _).trans ?_
      apply FPS.neg_congr
      exact (FPS.smulQ_mul_left 2 V_ser _).trans
        ((FPS.smulQ_congr 2 (FPS.smulQ_mul_right (RatQ.ofFrac 1 6) V_ser _)).trans
          ((fps_mul_smulQ 2 (RatQ.ofFrac 1 6) _).trans
            ((fps_smulQ_eq (by decide : (2 : RatQ) * RatQ.ofFrac 1 6 = RatQ.ofFrac 1 3) _).trans
              (FPS.smulQ_congr (RatQ.ofFrac 1 3) (FPS.mul_left_comm V_ser E2t2 V_ser)))))

private theorem step4_block_A3 :
    FPS.Eqv (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A3))
      (FPS.add (FPS.smulQ (-16) (FPS.mul U_ser (FPS.mul V_ser V_ser)))
        (FPS.smulQ (RatQ.ofFrac (-2) 3) (FPS.mul E2t2 (FPS.mul V_ser V_ser)))) := by
  have hD_U2 : FPS.Eqv (shiftOp 4 (FPS.mul U_ser U_ser)) (FPS.smulQ 2 (FPS.mul U_ser V_ser)) :=
    (shiftOp_mul 2 2 U_ser U_ser).trans (fun n => by
      change QMod.add (FPS.mul V_ser U_ser n) (FPS.mul U_ser V_ser n) =
        QMod.smulQ 2 (FPS.mul U_ser V_ser n)
      rw [FPS.mul_comm V_ser U_ser n]
      have h2q : (2 : RatQ) = 1 + 1 := by decide
      rw [h2q, QMod.add_smulQ, QMod.one_smulQ])
  have hD_EU : FPS.Eqv (shiftOp 4 (FPS.mul E2t2 U_ser)) (FPS.mul E2t2 V_ser) :=
    (shiftOp_mul 2 2 E2t2 U_ser).trans
      ((FPS.add_congr ((FPS.mul_congr (shiftOp_shift2_const QMod.E2) (FPS.Eqv.refl U_ser)).trans
        (FPS.zero_mul U_ser)) (FPS.Eqv.refl _)).trans (FPS.zero_add _))
  have hD : FPS.Eqv (shiftOp 4 F_A3)
      (FPS.add (FPS.smulQ (-8) (FPS.mul U_ser V_ser))
        (FPS.smulQ (RatQ.ofFrac (-1) 3) (FPS.mul E2t2 V_ser))) := by
    refine (shiftOp_add 4 _ _).trans ?_
    apply FPS.add_congr
    · exact (shiftOp_smulQ 4 (-4) _).trans
        ((FPS.smulQ_congr (-4) hD_U2).trans
          ((fps_mul_smulQ (-4) 2 _).trans
            (fps_smulQ_eq (by decide : (-4 : RatQ) * 2 = -8) _)))
    · refine (shiftOp_add 4 _ _).trans ?_
      have h0 : FPS.Eqv (shiftOp 4 (FPS.smulQ (RatQ.ofFrac 2 3) g2t4)) FPS.zero :=
        (shiftOp_smulQ 4 _ _).trans ((FPS.smulQ_congr _ (shiftOp_shift4_const g2QM)).trans (fps_smulQ_zero _))
      exact (FPS.add_congr ((shiftOp_smulQ 4 _ _).trans (FPS.smulQ_congr _ hD_EU)) h0).trans (FPS.add_zero _)
  refine (FPS.mul_congr (FPS.Eqv.refl _) hD).trans ((FPS.left_distrib _ _ _).trans ?_)
  apply FPS.add_congr
  · exact (FPS.smulQ_mul_left 2 V_ser _).trans
      ((FPS.smulQ_congr 2 (FPS.smulQ_mul_right (-8) V_ser _)).trans
        ((fps_mul_smulQ 2 (-8) _).trans
          ((fps_smulQ_eq (by decide : (2 : RatQ) * (-8) = -16) _).trans
            (FPS.smulQ_congr (-16) (FPS.mul_left_comm V_ser U_ser V_ser)))))
  · exact (FPS.smulQ_mul_left 2 V_ser _).trans
      ((FPS.smulQ_congr 2 (FPS.smulQ_mul_right (RatQ.ofFrac (-1) 3) V_ser _)).trans
        ((fps_mul_smulQ 2 (RatQ.ofFrac (-1) 3) _).trans
          ((fps_smulQ_eq (by decide : (2 : RatQ) * RatQ.ofFrac (-1) 3 = RatQ.ofFrac (-2) 3) _).trans
            (FPS.smulQ_congr (RatQ.ofFrac (-2) 3) (FPS.mul_left_comm V_ser E2t2 V_ser)))))

private def lin7Q (c1 c2 c3 c4 c5 c6 c7 : RatQ) (m1 m2 m3 m4 m5 m6 m7 : QMod) : QMod :=
  QMod.add (QMod.smulQ c1 m1) (QMod.add (QMod.smulQ c2 m2) (QMod.add (QMod.smulQ c3 m3)
    (QMod.add (QMod.smulQ c4 m4) (QMod.add (QMod.smulQ c5 m5)
      (QMod.add (QMod.smulQ c6 m6) (QMod.smulQ c7 m7))))))

private theorem qmod_add_four (a b c d : QMod) :
    QMod.add (QMod.add a b) (QMod.add c d) = QMod.add (QMod.add a c) (QMod.add b d) := by
  calc
    QMod.add (QMod.add a b) (QMod.add c d) = QMod.add a (QMod.add b (QMod.add c d)) := QMod.add_assoc _ _ _
    _ = QMod.add a (QMod.add (QMod.add c b) d) := by rw [← QMod.add_assoc b c d, QMod.add_comm b c]
    _ = QMod.add a (QMod.add c (QMod.add b d)) := by rw [QMod.add_assoc c b d]
    _ = QMod.add (QMod.add a c) (QMod.add b d) := (QMod.add_assoc _ _ _).symm

private theorem lin7Q_add (a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : RatQ)
    (m1 m2 m3 m4 m5 m6 m7 : QMod) :
    QMod.add (lin7Q a1 a2 a3 a4 a5 a6 a7 m1 m2 m3 m4 m5 m6 m7)
      (lin7Q b1 b2 b3 b4 b5 b6 b7 m1 m2 m3 m4 m5 m6 m7) =
      lin7Q (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7)
        m1 m2 m3 m4 m5 m6 m7 := by
  unfold lin7Q
  rw [qmod_add_four, ← QMod.add_smulQ,
      qmod_add_four, ← QMod.add_smulQ,
      qmod_add_four, ← QMod.add_smulQ,
      qmod_add_four, ← QMod.add_smulQ,
      qmod_add_four, ← QMod.add_smulQ,
      qmod_add_four, ← QMod.add_smulQ, ← QMod.add_smulQ]

private theorem lin7Q_zero (m1 m2 m3 m4 m5 m6 m7 : QMod) :
    lin7Q 0 0 0 0 0 0 0 m1 m2 m3 m4 m5 m6 m7 = QMod.zero := by
  unfold lin7Q
  rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
      QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
      QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.add_zero]

private def lin7 (c1 c2 c3 c4 c5 c6 c7 : RatQ) (m1 m2 m3 m4 m5 m6 m7 : FPS QMod) : FPS QMod :=
  fun n => lin7Q c1 c2 c3 c4 c5 c6 c7 (m1 n) (m2 n) (m3 n) (m4 n) (m5 n) (m6 n) (m7 n)

/-- Pure polynomial cancellation in `FPS QMod` closing Step 4:
    `-(12 U + E2t2)(4 U³ - g2t4 U - g3t6) - (12 U² - g2t4)(-4 U² - (1/3) E2t2 U + (2/3) g2t4)
     - ((2/3) E2t2 g2t4 + 12 g3t6) U - (E2t2 g3t6 + (2/3) g2t4²) ≈ 0`. -/
private theorem step4_poly_cancel (u e a b : FPS QMod) :
    FPS.Eqv
      (FPS.add
        (FPS.add
          (FPS.smulQ (-12) (FPS.mul u (FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul u (FPS.mul u u))) (FPS.mul a u)) b)))
          (FPS.smulQ (-1) (FPS.mul e (FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul u (FPS.mul u u))) (FPS.mul a u)) b))))
        (FPS.sub
          (FPS.sub
            (FPS.neg (FPS.mul (FPS.sub (FPS.smulQ 12 (FPS.mul u u)) a)
              (FPS.add (FPS.smulQ (-4) (FPS.mul u u))
                (FPS.add (FPS.smulQ (RatQ.ofFrac (-1) 3) (FPS.mul e u)) (FPS.smulQ (RatQ.ofFrac 2 3) a)))))
            (FPS.mul (FPS.add (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul e a)) (FPS.smulQ 12 b)) u))
          (FPS.add (FPS.mul e b) (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul a a)))))
      FPS.zero := by
  let u2 := FPS.mul u u
  let u3 := FPS.mul u u2
  let m1 := FPS.mul u u3
  let m2 := FPS.mul e u3
  let m3 := FPS.mul a u2
  let m4 := FPS.mul b u
  let m5 := FPS.mul e (FPS.mul a u)
  let m6 := FPS.mul e b
  let m7 := FPS.mul a a
  -- Piece 1: `-12 u (4 u³ - a u - b) ≈ lin7 (-48) 0 12 12 0 0 0`
  have hp1 : FPS.Eqv
      (FPS.smulQ (-12) (FPS.mul u (FPS.sub (FPS.sub (FPS.smulQ 4 u3) (FPS.mul a u)) b)))
      (lin7 (-48) 0 12 12 0 0 0 m1 m2 m3 m4 m5 m6 m7) := by
    have hmul : FPS.Eqv (FPS.mul u (FPS.sub (FPS.sub (FPS.smulQ 4 u3) (FPS.mul a u)) b))
        (FPS.add (FPS.add (FPS.smulQ 4 m1) (FPS.smulQ (-1) m3)) (FPS.smulQ (-1) m4)) := by
      refine (FPS.left_distrib u _ _).trans (FPS.add_congr ?_ ?_)
      · refine (FPS.left_distrib u _ _).trans (FPS.add_congr ?_ ?_)
        · exact FPS.smulQ_mul_right 4 u u3
        · exact (FPS.mul_neg u (FPS.mul a u)).trans
            ((fps_neg_eq_smulQ _).trans (FPS.smulQ_congr (-1) (FPS.mul_left_comm u a u)))
      · exact (FPS.mul_neg u b).trans ((fps_neg_eq_smulQ _).trans (FPS.smulQ_congr (-1) (FPS.mul_comm u b)))
    intro n
    rw [FPS.smulQ_congr (-12) hmul n]
    change QMod.smulQ (-12) (QMod.add (QMod.add (QMod.smulQ 4 (m1 n)) (QMod.smulQ (-1) (m3 n))) (QMod.smulQ (-1) (m4 n))) = _
    rw [QMod.smulQ_add, QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
    have hc1 : (-12 : RatQ) * 4 = -48 := by decide
    have hc2 : (-12 : RatQ) * (-1) = 12 := by decide
    rw [hc1, hc2]
    unfold lin7 lin7Q
    rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
        QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.zero_add, QMod.add_assoc]
  -- Piece 2: `-e (4 u³ - a u - b) ≈ lin7 0 (-4) 0 0 1 1 0`
  have hp2 : FPS.Eqv
      (FPS.smulQ (-1) (FPS.mul e (FPS.sub (FPS.sub (FPS.smulQ 4 u3) (FPS.mul a u)) b)))
      (lin7 0 (-4) 0 0 1 1 0 m1 m2 m3 m4 m5 m6 m7) := by
    have hmul : FPS.Eqv (FPS.mul e (FPS.sub (FPS.sub (FPS.smulQ 4 u3) (FPS.mul a u)) b))
        (FPS.add (FPS.add (FPS.smulQ 4 m2) (FPS.smulQ (-1) m5)) (FPS.smulQ (-1) m6)) := by
      refine (FPS.left_distrib e _ _).trans (FPS.add_congr ?_ ?_)
      · refine (FPS.left_distrib e _ _).trans (FPS.add_congr ?_ ?_)
        · exact FPS.smulQ_mul_right 4 e u3
        · exact (FPS.mul_neg e (FPS.mul a u)).trans (fps_neg_eq_smulQ _)
      · exact (FPS.mul_neg e b).trans (fps_neg_eq_smulQ _)
    intro n
    rw [FPS.smulQ_congr (-1) hmul n]
    change QMod.smulQ (-1) (QMod.add (QMod.add (QMod.smulQ 4 (m2 n)) (QMod.smulQ (-1) (m5 n))) (QMod.smulQ (-1) (m6 n))) = _
    rw [QMod.smulQ_add, QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
    have hc1 : (-1 : RatQ) * 4 = -4 := by decide
    have hc2 : (-1 : RatQ) * (-1) = 1 := by decide
    rw [hc1, hc2]
    unfold lin7 lin7Q
    rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
        QMod.add_zero, QMod.zero_add, QMod.zero_add, QMod.zero_add, QMod.add_assoc]
  -- Piece 3: `-(12 u² - a)(-4 u² - (1/3) e u + (2/3) a) ≈ lin7 48 4 (-12) 0 (-1/3) 0 (2/3)`
  have hp3 : FPS.Eqv
      (FPS.neg (FPS.mul (FPS.sub (FPS.smulQ 12 u2) a)
        (FPS.add (FPS.smulQ (-4) u2)
          (FPS.add (FPS.smulQ (RatQ.ofFrac (-1) 3) (FPS.mul e u)) (FPS.smulQ (RatQ.ofFrac 2 3) a)))))
      (lin7 48 4 (-12) 0 (RatQ.ofFrac (-1) 3) 0 (RatQ.ofFrac 2 3) m1 m2 m3 m4 m5 m6 m7) := by
    let B := FPS.add (FPS.smulQ (-4) u2)
      (FPS.add (FPS.smulQ (RatQ.ofFrac (-1) 3) (FPS.mul e u)) (FPS.smulQ (RatQ.ofFrac 2 3) a))
    have h12B : FPS.Eqv (FPS.mul (FPS.smulQ 12 u2) B)
        (lin7 (-48) (-4) 8 0 0 0 0 m1 m2 m3 m4 m5 m6 m7) := by
      have hmul : FPS.Eqv (FPS.mul u2 B)
          (FPS.add (FPS.smulQ (-4) m1) (FPS.add (FPS.smulQ (RatQ.ofFrac (-1) 3) m2) (FPS.smulQ (RatQ.ofFrac 2 3) m3))) := by
        refine (FPS.left_distrib u2 _ _).trans (FPS.add_congr ?_ ?_)
        · exact (FPS.smulQ_mul_right (-4) u2 u2).trans
            (FPS.smulQ_congr (-4) (FPS.mul_assoc u u u2))
        · refine (FPS.left_distrib u2 _ _).trans (FPS.add_congr ?_ ?_)
          · exact (FPS.smulQ_mul_right _ u2 (FPS.mul e u)).trans
              (FPS.smulQ_congr _ ((FPS.mul_comm u2 (FPS.mul e u)).trans
                ((FPS.mul_assoc e u u2))))
          · exact (FPS.smulQ_mul_right _ u2 a).trans (FPS.smulQ_congr _ (FPS.mul_comm u2 a))
      refine (FPS.smulQ_mul_left 12 u2 B).trans ?_
      intro n
      rw [FPS.smulQ_congr 12 hmul n]
      change QMod.smulQ 12 (QMod.add (QMod.smulQ (-4) (m1 n))
        (QMod.add (QMod.smulQ (RatQ.ofFrac (-1) 3) (m2 n)) (QMod.smulQ (RatQ.ofFrac 2 3) (m3 n)))) = _
      rw [QMod.smulQ_add, QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
      have hc1 : (12 : RatQ) * (-4) = -48 := by decide
      have hc2 : (12 : RatQ) * RatQ.ofFrac (-1) 3 = -4 := by decide
      have hc3 : (12 : RatQ) * RatQ.ofFrac 2 3 = 8 := by decide
      rw [hc1, hc2, hc3]
      unfold lin7 lin7Q
      rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
          QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.add_zero]
    have haB : FPS.Eqv (FPS.mul (FPS.neg a) B)
        (lin7 0 0 4 0 (RatQ.ofFrac 1 3) 0 (RatQ.ofFrac (-2) 3) m1 m2 m3 m4 m5 m6 m7) := by
      have hmul : FPS.Eqv (FPS.mul a B)
          (FPS.add (FPS.smulQ (-4) m3) (FPS.add (FPS.smulQ (RatQ.ofFrac (-1) 3) m5) (FPS.smulQ (RatQ.ofFrac 2 3) m7))) := by
        refine (FPS.left_distrib a _ _).trans (FPS.add_congr ?_ ?_)
        · exact FPS.smulQ_mul_right (-4) a u2
        · refine (FPS.left_distrib a _ _).trans (FPS.add_congr ?_ ?_)
          · exact (FPS.smulQ_mul_right _ a (FPS.mul e u)).trans
              (FPS.smulQ_congr _ (FPS.mul_left_comm a e u))
          · exact FPS.smulQ_mul_right _ a a
      refine (FPS.neg_mul a B).trans ((fps_neg_eq_smulQ _).trans ?_)
      intro n
      rw [FPS.smulQ_congr (-1) hmul n]
      change QMod.smulQ (-1) (QMod.add (QMod.smulQ (-4) (m3 n))
        (QMod.add (QMod.smulQ (RatQ.ofFrac (-1) 3) (m5 n)) (QMod.smulQ (RatQ.ofFrac 2 3) (m7 n)))) = _
      rw [QMod.smulQ_add, QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
      have hc1 : (-1 : RatQ) * (-4) = 4 := by decide
      have hc2 : (-1 : RatQ) * RatQ.ofFrac (-1) 3 = RatQ.ofFrac 1 3 := by decide
      have hc3 : (-1 : RatQ) * RatQ.ofFrac 2 3 = RatQ.ofFrac (-2) 3 := by decide
      rw [hc1, hc2, hc3]
      unfold lin7 lin7Q
      rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
          QMod.zero_add, QMod.zero_add, QMod.zero_add, QMod.zero_add]
    have hprod : FPS.Eqv (FPS.mul (FPS.sub (FPS.smulQ 12 u2) a) B)
        (lin7 (-48) (-4) 12 0 (RatQ.ofFrac 1 3) 0 (RatQ.ofFrac (-2) 3) m1 m2 m3 m4 m5 m6 m7) := by
      refine (FPS.right_distrib _ _ B).trans ?_
      intro n
      change QMod.add (FPS.mul (FPS.smulQ 12 u2) B n) (FPS.mul (FPS.neg a) B n) = _
      rw [h12B n, haB n]
      change QMod.add (lin7Q _ _ _ _ _ _ _ _ _ _ _ _ _ _) (lin7Q _ _ _ _ _ _ _ _ _ _ _ _ _ _) = _
      rw [lin7Q_add]
      have h1 : (-48 : RatQ) + 0 = -48 := by decide
      have h2 : (-4 : RatQ) + 0 = -4 := by decide
      have h3 : (8 : RatQ) + 4 = 12 := by decide
      have h4 : (0 : RatQ) + 0 = 0 := by decide
      have h5 : (0 : RatQ) + RatQ.ofFrac 1 3 = RatQ.ofFrac 1 3 := by decide
      have h6 : (0 : RatQ) + RatQ.ofFrac (-2) 3 = RatQ.ofFrac (-2) 3 := by decide
      rw [h1, h2, h3, h4, h5, h6]; rfl
    refine (FPS.neg_congr hprod).trans ((fps_neg_eq_smulQ _).trans (fun n => ?_))
    change QMod.smulQ (-1) (lin7Q _ _ _ _ _ _ _ _ _ _ _ _ _ _) = _
    unfold lin7 lin7Q
    rw [QMod.smulQ_add, QMod.smulQ_add, QMod.smulQ_add, QMod.smulQ_add, QMod.smulQ_add, QMod.smulQ_add,
        ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ,
        ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
    have h1 : (-1 : RatQ) * (-48) = 48 := by decide
    have h2 : (-1 : RatQ) * (-4) = 4 := by decide
    have h3 : (-1 : RatQ) * 12 = -12 := by decide
    have h4 : (-1 : RatQ) * 0 = 0 := by decide
    have h5 : (-1 : RatQ) * RatQ.ofFrac 1 3 = RatQ.ofFrac (-1) 3 := by decide
    have h6 : (-1 : RatQ) * RatQ.ofFrac (-2) 3 = RatQ.ofFrac 2 3 := by decide
    rw [h1, h2, h3, h4, h5, h6]
  -- Piece 4: `-(((2/3) e a + 12 b) u) ≈ lin7 0 0 0 (-12) (-2/3) 0 0`
  have hp4 : FPS.Eqv
      (FPS.neg (FPS.mul (FPS.add (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul e a)) (FPS.smulQ 12 b)) u))
      (lin7 0 0 0 (-12) (RatQ.ofFrac (-2) 3) 0 0 m1 m2 m3 m4 m5 m6 m7) := by
    have hmul : FPS.Eqv
        (FPS.mul (FPS.add (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul e a)) (FPS.smulQ 12 b)) u)
        (FPS.add (FPS.smulQ (RatQ.ofFrac 2 3) m5) (FPS.smulQ 12 m4)) := by
      refine (FPS.right_distrib _ _ u).trans (FPS.add_congr ?_ ?_)
      · exact (FPS.smulQ_mul_left _ (FPS.mul e a) u).trans
          (FPS.smulQ_congr _ (FPS.mul_assoc e a u))
      · exact FPS.smulQ_mul_left 12 b u
    refine (FPS.neg_congr hmul).trans ((fps_neg_eq_smulQ _).trans (fun n => ?_))
    change QMod.smulQ (-1) (QMod.add (QMod.smulQ (RatQ.ofFrac 2 3) (m5 n)) (QMod.smulQ 12 (m4 n))) = _
    rw [QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
    have h1 : (-1 : RatQ) * RatQ.ofFrac 2 3 = RatQ.ofFrac (-2) 3 := by decide
    have h2 : (-1 : RatQ) * 12 = -12 := by decide
    rw [h1, h2, QMod.add_comm]
    unfold lin7 lin7Q
    rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
        QMod.add_zero, QMod.add_zero, QMod.zero_add, QMod.zero_add, QMod.zero_add]
  -- Piece 5: `-(e b + (2/3) a²) ≈ lin7 0 0 0 0 0 (-1) (-2/3)`
  have hp5 : FPS.Eqv
      (FPS.neg (FPS.add (FPS.mul e b) (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul a a))))
      (lin7 0 0 0 0 0 (-1) (RatQ.ofFrac (-2) 3) m1 m2 m3 m4 m5 m6 m7) := by
    refine (fps_neg_eq_smulQ _).trans (fun n => ?_)
    change QMod.smulQ (-1) (QMod.add (m6 n) (QMod.smulQ (RatQ.ofFrac 2 3) (m7 n))) = _
    rw [QMod.smulQ_add, ← QMod.mul_smulQ]
    have h1 : (-1 : RatQ) * RatQ.ofFrac 2 3 = RatQ.ofFrac (-2) 3 := by decide
    rw [h1]
    unfold lin7 lin7Q
    rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
        QMod.zero_add, QMod.zero_add, QMod.zero_add, QMod.zero_add, QMod.zero_add]
  -- Sum all 5 `lin7`s!
  intro n
  change QMod.add (QMod.add _ _) (QMod.add (QMod.add _ _) _) = QMod.zero
  rw [hp1 n, hp2 n, hp3 n, hp4 n, hp5 n]
  unfold lin7
  rw [lin7Q_add, lin7Q_add, lin7Q_add, lin7Q_add]
  have s1 : (-48 : RatQ) + 0 + (48 + 0 + 0) = 0 := by decide
  have s2 : (0 : RatQ) + (-4) + (4 + 0 + 0) = 0 := by decide
  have s3 : (12 : RatQ) + 0 + ((-12) + 0 + 0) = 0 := by decide
  have s4 : (12 : RatQ) + 0 + (0 + (-12) + 0) = 0 := by decide
  have s5 : (0 : RatQ) + 1 + (RatQ.ofFrac (-1) 3 + RatQ.ofFrac (-2) 3 + 0) = 0 := by decide
  have s6 : (0 : RatQ) + 1 + (0 + 0 + (-1)) = 0 := by decide
  have s7 : (0 : RatQ) + 0 + (RatQ.ofFrac 2 3 + 0 + RatQ.ofFrac (-2) 3) = 0 := by decide
  rw [s1, s2, s3, s4, s5, s6, s7]
  exact lin7Q_zero _ _ _ _ _ _ _

private theorem step4_F_tilde_ode :
    FPS.Eqv (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_tilde))
      (FPS.mul Q12_ser F_tilde) := by
  apply FPS.eqv_of_sub_eqv_zero
  -- Split `2V·D₄(F_tilde) - Q12·F_tilde` over `F_tilde = F_A1 + (F_A2 + F_A3)`:
  have hL : FPS.Eqv (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_tilde))
      (FPS.add (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A1))
        (FPS.add (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A2))
          (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A3)))) :=
    (FPS.mul_congr (FPS.Eqv.refl _) ((shiftOp_add 4 F_A1 (FPS.add F_A2 F_A3)).trans
      (FPS.add_congr (FPS.Eqv.refl _) (shiftOp_add 4 F_A2 F_A3)))).trans
      ((FPS.left_distrib _ _ _).trans (FPS.add_congr (FPS.Eqv.refl _) (FPS.left_distrib _ _ _)))
  have hR : FPS.Eqv (FPS.mul Q12_ser F_tilde)
      (FPS.add (FPS.mul Q12_ser F_A1)
        (FPS.add (FPS.mul Q12_ser F_A2) (FPS.mul Q12_ser F_A3))) :=
    (FPS.left_distrib _ _ _).trans (FPS.add_congr (FPS.Eqv.refl _) (FPS.left_distrib _ _ _))
  -- Combine `step4_block_A1`, `step4_block_A2`, `step4_block_A3`:
  -- First show `A2_rem + A3_rem = -12 U V² - E2t2 V²`!
  have h23 : FPS.Eqv
      (FPS.add
        (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul V_ser V_ser)))
          (FPS.smulQ (RatQ.ofFrac 1 3) (FPS.mul E2t2 (FPS.mul V_ser V_ser))))
        (FPS.add (FPS.smulQ (-16) (FPS.mul U_ser (FPS.mul V_ser V_ser)))
          (FPS.smulQ (RatQ.ofFrac (-2) 3) (FPS.mul E2t2 (FPS.mul V_ser V_ser)))))
      (FPS.add (FPS.smulQ (-12) (FPS.mul U_ser (FPS.mul V_ser V_ser)))
        (FPS.smulQ (-1) (FPS.mul E2t2 (FPS.mul V_ser V_ser)))) := fun n => by
    change QMod.add (QMod.add (QMod.smulQ 4 _) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 3) _)))
        (QMod.add (QMod.smulQ (-16) _) (QMod.smulQ (RatQ.ofFrac (-2) 3) _)) =
      QMod.add (QMod.smulQ (-12) _) (QMod.smulQ (-1) _)
    rw [← qmod_smulQ_neg (RatQ.ofFrac 1 3), qmod_add_four, ← QMod.add_smulQ, ← QMod.add_smulQ]
    have c1 : (4 : RatQ) + (-16) = -12 := by decide
    have c2 : (-(RatQ.ofFrac 1 3)) + RatQ.ofFrac (-2) 3 = -1 := by decide
    rw [c1, c2]
  have hV2sub : FPS.Eqv
      (FPS.add (FPS.smulQ (-12) (FPS.mul U_ser (FPS.mul V_ser V_ser)))
        (FPS.smulQ (-1) (FPS.mul E2t2 (FPS.mul V_ser V_ser))))
      (FPS.add
        (FPS.smulQ (-12) (FPS.mul U_ser (FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)) g3t6)))
        (FPS.smulQ (-1) (FPS.mul E2t2 (FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)) g3t6)))) :=
    FPS.add_congr (FPS.smulQ_congr (-12) (FPS.mul_congr (FPS.Eqv.refl U_ser) step2_weierstrass_ode))
      (FPS.smulQ_congr (-1) (FPS.mul_congr (FPS.Eqv.refl E2t2) step2_weierstrass_ode))
  intro n
  have hsub := FPS.sub_congr hL hR n
  rw [hsub]
  have ha1 := step4_block_A1 n
  have ha2 := step4_block_A2 n
  have ha3 := step4_block_A3 n
  change QMod.add
      (QMod.add (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A1) n)
        (QMod.add (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A2) n)
          (FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_A3) n)))
      (QMod.neg (QMod.add (FPS.mul Q12_ser F_A1 n)
        (QMod.add (FPS.mul Q12_ser F_A2 n) (FPS.mul Q12_ser F_A3 n)))) = QMod.zero
  rw [ha1, ha2, ha3]
  -- Cancel `Q12·F_A1` and `Q12·F_A2`, leaving exactly `step4_poly_cancel U_ser E2t2 g2t4 g3t6 n`!
  let x1 := FPS.mul Q12_ser F_A1 n
  let x2 := FPS.mul Q12_ser F_A2 n
  let x3 := FPS.mul Q12_ser F_A3 n
  let r1a := FPS.mul (FPS.add (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul E2t2 g2t4)) (FPS.smulQ 12 g3t6)) U_ser n
  let r1b := FPS.add (FPS.mul E2t2 g3t6) (FPS.smulQ (RatQ.ofFrac 2 3) (FPS.mul g2t4 g2t4)) n
  let r2 := FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul V_ser V_ser)))
    (FPS.smulQ (RatQ.ofFrac 1 3) (FPS.mul E2t2 (FPS.mul V_ser V_ser))) n
  let r3 := FPS.add (FPS.smulQ (-16) (FPS.mul U_ser (FPS.mul V_ser V_ser)))
    (FPS.smulQ (RatQ.ofFrac (-2) 3) (FPS.mul E2t2 (FPS.mul V_ser V_ser))) n
  have hcancel :
      QMod.add (QMod.add (QMod.add (QMod.add x1 (QMod.neg r1a)) (QMod.neg r1b)) (QMod.add (QMod.add x2 r2) r3))
        (QMod.neg (QMod.add x1 (QMod.add x2 x3))) =
      QMod.add (QMod.add r2 r3) (QMod.add (QMod.add (QMod.neg x3) (QMod.neg r1a)) (QMod.neg r1b)) := by
    have hna1 : QMod.add x1 (QMod.neg x1) = QMod.zero := CommQAlg.add_neg x1
    have hna2 : QMod.add x2 (QMod.neg x2) = QMod.zero := CommQAlg.add_neg x2
    rw [QMod.neg_add_distrib, QMod.neg_add_distrib]
    -- Reassociate `(x1 + (-r1a) + (-r1b)) + (x2 + r2 + r3) + ((-x1) + (-x2) + (-x3))`:
    have hl1 : QMod.add (QMod.add (QMod.add x1 (QMod.neg r1a)) (QMod.neg r1b)) (QMod.add (QMod.add x2 r2) r3) =
        QMod.add (QMod.add x1 x2) (QMod.add (QMod.add r2 r3) (QMod.add (QMod.neg r1a) (QMod.neg r1b))) := by
      rw [QMod.add_assoc x1 (QMod.neg r1a) (QMod.neg r1b), QMod.add_assoc x2 r2 r3, qmod_add_four,
          QMod.add_comm (QMod.add (QMod.neg r1a) (QMod.neg r1b)) (QMod.add r2 r3)]
    have hr1 : QMod.add (QMod.neg x1) (QMod.add (QMod.neg x2) (QMod.neg x3)) =
        QMod.add (QMod.add (QMod.neg x1) (QMod.neg x2)) (QMod.neg x3) := (QMod.add_assoc _ _ _).symm
    rw [hl1, hr1, qmod_add_four (QMod.add x1 x2) _ (QMod.add (QMod.neg x1) (QMod.neg x2)) _,
        qmod_add_four x1 x2 (QMod.neg x1) (QMod.neg x2), hna1, hna2, QMod.add_zero, QMod.zero_add,
        QMod.add_assoc (QMod.add r2 r3), QMod.add_comm (QMod.add (QMod.neg r1a) (QMod.neg r1b)) (QMod.neg x3),
        ← QMod.add_assoc (QMod.neg x3) (QMod.neg r1a) (QMod.neg r1b)]
  change QMod.add (QMod.add (QMod.add (QMod.add x1 (QMod.neg r1a)) (QMod.neg r1b)) (QMod.add (QMod.add x2 r2) r3))
      (QMod.neg (QMod.add x1 (QMod.add x2 x3))) = QMod.zero
  rw [hcancel]
  have h23n : QMod.add r2 r3 =
      FPS.add
        (FPS.smulQ (-12) (FPS.mul U_ser (FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)) g3t6)))
        (FPS.smulQ (-1) (FPS.mul E2t2 (FPS.sub (FPS.sub (FPS.smulQ 4 (FPS.mul U_ser (FPS.mul U_ser U_ser))) (FPS.mul g2t4 U_ser)) g3t6))) n :=
    (h23 n).trans (hV2sub n)
  rw [h23n]
  exact step4_poly_cancel U_ser E2t2 g2t4 g3t6 n

/-- Step 4 conclusion: `F̃ ≈ 0` identically by strong induction (leading coeff `-4(n-1) ≠ 0` for `n ≥ 2`). -/
private theorem step4_F_tilde_zero : FPS.Eqv F_tilde FPS.zero := by
  have hV0 : V_ser 0 = QMod.smulQ (-2) QMod.one := by
    rw [show V_ser 0 = shiftOp 2 U_ser 0 from rfl, shiftOp_coeff, U_ser_0]; decide
  have hQ0 : Q12_ser 0 = QMod.smulQ 12 QMod.one := by
    change QMod.add (QMod.smulQ 12 (FPS.mul U_ser U_ser 0)) (QMod.neg (g2t4 0)) = _
    have hu20 : FPS.mul U_ser U_ser 0 = QMod.one := by
      rw [U_ser_sq_even 0]; change QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 0)) = _
      rw [U_ser_0]; decide
    have hg0 : g2t4 0 = QMod.zero := rfl
    rw [hu20, hg0]; decide
  have hG0 : G_ser 0 = QMod.one := by
    change QMod.add QMod.one (QMod.smulQ (RatQ.ofNat 0) (Leven_ser 0)) = QMod.one
    rw [show RatQ.ofNat 0 = 0 from rfl, QMod.zero_smulQ, QMod.add_zero]
  have hF0 : F_tilde 0 = QMod.zero := by
    have ha1 : F_A1 0 = QMod.zero := by
      change QMod.smulQ 2 QMod.zero = QMod.zero; exact QMod.smulQ_zero 2
    have ha2 : F_A2 0 = QMod.smulQ 4 QMod.one := by
      change QMod.smulQ (-2) (QMod.add QMod.zero (QMod.mul (G_ser 0) (V_ser 0))) = _
      rw [QMod.zero_add, hG0, hV0]; decide
    have ha3 : F_A3 0 = QMod.smulQ (-4) QMod.one := by
      have hu20 : FPS.mul U_ser U_ser 0 = QMod.one := by
        rw [U_ser_sq_even 0]; change QMod.add QMod.zero (QMod.mul (U_ser 0) (U_ser 0)) = _
        rw [U_ser_0]; decide
      have heu0 : FPS.mul E2t2 U_ser 0 = QMod.zero := by
        change QMod.add QMod.zero (QMod.mul QMod.zero (U_ser 0)) = QMod.zero
        rw [QMod.zero_mul, QMod.add_zero]
      change QMod.add (QMod.smulQ (-4) (FPS.mul U_ser U_ser 0))
        (QMod.add (QMod.smulQ (RatQ.ofFrac (-1) 3) (FPS.mul E2t2 U_ser 0))
          (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero)) = _
      rw [hu20, heu0]; decide
    change QMod.add (F_A1 0) (QMod.add (F_A2 0) (F_A3 0)) = QMod.zero
    rw [ha1, ha2, ha3]; decide
  have hF1 : F_tilde 1 = QMod.zero := by
    have hV1 : V_ser 1 = QMod.zero := by
      rw [show V_ser 1 = shiftOp 2 U_ser 1 from rfl, shiftOp_coeff, U_ser_odd 0]; exact QMod.smulQ_zero _
    have hG1 : G_ser 1 = QMod.zero := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 1) QMod.zero) = QMod.zero
      rw [QMod.smulQ_zero, QMod.add_zero]
    have ha1 : F_A1 1 = QMod.zero := by
      change QMod.smulQ 2 QMod.zero = QMod.zero; exact QMod.smulQ_zero 2
    have ha2 : F_A2 1 = QMod.zero := by
      change QMod.smulQ (-2) (QMod.add (QMod.add QMod.zero (QMod.mul (G_ser 0) (V_ser 1))) (QMod.mul (G_ser 1) (V_ser 0))) = QMod.zero
      rw [hG0, hV1, hG1, QMod.mul_zero, QMod.zero_mul, QMod.add_zero, QMod.add_zero, QMod.smulQ_zero]
    have ha3 : F_A3 1 = QMod.zero := by
      have heu1 : FPS.mul E2t2 U_ser 1 = QMod.zero := by
        change QMod.add (QMod.add QMod.zero (QMod.mul QMod.zero (U_ser 1))) (QMod.mul QMod.zero (U_ser 0)) = QMod.zero
        rw [QMod.zero_mul, QMod.zero_mul, QMod.add_zero, QMod.add_zero]
      change QMod.add (QMod.smulQ (-4) (FPS.mul U_ser U_ser 1))
        (QMod.add (QMod.smulQ (RatQ.ofFrac (-1) 3) (FPS.mul E2t2 U_ser 1))
          (QMod.smulQ (RatQ.ofFrac 2 3) QMod.zero)) = QMod.zero
      rw [U_ser_sq_odd 0, heu1, QMod.smulQ_zero, QMod.smulQ_zero, QMod.smulQ_zero, QMod.add_zero, QMod.add_zero]
    change QMod.add (F_A1 1) (QMod.add (F_A2 1) (F_A3 1)) = QMod.zero
    rw [ha1, ha2, ha3, QMod.add_zero, QMod.add_zero]
  have hstrong : ∀ N n, n ≤ N → F_tilde n = QMod.zero := by
    intro N
    induction N with
    | zero =>
      intro n hn; have := Nat.eq_zero_of_le_zero hn; subst this; exact hF0
    | succ N ih =>
      intro n hn
      by_cases hle : n ≤ N
      · exact ih n hle
      · have hne : n = N + 1 := nat_le_of_not_le_succ hn hle
        subst hne
        cases N with
        | zero => exact hF1
        | succ k =>
          -- `n = k + 2 ≥ 2`: evaluate `step4_F_tilde_ode` at `k + 2`!
          have hode := step4_F_tilde_ode (k + 2)
          -- On LHS, `i = 0` gives `2 V_0 · (k + 2 - 4) F_{k+2}`, all `i ≥ 1` have `F_{k+2-i} = 0`!
          have hL_eval : FPS.mul (FPS.smulQ 2 V_ser) (shiftOp 4 F_tilde) (k + 2) =
              QMod.smulQ ((-4) * (RatQ.ofNat (k + 2) - RatQ.ofNat 4)) (F_tilde (k + 2)) := by
            change CommQAlg.finSum (k + 3) (fun i =>
                QMod.mul (QMod.smulQ 2 (V_ser i)) (shiftOp 4 F_tilde (k + 2 - i))) = _
            have honly0 : ∀ i, i < k + 3 →
                QMod.mul (QMod.smulQ 2 (V_ser i)) (shiftOp 4 F_tilde (k + 2 - i)) =
                  if i = 0 then QMod.smulQ ((-4) * (RatQ.ofNat (k + 2) - RatQ.ofNat 4)) (F_tilde (k + 2))
                  else QMod.zero := by
              intro i hi
              cases i with
              | zero =>
                simp only [↓reduceIte, Nat.sub_zero]
                rw [hV0, shiftOp_coeff, QMod.smulQ_mul_left, QMod.smulQ_mul_left, QMod.smulQ_mul_right,
                    ← QMod.mul_smulQ, ← QMod.mul_smulQ, QMod.one_mul]
                have hc : (2 : RatQ) * (-2) = -4 := by decide
                rw [hc]
              | succ j =>
                simp only [Nat.succ_ne_zero, ↓reduceIte]
                have hlt : k + 2 - (j + 1) ≤ k + 1 := by
                  rw [Nat.succ_sub_succ]; exact Nat.sub_le (k + 1) j
                rw [shiftOp_coeff, ih _ hlt, QMod.smulQ_zero, QMod.mul_zero]
            rw [CommQAlg.finSum_congr honly0]
            -- Evaluate `finSum (k + 3) (fun i => if i = 0 then val else 0) = val`:
            have hfs0 : ∀ (m : Nat) (val : QMod),
                CommQAlg.finSum (m + 1) (fun i => if i = 0 then val else QMod.zero) = val := by
              intro m val
              induction m with
              | zero => exact QMod.zero_add val
              | succ m' ihm =>
                change QMod.add (CommQAlg.finSum (m' + 1) (fun i => if i = 0 then val else QMod.zero))
                    (if m' + 1 = 0 then val else QMod.zero) = val
                rw [ihm]; exact QMod.add_zero val
            exact hfs0 (k + 2) _
          have hR_eval : FPS.mul Q12_ser F_tilde (k + 2) =
              QMod.smulQ 12 (F_tilde (k + 2)) := by
            change CommQAlg.finSum (k + 3) (fun i => QMod.mul (Q12_ser i) (F_tilde (k + 2 - i))) = _
            have honly0 : ∀ i, i < k + 3 →
                QMod.mul (Q12_ser i) (F_tilde (k + 2 - i)) =
                  if i = 0 then QMod.smulQ 12 (F_tilde (k + 2)) else QMod.zero := by
              intro i hi
              cases i with
              | zero =>
                simp only [↓reduceIte, Nat.sub_zero]
                rw [hQ0, QMod.smulQ_mul_left, QMod.one_mul]
              | succ j =>
                simp only [Nat.succ_ne_zero, ↓reduceIte]
                have hlt : k + 2 - (j + 1) ≤ k + 1 := by
                  rw [Nat.succ_sub_succ]; exact Nat.sub_le (k + 1) j
                rw [ih _ hlt, QMod.mul_zero]
            rw [CommQAlg.finSum_congr honly0]
            have hfs0 : ∀ (m : Nat) (val : QMod),
                CommQAlg.finSum (m + 1) (fun i => if i = 0 then val else QMod.zero) = val := by
              intro m val
              induction m with
              | zero => exact QMod.zero_add val
              | succ m' ihm =>
                change QMod.add (CommQAlg.finSum (m' + 1) (fun i => if i = 0 then val else QMod.zero))
                    (if m' + 1 = 0 then val else QMod.zero) = val
                rw [ihm]; exact QMod.add_zero val
            exact hfs0 (k + 2) _
          rw [hL_eval, hR_eval] at hode
          -- `(-4 (k + 2 - 4) - 12) F_{k+2} = -4 (k + 1) F_{k+2} = 0`!
          have hzero : QMod.smulQ (-(RatQ.ofNat (4 * (k + 1)))) (F_tilde (k + 2)) = QMod.zero := by
            have hsub : QMod.add (QMod.smulQ ((-4) * (RatQ.ofNat (k + 2) - RatQ.ofNat 4)) (F_tilde (k + 2)))
                (QMod.neg (QMod.smulQ 12 (F_tilde (k + 2)))) = QMod.zero := by
              rw [hode]; exact CommQAlg.add_neg _
            rw [← qmod_smulQ_neg 12, ← QMod.add_smulQ] at hsub
            have hcoef : (-4 : RatQ) * (RatQ.ofNat (k + 2) - RatQ.ofNat 4) + (-12) =
                -(RatQ.ofNat (4 * (k + 1))) := by
              change (-4 : RatQ) * (RatQ.ofNat (k + 2) + (-RatQ.ofNat 4)) + (-12) = _
              rw [RatQ.left_distrib, RatQ.mul_neg,
                  show (-4 : RatQ) * RatQ.ofNat 4 = -16 by decide, RatQ.neg_neg,
                  RatQ.add_assoc, show (16 : RatQ) + (-12) = 4 by decide,
                  RatQ.ofNat_add k 2, RatQ.left_distrib,
                  show (-4 : RatQ) * RatQ.ofNat 2 = -8 by decide,
                  RatQ.add_assoc, show (-8 : RatQ) + 4 = -4 by decide,
                  RatQ.ofNat_mul 4 (k + 1), RatQ.ofNat_add k 1,
                  RatQ.left_distrib, show RatQ.ofNat 1 = 1 from rfl, RatQ.mul_one,
                  show (-(RatQ.ofNat 4 * RatQ.ofNat k + RatQ.ofNat 4)) =
                    (-RatQ.ofNat 4) * RatQ.ofNat k + (-RatQ.ofNat 4) by
                      have h := CommQAlg.neg_add_distrib (R := RatQ) (RatQ.ofNat 4 * RatQ.ofNat k) (RatQ.ofNat 4)
                      have h' : -(RatQ.ofNat 4 * RatQ.ofNat k + RatQ.ofNat 4) =
                        -(RatQ.ofNat 4 * RatQ.ofNat k) + (-RatQ.ofNat 4) := h
                      rw [h', ← RatQ.neg_mul]]
              rfl
            rw [hcoef] at hsub
            exact hsub
          have hne : -(RatQ.ofNat (4 * (k + 1))) ≠ 0 := by
            intro h
            have h1 := congrArg (fun x : RatQ => -x) h
            rw [RatQ.neg_neg, RatQ.neg_zero] at h1
            exact RatQ.ofNat_ne_zero (Nat.mul_pos (by decide : 0 < 4) (Nat.succ_pos k)) h1
          exact ratQ_smulQ_eq_zero_of_ne_zero hne hzero
  intro n
  exact hstrong n n (Nat.le_refl n)

/-! #### Step 5: `K = 2 t² θ(L_even) + U - G² + (1/6) E₂ t² ≈ 0` -/

private def K_ser : FPS QMod :=
  FPS.add (FPS.sub (FPS.add (FPS.smulQ 2 (shift2 (thetaFPS Leven_ser))) U_ser) (FPS.mul G_ser G_ser))
    (FPS.smulQ (RatQ.ofFrac 1 6) E2t2)

private def M_ser : FPS QMod :=
  FPS.sub
    (FPS.add (FPS.add (FPS.smulQ 2 (shift2 (thetaFPS G_ser))) V_ser) (FPS.smulQ 2 (FPS.mul G_ser U_ser)))
    (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 G_ser))

private theorem step5_D2_K : FPS.Eqv (shiftOp 2 K_ser) M_ser := by
  have h1 : FPS.Eqv (shiftOp 2 (FPS.smulQ 2 (shift2 (thetaFPS Leven_ser))))
      (FPS.smulQ 2 (shift2 (thetaFPS G_ser))) := by
    have hD0 : FPS.Eqv (shiftOp 0 (thetaFPS Leven_ser)) (thetaFPS G_ser) := by
      have ha : FPS.Eqv (shiftOp 0 (thetaFPS Leven_ser)) (FPS.euler (thetaFPS Leven_ser)) := fun n => by
        rw [shiftOp_coeff]
        change QMod.smulQ (RatQ.ofNat n + (-0)) _ = QMod.smulQ (RatQ.ofNat n) _
        rw [RatQ.neg_zero, RatQ.add_zero]
      have hb : FPS.Eqv (thetaFPS G_ser) (FPS.euler (thetaFPS Leven_ser)) :=
        (thetaFPS_add FPS.one (FPS.euler Leven_ser)).trans
          ((FPS.add_congr thetaFPS_one (thetaFPS_euler Leven_ser)).trans (FPS.zero_add _))
      exact ha.trans hb.symm
    exact (shiftOp_smulQ 2 2 _).trans
      (FPS.smulQ_congr 2 ((shiftOp_shift2 0 _).trans (fps_shift2_congr hD0)))
  have h2 : FPS.Eqv (shiftOp 2 (FPS.mul G_ser G_ser))
      (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 G_ser)) (FPS.smulQ 2 (FPS.mul G_ser U_ser))) := by
    have ha := shiftOp_mul 1 1 G_ser G_ser
    have hb : FPS.Eqv (FPS.add (FPS.mul (shiftOp 1 G_ser) G_ser) (FPS.mul G_ser (shiftOp 1 G_ser)))
        (FPS.smulQ 2 (FPS.mul (shiftOp 1 G_ser) G_ser)) := fun n => by
      change QMod.add (FPS.mul (shiftOp 1 G_ser) G_ser n) (FPS.mul G_ser (shiftOp 1 G_ser) n) =
        QMod.smulQ 2 (FPS.mul (shiftOp 1 G_ser) G_ser n)
      rw [FPS.mul_comm G_ser (shiftOp 1 G_ser) n]
      have h2q : (2 : RatQ) = 1 + 1 := by decide
      rw [h2q, QMod.add_smulQ, QMod.one_smulQ]
    refine ha.trans (hb.trans ?_)
    refine (FPS.smulQ_congr 2 (FPS.mul_congr step3_D1_G (FPS.Eqv.refl G_ser))).trans ?_
    refine (FPS.smulQ_congr 2 ((FPS.right_distrib _ _ G_ser).trans
      (FPS.add_congr (FPS.smulQ_mul_left _ E2t2 G_ser) (FPS.neg_mul U_ser G_ser)))).trans ?_
    refine (fps_smulQ_sub 2 _ _).trans ?_
    apply FPS.sub_congr
    · exact (fps_mul_smulQ 2 (RatQ.ofFrac 1 12) _).trans
        (fps_smulQ_eq (by decide : (2 : RatQ) * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 6) _)
    · exact FPS.smulQ_congr 2 (FPS.mul_comm U_ser G_ser)
  have h3 : FPS.Eqv (shiftOp 2 (FPS.smulQ (RatQ.ofFrac 1 6) E2t2)) FPS.zero :=
    (shiftOp_smulQ 2 _ _).trans ((FPS.smulQ_congr _ (shiftOp_shift2_const QMod.E2)).trans (fps_smulQ_zero _))
  refine (shiftOp_add 2 _ _).trans ((FPS.add_congr ((shiftOp_sub 2 _ _).trans
    (FPS.sub_congr ((shiftOp_add 2 _ _).trans (FPS.add_congr h1 (FPS.Eqv.refl V_ser))) h2)) h3).trans ?_)
  refine (FPS.add_zero _).trans (fun n => ?_)
  let a := FPS.add (FPS.smulQ 2 (shift2 (thetaFPS G_ser))) V_ser n
  let b := FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 G_ser) n
  let c := FPS.smulQ 2 (FPS.mul G_ser U_ser) n
  change QMod.add a (QMod.neg (QMod.add b (QMod.neg c))) = QMod.add (QMod.add a c) (QMod.neg b)
  rw [QMod.neg_add_distrib, qmod_neg_neg, QMod.add_comm (QMod.neg b) c, ← QMod.add_assoc]

private theorem step5_D3_M : FPS.Eqv (shiftOp 3 M_ser) (FPS.neg F_tilde) := by
  -- Term 1: `D₃(2 t² θG) = 2 t² θ(D₁ G) = 2 t² θ((1/12) E₂ t² - U) = (1/72)(E₂² - E₄) t⁴ - 2 t² θU`
  have hE2sq : FPS.Eqv (FPS.mul E2t2 E2t2) (shift2 (shift2 (FPS.const (QMod.mul QMod.E2 QMod.E2)))) :=
    (shift2_mul_left (FPS.const QMod.E2) E2t2).trans
      (fps_shift2_congr ((shift2_mul_right _ (FPS.const QMod.E2)).trans
        (fps_shift2_congr (fps_const_mul_const QMod.E2 QMod.E2))))
  have hthE2 : FPS.Eqv (FPS.smulQ (RatQ.ofFrac 1 6) (shift2 (thetaFPS E2t2)))
      (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 72) (FPS.mul E2t2 E2t2)) (FPS.smulQ (RatQ.ofFrac 1 6) g2t4)) := by
    have hth : FPS.Eqv (thetaFPS E2t2) (shift2 (FPS.const QMod.dE2)) :=
      (fps_theta_shift2 _).trans (fps_shift2_congr (fun n => by
        cases n with
        | zero => exact (by decide : QMod.theta QMod.E2 = QMod.dE2)
        | succ _ => rfl))
    intro n
    rw [FPS.smulQ_congr _ (fps_shift2_congr hth) n,
        FPS.sub_congr (FPS.smulQ_congr _ hE2sq) (FPS.Eqv.refl _) n]
    match n with
    | 0 | 1 | 2 | 3 =>
      change QMod.smulQ (RatQ.ofFrac 1 6) QMod.zero =
        QMod.add (QMod.smulQ (RatQ.ofFrac 1 72) QMod.zero) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) QMod.zero))
      decide
    | 4 =>
      change QMod.smulQ (RatQ.ofFrac 1 6) QMod.dE2 =
        QMod.add (QMod.smulQ (RatQ.ofFrac 1 72) (QMod.mul QMod.E2 QMod.E2))
          (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) g2QM))
      decide
    | k + 5 =>
      change QMod.smulQ (RatQ.ofFrac 1 6) QMod.zero =
        QMod.add (QMod.smulQ (RatQ.ofFrac 1 72) QMod.zero) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) QMod.zero))
      decide
  have ht1 : FPS.Eqv (shiftOp 3 (FPS.smulQ 2 (shift2 (thetaFPS G_ser))))
      (FPS.sub (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 72) (FPS.mul E2t2 E2t2)) (FPS.smulQ (RatQ.ofFrac 1 6) g2t4))
        F_A1) := by
    refine ((shiftOp_smulQ 3 2 _).trans (FPS.smulQ_congr 2 ((shiftOp_shift2 1 _).trans
      (fps_shift2_congr ((shiftOp_thetaFPS 1 G_ser).trans (thetaFPS_congr step3_D1_G)))))).trans ?_
    refine (FPS.smulQ_congr 2 (fps_shift2_congr ((thetaFPS_sub _ U_ser).trans
      (FPS.sub_congr (thetaFPS_smulQ (RatQ.ofFrac 1 12) E2t2) (FPS.Eqv.refl _))))).trans ?_
    refine ((FPS.smulQ_congr 2 (fps_shift2_sub _ _)).trans (fps_smulQ_sub 2 _ _)).trans ?_
    apply FPS.sub_congr _ (FPS.Eqv.refl F_A1)
    exact (FPS.smulQ_congr 2 (fps_shift2_smulQ _ _)).trans
      ((fps_mul_smulQ 2 (RatQ.ofFrac 1 12) _).trans
        ((fps_smulQ_eq (by decide : (2 : RatQ) * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 6) _).trans hthE2))
  -- Term 3: `D₃(2 G U) = (1/6) E2t2 U - 2 U² + 2 G V`
  have ht3 : FPS.Eqv (shiftOp 3 (FPS.smulQ 2 (FPS.mul G_ser U_ser)))
      (FPS.add (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 U_ser)) (FPS.smulQ 2 (FPS.mul U_ser U_ser)))
        (FPS.smulQ 2 (FPS.mul G_ser V_ser))) := by
    refine (shiftOp_smulQ 3 2 _).trans ((FPS.smulQ_congr 2 (shiftOp_mul 1 2 G_ser U_ser)).trans
      ((fps_smulQ_add 2 _ _).trans (FPS.add_congr ?_ (FPS.Eqv.refl _))))
    refine (FPS.smulQ_congr 2 (FPS.mul_congr step3_D1_G (FPS.Eqv.refl U_ser))).trans ?_
    refine (FPS.smulQ_congr 2 ((FPS.right_distrib _ _ U_ser).trans
      (FPS.add_congr (FPS.smulQ_mul_left _ E2t2 U_ser) (FPS.neg_mul U_ser U_ser)))).trans ?_
    refine (fps_smulQ_sub 2 _ _).trans (FPS.sub_congr ?_ (FPS.Eqv.refl _))
    exact (fps_mul_smulQ 2 (RatQ.ofFrac 1 12) _).trans
      (fps_smulQ_eq (by decide : (2 : RatQ) * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 6) _)
  -- Term 4: `D₃((1/6) E2t2 G) = (1/72) E2t2² - (1/6) E2t2 U`
  have ht4 : FPS.Eqv (shiftOp 3 (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 G_ser)))
      (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 72) (FPS.mul E2t2 E2t2))
        (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 U_ser))) := by
    refine (shiftOp_smulQ 3 _ _).trans ?_
    have hmul : FPS.Eqv (shiftOp 3 (FPS.mul E2t2 G_ser)) (FPS.mul E2t2 (shiftOp 1 G_ser)) :=
      (shiftOp_mul 2 1 E2t2 G_ser).trans
        ((FPS.add_congr ((FPS.mul_congr (shiftOp_shift2_const QMod.E2) (FPS.Eqv.refl G_ser)).trans
          (FPS.zero_mul G_ser)) (FPS.Eqv.refl _)).trans (FPS.zero_add _))
    refine (FPS.smulQ_congr _ (hmul.trans (FPS.mul_congr (FPS.Eqv.refl E2t2) step3_D1_G))).trans ?_
    refine (FPS.smulQ_congr _ ((FPS.left_distrib E2t2 _ _).trans
      (FPS.add_congr (FPS.smulQ_mul_right _ E2t2 E2t2) (FPS.mul_neg E2t2 U_ser)))).trans ?_
    refine (fps_smulQ_sub _ _ _).trans (FPS.sub_congr ?_ (FPS.Eqv.refl _))
    exact (fps_mul_smulQ (RatQ.ofFrac 1 6) (RatQ.ofFrac 1 12) _).trans
      (fps_smulQ_eq (by decide : RatQ.ofFrac 1 6 * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 72) _)
  -- Combine all 4 terms cleanly using `lin7Q`!
  have hM : FPS.Eqv (shiftOp 3 M_ser)
      (FPS.sub
        (FPS.add
          (FPS.add
            (FPS.sub (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 72) (FPS.mul E2t2 E2t2)) (FPS.smulQ (RatQ.ofFrac 1 6) g2t4)) F_A1)
            (FPS.sub (FPS.smulQ 6 (FPS.mul U_ser U_ser)) (FPS.smulQ (RatQ.ofFrac 1 2) g2t4)))
          (FPS.add (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 U_ser)) (FPS.smulQ 2 (FPS.mul U_ser U_ser)))
            (FPS.smulQ 2 (FPS.mul G_ser V_ser))))
        (FPS.sub (FPS.smulQ (RatQ.ofFrac 1 72) (FPS.mul E2t2 E2t2))
          (FPS.smulQ (RatQ.ofFrac 1 6) (FPS.mul E2t2 U_ser)))) :=
    (shiftOp_sub 3 _ _).trans
      (FPS.sub_congr ((shiftOp_add 3 _ _).trans
        (FPS.add_congr ((shiftOp_add 3 _ _).trans (FPS.add_congr ht1 step1_D3_V)) ht3)) ht4)
  refine hM.trans (fun n => ?_)
  let e2sq := FPS.mul E2t2 E2t2 n
  let g2v := g2t4 n
  let fa1 := F_A1 n
  let u2v := FPS.mul U_ser U_ser n
  let euv := FPS.mul E2t2 U_ser n
  let gvv := FPS.mul G_ser V_ser n
  -- Show `(LHS - (-F_tilde)) = LHS + F_tilde = 0`, i.e., `LHS = -F_tilde`:
  have hL : QMod.add
      (QMod.add
        (QMod.add
          (QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 1 72) e2sq) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) g2v))) (QMod.neg fa1))
          (QMod.add (QMod.smulQ 6 u2v) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) g2v))))
        (QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 1 6) euv) (QMod.neg (QMod.smulQ 2 u2v))) (QMod.smulQ 2 gvv)))
      (QMod.neg (QMod.add (QMod.smulQ (RatQ.ofFrac 1 72) e2sq) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) euv)))) =
      lin7Q 0 (RatQ.ofFrac (-2) 3) (-1) 4 (RatQ.ofFrac 1 3) 2 0 e2sq g2v fa1 u2v euv gvv QMod.zero := by
    have p1 : QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 1 72) e2sq) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) g2v))) (QMod.neg fa1) =
        lin7Q (RatQ.ofFrac 1 72) (RatQ.ofFrac (-1) 6) (-1) 0 0 0 0 e2sq g2v fa1 u2v euv gvv QMod.zero := by
      rw [← qmod_smulQ_neg (RatQ.ofFrac 1 6), qmod_neg_eq_smulQ fa1]
      unfold lin7Q
      rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
          QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.add_assoc]; rfl
    have p2 : QMod.add (QMod.smulQ 6 u2v) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 2) g2v)) =
        lin7Q 0 (RatQ.ofFrac (-1) 2) 0 6 0 0 0 e2sq g2v fa1 u2v euv gvv QMod.zero := by
      rw [← qmod_smulQ_neg (RatQ.ofFrac 1 2)]
      unfold lin7Q
      rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
          QMod.add_zero, QMod.add_zero, QMod.add_zero, QMod.zero_add, QMod.zero_add, QMod.add_comm]; rfl
    have p3 : QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 1 6) euv) (QMod.neg (QMod.smulQ 2 u2v))) (QMod.smulQ 2 gvv) =
        lin7Q 0 0 0 (-2) (RatQ.ofFrac 1 6) 2 0 e2sq g2v fa1 u2v euv gvv QMod.zero := by
      rw [← qmod_smulQ_neg 2]
      unfold lin7Q
      rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
          QMod.add_zero, QMod.zero_add, QMod.zero_add, QMod.zero_add,
          QMod.add_comm (QMod.smulQ (RatQ.ofFrac 1 6) euv), QMod.add_assoc]
    have p4 : QMod.neg (QMod.add (QMod.smulQ (RatQ.ofFrac 1 72) e2sq) (QMod.neg (QMod.smulQ (RatQ.ofFrac 1 6) euv))) =
        lin7Q (RatQ.ofFrac (-1) 72) 0 0 0 (RatQ.ofFrac 1 6) 0 0 e2sq g2v fa1 u2v euv gvv QMod.zero := by
      rw [QMod.neg_add_distrib, qmod_neg_neg, ← qmod_smulQ_neg (RatQ.ofFrac 1 72)]
      unfold lin7Q
      rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_smulQ,
          QMod.add_zero, QMod.add_zero, QMod.zero_add, QMod.zero_add, QMod.zero_add]; rfl
    rw [p1, p2, p3, p4, lin7Q_add, lin7Q_add, lin7Q_add]
    have c1 : RatQ.ofFrac 1 72 + 0 + 0 + RatQ.ofFrac (-1) 72 = 0 := by decide
    have c2 : RatQ.ofFrac (-1) 6 + RatQ.ofFrac (-1) 2 + 0 + 0 = RatQ.ofFrac (-2) 3 := by decide
    have c3 : (-1 : RatQ) + 0 + 0 + 0 = -1 := by decide
    have c4 : (0 : RatQ) + 6 + (-2) + 0 = 4 := by decide
    have c5 : (0 : RatQ) + 0 + RatQ.ofFrac 1 6 + RatQ.ofFrac 1 6 = RatQ.ofFrac 1 3 := by decide
    have c6 : (0 : RatQ) + 0 + 2 + 0 = 2 := by decide
    have c7 : (0 : RatQ) + 0 + 0 + 0 = 0 := by decide
    rw [c1, c2, c3, c4, c5, c6, c7]
  have hR : FPS.neg F_tilde n =
      lin7Q 0 (RatQ.ofFrac (-2) 3) (-1) 4 (RatQ.ofFrac 1 3) 2 0 e2sq g2v fa1 u2v euv gvv QMod.zero := by
    change QMod.neg (QMod.add fa1 (QMod.add (QMod.smulQ (-2) gvv)
      (QMod.add (QMod.smulQ (-4) u2v) (QMod.add (QMod.smulQ (RatQ.ofFrac (-1) 3) euv)
        (QMod.smulQ (RatQ.ofFrac 2 3) g2v))))) = _
    rw [QMod.neg_add_distrib, QMod.neg_add_distrib, QMod.neg_add_distrib, QMod.neg_add_distrib,
        qmod_neg_eq_smulQ fa1,
        ← qmod_smulQ_neg (-2), ← qmod_smulQ_neg (-4),
        ← qmod_smulQ_neg (RatQ.ofFrac (-1) 3), ← qmod_smulQ_neg (RatQ.ofFrac 2 3)]
    have c1 : -(-2 : RatQ) = 2 := by decide
    have c2 : -(-4 : RatQ) = 4 := by decide
    have c3 : -(RatQ.ofFrac (-1) 3) = RatQ.ofFrac 1 3 := by decide
    have c4 : -(RatQ.ofFrac 2 3) = RatQ.ofFrac (-2) 3 := by decide
    rw [c1, c2, c3, c4]
    unfold lin7Q
    rw [QMod.zero_smulQ, QMod.zero_smulQ, QMod.zero_add, QMod.add_zero]
    -- Reorder `(-fa1) + (2 gvv + (4 u2v + ((1/3) euv + (-2/3) g2v)))` = `(-2/3) g2v + ((-fa1) + (4 u2v + ((1/3) euv + 2 gvv)))`:
    let a := QMod.smulQ (-1) fa1
    let b := QMod.smulQ 2 gvv
    let c := QMod.smulQ 4 u2v
    let d := QMod.smulQ (RatQ.ofFrac 1 3) euv
    let e := QMod.smulQ (RatQ.ofFrac (-2) 3) g2v
    change QMod.add a (QMod.add b (QMod.add c (QMod.add d e))) =
      QMod.add e (QMod.add a (QMod.add c (QMod.add d b)))
    calc
      QMod.add a (QMod.add b (QMod.add c (QMod.add d e)))
          = QMod.add a (QMod.add (QMod.add c (QMod.add d e)) b) := by rw [QMod.add_comm b]
      _ = QMod.add a (QMod.add c (QMod.add (QMod.add d e) b)) := by rw [QMod.add_assoc c]
      _ = QMod.add a (QMod.add c (QMod.add e (QMod.add d b))) := by
            rw [QMod.add_comm d e, QMod.add_assoc e d b]
      _ = QMod.add a (QMod.add e (QMod.add c (QMod.add d b))) := by
            rw [← QMod.add_assoc c e, QMod.add_comm c e, QMod.add_assoc e c]
      _ = QMod.add e (QMod.add a (QMod.add c (QMod.add d b))) := by
            rw [← QMod.add_assoc a e, QMod.add_comm a e, QMod.add_assoc e a]
  exact hL.trans hR.symm

/-- Step 5 conclusion: `K = 2 t² θ(L_even) + U - G² + (1/6) E₂ t² ≈ 0` identically! -/
private theorem step5_K_zero : FPS.Eqv K_ser FPS.zero := by
  have hD3D2 : FPS.Eqv (shiftOp 3 (shiftOp 2 K_ser)) FPS.zero :=
    (shiftOp_congr 3 step5_D2_K).trans (step5_D3_M.trans
      ((FPS.neg_congr step4_F_tilde_zero).trans (fun _ => rfl)))
  intro n
  have hn := hD3D2 n
  rw [shiftOp_coeff, shiftOp_coeff, ← QMod.mul_smulQ] at hn
  match n with
  | 0 =>
    have hG0 : G_ser 0 = QMod.one := by
      change QMod.add QMod.one (QMod.smulQ (RatQ.ofNat 0) (Leven_ser 0)) = QMod.one
      rw [show RatQ.ofNat 0 = 0 from rfl, QMod.zero_smulQ, QMod.add_zero]
    change QMod.add (QMod.add (QMod.add (QMod.smulQ 2 QMod.zero) (U_ser 0))
        (QMod.neg (QMod.add QMod.zero (QMod.mul (G_ser 0) (G_ser 0)))))
      (QMod.smulQ (RatQ.ofFrac 1 6) QMod.zero) = QMod.zero
    rw [U_ser_0, hG0]; decide
  | 1 =>
    have hG0 : G_ser 0 = QMod.one := by
      change QMod.add QMod.one (QMod.smulQ (RatQ.ofNat 0) (Leven_ser 0)) = QMod.one
      rw [show RatQ.ofNat 0 = 0 from rfl, QMod.zero_smulQ, QMod.add_zero]
    have hG1 : G_ser 1 = QMod.zero := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 1) QMod.zero) = QMod.zero
      rw [QMod.smulQ_zero, QMod.add_zero]
    change QMod.add (QMod.add (QMod.add (QMod.smulQ 2 QMod.zero) (U_ser 1))
        (QMod.neg (QMod.add (QMod.add QMod.zero (QMod.mul (G_ser 0) (G_ser 1))) (QMod.mul (G_ser 1) (G_ser 0)))))
      (QMod.smulQ (RatQ.ofFrac 1 6) QMod.zero) = QMod.zero
    rw [U_ser_odd 0, hG0, hG1]; decide
  | 2 =>
    have hG0 : G_ser 0 = QMod.one := by
      change QMod.add QMod.one (QMod.smulQ (RatQ.ofNat 0) (Leven_ser 0)) = QMod.one
      rw [show RatQ.ofNat 0 = 0 from rfl, QMod.zero_smulQ, QMod.add_zero]
    have hG1 : G_ser 1 = QMod.zero := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 1) QMod.zero) = QMod.zero
      rw [QMod.smulQ_zero, QMod.add_zero]
    have hG2 : G_ser 2 = QMod.smulQ (RatQ.ofFrac 1 12) QMod.E2 := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 2) (weierstrassLog 1)) = _
      rw [QMod.zero_add]; unfold weierstrassLog; decide
    have hL0 : Leven_ser 0 = QMod.zero := rfl
    change QMod.add (QMod.add (QMod.add (QMod.smulQ 2 (QMod.theta (Leven_ser 0))) (U_ser 2))
        (QMod.neg (QMod.add (QMod.add (QMod.add QMod.zero (QMod.mul (G_ser 0) (G_ser 2))) (QMod.mul (G_ser 1) (G_ser 1))) (QMod.mul (G_ser 2) (G_ser 0)))))
      (QMod.smulQ (RatQ.ofFrac 1 6) QMod.E2) = QMod.zero
    rw [hL0, U_ser_2, hG0, hG1, hG2]; decide
  | 3 =>
    have hG0 : G_ser 0 = QMod.one := by
      change QMod.add QMod.one (QMod.smulQ (RatQ.ofNat 0) (Leven_ser 0)) = QMod.one
      rw [show RatQ.ofNat 0 = 0 from rfl, QMod.zero_smulQ, QMod.add_zero]
    have hG1 : G_ser 1 = QMod.zero := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 1) QMod.zero) = QMod.zero
      rw [QMod.smulQ_zero, QMod.add_zero]
    have hG2 : G_ser 2 = QMod.smulQ (RatQ.ofFrac 1 12) QMod.E2 := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 2) (weierstrassLog 1)) = _
      rw [QMod.zero_add]; unfold weierstrassLog; decide
    have hG3 : G_ser 3 = QMod.zero := by
      change QMod.add QMod.zero (QMod.smulQ (RatQ.ofNat 3) QMod.zero) = QMod.zero
      rw [QMod.smulQ_zero, QMod.add_zero]
    have hL1 : Leven_ser 1 = QMod.zero := rfl
    change QMod.add (QMod.add (QMod.add (QMod.smulQ 2 (QMod.theta (Leven_ser 1))) (U_ser 3))
        (QMod.neg (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero (QMod.mul (G_ser 0) (G_ser 3))) (QMod.mul (G_ser 1) (G_ser 2))) (QMod.mul (G_ser 2) (G_ser 1))) (QMod.mul (G_ser 3) (G_ser 0)))))
      (QMod.smulQ (RatQ.ofFrac 1 6) QMod.zero) = QMod.zero
    rw [hL1, U_ser_odd 1, hG0, hG1, hG2, hG3]; decide
  | k + 4 =>
    have hne : (RatQ.ofNat (k + 4) - RatQ.ofNat 3) * (RatQ.ofNat (k + 4) - RatQ.ofNat 2) ≠ 0 := by
      rw [← ratQ_ofNat_sub_ofNat (k + 4) 3 (Nat.le_trans (by decide : 3 ≤ 4) (Nat.le_add_left 4 k)),
          ← ratQ_ofNat_sub_ofNat (k + 4) 2 (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_left 4 k)),
          ← RatQ.ofNat_mul]
      exact RatQ.ofNat_ne_zero (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos (k + 1)))
    exact ratQ_smulQ_eq_zero_of_ne_zero hne hn

/-! #### Step 6: Heat Equation -> `H_qm(w) = exp(weierstrassLog(w))` & Closed Master Formula -/

private theorem deriv_embedEven (A : FPS QMod) :
    FPS.Eqv (FPS.deriv (embedEven A)) (FPS.smulQ 2 (FPS.shift (embedEven (FPS.deriv A)))) := by
  intro n
  by_cases hev : n % 2 = 0
  · have hn : n = 2 * (n / 2) := nat_eq_two_mul_div_of_even hev
    rw [hn]
    generalize n / 2 = m
    change QMod.smulQ (RatQ.ofNat (2 * m + 1)) (embedEven A (2 * m + 1)) =
      QMod.smulQ 2 (FPS.shift (embedEven (FPS.deriv A)) (2 * m))
    have hL : embedEven A (2 * m + 1) = QMod.zero := by
      unfold embedEven; have hne : (2 * m + 1) % 2 ≠ 0 := nat_two_mul_add_one_mod_ne m
      simp only [hne, ↓reduceIte]
    have hR : FPS.shift (embedEven (FPS.deriv A)) (2 * m) = QMod.zero := by
      cases m with
      | zero => rfl
      | succ k =>
        change embedEven (FPS.deriv A) (2 * k + 1) = QMod.zero
        unfold embedEven; have hne : (2 * k + 1) % 2 ≠ 0 := nat_two_mul_add_one_mod_ne k
        simp only [hne, ↓reduceIte]
    rw [hL, hR, QMod.smulQ_zero, QMod.smulQ_zero]
  · have hn : n = 2 * (n / 2) + 1 := nat_eq_two_mul_div_add_one_of_odd hev
    rw [hn]
    generalize n / 2 = m
    change QMod.smulQ (RatQ.ofNat (2 * m + 2)) (embedEven A (2 * m + 2)) =
      QMod.smulQ 2 (embedEven (FPS.deriv A) (2 * m))
    unfold embedEven
    have hm : 2 * (m + 1) = 2 * m + 2 := Nat.mul_succ 2 m
    have h1 : (2 * m + 2) % 2 = 0 := by rw [← hm]; exact nat_two_mul_mod (m + 1)
    have h2 : (2 * m + 2) / 2 = m + 1 := by rw [← hm]; exact nat_two_mul_div (m + 1)
    have h3 : (2 * m) % 2 = 0 := nat_two_mul_mod m
    have h4 : (2 * m) / 2 = m := nat_two_mul_div m
    simp only [h1, h2, h3, h4, ↓reduceIte]
    change QMod.smulQ (RatQ.ofNat (2 * m + 2)) (A (m + 1)) =
      QMod.smulQ 2 (QMod.smulQ (RatQ.ofNat (m + 1)) (A (m + 1)))
    rw [← QMod.mul_smulQ, show (2 : RatQ) = RatQ.ofNat 2 from rfl, ← RatQ.ofNat_mul, hm]

theorem expFPS_embedEven (L : FPS QMod) :
    FPS.Eqv (FPS.expFPS (embedEven L)) (embedEven (FPS.expFPS L)) := by
  apply FPS.ode_linear_unique (h := FPS.deriv (embedEven L))
  · exact (FPS.expFPS_zero_at _).trans (FPS.expFPS_zero_at L).symm
  · exact FPS.deriv_expFPS (embedEven L)
  · have h1 := deriv_embedEven (FPS.expFPS L)
    have h2 : FPS.Eqv (embedEven (FPS.deriv (FPS.expFPS L)))
        (FPS.mul (embedEven (FPS.deriv L)) (embedEven (FPS.expFPS L))) :=
      (show FPS.Eqv (embedEven (FPS.deriv (FPS.expFPS L))) (embedEven (FPS.mul (FPS.deriv L) (FPS.expFPS L))) from
        fun n => by
          unfold embedEven; split
          · exact FPS.deriv_expFPS L (n / 2)
          · rfl).trans (embedEven_mul (FPS.deriv L) (FPS.expFPS L))
    have h3 : FPS.Eqv (FPS.shift (FPS.mul (embedEven (FPS.deriv L)) (embedEven (FPS.expFPS L))))
        (FPS.mul (FPS.shift (embedEven (FPS.deriv L))) (embedEven (FPS.expFPS L))) :=
      ((FPS.mul_X_eq_shift _).symm.trans ((FPS.mul_assoc FPS.X _ _).symm.trans
        (FPS.mul_congr (FPS.mul_X_eq_shift _) (FPS.Eqv.refl _))))
    have h4 : FPS.Eqv
        (FPS.smulQ 2 (FPS.mul (FPS.shift (embedEven (FPS.deriv L))) (embedEven (FPS.expFPS L))))
        (FPS.mul (FPS.deriv (embedEven L)) (embedEven (FPS.expFPS L))) :=
      (FPS.smulQ_mul_left 2 _ _).symm.trans
        (FPS.mul_congr (deriv_embedEven L).symm (FPS.Eqv.refl _))
    have h2s : FPS.Eqv (FPS.shift (embedEven (FPS.deriv (FPS.expFPS L))))
        (FPS.shift (FPS.mul (embedEven (FPS.deriv L)) (embedEven (FPS.expFPS L)))) := fun n => by
      cases n with
      | zero => rfl
      | succ k => exact h2 k
    exact h1.trans ((FPS.smulQ_congr 2 (h2s.trans h3)).trans h4)

/-- **Weierstrass–Eisenstein Exponential Identity (All Orders):**
    `H_qm(w) = exp(weierstrassLog(w))` in `QMod[[w]]`, where
    `weierstrassLog(w) = (1/24) E₂ w + ∑_{m≥2} (-d_m / (2m (2m-1))) w^m = ∑_{m≥1} (B_{2m} / (2m (2m)!)) E_{2m} w^m`. -/
theorem hQM_eq_exp_weierstrassLog : FPS.Eqv hQM (FPS.expFPS weierstrassLog) := by
  let E := FPS.expFPS Leven_ser
  let f := FPS.shift E
  -- Heat equation `4 f'' = (8 θ + E₂) f` from `K_ser = 0` and `D₁(G) = (1/12) E₂ t² - U`:
  have hheat_eq : FPS.Eqv (FPS.smulQ 4 (FPS.add (shiftOp 1 G_ser) (FPS.mul G_ser G_ser)))
      (FPS.add (FPS.smulQ 8 (shift2 (thetaFPS Leven_ser))) E2t2) := by
    -- From `step3_D1_G` and `step5_K_zero`:
    -- `4 (D₁ G + G²) = 4 ((1/12) E₂t² - U + G²) = (1/3) E₂t² - 4 (U - G²)`
    -- and `K = 2 t² θL + (U - G²) + (1/6) E₂t² = 0 => -(U - G²) = 2 t² θL + (1/6) E₂t²`!
    intro n
    have hD1 := step3_D1_G n
    have hK := step5_K_zero n
    change QMod.smulQ 4 (QMod.add (shiftOp 1 G_ser n) (FPS.mul G_ser G_ser n)) =
      QMod.add (QMod.smulQ 8 (shift2 (thetaFPS Leven_ser) n)) (E2t2 n)
    rw [hD1]
    change QMod.smulQ 4 (QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 1 12) (E2t2 n)) (QMod.neg (U_ser n)))
        (FPS.mul G_ser G_ser n)) =
      QMod.add (QMod.smulQ 8 (shift2 (thetaFPS Leven_ser) n)) (E2t2 n)
    have hK' : QMod.add (QMod.neg (U_ser n)) (FPS.mul G_ser G_ser n) =
        QMod.add (QMod.smulQ 2 (shift2 (thetaFPS Leven_ser) n)) (QMod.smulQ (RatQ.ofFrac 1 6) (E2t2 n)) := by
      -- From `K n = ((2 t² θL + U) - G²) + (1/6) E₂t² = 0`:
      change QMod.add (QMod.add (QMod.add (QMod.smulQ 2 (shift2 (thetaFPS Leven_ser) n)) (U_ser n))
          (QMod.neg (FPS.mul G_ser G_ser n))) (QMod.smulQ (RatQ.ofFrac 1 6) (E2t2 n)) = QMod.zero at hK
      let a := QMod.smulQ 2 (shift2 (thetaFPS Leven_ser) n)
      let u := U_ser n
      let g2 := FPS.mul G_ser G_ser n
      let e := QMod.smulQ (RatQ.ofFrac 1 6) (E2t2 n)
      have hre : QMod.add (QMod.add a e) (QMod.add u (QMod.neg g2)) = QMod.zero := by
        have hs : QMod.add (QMod.add (QMod.add a u) (QMod.neg g2)) e =
            QMod.add (QMod.add a e) (QMod.add u (QMod.neg g2)) := by
          rw [QMod.add_assoc a u (QMod.neg g2), QMod.add_assoc a (QMod.add u (QMod.neg g2)) e,
              QMod.add_comm (QMod.add u (QMod.neg g2)) e, ← QMod.add_assoc a e]
        exact hs.symm.trans hK
      have hadd := congrArg (QMod.add (QMod.add (QMod.neg u) g2)) hre
      rw [QMod.add_zero] at hadd
      have hcancel : QMod.add (QMod.add (QMod.neg u) g2) (QMod.add (QMod.add a e) (QMod.add u (QMod.neg g2))) =
          QMod.add a e := by
        rw [QMod.add_comm (QMod.add a e) (QMod.add u (QMod.neg g2)), ← QMod.add_assoc,
            qmod_add_four (QMod.neg u) g2 u (QMod.neg g2), qmod_neg_add u, qmod_add_neg g2,
            QMod.add_zero, QMod.zero_add]
      rw [hcancel] at hadd
      -- `hadd : a + e = (-u + g2) + 0 = -u + g2`? Wait: `congrArg (QMod.add (-u + g2))` gave
      -- `(-u + g2) + ((a + e) + (u + (-g2))) = (-u + g2) + 0`, so `a + e = -u + g2`!
      exact hadd.symm
    rw [QMod.add_assoc, hK', QMod.smulQ_add, QMod.smulQ_add,
        ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
    have c1 : (4 : RatQ) * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 3 := by decide
    have c2 : (4 : RatQ) * 2 = 8 := by decide
    have c3 : (4 : RatQ) * RatQ.ofFrac 1 6 = RatQ.ofFrac 2 3 := by decide
    rw [c1, c2, c3, QMod.add_comm (QMod.smulQ 8 _), ← QMod.add_assoc, ← QMod.add_smulQ,
        show RatQ.ofFrac 1 3 + RatQ.ofFrac 2 3 = 1 by decide, QMod.one_smulQ, QMod.add_comm]
  -- Now relate `deriv (deriv f)` to `(D₁ G + G²) * E`:
  have hf_d1 : FPS.Eqv (FPS.deriv f) (FPS.mul G_ser E) := by
    have h1 : FPS.Eqv (FPS.deriv f) (FPS.add E (FPS.euler E)) := by
      have ha : FPS.Eqv f (FPS.mul FPS.X E) := (FPS.mul_X_eq_shift E).symm
      exact (FPS.deriv_congr ha).trans ((FPS.deriv_mul FPS.X E).trans
        (FPS.add_congr ((FPS.mul_congr FPS.deriv_X (FPS.Eqv.refl E)).trans (FPS.one_mul E))
          (FPS.euler_eq_mul_X_deriv E).symm))
    have h2 : FPS.Eqv (FPS.euler E) (FPS.mul (FPS.euler Leven_ser) E) :=
      (FPS.euler_eq_mul_X_deriv E).trans
        ((FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.deriv_expFPS Leven_ser)).trans
          ((FPS.mul_assoc FPS.X (FPS.deriv Leven_ser) E).symm.trans
            (FPS.mul_congr (FPS.euler_eq_mul_X_deriv Leven_ser).symm (FPS.Eqv.refl E))))
    exact h1.trans ((FPS.add_congr (FPS.one_mul E).symm h2).trans (FPS.right_distrib FPS.one _ E).symm)
  have hf_d2 : FPS.Eqv (FPS.mul FPS.X (FPS.deriv (FPS.deriv f)))
      (FPS.mul (FPS.add (shiftOp 1 G_ser) (FPS.mul G_ser G_ser)) E) := by
    have h1 := (FPS.mul_congr (FPS.Eqv.refl FPS.X) ((FPS.deriv_congr hf_d1).trans (FPS.deriv_mul G_ser E)))
    have h2 := FPS.left_distrib FPS.X (FPS.mul (FPS.deriv G_ser) E) (FPS.mul G_ser (FPS.deriv E))
    have h3 : FPS.Eqv (FPS.mul FPS.X (FPS.mul (FPS.deriv G_ser) E)) (FPS.mul (FPS.euler G_ser) E) :=
      (FPS.mul_assoc FPS.X (FPS.deriv G_ser) E).symm.trans
        (FPS.mul_congr (FPS.euler_eq_mul_X_deriv G_ser).symm (FPS.Eqv.refl E))
    have h4 : FPS.Eqv (FPS.mul FPS.X (FPS.mul G_ser (FPS.deriv E)))
        (FPS.mul (FPS.mul G_ser (FPS.euler Leven_ser)) E) := by
      have ha := (FPS.mul_left_comm FPS.X G_ser (FPS.deriv E)).trans
        (FPS.mul_congr (FPS.Eqv.refl G_ser) ((FPS.euler_eq_mul_X_deriv E).symm.trans
          ((FPS.euler_eq_mul_X_deriv E).trans
            ((FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.deriv_expFPS Leven_ser)).trans
              ((FPS.mul_assoc FPS.X (FPS.deriv Leven_ser) E).symm.trans
                (FPS.mul_congr (FPS.euler_eq_mul_X_deriv Leven_ser).symm (FPS.Eqv.refl E)))))))
      exact ha.trans (FPS.mul_assoc G_ser (FPS.euler Leven_ser) E).symm
    have h5 : FPS.Eqv (FPS.add (FPS.euler G_ser) (FPS.mul G_ser (FPS.euler Leven_ser)))
        (FPS.add (shiftOp 1 G_ser) (FPS.mul G_ser G_ser)) := by
      -- Since `G = 1 + euler Leven_ser`, `euler Leven_ser = G - 1`, so `G * euler Leven_ser = G² - G`!
      have hGsub : FPS.Eqv (FPS.euler Leven_ser) (FPS.sub G_ser FPS.one) := fun n => by
        change FPS.euler Leven_ser n = QMod.add (QMod.add (FPS.one n) (FPS.euler Leven_ser n)) (QMod.neg (FPS.one n))
        rw [QMod.add_comm (FPS.one n), QMod.add_assoc, qmod_add_neg, QMod.add_zero]
      have hprod : FPS.Eqv (FPS.mul G_ser (FPS.euler Leven_ser)) (FPS.sub (FPS.mul G_ser G_ser) G_ser) :=
        (FPS.mul_congr (FPS.Eqv.refl G_ser) hGsub).trans
          ((FPS.left_distrib G_ser G_ser (FPS.neg FPS.one)).trans
            (FPS.add_congr (FPS.Eqv.refl _) ((FPS.mul_neg G_ser FPS.one).trans (FPS.neg_congr (FPS.mul_one G_ser)))))
      refine (FPS.add_congr (FPS.Eqv.refl _) hprod).trans (fun n => ?_)
      change QMod.add (FPS.euler G_ser n) (QMod.add (FPS.mul G_ser G_ser n) (QMod.neg (G_ser n))) =
        QMod.add (QMod.add (FPS.euler G_ser n) (QMod.neg (QMod.smulQ 1 (G_ser n)))) (FPS.mul G_ser G_ser n)
      rw [QMod.one_smulQ, QMod.add_comm (FPS.mul G_ser G_ser n) (QMod.neg (G_ser n)), ← QMod.add_assoc]
    exact h1.trans (h2.trans ((FPS.add_congr h3 h4).trans
      ((FPS.right_distrib _ _ E).symm.trans (FPS.mul_congr h5 (FPS.Eqv.refl E)))))
  -- Multiply by `4 X` (`shift2 (4 f'') = (8 t² θL + E₂ t²) f = shift2 (8 θf + E₂ f)`):
  have hshift2_heat : FPS.Eqv (shift2 (FPS.smulQ 4 (FPS.deriv (FPS.deriv f))))
      (shift2 (FPS.add (FPS.smulQ 8 (thetaFPS f)) (FPS.smulR QMod.E2 f))) := by
    have hLHS : FPS.Eqv (shift2 (FPS.smulQ 4 (FPS.deriv (FPS.deriv f))))
        (FPS.mul (FPS.smulQ 4 (FPS.add (shiftOp 1 G_ser) (FPS.mul G_ser G_ser))) f) := by
      have ha : FPS.Eqv (shift2 (FPS.smulQ 4 (FPS.deriv (FPS.deriv f))))
          (FPS.smulQ 4 (FPS.mul FPS.X (FPS.mul FPS.X (FPS.deriv (FPS.deriv f))))) :=
        (fps_shift2_smulQ 4 _).trans (FPS.smulQ_congr 4
          ((FPS.mul_X_eq_shift _).symm.trans (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.mul_X_eq_shift _).symm)))
      have hb : FPS.Eqv (FPS.mul FPS.X (FPS.mul FPS.X (FPS.deriv (FPS.deriv f))))
          (FPS.mul (FPS.add (shiftOp 1 G_ser) (FPS.mul G_ser G_ser)) f) :=
        (FPS.mul_congr (FPS.Eqv.refl FPS.X) hf_d2).trans
          ((FPS.mul_left_comm FPS.X _ E).trans
            (FPS.mul_congr (FPS.Eqv.refl _) (FPS.mul_X_eq_shift E)))
      exact ha.trans ((FPS.smulQ_congr 4 hb).trans (FPS.smulQ_mul_left 4 _ f).symm)
    have hRHS : FPS.Eqv (FPS.mul (FPS.add (FPS.smulQ 8 (shift2 (thetaFPS Leven_ser))) E2t2) f)
        (shift2 (FPS.add (FPS.smulQ 8 (thetaFPS f)) (FPS.smulR QMod.E2 f))) := by
      have hthf : FPS.Eqv (FPS.mul (thetaFPS Leven_ser) f) (thetaFPS f) := by
        have h1 : FPS.Eqv (thetaFPS E) (FPS.mul (thetaFPS Leven_ser) E) := thetaFPS_expFPS Leven_ser rfl
        have h2 : FPS.Eqv (thetaFPS f) (FPS.shift (FPS.mul (thetaFPS Leven_ser) E)) :=
          (thetaFPS_shift E).trans (fun n => by cases n with | zero => rfl | succ k => exact h1 k)
        have h3 : FPS.Eqv (FPS.mul (thetaFPS Leven_ser) f) (FPS.shift (FPS.mul (thetaFPS Leven_ser) E)) :=
          (FPS.mul_congr (FPS.Eqv.refl _) (FPS.mul_X_eq_shift E).symm).trans
            ((FPS.mul_left_comm (thetaFPS Leven_ser) FPS.X E).trans (FPS.mul_X_eq_shift _))
        exact h3.trans h2.symm
      refine (FPS.right_distrib _ _ f).trans ?_
      refine (FPS.add_congr ?_ ?_).trans (fps_shift2_add _ _).symm
      · exact (FPS.smulQ_mul_left 8 _ f).trans
          ((FPS.smulQ_congr 8 ((shift2_mul_left _ f).trans (fps_shift2_congr hthf))).trans
            (fps_shift2_smulQ 8 (thetaFPS f)).symm)
      · exact (shift2_mul_left (FPS.const QMod.E2) f).trans
          (fps_shift2_congr (FPS.const_mul QMod.E2 f))
    exact hLHS.trans ((FPS.mul_congr hheat_eq (FPS.Eqv.refl f)).trans hRHS)
  -- Cancel `shift2` to get the exact heat equation `4 f'' = 8 θf + E₂ f`:
  have hheat : FPS.Eqv (FPS.smulQ 4 (FPS.deriv (FPS.deriv f)))
      (FPS.add (FPS.smulQ 8 (thetaFPS f)) (FPS.smulR QMod.E2 f)) := fun n =>
    hshift2_heat (n + 2)
  -- Now prove `hQM m = FPS.expFPS weierstrassLog m` by induction on `m`!
  have hEeven : FPS.Eqv E (embedEven (FPS.expFPS weierstrassLog)) := expFPS_embedEven weierstrassLog
  have hE_at : ∀ m : Nat, E (2 * m) = FPS.expFPS weierstrassLog m := fun m => by
    rw [hEeven (2 * m)]
    unfold embedEven
    have h1 : (2 * m) % 2 = 0 := nat_two_mul_mod m
    have h2 : (2 * m) / 2 = m := nat_two_mul_div m
    simp only [h1, h2, ↓reduceIte]
  intro m
  induction m with
  | zero => exact hQM_zero_at.trans (FPS.expFPS_zero_at weierstrassLog).symm
  | succ k ih =>
    -- Evaluate `hheat` at `2 * k + 1`:
    have hk := hheat (2 * k + 1)
    -- LHS is `4 * (2k+2) * (2k+3) * f (2k+3) = 4 * (2k+2) * (2k+3) * E (2k+2)`:
    have hL : FPS.smulQ 4 (FPS.deriv (FPS.deriv f)) (2 * k + 1) =
        QMod.smulQ (RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3))) (FPS.expFPS weierstrassLog (k + 1)) := by
      change QMod.smulQ 4 (QMod.smulQ (RatQ.ofNat (2 * k + 2))
          (QMod.smulQ (RatQ.ofNat (2 * k + 3)) (E (2 * k + 2)))) = _
      rw [show 2 * k + 2 = 2 * (k + 1) from (Nat.mul_succ 2 k).symm, hE_at (k + 1),
          ← QMod.mul_smulQ, ← QMod.mul_smulQ, show (4 : RatQ) = RatQ.ofNat 4 from rfl,
          ← RatQ.ofNat_mul, ← RatQ.ofNat_mul, Nat.mul_assoc]
    -- RHS is `8 θ(E (2k)) + E₂ · E (2k) = 8 θ(hQM k) + E₂ · hQM k`:
    have hR : FPS.add (FPS.smulQ 8 (thetaFPS f)) (FPS.smulR QMod.E2 f) (2 * k + 1) =
        QMod.add (QMod.smulQ 8 (QMod.theta (hQM k))) (QMod.mul QMod.E2 (hQM k)) := by
      change QMod.add (QMod.smulQ 8 (QMod.theta (E (2 * k)))) (QMod.mul QMod.E2 (E (2 * k))) = _
      rw [hE_at k, ← ih]
    rw [hL, hR] at hk
    -- Also `4 * (2k+2) * (2k+3) * hQM (k+1) = 8 θ(hQM k) + E₂ · hQM k` directly from `cLadder`!
    have hhQM_step : QMod.smulQ (RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3))) (hQM (k + 1)) =
        QMod.add (QMod.smulQ 8 (QMod.theta (hQM k))) (QMod.mul QMod.E2 (hQM k)) := by
      unfold hQM
      rw [QMod.theta_smulQ, ← QMod.mul_smulQ 8, RatQ.mul_comm 8, QMod.mul_smulQ,
          QMod.smulQ_mul_right, ← QMod.smulQ_add, ← QMod.mul_smulQ]
      have hden_k : 0 < 4 ^ k * fact (2 * k + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos _)
      have hden_k1 : 0 < 4 ^ (k + 1) * fact (2 * (k + 1) + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos _)
      have hfac : 4 ^ (k + 1) * fact (2 * (k + 1) + 1) =
          (4 * (2 * k + 2) * (2 * k + 3)) * (4 ^ k * fact (2 * k + 1)) := by
        have h1 : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
        have h2 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := congrArg (· + 1) (Nat.mul_succ 2 k)
        have h3 : fact (2 * (k + 1) + 1) = (2 * k + 3) * ((2 * k + 2) * fact (2 * k + 1)) := by
          rw [h2]; rfl
        rw [h1, h3]
        -- Pure Nat commutativity/associativity:
        calc
          4 ^ k * 4 * ((2 * k + 3) * ((2 * k + 2) * fact (2 * k + 1)))
              = (4 * ((2 * k + 2) * (2 * k + 3))) * (4 ^ k * fact (2 * k + 1)) := by
                rw [Nat.mul_comm (2 * k + 3) ((2 * k + 2) * fact (2 * k + 1)),
                    Nat.mul_assoc (2 * k + 2) (fact (2 * k + 1)) (2 * k + 3),
                    Nat.mul_comm (fact (2 * k + 1)) (2 * k + 3),
                    ← Nat.mul_assoc (2 * k + 2) (2 * k + 3) (fact (2 * k + 1)),
                    Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc 4 (4 ^ k),
                    Nat.mul_left_comm (4 ^ k) ((2 * k + 2) * (2 * k + 3)) (fact (2 * k + 1)),
                    ← Nat.mul_assoc 4 ((2 * k + 2) * (2 * k + 3))]
          _ = (4 * (2 * k + 2) * (2 * k + 3)) * (4 ^ k * fact (2 * k + 1)) := by
                rw [Nat.mul_assoc 4 (2 * k + 2) (2 * k + 3)]
      have hcoef : RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3)) *
            RatQ.inv (RatQ.ofNat (4 ^ (k + 1) * fact (2 * (k + 1) + 1))) =
          RatQ.inv (RatQ.ofNat (4 ^ k * fact (2 * k + 1))) := by
        have hmul : RatQ.ofNat (4 ^ (k + 1) * fact (2 * (k + 1) + 1)) *
            (RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3)) *
              RatQ.inv (RatQ.ofNat (4 ^ (k + 1) * fact (2 * (k + 1) + 1)))) =
            RatQ.ofNat (4 ^ (k + 1) * fact (2 * (k + 1) + 1)) *
              RatQ.inv (RatQ.ofNat (4 ^ k * fact (2 * k + 1))) := by
          rw [RatQ.mul_left_comm, RatQ.ofNat_mul_inv _ hden_k1, RatQ.mul_one,
              hfac, RatQ.ofNat_mul (4 * (2 * k + 2) * (2 * k + 3)) (4 ^ k * fact (2 * k + 1)),
              RatQ.mul_assoc, RatQ.ofNat_mul_inv _ hden_k, RatQ.mul_one]
        have hinv_both := congrArg (fun x : RatQ => RatQ.inv (RatQ.ofNat (4 ^ (k + 1) * fact (2 * (k + 1) + 1))) * x) hmul
        rw [← RatQ.mul_assoc, RatQ.ofNat_inv_mul _ hden_k1, RatQ.one_mul,
            ← RatQ.mul_assoc, RatQ.ofNat_inv_mul _ hden_k1, RatQ.one_mul] at hinv_both
        exact hinv_both
      rw [hcoef]; rfl
    have heq_scaled : QMod.smulQ (RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3)))
        (QMod.sub (hQM (k + 1)) (FPS.expFPS weierstrassLog (k + 1))) = QMod.zero := by
      change QMod.smulQ _ (QMod.add _ (QMod.neg _)) = QMod.zero
      rw [QMod.smulQ_add]
      have hneg : QMod.smulQ (RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3)))
          (QMod.neg (FPS.expFPS weierstrassLog (k + 1))) =
          QMod.neg (QMod.smulQ (RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3)))
            (FPS.expFPS weierstrassLog (k + 1))) := by
        rw [qmod_neg_eq_smulQ (FPS.expFPS weierstrassLog (k + 1)),
            qmod_neg_eq_smulQ (QMod.smulQ _ _), ← QMod.mul_smulQ, ← QMod.mul_smulQ, RatQ.mul_comm]
      rw [hneg, hhQM_step, hk]
      exact qmod_add_neg _
    have hne : RatQ.ofNat (4 * (2 * k + 2) * (2 * k + 3)) ≠ 0 :=
      RatQ.ofNat_ne_zero (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))
    have hsub0 := ratQ_smulQ_eq_zero_of_ne_zero hne heq_scaled
    calc
      hQM (k + 1) = QMod.add (hQM (k + 1)) QMod.zero := (QMod.add_zero _).symm
      _ = QMod.add (hQM (k + 1)) (QMod.add (QMod.neg (FPS.expFPS weierstrassLog (k + 1))) (FPS.expFPS weierstrassLog (k + 1))) := by
            rw [qmod_neg_add]
      _ = QMod.add (QMod.sub (hQM (k + 1)) (FPS.expFPS weierstrassLog (k + 1))) (FPS.expFPS weierstrassLog (k + 1)) :=
            (QMod.add_assoc _ _ _).symm
      _ = FPS.expFPS weierstrassLog (k + 1) := by rw [hsub0, QMod.zero_add]

/-- **Weierstrass–Eisenstein Logarithm Identity (All Orders):**
    `log(H_qm(w)) = weierstrassLog(w)` in `QMod[[w]]`. -/
theorem logFPS_hQM_eq_weierstrassLog : FPS.Eqv (FPS.logFPS hQM) weierstrassLog :=
  (FPS.logFPS_congr hQM_eq_exp_weierstrassLog hQM_zero_at).trans
    (FPS.logFPS_expFPS weierstrassLog weierstrassLog_zero_at)

/-- **Closed Exponential Formula for `Ψ_{k, j}` (All `k, j`):**
    `Ψ_{k, j} = [w^j] exp(-k · weierstrassLog(w))`. -/
theorem psiCoeff_eq_exp_weierstrassLog (k j : Nat) :
    psiCoeff k j = FPS.expFPS (FPS.smulQ (-(RatQ.ofNat k)) weierstrassLog) j := by
  unfold psiCoeff
  have h1 : FPS.Eqv (FPS.pow (FPS.invUnit hQM) k) (FPS.rpowFPS (-(RatQ.ofNat k)) hQM) := by
    have ha := FPS.rpowFPS_nat (FPS.invUnit hQM) (FPS.invUnit_zero hQM) k
    have hb := FPS.rpowFPS_congr (RatQ.ofNat k) (FPS.rpowFPS_neg_one hQM hQM_zero_at).symm (FPS.invUnit_zero hQM)
    have hc := FPS.rpowFPS_mul_exp (RatQ.ofNat k) (-1) hQM
    have hd : (RatQ.ofNat k) * (-1 : RatQ) = -(RatQ.ofNat k) := by
      rw [RatQ.mul_neg, RatQ.mul_one]
    exact ha.symm.trans (hb.trans (hc.trans (fun n => by rw [hd])))
  have h2 : FPS.Eqv (FPS.rpowFPS (-(RatQ.ofNat k)) hQM)
      (FPS.expFPS (FPS.smulQ (-(RatQ.ofNat k)) weierstrassLog)) :=
    FPS.expFPS_congr (FPS.smulQ_congr (-(RatQ.ofNat k)) logFPS_hQM_eq_weierstrassLog)
  exact (h1.trans h2) j

/-- **Closed Non-Recursive Master Formula (All `k ≥ 1`, All `r ∈ ℚ`):**
    `F_{r, k} = (1/k) [t^{k-1}] exp(β_k(r)·t - k·embedEven(weierstrassLog)(t))`. -/
theorem masterFormula_closed_exp_all_r (r : RatQ) (m : Nat) :
    masterFormula r (m + 1) =
      QMod.smulQ (RatQ.inv (RatQ.ofNat (m + 1)))
        (FPS.expFPS
          (FPS.sub
            (FPS.smulQ (betaK r (m + 1)) FPS.X)
            (FPS.smulQ (RatQ.ofNat (m + 1)) (embedEven weierstrassLog)))
          m) := by
  let A := FPS.smulQ (betaK r (m + 1)) (FPS.X : FPS QMod)
  let B := FPS.smulQ (-(RatQ.ofNat (m + 1))) (embedEven weierstrassLog)
  have hsub : FPS.Eqv
      (FPS.sub (FPS.smulQ (betaK r (m + 1)) FPS.X)
        (FPS.smulQ (RatQ.ofNat (m + 1)) (embedEven weierstrassLog)))
      (FPS.add A B) := fun n => by
    change QMod.add _ (QMod.neg (QMod.smulQ (RatQ.ofNat (m + 1)) _)) =
      QMod.add _ (QMod.smulQ (-(RatQ.ofNat (m + 1))) _)
    rw [qmod_smulQ_neg]
  have hexp : FPS.Eqv (FPS.expFPS (FPS.add A B)) (FPS.mul (FPS.expFPS A) (FPS.expFPS B)) :=
    FPS.expFPS_add A B
  have hB_even : FPS.Eqv (FPS.expFPS B)
      (embedEven (FPS.expFPS (FPS.smulQ (-(RatQ.ofNat (m + 1))) weierstrassLog))) := by
    have hsm : FPS.Eqv B (embedEven (FPS.smulQ (-(RatQ.ofNat (m + 1))) weierstrassLog)) := fun n => by
      change QMod.smulQ (-(RatQ.ofNat (m + 1))) (embedEven weierstrassLog n) =
        embedEven (FPS.smulQ (-(RatQ.ofNat (m + 1))) weierstrassLog) n
      unfold embedEven
      split
      · rfl
      · exact QMod.smulQ_zero _
    exact (FPS.expFPS_congr hsm).trans (expFPS_embedEven _)
  rw [(FPS.expFPS_congr hsub).trans (hexp.trans (FPS.mul_congr (FPS.Eqv.refl _) hB_even)) m]
  -- Expand `[t^m] (exp(β t) * embedEven(exp(-k L)))` and keep even indices `i = 2 j`:
  unfold masterFormula
  dsimp only
  -- Rewrite RHS `finSum (m + 1)` over `i = 0..m` to even terms `2j` (`j = 0..m/2`):
  have hconv : FPS.mul (FPS.expFPS A) (embedEven (FPS.expFPS (FPS.smulQ (-(RatQ.ofNat (m + 1))) weierstrassLog))) m =
      CommQAlg.finSum (m / 2 + 1) (fun j =>
        QMod.smulQ ((betaK r (m + 1) ^ (m - 2 * j)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j))))
          (psiCoeff (m + 1) j)) := by
    have hrev : FPS.mul (FPS.expFPS A) (embedEven (FPS.expFPS (FPS.smulQ (-(RatQ.ofNat (m + 1))) weierstrassLog))) m =
        CommQAlg.finSum (m + 1) (fun i =>
          QMod.mul (embedEven (FPS.expFPS (FPS.smulQ (-(RatQ.ofNat (m + 1))) weierstrassLog)) i)
            (FPS.expFPS A (m - i))) :=
      FPS.mul_comm _ _ m
    rw [hrev]
    -- Helper: `finSum (N + 1)` of a function vanishing on odd indices equals `finSum (N/2 + 1)` over `2j`!
    have hsum_even : ∀ (N : Nat) (f : Nat → QMod),
        (∀ i, i % 2 ≠ 0 → f i = QMod.zero) →
        CommQAlg.finSum (N + 1) f = CommQAlg.finSum (N / 2 + 1) (fun j => f (2 * j)) := by
      intro N f hodd
      induction N with
      | zero => rfl
      | succ k ih =>
        by_cases hev : (k + 1) % 2 = 0
        · have hdiv : (k + 1) / 2 = k / 2 + 1 := nat_succ_div_two_of_even hev
          have h2 : 2 * (k / 2 + 1) = k + 1 := by rw [← hdiv]; exact (nat_eq_two_mul_div_of_even hev).symm
          change QMod.add (CommQAlg.finSum (k + 1) f) (f (k + 1)) = _
          rw [ih, hdiv]
          change QMod.add (CommQAlg.finSum (k / 2 + 1) (fun j => f (2 * j))) (f (k + 1)) =
            QMod.add (CommQAlg.finSum (k / 2 + 1) (fun j => f (2 * j))) (f (2 * (k / 2 + 1)))
          rw [h2]
        · have hdiv : (k + 1) / 2 = k / 2 := nat_succ_div_two_of_odd hev
          change QMod.add (CommQAlg.finSum (k + 1) f) (f (k + 1)) = _
          rw [ih, hodd (k + 1) hev, QMod.add_zero, hdiv]
    rw [hsum_even m _ (fun i hi => by
      unfold embedEven; simp only [hi, ↓reduceIte]; exact QMod.zero_mul _)]
    apply CommQAlg.finSum_congr
    intro j _
    unfold embedEven
    have h1 : (2 * j) % 2 = 0 := nat_two_mul_mod j
    have h2 : (2 * j) / 2 = j := nat_two_mul_div j
    simp only [h1, h2, ↓reduceIte]
    rw [← psiCoeff_eq_exp_weierstrassLog (m + 1) j, expFPS_smulQ_X_coeff (betaK r (m + 1)) (m - 2 * j)]
    change QMod.mul (psiCoeff (m + 1) j) (QMod.smulQ _ QMod.one) = _
    rw [QMod.smulQ_mul_right, QMod.mul_one]
  rw [hconv, ← QMod.finSum_smulQ]
  apply CommQAlg.finSum_congr
  intro j _
  rw [← QMod.mul_smulQ]
  apply congrArg (fun q => QMod.smulQ q (psiCoeff (m + 1) j))
  -- `(β^d / ((m+1) * d!)) = (1/(m+1)) * (β^d / d!)`
  have hinv_mul : RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))) =
      RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j))) := by
    have h1 : 0 < m + 1 := Nat.succ_pos m
    have h2 : 0 < fact (m - 2 * j) := fact_pos _
    have h12 : 0 < (m + 1) * fact (m - 2 * j) := Nat.mul_pos h1 h2
    have hmul : RatQ.ofNat ((m + 1) * fact (m - 2 * j)) *
        RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))) =
        RatQ.ofNat ((m + 1) * fact (m - 2 * j)) *
          (RatQ.inv (RatQ.ofNat (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m - 2 * j)))) := by
      rw [RatQ.ofNat_mul_inv _ h12, RatQ.ofNat_mul (m + 1),
          RatQ.mul_assoc (RatQ.ofNat (m + 1)),
          RatQ.mul_left_comm (RatQ.ofNat (fact (m - 2 * j))),
          ← RatQ.mul_assoc (RatQ.ofNat (m + 1)), RatQ.ofNat_mul_inv _ h1,
          RatQ.one_mul, RatQ.ofNat_mul_inv _ h2]
    have hboth := congrArg (fun x : RatQ => RatQ.inv (RatQ.ofNat ((m + 1) * fact (m - 2 * j))) * x) hmul
    rw [← RatQ.mul_assoc, RatQ.ofNat_inv_mul _ h12, RatQ.one_mul,
        ← RatQ.mul_assoc, RatQ.ofNat_inv_mul _ h12, RatQ.one_mul] at hboth
    exact hboth
  rw [hinv_mul, RatQ.mul_left_comm]

/-! ### 2. Exact Bernoulli–Eisenstein Verification for Weights `2..20` (`m = 1..10`) -/

/-- Exact even-index Bernoulli numbers `B_{2m}` for `m = 1..10`. -/
def bernoulliEven : Nat → RatQ
  | 1 => qLit 1 6
  | 2 => qLit (-1) 30
  | 3 => qLit 1 42
  | 4 => qLit (-1) 30
  | 5 => qLit 5 66
  | 6 => qLit (-691) 2730
  | 7 => qLit 7 6
  | 8 => qLit (-3617) 510
  | 9 => qLit 43867 798
  | 10 => qLit (-174611) 330
  | _ => 0

/-- Normalized weight-8 Eisenstein series `E₈ = E₄²`. -/
def E8 : QMod := QMod.mono (0, 2, 0) 1
/-- Normalized weight-10 Eisenstein series `E₁₀ = E₄ E₆`. -/
def E10 : QMod := QMod.mono (0, 1, 1) 1
/-- Normalized weight-14 Eisenstein series `E₁₄ = E₄² E₆` (`dim M₁₄ = 1`, `dim S₁₄ = 0`). -/
def E14 : QMod := QMod.mono (0, 2, 1) 1
/-- Normalized weight-16 Eisenstein series `E₁₆ = (1617/3617) E₄⁴ + (2000/3617) E₄ E₆²`. -/
def E16 : QMod :=
  QMod.add (QMod.smulQ (qLit 1617 3617) (QMod.mono (0, 4, 0) 1))
    (QMod.smulQ (qLit 2000 3617) (QMod.mono (0, 1, 2) 1))
/-- Normalized weight-18 Eisenstein series `E₁₈ = (38367/43867) E₄³ E₆ + (5500/43867) E₆³`. -/
def E18 : QMod :=
  QMod.add (QMod.smulQ (qLit 38367 43867) (QMod.mono (0, 3, 1) 1))
    (QMod.smulQ (qLit 5500 43867) (QMod.mono (0, 0, 3) 1))
/-- Normalized weight-20 Eisenstein series `E₂₀ = (53361/174611) E₄⁵ + (121250/174611) E₄² E₆²`. -/
def E20 : QMod :=
  QMod.add (QMod.smulQ (qLit 53361 174611) (QMod.mono (0, 5, 0) 1))
    (QMod.smulQ (qLit 121250 174611) (QMod.mono (0, 2, 2) 1))

/-- Canonical normalized Eisenstein series `E_{2m}` for `m = 1..10`. -/
def eisensteinEven : Nat → QMod
  | 1 => QMod.E2
  | 2 => QMod.E4
  | 3 => QMod.E6
  | 4 => E8
  | 5 => E10
  | 6 => E12
  | 7 => E14
  | 8 => E16
  | 9 => E18
  | 10 => E20
  | _ => QMod.zero

/-- Canonical weight-16 cusp form `E₄ Δ` (`dim S₁₆ = 1`). -/
def E4Delta : QMod := QMod.mul QMod.E4 Delta
/-- Canonical weight-18 cusp form `E₆ Δ` (`dim S₁₈ = 1`). -/
def E6Delta : QMod := QMod.mul QMod.E6 Delta
/-- Canonical weight-20 cusp form `E₄² Δ` (`dim S₂₀ = 1`). -/
def E4SqDelta : QMod := QMod.mul E8 Delta

theorem evalConst_E14 : QMod.evalConst E14 = 1 := by decide
theorem evalConst_E16 : QMod.evalConst E16 = 1 := by decide
theorem evalConst_E18 : QMod.evalConst E18 = 1 := by decide
theorem evalConst_E20 : QMod.evalConst E20 = 1 := by decide
theorem evalConst_E4Delta : QMod.evalConst E4Delta = 0 := by decide
theorem evalConst_E6Delta : QMod.evalConst E6Delta = 0 := by decide
theorem evalConst_E4SqDelta : QMod.evalConst E4SqDelta = 0 := by decide

theorem isHomog_E14 : QMod.isHomog 14 E14 := QMod.isHomog_mono (0, 2, 1) 1
theorem isHomog_E16 : QMod.isHomog 16 E16 :=
  QMod.isHomog_add (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 4, 0) 1))
    (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 1, 2) 1))
theorem isHomog_E18 : QMod.isHomog 18 E18 :=
  QMod.isHomog_add (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 3, 1) 1))
    (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 0, 3) 1))
theorem isHomog_E20 : QMod.isHomog 20 E20 :=
  QMod.isHomog_add (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 5, 0) 1))
    (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 2, 2) 1))
theorem isHomog_E4Delta : QMod.isHomog 16 E4Delta := QMod.isHomog_mul QMod.isHomog_E4 isHomog_Delta
theorem isHomog_E6Delta : QMod.isHomog 18 E6Delta := QMod.isHomog_mul QMod.isHomog_E6 isHomog_Delta
theorem isHomog_E4SqDelta : QMod.isHomog 20 E4SqDelta :=
  QMod.isHomog_mul (QMod.isHomog_mono (0, 2, 0) 1) isHomog_Delta

-- Step-by-step exact literals for `weierstrassD 2..10` (fast default-`maxRecDepth` evaluation):
private def d2_lit : QMod := ⟨[((0, 1, 0), qLit 1 240)], by decide⟩
private def d3_lit : QMod := ⟨[((0, 0, 1), qLit (-1) 6048)], by decide⟩
private def d4_lit : QMod := ⟨[((0, 2, 0), qLit 1 172800)], by decide⟩
private def d5_lit : QMod := ⟨[((0, 1, 1), qLit (-1) 5322240)], by decide⟩
private def d6_lit : QMod := ⟨[((0, 0, 2), qLit 1 475517952), ((0, 3, 0), qLit 1 269568000)], by decide⟩
private def d7_lit : QMod := ⟨[((0, 2, 1), qLit (-1) 5748019200)], by decide⟩
private def d8_lit : QMod := ⟨[((0, 1, 2), qLit 1 355687428096), ((0, 4, 0), qLit 1 439934976000)], by decide⟩
private def d9_lit : QMod := ⟨[((0, 0, 3), qLit (-1) 54642718900224), ((0, 3, 1), qLit (-29) 227161718784000)], by decide⟩
private def d10_lit : QMod := ⟨[((0, 2, 2), qLit 97 33804533166243840), ((0, 5, 0), qLit 1 791882956800000)], by decide⟩

private theorem weierstrassD_2_lit : weierstrassD 2 = d2_lit := by rw [weierstrassD_2]; decide
private theorem weierstrassD_3_lit : weierstrassD 3 = d3_lit := by rw [weierstrassD_3]; decide
private theorem weierstrassD_4_lit : weierstrassD 4 = d4_lit := by
  rw [weierstrassD_rec 4 (by decide)]
  change QMod.smulQ _ (QMod.add QMod.zero (QMod.mul (weierstrassD 2) (weierstrassD 2))) = d4_lit
  rw [weierstrassD_2_lit]; decide
private theorem weierstrassD_5_lit : weierstrassD 5 = d5_lit := by
  rw [weierstrassD_rec 5 (by decide)]
  change QMod.smulQ _ (QMod.add (QMod.add QMod.zero (QMod.mul (weierstrassD 2) (weierstrassD 3)))
    (QMod.mul (weierstrassD 3) (weierstrassD 2))) = d5_lit
  rw [weierstrassD_2_lit, weierstrassD_3_lit]; decide
private theorem weierstrassD_6_lit : weierstrassD 6 = d6_lit := by
  rw [weierstrassD_rec 6 (by decide)]
  change QMod.smulQ _ (QMod.add (QMod.add (QMod.add QMod.zero (QMod.mul (weierstrassD 2) (weierstrassD 4)))
    (QMod.mul (weierstrassD 3) (weierstrassD 3))) (QMod.mul (weierstrassD 4) (weierstrassD 2))) = d6_lit
  rw [weierstrassD_2_lit, weierstrassD_3_lit, weierstrassD_4_lit]; decide
private theorem weierstrassD_7_lit : weierstrassD 7 = d7_lit := by
  rw [weierstrassD_rec 7 (by decide)]
  change QMod.smulQ _ (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero
    (QMod.mul (weierstrassD 2) (weierstrassD 5)))
    (QMod.mul (weierstrassD 3) (weierstrassD 4)))
    (QMod.mul (weierstrassD 4) (weierstrassD 3)))
    (QMod.mul (weierstrassD 5) (weierstrassD 2))) = d7_lit
  rw [weierstrassD_2_lit, weierstrassD_3_lit, weierstrassD_4_lit, weierstrassD_5_lit]; decide
private theorem weierstrassD_8_lit : weierstrassD 8 = d8_lit := by
  rw [weierstrassD_rec 8 (by decide)]
  change QMod.smulQ _ (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero
    (QMod.mul (weierstrassD 2) (weierstrassD 6)))
    (QMod.mul (weierstrassD 3) (weierstrassD 5)))
    (QMod.mul (weierstrassD 4) (weierstrassD 4)))
    (QMod.mul (weierstrassD 5) (weierstrassD 3)))
    (QMod.mul (weierstrassD 6) (weierstrassD 2))) = d8_lit
  rw [weierstrassD_2_lit, weierstrassD_3_lit, weierstrassD_4_lit, weierstrassD_5_lit, weierstrassD_6_lit]; decide
private theorem weierstrassD_9_lit : weierstrassD 9 = d9_lit := by
  rw [weierstrassD_rec 9 (by decide)]
  change QMod.smulQ _ (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero
    (QMod.mul (weierstrassD 2) (weierstrassD 7)))
    (QMod.mul (weierstrassD 3) (weierstrassD 6)))
    (QMod.mul (weierstrassD 4) (weierstrassD 5)))
    (QMod.mul (weierstrassD 5) (weierstrassD 4)))
    (QMod.mul (weierstrassD 6) (weierstrassD 3)))
    (QMod.mul (weierstrassD 7) (weierstrassD 2))) = d9_lit
  rw [weierstrassD_2_lit, weierstrassD_3_lit, weierstrassD_4_lit, weierstrassD_5_lit,
      weierstrassD_6_lit, weierstrassD_7_lit]; decide
private theorem weierstrassD_10_lit : weierstrassD 10 = d10_lit := by
  rw [weierstrassD_rec 10 (by decide)]
  change QMod.smulQ _ (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add QMod.zero
    (QMod.mul (weierstrassD 2) (weierstrassD 8)))
    (QMod.mul (weierstrassD 3) (weierstrassD 7)))
    (QMod.mul (weierstrassD 4) (weierstrassD 6)))
    (QMod.mul (weierstrassD 5) (weierstrassD 5)))
    (QMod.mul (weierstrassD 6) (weierstrassD 4)))
    (QMod.mul (weierstrassD 7) (weierstrassD 3)))
    (QMod.mul (weierstrassD 8) (weierstrassD 2))) = d10_lit
  rw [weierstrassD_2_lit, weierstrassD_3_lit, weierstrassD_4_lit, weierstrassD_5_lit,
      weierstrassD_6_lit, weierstrassD_7_lit, weierstrassD_8_lit]; decide

/-- Fast exact binomial coefficient `C(n, k) = n! / (k! (n-k)!)` on `Nat` (`O(n)`). -/
def binomNat (n k : Nat) : Nat :=
  if k ≤ n then fact n / (fact k * fact (n - k)) else 0

/-- Full Bernoulli sequence `B_n` for `n = 0..20` (`B_0 = 1`, `B_1 = -1/2`, odd `B_{2m+1} = 0`). -/
def bernoulliFull (n : Nat) : RatQ :=
  if n = 0 then 1
  else if n = 1 then qLit (-1) 2
  else if n % 2 = 0 then bernoulliEven (n / 2)
  else 0

/-- Exact defining Bernoulli identity `∑_{k=0}^{n-1} C(n, k) B_k = 0` verified for all `n = 2..21`,
    uniquely certifying `bernoulliEven 1..10` (`B_2..B_{20}`). -/
theorem bernoulliFull_recurrence_2_to_21 :
    ∀ n : Nat, 2 ≤ n → n ≤ 21 →
      CommQAlg.finSum n (fun k => RatQ.ofNat (binomNat n k) * bernoulliFull k) = 0 := by
  intro n hlo hhi
  match n with
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => decide
  | 0 => exact False.elim (Nat.not_le_of_gt (by decide : 0 < 2) hlo)
  | 1 => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) hlo)
  | k + 22 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 21 < 22) (Nat.le_add_left 22 k)) hhi)

private theorem weierstrassLog_eq_be_1 :
    weierstrassLog 1 = QMod.smulQ (bernoulliEven 1 * RatQ.inv (RatQ.ofNat (2 * 1 * fact (2 * 1)))) (eisensteinEven 1) := by decide
private theorem weierstrassLog_eq_be_2 :
    weierstrassLog 2 = QMod.smulQ (bernoulliEven 2 * RatQ.inv (RatQ.ofNat (2 * 2 * fact (2 * 2)))) (eisensteinEven 2) := by
  change QMod.smulQ _ (weierstrassD 2) = _; rw [weierstrassD_2_lit]; decide
private theorem weierstrassLog_eq_be_3 :
    weierstrassLog 3 = QMod.smulQ (bernoulliEven 3 * RatQ.inv (RatQ.ofNat (2 * 3 * fact (2 * 3)))) (eisensteinEven 3) := by
  change QMod.smulQ _ (weierstrassD 3) = _; rw [weierstrassD_3_lit]; decide
private theorem weierstrassLog_eq_be_4 :
    weierstrassLog 4 = QMod.smulQ (bernoulliEven 4 * RatQ.inv (RatQ.ofNat (2 * 4 * fact (2 * 4)))) (eisensteinEven 4) := by
  change QMod.smulQ _ (weierstrassD 4) = _; rw [weierstrassD_4_lit]; decide
private theorem weierstrassLog_eq_be_5 :
    weierstrassLog 5 = QMod.smulQ (bernoulliEven 5 * RatQ.inv (RatQ.ofNat (2 * 5 * fact (2 * 5)))) (eisensteinEven 5) := by
  change QMod.smulQ _ (weierstrassD 5) = _; rw [weierstrassD_5_lit]; decide
private theorem ratQ_mul_right_comm (a b c : RatQ) : a * b * c = a * c * b := by
  rw [RatQ.mul_assoc, RatQ.mul_comm b c, ← RatQ.mul_assoc]

private theorem weierstrassLog_eq_be_6 :
    weierstrassLog 6 = QMod.smulQ (bernoulliEven 6 * RatQ.inv (RatQ.ofNat (2 * 6 * fact (2 * 6)))) (eisensteinEven 6) := by
  change QMod.smulQ _ (weierstrassD 6) = QMod.smulQ _ E12
  rw [weierstrassD_6_lit]; unfold E12
  rw [QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ,
      ratQ_mul_right_comm (bernoulliEven 6) _ (RatQ.ofFrac 441 691),
      ratQ_mul_right_comm (bernoulliEven 6) _ (RatQ.ofFrac 250 691)]
  have hc1 : bernoulliEven 6 * RatQ.ofFrac 441 691 = qLit (-21) 130 := by decide
  have hc2 : bernoulliEven 6 * RatQ.ofFrac 250 691 = qLit (-25) 273 := by decide
  rw [hc1, hc2]; decide
private theorem weierstrassLog_eq_be_7 :
    weierstrassLog 7 = QMod.smulQ (bernoulliEven 7 * RatQ.inv (RatQ.ofNat (2 * 7 * fact (2 * 7)))) (eisensteinEven 7) := by
  change QMod.smulQ _ (weierstrassD 7) = _; rw [weierstrassD_7_lit]; decide
private theorem weierstrassLog_eq_be_8 :
    weierstrassLog 8 = QMod.smulQ (bernoulliEven 8 * RatQ.inv (RatQ.ofNat (2 * 8 * fact (2 * 8)))) (eisensteinEven 8) := by
  change QMod.smulQ _ (weierstrassD 8) = QMod.smulQ _ E16
  rw [weierstrassD_8_lit]; unfold E16
  rw [QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ,
      ratQ_mul_right_comm (bernoulliEven 8) _ (qLit 1617 3617),
      ratQ_mul_right_comm (bernoulliEven 8) _ (qLit 2000 3617)]
  have hc1 : bernoulliEven 8 * qLit 1617 3617 = qLit (-539) 170 := by decide
  have hc2 : bernoulliEven 8 * qLit 2000 3617 = qLit (-200) 51 := by decide
  rw [hc1, hc2]; decide
private theorem weierstrassLog_eq_be_9 :
    weierstrassLog 9 = QMod.smulQ (bernoulliEven 9 * RatQ.inv (RatQ.ofNat (2 * 9 * fact (2 * 9)))) (eisensteinEven 9) := by
  change QMod.smulQ _ (weierstrassD 9) = QMod.smulQ _ E18
  rw [weierstrassD_9_lit]; unfold E18
  rw [QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ,
      ratQ_mul_right_comm (bernoulliEven 9) _ (qLit 38367 43867),
      ratQ_mul_right_comm (bernoulliEven 9) _ (qLit 5500 43867)]
  have hc1 : bernoulliEven 9 * qLit 38367 43867 = qLit 1827 38 := by decide
  have hc2 : bernoulliEven 9 * qLit 5500 43867 = qLit 2750 399 := by decide
  rw [hc1, hc2]; decide
private theorem weierstrassLog_eq_be_10 :
    weierstrassLog 10 = QMod.smulQ (bernoulliEven 10 * RatQ.inv (RatQ.ofNat (2 * 10 * fact (2 * 10)))) (eisensteinEven 10) := by
  change QMod.smulQ _ (weierstrassD 10) = QMod.smulQ _ E20
  rw [weierstrassD_10_lit]; unfold E20
  rw [QMod.smulQ_add, ← QMod.mul_smulQ, ← QMod.mul_smulQ,
      ratQ_mul_right_comm (bernoulliEven 10) _ (qLit 53361 174611),
      ratQ_mul_right_comm (bernoulliEven 10) _ (qLit 121250 174611)]
  have hc1 : bernoulliEven 10 * qLit 53361 174611 = qLit (-1617) 10 := by decide
  have hc2 : bernoulliEven 10 * qLit 121250 174611 = qLit (-12125) 33 := by decide
  rw [hc1, hc2]; decide

/-- **Exact Bernoulli–Eisenstein Coefficient Identification (Weights `2..20`, `m = 1..10`):**
    `weierstrassLog m = (B_{2m} / (2m (2m)!)) · E_{2m}` for every `1 ≤ m ≤ 10`. -/
theorem weierstrassLog_eq_bernoulli_eisenstein_1_to_10 :
    ∀ m : Nat, 1 ≤ m → m ≤ 10 →
      weierstrassLog m =
        QMod.smulQ (bernoulliEven m * RatQ.inv (RatQ.ofNat (2 * m * fact (2 * m)))) (eisensteinEven m) := by
  intro m hlo hhi
  match m with
  | 1 => exact weierstrassLog_eq_be_1
  | 2 => exact weierstrassLog_eq_be_2
  | 3 => exact weierstrassLog_eq_be_3
  | 4 => exact weierstrassLog_eq_be_4
  | 5 => exact weierstrassLog_eq_be_5
  | 6 => exact weierstrassLog_eq_be_6
  | 7 => exact weierstrassLog_eq_be_7
  | 8 => exact weierstrassLog_eq_be_8
  | 9 => exact weierstrassLog_eq_be_9
  | 10 => exact weierstrassLog_eq_be_10
  | 0 => exact False.elim (Nat.not_le_of_gt (by decide : 0 < 1) hlo)
  | k + 11 => exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 10 < 11) (Nat.le_add_left 11 k)) hhi)

/-! ### 3. All-`n` Exact Constant-Term Closed Form via Lagrange–Bürmann Inversion -/

/-- Pascal-recurrence binomial coefficient on `Nat`, proved equal to `binomNat`. -/
private def binomPascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomPascal n k + binomPascal n (k + 1)

private theorem binomPascal_zero_right (n : Nat) : binomPascal n 0 = 1 := by
  cases n <;> rfl

private theorem binomPascal_eq_zero_of_lt {n k : Nat} (h : n < k) : binomPascal n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero (n + 1) h)
    | succ k =>
      unfold binomPascal
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
      rw [ih h1, ih h2]

private theorem binomPascal_self (n : Nat) : binomPascal n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold binomPascal
    rw [ih, binomPascal_eq_zero_of_lt (Nat.lt_succ_self n)]

private theorem binomPascal_mul_fact (n k : Nat) (hk : k ≤ n) :
    binomPascal n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero =>
      rw [binomPascal_zero_right, Nat.sub_zero]
      change 1 * (1 * fact (n + 1)) = fact (n + 1)
      rw [Nat.one_mul, Nat.one_mul]
    | succ k =>
      cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hk) with
      | inr hkeq =>
        subst hkeq
        rw [binomPascal_self, Nat.sub_self, Nat.one_mul]
        change fact (k + 1) * 1 = fact (k + 1)
        exact Nat.mul_one _
      | inl hklt =>
        unfold binomPascal
        have hkle : k ≤ n := Nat.le_of_lt hklt
        have hk1le : k + 1 ≤ n := hklt
        have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        have hsub_pos : n - k = (n - (k + 1)) + 1 := by
          have h1 : k + 1 + (n - (k + 1)) = n := Nat.add_sub_of_le hk1le
          have h2 : k + ((n - (k + 1)) + 1) = n := by
            calc k + ((n - (k + 1)) + 1) = k + (1 + (n - (k + 1))) := by rw [Nat.add_comm (n - (k + 1)) 1]
              _ = (k + 1) + (n - (k + 1)) := (Nat.add_assoc k 1 _).symm
              _ = n := h1
          conv => lhs; rw [← h2]
          rw [Nat.add_sub_cancel_left]
        rw [hsub, Nat.add_mul]
        have hT1 : binomPascal n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          change binomPascal n k * (((k + 1) * fact k) * fact (n - k)) = (k + 1) * fact n
          have hrw : binomPascal n k * (((k + 1) * fact k) * fact (n - k)) =
              (k + 1) * (binomPascal n k * (fact k * fact (n - k))) := by
            rw [Nat.mul_assoc (k + 1), Nat.mul_left_comm]
          rw [hrw, ih k hkle]
        have hT2 : binomPascal n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have hfact_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv => lhs; rw [hsub_pos]
            change ((n - (k + 1)) + 1) * fact (n - (k + 1)) = (n - k) * fact (n - (k + 1))
            rw [← hsub_pos]
          rw [hfact_sub]
          have hrw : binomPascal n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) =
              (n - k) * (binomPascal n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
            rw [Nat.mul_left_comm (fact (k + 1)) (n - k), Nat.mul_left_comm]
          rw [hrw, ih (k + 1) hk1le]
        rw [hT1, hT2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by
          calc (k + 1) + (n - k) = (k + (n - k)) + 1 := by ac_rfl
            _ = n + 1 := by rw [Nat.add_sub_of_le hkle]
        rw [hsum]; rfl

theorem binomNat_eq_binomPascal (n k : Nat) : binomNat n k = binomPascal n k := by
  unfold binomNat
  by_cases hk : k ≤ n
  · simp only [hk, ↓reduceIte]
    rw [← binomPascal_mul_fact n k hk]
    exact Nat.mul_div_cancel _ (Nat.mul_pos (fact_pos k) (fact_pos (n - k)))
  · simp only [hk, ↓reduceIte]
    exact (binomPascal_eq_zero_of_lt (Nat.lt_of_not_le hk)).symm

theorem binomNat_mul_fact (n k : Nat) (hk : k ≤ n) :
    binomNat n k * (fact k * fact (n - k)) = fact n := by
  rw [binomNat_eq_binomPascal]
  exact binomPascal_mul_fact n k hk

theorem binomNat_central_step (n : Nat) :
    binomNat (2 * (n + 1)) (n + 1) * (n + 1) = 2 * (2 * n + 1) * binomNat (2 * n) n := by
  have hle1 : n + 1 ≤ 2 * (n + 1) := by rw [Nat.two_mul]; exact Nat.le_add_right (n + 1) (n + 1)
  have hle2 : n ≤ 2 * n := by rw [Nat.two_mul]; exact Nat.le_add_right n n
  have h1 := binomNat_mul_fact (2 * (n + 1)) (n + 1) hle1
  have h2 := binomNat_mul_fact (2 * n) n hle2
  have hsub1 : 2 * (n + 1) - (n + 1) = n + 1 := by rw [Nat.two_mul, Nat.add_sub_cancel]
  have hsub2 : 2 * n - n = n := by rw [Nat.two_mul, Nat.add_sub_cancel]
  rw [hsub1] at h1
  rw [hsub2] at h2
  have h2n2 : 2 * (n + 1) = (2 * n + 1) + 1 := Nat.mul_succ 2 n
  have hfact_step : fact (2 * (n + 1)) = 2 * (n + 1) * (2 * n + 1) * fact (2 * n) := by
    rw [h2n2]
    change ((2 * n + 1) + 1) * ((2 * n + 1) * fact (2 * n)) = _
    have heq : (2 * n + 1) + 1 = 2 * (n + 1) := h2n2.symm
    rw [heq, ← Nat.mul_assoc]
  rw [hfact_step, ← h2] at h1
  have hL : binomNat (2 * (n + 1)) (n + 1) * (fact (n + 1) * fact (n + 1)) =
      (binomNat (2 * (n + 1)) (n + 1) * (n + 1)) * ((n + 1) * (fact n * fact n)) := by
    change binomNat (2 * (n + 1)) (n + 1) * (((n + 1) * fact n) * ((n + 1) * fact n)) = _
    calc
      binomNat (2 * (n + 1)) (n + 1) * (((n + 1) * fact n) * ((n + 1) * fact n))
          = binomNat (2 * (n + 1)) (n + 1) * ((n + 1) * ((n + 1) * (fact n * fact n))) := by
            congr 1
            rw [Nat.mul_assoc (n + 1) (fact n), Nat.mul_left_comm (fact n) (n + 1)]
      _ = (binomNat (2 * (n + 1)) (n + 1) * (n + 1)) * ((n + 1) * (fact n * fact n)) := by
            rw [Nat.mul_assoc]
  have hR : 2 * (n + 1) * (2 * n + 1) * (binomNat (2 * n) n * (fact n * fact n)) =
      (2 * (2 * n + 1) * binomNat (2 * n) n) * ((n + 1) * (fact n * fact n)) := by
    calc
      2 * (n + 1) * (2 * n + 1) * (binomNat (2 * n) n * (fact n * fact n))
          = (2 * (2 * n + 1) * (n + 1)) * (binomNat (2 * n) n * (fact n * fact n)) := by
            rw [Nat.mul_right_comm 2 (n + 1) (2 * n + 1)]
      _ = (2 * (2 * n + 1)) * ((n + 1) * (binomNat (2 * n) n * (fact n * fact n))) := by
            rw [Nat.mul_assoc]
      _ = (2 * (2 * n + 1)) * (binomNat (2 * n) n * ((n + 1) * (fact n * fact n))) := by
            rw [Nat.mul_left_comm (n + 1) (binomNat (2 * n) n)]
      _ = (2 * (2 * n + 1) * binomNat (2 * n) n) * ((n + 1) * (fact n * fact n)) := by
            rw [← Nat.mul_assoc]
  rw [hL, hR] at h1
  have hpos : 0 < (n + 1) * (fact n * fact n) :=
    Nat.mul_pos (Nat.succ_pos n) (Nat.mul_pos (fact_pos n) (fact_pos n))
  exact Nat.eq_of_mul_eq_mul_right hpos h1

/-- Alternating sign `(-1)^n ∈ RatQ`. -/
def altSign (n : Nat) : RatQ := if n % 2 = 0 then 1 else -1

theorem altSign_zero : altSign 0 = 1 := by decide

theorem altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := by
  unfold altSign
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by
      rw [nat_eq_two_mul_div_of_even h]; exact nat_two_mul_add_one_mod_ne (n / 2)
    simp only [h, h1, ↓reduceIte]
  · have h1 : (n + 1) % 2 = 0 := by
      have hn := nat_eq_two_mul_div_add_one_of_odd h
      have hn1 : n + 1 = 2 * (n / 2 + 1) := by
        calc n + 1 = (2 * (n / 2) + 1) + 1 := by rw [← hn]
          _ = 2 * (n / 2) + 2 := Nat.add_assoc _ 1 1
          _ = 2 * (n / 2 + 1) := (Nat.mul_succ 2 (n / 2)).symm
      rw [hn1]; exact nat_two_mul_mod _
    simp only [h, h1, ↓reduceIte]
    decide

private theorem ratQ_inv_mul_of_ne_zero {a b : RatQ} (ha : a ≠ 0) (hb : b ≠ 0) :
    RatQ.inv (a * b) = RatQ.inv a * RatQ.inv b := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 := congrArg (RatQ.inv a * ·) h
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel a ha, RatQ.one_mul, RatQ.mul_zero] at h1
    exact hb h1
  have hmul : (a * b) * (RatQ.inv a * RatQ.inv b) = 1 := by
    calc
      (a * b) * (RatQ.inv a * RatQ.inv b)
          = (a * RatQ.inv a) * (b * RatQ.inv b) := by
            rw [RatQ.mul_assoc a b, RatQ.mul_left_comm b (RatQ.inv a), ← RatQ.mul_assoc]
      _ = 1 * 1 := by rw [RatQ.mul_inv_cancel a ha, RatQ.mul_inv_cancel b hb]
      _ = 1 := RatQ.one_mul 1
  calc
    RatQ.inv (a * b) = RatQ.inv (a * b) * 1 := (RatQ.mul_one _).symm
    _ = RatQ.inv (a * b) * ((a * b) * (RatQ.inv a * RatQ.inv b)) := by rw [hmul]
    _ = (RatQ.inv (a * b) * (a * b)) * (RatQ.inv a * RatQ.inv b) := (RatQ.mul_assoc _ _ _).symm
    _ = 1 * (RatQ.inv a * RatQ.inv b) := by rw [RatQ.inv_mul_cancel _ hab]
    _ = RatQ.inv a * RatQ.inv b := RatQ.one_mul _

private theorem ratQ_mul_left_cancel {a b c : RatQ} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (RatQ.inv a * ·) h
  rw [← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.inv_mul_cancel a ha, RatQ.one_mul, RatQ.one_mul] at h1
  exact h1

private theorem pow_pos_of_pos (a n : Nat) (ha : 0 < a) : 0 < a ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

private theorem pow_four_mul_four (n : Nat) : 4 ^ n * 4 ^ n = 16 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ 4 n, Nat.pow_succ 16 n]
    calc
      4 ^ n * 4 * (4 ^ n * 4) = (4 ^ n * 4 ^ n) * (4 * 4) := by
        rw [Nat.mul_assoc (4 ^ n) 4, Nat.mul_left_comm 4 (4 ^ n) 4, ← Nat.mul_assoc]
      _ = 16 ^ n * 16 := by rw [ih]

/-- Exact central-binomial formula for `binomQ (-1/2) n`:
    `C(-1/2, n) = (-1)^n · C(2n, n) / 4^n`. -/
theorem binomQ_neg_half (n : Nat) :
    binomQ (-RatQ.ofFrac 1 2) n =
      altSign n * RatQ.ofNat (binomNat (2 * n) n) * RatQ.inv (RatQ.ofNat (4 ^ n)) := by
  induction n with
  | zero =>
    change (1 : RatQ) * RatQ.inv (RatQ.ofNat 1) =
      altSign 0 * RatQ.ofNat 1 * RatQ.inv (RatQ.ofNat 1)
    decide
  | succ n ih =>
    apply ratQ_mul_left_cancel (RatQ.ofNat_ne_zero (Nat.succ_pos n))
    rw [binomQ_succ_mul (-RatQ.ofFrac 1 2) n, ih]
    -- Show `-(1/2) - n = -(2n + 1) * inv 2`
    have hfactor : -RatQ.ofFrac 1 2 - RatQ.ofNat n =
        -(RatQ.ofNat (2 * n + 1) * RatQ.inv (RatQ.ofNat 2)) := by
      apply ratQ_mul_left_cancel (a := RatQ.ofNat 2) (by decide)
      have h2half : RatQ.ofNat 2 * (-RatQ.ofFrac 1 2) = -1 := by decide
      have h2inv2 : RatQ.ofNat 2 * RatQ.inv (RatQ.ofNat 2) = 1 :=
        RatQ.ofNat_mul_inv 2 (Nat.succ_pos 1)
      change RatQ.ofNat 2 * (-RatQ.ofFrac 1 2 + (-RatQ.ofNat n)) =
          RatQ.ofNat 2 * (-(RatQ.ofNat (2 * n + 1) * RatQ.inv (RatQ.ofNat 2)))
      rw [RatQ.left_distrib, h2half, RatQ.mul_neg, ← RatQ.ofNat_mul,
          RatQ.mul_neg, ← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat 2) (RatQ.ofNat (2 * n + 1)),
          RatQ.mul_assoc, h2inv2, RatQ.mul_one]
      have h2n1 : RatQ.ofNat (2 * n + 1) = RatQ.ofNat (2 * n) + 1 := RatQ.ofNat_add (2 * n) 1
      rw [h2n1]
      have hneg_add : -(RatQ.ofNat (2 * n) + 1) = (-1) + (-RatQ.ofNat (2 * n)) := by
        have hsum : (RatQ.ofNat (2 * n) + 1) + ((-1) + (-RatQ.ofNat (2 * n))) = 0 := by
          calc
            (RatQ.ofNat (2 * n) + 1) + ((-1) + (-RatQ.ofNat (2 * n)))
                = RatQ.ofNat (2 * n) + ((1 + (-1)) + (-RatQ.ofNat (2 * n))) := by
                  simp only [RatQ.add_assoc]
            _ = RatQ.ofNat (2 * n) + (-RatQ.ofNat (2 * n)) := by
                  rw [RatQ.add_neg_cancel, RatQ.zero_add]
            _ = 0 := RatQ.add_neg_cancel _
        calc
          -(RatQ.ofNat (2 * n) + 1) = -(RatQ.ofNat (2 * n) + 1) + 0 := (RatQ.add_zero _).symm
          _ = -(RatQ.ofNat (2 * n) + 1) + ((RatQ.ofNat (2 * n) + 1) + ((-1) + (-RatQ.ofNat (2 * n)))) := by
                rw [hsum]
          _ = (-(RatQ.ofNat (2 * n) + 1) + (RatQ.ofNat (2 * n) + 1)) + ((-1) + (-RatQ.ofNat (2 * n))) :=
                (RatQ.add_assoc _ _ _).symm
          _ = (-1) + (-RatQ.ofNat (2 * n)) := by rw [RatQ.neg_add_cancel, RatQ.zero_add]
      rw [hneg_add]
    rw [hfactor, altSign_succ]
    -- Rewrite RHS using `binomNat_central_step n` and `4^(n+1) = 4^n * 4`:
    have h4step : RatQ.inv (RatQ.ofNat (4 ^ (n + 1))) =
        RatQ.inv (RatQ.ofNat (4 ^ n)) * RatQ.inv (RatQ.ofNat 4) := by
      rw [Nat.pow_succ, RatQ.ofNat_mul]
      exact ratQ_inv_mul_of_ne_zero
        (RatQ.ofNat_ne_zero (pow_pos_of_pos 4 n (by decide))) (by decide)
    have h24 : RatQ.ofNat 2 * RatQ.inv (RatQ.ofNat 4) = RatQ.inv (RatQ.ofNat 2) := by decide
    have hcent : RatQ.ofNat (n + 1) * RatQ.ofNat (binomNat (2 * (n + 1)) (n + 1)) =
        RatQ.ofNat 2 * RatQ.ofNat (2 * n + 1) * RatQ.ofNat (binomNat (2 * n) n) := by
      rw [← RatQ.ofNat_mul, Nat.mul_comm (n + 1), binomNat_central_step n,
          RatQ.ofNat_mul, RatQ.ofNat_mul]
    rw [h4step]
    calc
      altSign n * RatQ.ofNat (binomNat (2 * n) n) * RatQ.inv (RatQ.ofNat (4 ^ n)) *
          (-(RatQ.ofNat (2 * n + 1) * RatQ.inv (RatQ.ofNat 2)))
          = -(altSign n * RatQ.ofNat (binomNat (2 * n) n) * RatQ.inv (RatQ.ofNat (4 ^ n)) *
              (RatQ.ofNat (2 * n + 1) * (RatQ.ofNat 2 * RatQ.inv (RatQ.ofNat 4)))) := by
            rw [h24, RatQ.mul_neg]
      _ = (-altSign n) * (RatQ.ofNat 2 * RatQ.ofNat (2 * n + 1) * RatQ.ofNat (binomNat (2 * n) n)) *
            (RatQ.inv (RatQ.ofNat (4 ^ n)) * RatQ.inv (RatQ.ofNat 4)) := by
            rw [RatQ.neg_mul, RatQ.neg_mul]
            congr 1
            simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
      _ = (-altSign n) * (RatQ.ofNat (n + 1) * RatQ.ofNat (binomNat (2 * (n + 1)) (n + 1))) *
            (RatQ.inv (RatQ.ofNat (4 ^ n)) * RatQ.inv (RatQ.ofNat 4)) := by
            rw [← hcent]
      _ = RatQ.ofNat (n + 1) *
            ((-altSign n) * RatQ.ofNat (binomNat (2 * (n + 1)) (n + 1)) *
              (RatQ.inv (RatQ.ofNat (4 ^ n)) * RatQ.inv (RatQ.ofNat 4))) := by
            simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]

/-- Coefficientwise constant-term projection `QMod[[w]] → ℚ[[w]]`. -/
def evalConstFPS (F : FPS QMod) : FPS RatQ := fun n => QMod.evalConst (F n)

private theorem evalConst_finSum (n : Nat) (f : Nat → QMod) :
    QMod.evalConst (CommQAlg.finSum n f) = CommQAlg.finSum n (fun i => QMod.evalConst (f i)) := by
  induction n with
  | zero => exact QMod.evalConst_zero
  | succ k ih =>
    rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ]
    change QMod.evalConst (QMod.add (CommQAlg.finSum k f) (f k)) =
      CommQAlg.finSum k (fun i => QMod.evalConst (f i)) + QMod.evalConst (f k)
    rw [QMod.evalConst_add, ih]

private theorem evalConstFPS_one : FPS.Eqv (evalConstFPS (FPS.one : FPS QMod)) (FPS.one : FPS RatQ) := fun n => by
  cases n with
  | zero => exact QMod.evalConst_one
  | succ _ => exact QMod.evalConst_zero

private theorem evalConstFPS_mul (F G : FPS QMod) :
    FPS.Eqv (evalConstFPS (FPS.mul F G)) (FPS.mul (evalConstFPS F) (evalConstFPS G)) := fun n => by
  unfold evalConstFPS
  change QMod.evalConst (CommQAlg.finSum (n + 1) (fun i => QMod.mul (F i) (G (n - i)))) =
      CommQAlg.finSum (n + 1) (fun i => QMod.evalConst (F i) * QMod.evalConst (G (n - i)))
  rw [evalConst_finSum]
  apply CommQAlg.finSum_congr
  intro i _
  exact QMod.evalConst_mul (F i) (G (n - i))

private theorem evalConstFPS_pow (F : FPS QMod) (k : Nat) :
    FPS.Eqv (evalConstFPS (FPS.pow F k)) (FPS.pow (evalConstFPS F) k) := by
  induction k with
  | zero => exact evalConstFPS_one
  | succ k ih =>
    exact (evalConstFPS_mul F (FPS.pow F k)).trans (FPS.mul_congr (FPS.Eqv.refl _) ih)

private theorem evalConstFPS_invUnit (F : FPS QMod) (hF0 : F 0 = QMod.one) :
    FPS.Eqv (evalConstFPS (FPS.invUnit F)) (FPS.invUnit (evalConstFPS F)) := by
  have he0 : evalConstFPS F 0 = 1 := by
    unfold evalConstFPS; rw [hF0]; exact QMod.evalConst_one
  apply FPS.eqv_of_unit_mul_eqv he0
  have hmid : FPS.Eqv (evalConstFPS (FPS.mul F (FPS.invUnit F))) (evalConstFPS FPS.one) :=
    fun n => congrArg QMod.evalConst (FPS.mul_invUnit F hF0 n)
  have hprod : FPS.Eqv (FPS.mul (evalConstFPS F) (evalConstFPS (FPS.invUnit F))) FPS.one :=
    (evalConstFPS_mul F (FPS.invUnit F)).symm.trans (hmid.trans evalConstFPS_one)
  exact hprod.trans (FPS.mul_invUnit (evalConstFPS F) he0).symm

/-- Constant-term series `hConst(w) = evalConst(H_qm(w)) = ∑_{m≥0} w^m / (4^m (2m+1)!)`. -/
def hConst : FPS RatQ := evalConstFPS hQM

theorem hConst_coeff (m : Nat) :
    hConst m = RatQ.inv (RatQ.ofNat (4 ^ m * fact (2 * m + 1))) := by
  unfold hConst evalConstFPS hQM
  rw [QMod.evalConst_smulQ, evalConst_cLadder m, RatQ.mul_one]

theorem hConst_zero_at : hConst 0 = 1 := by
  rw [hConst_coeff 0]; decide

theorem evalConst_psiCoeff_eq_hConst (k j : Nat) :
    QMod.evalConst (psiCoeff k j) = FPS.pow (FPS.invUnit hConst) k j := by
  change evalConstFPS (FPS.pow (FPS.invUnit hQM) k) j = _
  rw [evalConstFPS_pow (FPS.invUnit hQM) k j]
  exact FPS.pow_congr (evalConstFPS_invUnit hQM hQM_zero_at) k j

/-- Even-index embedding on `FPS RatQ`. -/
private def embedEvenQ (F : FPS RatQ) : FPS RatQ := fun n =>
  if n % 2 = 0 then F (n / 2) else 0

private theorem embedEvenQ_one : FPS.Eqv (embedEvenQ (FPS.one : FPS RatQ)) FPS.one := fun n => by
  cases n with
  | zero => rfl
  | succ k =>
    unfold embedEvenQ
    by_cases h : (k + 1) % 2 = 0
    · simp only [h, ↓reduceIte]
      have hpos : 0 < (k + 1) / 2 := by
        rw [nat_succ_div_two_of_even h]; exact Nat.succ_pos (k / 2)
      cases hq : (k + 1) / 2 with
      | zero => rw [hq] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
      | succ _ => rfl
    · simp only [h, ↓reduceIte]; rfl

private theorem embedEvenQ_mul (F G : FPS RatQ) :
    FPS.Eqv (embedEvenQ (FPS.mul F G)) (FPS.mul (embedEvenQ F) (embedEvenQ G)) := fun n => by
  unfold embedEvenQ
  by_cases hmod : n % 2 = 0
  · simp only [hmod, ↓reduceIte]
    have hsum_even : ∀ (m : Nat) (h : Nat → RatQ),
        (∀ j, j % 2 = 1 → h j = 0) →
        CommQAlg.finSum (2 * m + 1) h = CommQAlg.finSum (m + 1) (fun i => h (2 * i)) := by
      intro m h hodd
      induction m with
      | zero => rfl
      | succ t iht =>
        have h2t : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by
          rw [Nat.mul_succ 2 t]
        rw [h2t, CommQAlg.finSum_succ, CommQAlg.finSum_succ, iht]
        have ho : (2 * t + 1) % 2 = 1 := nat_two_mul_add_one_mod t
        have hz : h (2 * t + 1) = CommQAlg.zero := hodd (2 * t + 1) ho
        rw [hz, CommQAlg.add_zero]
        have heq2 : 2 * t + 1 + 1 = 2 * (t + 1) := (Nat.mul_succ 2 t).symm
        rw [heq2]; rfl
    have hn : n = 2 * (n / 2) := nat_eq_two_mul_div_of_even hmod
    let M := n / 2
    have hne : n = 2 * M := hn
    change CommQAlg.finSum (M + 1) (fun i => F i * G (M - i)) =
        CommQAlg.finSum (n + 1) (fun j =>
          (if j % 2 = 0 then F (j / 2) else 0) * (if (n - j) % 2 = 0 then G ((n - j) / 2) else 0))
    rw [hne, hsum_even M]
    · apply CommQAlg.finSum_congr
      intro i hi
      have h1 : (2 * i) % 2 = 0 := nat_two_mul_mod i
      have hsub : 2 * M - 2 * i = 2 * (M - i) := (Nat.mul_sub_left_distrib 2 M i).symm
      have h2 : (2 * M - 2 * i) % 2 = 0 := by rw [hsub]; exact nat_two_mul_mod (M - i)
      have hd1 : (2 * i) / 2 = i := nat_two_mul_div i
      have hd2 : (2 * M - 2 * i) / 2 = M - i := by rw [hsub]; exact nat_two_mul_div (M - i)
      simp only [h1, h2, ↓reduceIte, hd1, hd2]
    · intro j hj
      have hne0 : j % 2 ≠ 0 := by rw [hj]; decide
      simp only [hne0, ↓reduceIte, RatQ.zero_mul]
  · simp only [hmod, ↓reduceIte]
    change (0 : RatQ) = CommQAlg.finSum (n + 1) (fun j =>
        (if j % 2 = 0 then F (j / 2) else 0) * (if (n - j) % 2 = 0 then G ((n - j) / 2) else 0))
    symm
    rw [CommQAlg.finSum_congr (g := fun _ => (0 : RatQ)) (fun j hj => by
      by_cases hj0 : j % 2 = 0
      · have hsub_ne : (n - j) % 2 ≠ 0 := by
          intro hsub0
          have hle : j ≤ n := Nat.le_of_lt_succ hj
          have hn_eq : n = 2 * ((n - j) / 2 + j / 2) := by
            calc n = (n - j) + j := (Nat.sub_add_cancel hle).symm
              _ = 2 * ((n - j) / 2) + 2 * (j / 2) := by
                  rw [← nat_eq_two_mul_div_of_even hsub0, ← nat_eq_two_mul_div_of_even hj0]
              _ = 2 * ((n - j) / 2 + j / 2) := (Nat.mul_add 2 _ _).symm
          exact hmod (by rw [hn_eq]; exact nat_two_mul_mod _)
        simp only [hj0, hsub_ne, ↓reduceIte, RatQ.mul_zero]
      · simp only [hj0, ↓reduceIte, RatQ.zero_mul])]
    exact CommQAlg.finSum_zero_fn (n + 1)

private theorem embedEvenQ_pow (F : FPS RatQ) (k : Nat) :
    FPS.Eqv (embedEvenQ (FPS.pow F k)) (FPS.pow (embedEvenQ F) k) := by
  induction k with
  | zero => exact embedEvenQ_one
  | succ k ih => exact (embedEvenQ_mul F (FPS.pow F k)).trans (FPS.mul_congr (FPS.Eqv.refl _) ih)

private theorem invUnit_embedEvenQ (F : FPS RatQ) (hF0 : F 0 = 1) :
    FPS.Eqv (FPS.invUnit (embedEvenQ F)) (embedEvenQ (FPS.invUnit F)) := by
  have he0 : embedEvenQ F 0 = 1 := hF0
  apply FPS.eqv_of_unit_mul_eqv he0
  have hmid : FPS.Eqv (embedEvenQ (FPS.mul F (FPS.invUnit F))) (embedEvenQ FPS.one) := fun n => by
    unfold embedEvenQ
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]; exact FPS.mul_invUnit F hF0 (n / 2)
    · simp only [h, ↓reduceIte]
  have hprod : FPS.Eqv (FPS.mul (embedEvenQ F) (embedEvenQ (FPS.invUnit F))) FPS.one :=
    (embedEvenQ_mul F (FPS.invUnit F)).symm.trans (hmid.trans embedEvenQ_one)
  exact (FPS.mul_invUnit (embedEvenQ F) he0).trans hprod.symm

/-- `2 sinh(t/2) = exp(t/2) - exp(-t/2) ∈ ℚ[[t]]`. -/
private def expHalfP : FPS RatQ := FPS.expFPS (FPS.smulQ (RatQ.ofFrac 1 2) FPS.X)
private def expHalfM : FPS RatQ := FPS.expFPS (FPS.smulQ (-(RatQ.ofFrac 1 2)) FPS.X)
private def sinhHalf : FPS RatQ := FPS.sub expHalfP expHalfM

private theorem ratQ_half_pow_two_mul (m : Nat) :
    (RatQ.ofFrac 1 2) ^ (2 * m) = RatQ.inv (RatQ.ofNat (4 ^ m)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := Nat.mul_succ 2 m
    rw [h2m]
    change RatQ.ofFrac 1 2 * (RatQ.ofFrac 1 2 * (RatQ.ofFrac 1 2) ^ (2 * m)) = _
    rw [ih, ← RatQ.mul_assoc]
    have hq4 : RatQ.ofFrac 1 2 * RatQ.ofFrac 1 2 = RatQ.inv (RatQ.ofNat 4) := by decide
    rw [hq4, Nat.pow_succ, RatQ.ofNat_mul,
        ratQ_inv_mul_of_ne_zero (RatQ.ofNat_ne_zero (pow_pos_of_pos 4 m (by decide))) (by decide),
        RatQ.mul_comm]

private theorem ratQ_neg_pow_even (a : RatQ) (m : Nat) : (-a) ^ (2 * m) = a ^ (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := Nat.mul_succ 2 m
    rw [h2m]
    change (-a) * ((-a) * (-a) ^ (2 * m)) = a * (a * a ^ (2 * m))
    rw [ih, ← RatQ.mul_assoc, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg, RatQ.mul_assoc]

private theorem ratQ_neg_pow_odd (a : RatQ) (m : Nat) : (-a) ^ (2 * m + 1) = -(a ^ (2 * m + 1)) := by
  change (-a) * (-a) ^ (2 * m) = -(a * a ^ (2 * m))
  rw [ratQ_neg_pow_even, RatQ.neg_mul]

private theorem sinhHalf_eq_X_embedEven_hConst :
    FPS.Eqv sinhHalf (FPS.mul FPS.X (embedEvenQ hConst)) := fun n => by
  have hsh : FPS.mul (FPS.X : FPS RatQ) (embedEvenQ hConst) n = FPS.shift (embedEvenQ hConst) n :=
    FPS.mul_X_eq_shift (embedEvenQ hConst) n
  rw [hsh]
  unfold sinhHalf expHalfP expHalfM
  change FPS.expFPS (FPS.smulQ (RatQ.ofFrac 1 2) (FPS.X : FPS RatQ)) n +
      (-(FPS.expFPS (FPS.smulQ (-(RatQ.ofFrac 1 2)) (FPS.X : FPS RatQ)) n)) = _
  rw [expFPS_smulQ_X_coeff, expFPS_smulQ_X_coeff]
  change (RatQ.ofFrac 1 2 ^ n * RatQ.inv (RatQ.ofNat (fact n))) * 1 +
      (-((-(RatQ.ofFrac 1 2)) ^ n * RatQ.inv (RatQ.ofNat (fact n)) * 1)) = _
  rw [RatQ.mul_one, RatQ.mul_one]
  cases n with
  | zero => decide
  | succ k =>
    change _ = embedEvenQ hConst k
    unfold embedEvenQ
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hk : k = 2 * (k / 2) := nat_eq_two_mul_div_of_even hev
      generalize hm : k / 2 = m
      have hkm : k = 2 * m := by rw [← hm]; exact hk
      rw [hConst_coeff m, hkm, ratQ_neg_pow_odd, RatQ.neg_mul, RatQ.neg_neg]
      have h2half : (RatQ.ofFrac 1 2) ^ (2 * m + 1) + (RatQ.ofFrac 1 2) ^ (2 * m + 1) =
          RatQ.inv (RatQ.ofNat (4 ^ m)) := by
        change RatQ.ofFrac 1 2 * (RatQ.ofFrac 1 2) ^ (2 * m) +
            RatQ.ofFrac 1 2 * (RatQ.ofFrac 1 2) ^ (2 * m) = _
        rw [← RatQ.right_distrib, ratQ_half_pow_two_mul]
        have h1 : RatQ.ofFrac 1 2 + RatQ.ofFrac 1 2 = 1 := by decide
        rw [h1, RatQ.one_mul]
      rw [← RatQ.right_distrib, h2half, RatQ.ofNat_mul,
          ratQ_inv_mul_of_ne_zero
            (RatQ.ofNat_ne_zero (pow_pos_of_pos 4 m (by decide)))
            (RatQ.ofNat_ne_zero (fact_pos (2 * m + 1)))]
    · simp only [hev, ↓reduceIte]
      have hk_odd := nat_eq_two_mul_div_add_one_of_odd hev
      have hk1 : k + 1 = 2 * (k / 2 + 1) := by
        calc k + 1 = (2 * (k / 2) + 1) + 1 := by rw [← hk_odd]
          _ = 2 * (k / 2) + 2 := Nat.add_assoc _ 1 1
          _ = 2 * (k / 2 + 1) := (Nat.mul_succ 2 (k / 2)).symm
      rw [hk1, ratQ_neg_pow_even, RatQ.add_neg_cancel]

private theorem sinhHalf_zero_at : sinhHalf 0 = 0 := by
  rw [sinhHalf_eq_X_embedEven_hConst 0, FPS.mul_zero_at]; exact RatQ.zero_mul _

private theorem sinhHalf_one_at : sinhHalf 1 = 1 := by
  rw [sinhHalf_eq_X_embedEven_hConst 1, FPS.mul_X_eq_shift (embedEvenQ hConst) 1]
  exact hConst_zero_at

private theorem deriv_expHalfP : FPS.Eqv (FPS.deriv expHalfP) (FPS.smulQ (RatQ.ofFrac 1 2) expHalfP) := by
  refine (FPS.deriv_expFPS _).trans ?_
  have hd : FPS.Eqv (FPS.deriv (FPS.smulQ (RatQ.ofFrac 1 2) (FPS.X : FPS RatQ)))
      (FPS.const (RatQ.ofFrac 1 2)) := by
    refine (FPS.deriv_smulQ _ _).trans ((FPS.smulQ_congr _ FPS.deriv_X).trans ?_)
    intro m
    cases m with
    | zero => exact RatQ.mul_one _
    | succ _ => exact RatQ.mul_zero _
  refine (FPS.mul_congr hd (FPS.Eqv.refl _)).trans ((FPS.const_mul _ _).trans ?_)
  intro m; rfl

private theorem deriv_expHalfM : FPS.Eqv (FPS.deriv expHalfM) (FPS.smulQ (-(RatQ.ofFrac 1 2)) expHalfM) := by
  refine (FPS.deriv_expFPS _).trans ?_
  have hd : FPS.Eqv (FPS.deriv (FPS.smulQ (-(RatQ.ofFrac 1 2)) (FPS.X : FPS RatQ)))
      (FPS.const (-(RatQ.ofFrac 1 2))) := by
    refine (FPS.deriv_smulQ _ _).trans ((FPS.smulQ_congr _ FPS.deriv_X).trans ?_)
    intro m
    cases m with
    | zero => exact RatQ.mul_one _
    | succ _ => exact RatQ.mul_zero _
  refine (FPS.mul_congr hd (FPS.Eqv.refl _)).trans ((FPS.const_mul _ _).trans ?_)
  intro m; rfl

private theorem expHalfP_mul_expHalfM : FPS.Eqv (FPS.mul expHalfP expHalfM) FPS.one := by
  refine (FPS.expFPS_add _ _).symm.trans ((FPS.expFPS_congr ?_).trans FPS.expFPS_zero)
  intro n
  change RatQ.ofFrac 1 2 * (FPS.X n) + (-(RatQ.ofFrac 1 2)) * (FPS.X n) = 0
  rw [← RatQ.right_distrib, RatQ.add_neg_cancel, RatQ.zero_mul]

private theorem deriv_sinhHalf :
    FPS.Eqv (FPS.deriv sinhHalf) (FPS.smulQ (RatQ.ofFrac 1 2) (FPS.add expHalfP expHalfM)) := by
  have hsub : FPS.Eqv (FPS.deriv sinhHalf) (FPS.add (FPS.deriv expHalfP) (FPS.neg (FPS.deriv expHalfM))) := by
    refine (FPS.deriv_add expHalfP (FPS.neg expHalfM)).trans (FPS.add_congr (FPS.Eqv.refl _) ?_)
    intro n
    change RatQ.ofNat (n + 1) * (-expHalfM (n + 1)) = -(RatQ.ofNat (n + 1) * expHalfM (n + 1))
    exact RatQ.mul_neg _ _
  refine hsub.trans ?_
  intro n
  change FPS.deriv expHalfP n + (-(FPS.deriv expHalfM n)) =
      RatQ.ofFrac 1 2 * (expHalfP n + expHalfM n)
  rw [deriv_expHalfP n, deriv_expHalfM n]
  change RatQ.ofFrac 1 2 * expHalfP n + (-((-(RatQ.ofFrac 1 2)) * expHalfM n)) =
      RatQ.ofFrac 1 2 * (expHalfP n + expHalfM n)
  rw [RatQ.neg_mul, RatQ.neg_neg, RatQ.left_distrib]

private theorem ratQ_add_left_comm (a b c : RatQ) : a + (b + c) = b + (a + c) := by
  rw [← RatQ.add_assoc, RatQ.add_comm a b, RatQ.add_assoc]

private theorem deriv_sinhHalf_sq :
    FPS.Eqv (FPS.mul (FPS.deriv sinhHalf) (FPS.deriv sinhHalf))
      (FPS.add FPS.one (FPS.smulQ (RatQ.ofFrac 1 4) (FPS.mul sinhHalf sinhHalf))) := by
  have h14 : RatQ.ofFrac 1 2 * RatQ.ofFrac 1 2 = RatQ.ofFrac 1 4 := by decide
  have hL : FPS.Eqv (FPS.mul (FPS.deriv sinhHalf) (FPS.deriv sinhHalf))
      (FPS.smulQ (RatQ.ofFrac 1 4) (FPS.mul (FPS.add expHalfP expHalfM) (FPS.add expHalfP expHalfM))) := by
    refine (FPS.mul_congr deriv_sinhHalf deriv_sinhHalf).trans ?_
    refine (FPS.smulQ_mul_left _ _ _).trans ((FPS.smulQ_congr _ (FPS.smulQ_mul_right _ _ _)).trans ?_)
    intro n
    change RatQ.ofFrac 1 2 * (RatQ.ofFrac 1 2 * _) = RatQ.ofFrac 1 4 * _
    rw [← RatQ.mul_assoc, h14]
  -- Expand `(Ep + Em)^2 = (Ep^2 + Em^2) + 2 Ep Em` and `(Ep - Em)^2 = (Ep^2 + Em^2) - 2 Ep Em`:
  have hexp_sq : ∀ (a b : FPS RatQ),
      FPS.Eqv (FPS.mul (FPS.add a b) (FPS.add a b))
        (FPS.add (FPS.add (FPS.mul a a) (FPS.mul b b)) (FPS.smulQ 2 (FPS.mul a b))) := by
    intro a b
    refine (FPS.left_distrib (FPS.add a b) a b).trans ?_
    refine (FPS.add_congr (FPS.right_distrib a b a) (FPS.right_distrib a b b)).trans ?_
    intro n
    have hcomm : FPS.mul b a n = FPS.mul a b n := FPS.mul_comm b a n
    change (FPS.mul a a n + FPS.mul b a n) + (FPS.mul a b n + FPS.mul b b n) =
        (FPS.mul a a n + FPS.mul b b n) + 2 * FPS.mul a b n
    rw [hcomm]
    have h2 : (2 : RatQ) * FPS.mul a b n = FPS.mul a b n + FPS.mul a b n := by
      have h11 : (2 : RatQ) = 1 + 1 := by decide
      rw [h11, RatQ.right_distrib, RatQ.one_mul]
    rw [h2]
    rw [RatQ.add_assoc (FPS.mul a a n), ratQ_add_left_comm (FPS.mul a b n) (FPS.mul a b n) (FPS.mul b b n),
        ← RatQ.add_assoc (FPS.mul a b n) (FPS.mul a b n), RatQ.add_comm (FPS.mul a b n + FPS.mul a b n) (FPS.mul b b n),
        ← RatQ.add_assoc]
  have hPsq : FPS.Eqv (FPS.mul (FPS.add expHalfP expHalfM) (FPS.add expHalfP expHalfM))
      (FPS.add (FPS.add (FPS.mul expHalfP expHalfP) (FPS.mul expHalfM expHalfM)) (FPS.smulQ 2 FPS.one)) :=
    (hexp_sq expHalfP expHalfM).trans
      (FPS.add_congr (FPS.Eqv.refl _) (FPS.smulQ_congr 2 expHalfP_mul_expHalfM))
  have hMsq : FPS.Eqv (FPS.mul sinhHalf sinhHalf)
      (FPS.add (FPS.add (FPS.mul expHalfP expHalfP) (FPS.mul expHalfM expHalfM)) (FPS.smulQ (-2) FPS.one)) := by
    refine (hexp_sq expHalfP (FPS.neg expHalfM)).trans ?_
    have hneg2 : FPS.Eqv (FPS.mul (FPS.neg expHalfM) (FPS.neg expHalfM)) (FPS.mul expHalfM expHalfM) :=
      (FPS.neg_mul _ _).trans ((FPS.neg_congr (FPS.mul_neg _ _)).trans (fun n => RatQ.neg_neg _))
    have hcross : FPS.Eqv (FPS.smulQ 2 (FPS.mul expHalfP (FPS.neg expHalfM))) (FPS.smulQ (-2) FPS.one) := by
      refine (FPS.smulQ_congr 2 ((FPS.mul_neg _ _).trans (FPS.neg_congr expHalfP_mul_expHalfM))).trans ?_
      intro n
      change (2 : RatQ) * (-FPS.one n) = (-2 : RatQ) * FPS.one n
      rw [RatQ.mul_neg, RatQ.neg_mul]
    exact FPS.add_congr (FPS.add_congr (FPS.Eqv.refl _) hneg2) hcross
  refine hL.trans ((FPS.smulQ_congr _ hPsq).trans ?_)
  intro n
  change RatQ.ofFrac 1 4 * ((FPS.mul expHalfP expHalfP n + FPS.mul expHalfM expHalfM n) + (2 : RatQ) * FPS.one n) =
      FPS.one n + RatQ.ofFrac 1 4 * FPS.mul sinhHalf sinhHalf n
  rw [hMsq n]
  change RatQ.ofFrac 1 4 * ((FPS.mul expHalfP expHalfP n + FPS.mul expHalfM expHalfM n) + (2 : RatQ) * FPS.one n) =
      FPS.one n + RatQ.ofFrac 1 4 * ((FPS.mul expHalfP expHalfP n + FPS.mul expHalfM expHalfM n) + (-2 : RatQ) * FPS.one n)
  generalize FPS.mul expHalfP expHalfP n + FPS.mul expHalfM expHalfM n = S
  rw [RatQ.left_distrib, RatQ.left_distrib, ← RatQ.mul_assoc, ← RatQ.mul_assoc]
  have ha : RatQ.ofFrac 1 4 * 2 = RatQ.ofFrac 1 2 := by decide
  have hb : RatQ.ofFrac 1 4 * (-2) = -RatQ.ofFrac 1 2 := by decide
  have hc : (1 : RatQ) + (-RatQ.ofFrac 1 2) = RatQ.ofFrac 1 2 := by decide
  rw [ha, hb]
  calc
    RatQ.ofFrac 1 4 * S + RatQ.ofFrac 1 2 * FPS.one n
        = RatQ.ofFrac 1 4 * S + ((1 : RatQ) + (-RatQ.ofFrac 1 2)) * FPS.one n := by rw [hc]
    _ = RatQ.ofFrac 1 4 * S + (FPS.one n + (-RatQ.ofFrac 1 2) * FPS.one n) := by
          rw [RatQ.right_distrib, RatQ.one_mul]
    _ = FPS.one n + (RatQ.ofFrac 1 4 * S + (-RatQ.ofFrac 1 2) * FPS.one n) := by
          rw [← RatQ.add_assoc, RatQ.add_comm (RatQ.ofFrac 1 4 * S) (FPS.one n), RatQ.add_assoc]

private def quarterX2 : FPS RatQ := FPS.smulQ (RatQ.ofFrac 1 4) (FPS.pow FPS.X 2)

private theorem quarterX2_zero_at : quarterX2 0 = 0 := by
  unfold quarterX2
  change RatQ.ofFrac 1 4 * FPS.pow (FPS.X : FPS RatQ) 2 0 = 0
  rw [FPS.pow_X_coeff 2 0]
  decide

private theorem pow_quarterX2_coeff (j m : Nat) :
    FPS.pow quarterX2 j m = if m = 2 * j then RatQ.inv (RatQ.ofNat (4 ^ j)) else 0 := by
  induction j generalizing m with
  | zero =>
    change FPS.one m = if m = 0 then RatQ.inv (RatQ.ofNat 1) else 0
    cases m with
    | zero => decide
    | succ k => simp only [Nat.succ_ne_zero, ↓reduceIte]; rfl
  | succ j ih =>
    have hpow : FPS.Eqv (FPS.pow quarterX2 (j + 1)) (FPS.mul quarterX2 (FPS.pow quarterX2 j)) :=
      FPS.Eqv.refl _
    rw [hpow m]
    change CommQAlg.finSum (m + 1) (fun i =>
        (RatQ.ofFrac 1 4 * FPS.pow (FPS.X : FPS RatQ) 2 i) * FPS.pow quarterX2 j (m - i)) = _
    have hcz : (CommQAlg.zero : RatQ) = 0 := rfl
    have hco : (CommQAlg.one : RatQ) = 1 := rfl
    by_cases hm : m < 2
    · have hne : m ≠ 2 * (j + 1) := by
        have hge : 2 ≤ 2 * (j + 1) := by rw [Nat.mul_succ]; exact Nat.le_add_left 2 (2 * j)
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hm hge)
      simp only [hne, ↓reduceIte]
      rw [CommQAlg.finSum_congr (g := fun _ => (0 : RatQ)) (fun i hi => by
        have hi2 : i ≠ 2 := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) hm)
        rw [FPS.pow_X_coeff 2 i]
        simp only [hi2, ↓reduceIte, hcz, RatQ.mul_zero, RatQ.zero_mul])]
      exact CommQAlg.finSum_zero_fn (m + 1)
    · have h2le : 2 ≤ m := Nat.le_of_not_lt hm
      have h2lt : 2 < m + 1 := Nat.lt_succ_of_le h2le
      rw [CommQAlg.finSum_single h2lt]
      · rw [FPS.pow_X_coeff 2 2]
        simp only [↓reduceIte, hco, RatQ.mul_one, ih (m - 2)]
        by_cases hmeq : m = 2 * (j + 1)
        · have hsub : 2 * (j + 1) - 2 = 2 * j := by rw [Nat.mul_succ, Nat.add_sub_cancel]
          simp only [hmeq, hsub, ↓reduceIte]
          rw [Nat.pow_succ, RatQ.ofNat_mul,
              ratQ_inv_mul_of_ne_zero (RatQ.ofNat_ne_zero (pow_pos_of_pos 4 j (by decide))) (by decide),
              RatQ.mul_comm]
          have h14 : RatQ.ofFrac 1 4 = RatQ.inv (RatQ.ofNat 4) := by decide
          rw [h14]
        · have hsub : m - 2 ≠ 2 * j := by
            intro h
            have h' := congrArg (· + 2) h
            rw [Nat.sub_add_cancel h2le, ← Nat.mul_succ] at h'
            exact hmeq h'
          simp only [hmeq, hsub, ↓reduceIte, RatQ.mul_zero]
      · intro i _ hne
        rw [FPS.pow_X_coeff 2 i]
        simp only [hne, ↓reduceIte, hcz, RatQ.mul_zero, RatQ.zero_mul]

private theorem deriv_compInv_sinhHalf :
    FPS.Eqv (FPS.deriv (LagrangeBurgers.compInv sinhHalf))
      (FPS.comp (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2)) quarterX2) := by
  let A := LagrangeBurgers.compInv sinhHalf
  let B := FPS.comp (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2)) quarterX2
  let Q := FPS.add (FPS.one : FPS RatQ) quarterX2
  have hA0 : A 0 = 0 := LagrangeBurgers.compInv_zero_at sinhHalf
  have hA1 : A 1 = 1 := LagrangeBurgers.compInv_one_at sinhHalf
  have hGA : FPS.Eqv (FPS.comp sinhHalf A) FPS.X :=
    LagrangeBurgers.comp_compInv sinhHalf sinhHalf_zero_at sinhHalf_one_at
  -- Differentiate `G ∘ A ≈ X`: `(G' ∘ A) * A' ≈ 1`
  have hchain : FPS.Eqv (FPS.mul (FPS.comp (FPS.deriv sinhHalf) A) (FPS.deriv A)) FPS.one :=
    (FPS.deriv_comp sinhHalf A hA0).symm.trans ((FPS.deriv_congr hGA).trans FPS.deriv_X)
  -- Square: `((G')^2 ∘ A) * (A')^2 ≈ 1`
  have hsq1 : FPS.Eqv
      (FPS.mul (FPS.comp (FPS.mul (FPS.deriv sinhHalf) (FPS.deriv sinhHalf)) A)
               (FPS.mul (FPS.deriv A) (FPS.deriv A))) FPS.one := by
    have hmul := FPS.mul_congr hchain hchain
    have hre : FPS.Eqv
        (FPS.mul (FPS.mul (FPS.comp (FPS.deriv sinhHalf) A) (FPS.deriv A))
                 (FPS.mul (FPS.comp (FPS.deriv sinhHalf) A) (FPS.deriv A)))
        (FPS.mul (FPS.mul (FPS.comp (FPS.deriv sinhHalf) A) (FPS.comp (FPS.deriv sinhHalf) A))
                 (FPS.mul (FPS.deriv A) (FPS.deriv A))) :=
      (FPS.mul_assoc _ _ _).trans
        ((FPS.mul_congr (FPS.Eqv.refl _)
          ((FPS.mul_assoc _ _ _).symm.trans
            ((FPS.mul_congr (FPS.mul_comm _ _) (FPS.Eqv.refl _)).trans (FPS.mul_assoc _ _ _)))).trans
          (FPS.mul_assoc _ _ _).symm)
    exact (FPS.mul_congr (FPS.comp_mul _ _ A hA0) (FPS.Eqv.refl _)).trans
      (hre.symm.trans (hmul.trans (FPS.one_mul FPS.one)))
  -- Compute `(1 + (1/4) G^2) ∘ A ≈ 1 + (1/4) X^2 = Q`:
  have hQ_comp : FPS.Eqv
      (FPS.comp (FPS.add FPS.one (FPS.smulQ (RatQ.ofFrac 1 4) (FPS.mul sinhHalf sinhHalf))) A) Q := by
    refine (FPS.comp_add _ _ A).trans (FPS.add_congr (FPS.comp_one A) ?_)
    refine (FPS.comp_smulQ _ _ A).trans (FPS.smulQ_congr _ ?_)
    refine (FPS.comp_mul sinhHalf sinhHalf A hA0).trans ?_
    refine (FPS.mul_congr hGA hGA).trans ?_
    exact (FPS.mul_congr (FPS.Eqv.refl FPS.X) (FPS.mul_one FPS.X).symm)
  have hQA : FPS.Eqv (FPS.mul Q (FPS.mul (FPS.deriv A) (FPS.deriv A))) FPS.one :=
    (FPS.mul_congr hQ_comp.symm (FPS.Eqv.refl _)).trans
      ((FPS.mul_congr (FPS.comp_congr deriv_sinhHalf_sq.symm (FPS.Eqv.refl A)) (FPS.Eqv.refl _)).trans hsq1)
  -- Show `Q * B^2 ≈ 1` from `(1 + X) * ((1 + X)^{-1/2})^2 ≈ 1` composed with `quarterX2`:
  have h1X_sq : FPS.Eqv
      (FPS.mul (FPS.add (FPS.one : FPS RatQ) FPS.X)
        (FPS.mul (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2))
                 (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2)))) FPS.one := by
    let P := FPS.add (FPS.one : FPS RatQ) FPS.X
    have hP0 : P 0 = 1 := by change (1 : RatQ) + 0 = 1; exact RatQ.add_zero 1
    have hr := LagrangeBurgers.rpowFPS_oneAdd_eq (R := RatQ) (-RatQ.ofFrac 1 2)
    have hsq : FPS.Eqv (FPS.mul (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2))
                                (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2)))
        (FPS.invUnit P) := by
      refine (FPS.mul_congr hr.symm hr.symm).trans ?_
      refine (FPS.rpowFPS_add (-RatQ.ofFrac 1 2) (-RatQ.ofFrac 1 2) P).symm.trans ?_
      have hm1 : (-RatQ.ofFrac 1 2) + (-RatQ.ofFrac 1 2) = -1 := by decide
      rw [hm1]
      exact FPS.rpowFPS_neg_one P hP0
    exact (FPS.mul_congr (FPS.Eqv.refl P) hsq).trans (FPS.mul_invUnit P hP0)
  have hQB : FPS.Eqv (FPS.mul Q (FPS.mul B B)) FPS.one := by
    have hcomp1 := FPS.comp_congr h1X_sq (FPS.Eqv.refl quarterX2)
    have hLHS : FPS.Eqv (FPS.comp (FPS.mul (FPS.add (FPS.one : FPS RatQ) FPS.X)
          (FPS.mul (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2))
                   (LagrangeBurgers.oneAddPow (-RatQ.ofFrac 1 2)))) quarterX2)
        (FPS.mul Q (FPS.mul B B)) := by
      refine (FPS.comp_mul _ _ quarterX2 quarterX2_zero_at).trans ?_
      refine FPS.mul_congr ?_ (FPS.comp_mul _ _ quarterX2 quarterX2_zero_at)
      exact (FPS.comp_add FPS.one FPS.X quarterX2).trans
        (FPS.add_congr (FPS.comp_one quarterX2) (FPS.comp_X_left quarterX2 quarterX2_zero_at))
    exact hLHS.symm.trans (hcomp1.trans (FPS.comp_one quarterX2))
  -- Cancel unit `Q` (`Q 0 = 1`): `(A')^2 ≈ B^2`, hence `(A' + B) * (A' - B) ≈ 0`
  have hQ0 : Q 0 = 1 := by
    change (1 : RatQ) + quarterX2 0 = 1
    rw [quarterX2_zero_at, RatQ.add_zero]
  have hsq_eq : FPS.Eqv (FPS.mul (FPS.deriv A) (FPS.deriv A)) (FPS.mul B B) :=
    FPS.eqv_of_unit_mul_eqv hQ0 (hQA.trans hQB.symm)
  -- Factor `((1/2) • (A' + B)) * (A' - B) ≈ 0` and cancel unit `(1/2) • (A' + B)`!
  have hsum0 : FPS.smulQ (RatQ.ofFrac 1 2) (FPS.add (FPS.deriv A) B) 0 = 1 := by
    change RatQ.ofFrac 1 2 * (RatQ.ofNat 1 * A 1 + B 0) = 1
    have hB0 : B 0 = 1 := by
      dsimp only [B]
      rw [FPS.comp_zero_at, LagrangeBurgers.oneAddPow_zero_at]
      rfl
    rw [hA1, hB0]; decide
  have hprod0 : FPS.Eqv
      (FPS.mul (FPS.smulQ (RatQ.ofFrac 1 2) (FPS.add (FPS.deriv A) B)) (FPS.sub (FPS.deriv A) B))
      (FPS.mul (FPS.smulQ (RatQ.ofFrac 1 2) (FPS.add (FPS.deriv A) B)) FPS.zero) := by
    refine (FPS.smulQ_mul_left _ _ _).trans ?_
    have hdiff : FPS.Eqv (FPS.mul (FPS.add (FPS.deriv A) B) (FPS.sub (FPS.deriv A) B)) FPS.zero := by
      refine (FPS.left_distrib (FPS.add (FPS.deriv A) B) (FPS.deriv A) (FPS.neg B)).trans ?_
      refine (FPS.add_congr (FPS.right_distrib (FPS.deriv A) B (FPS.deriv A))
        ((FPS.mul_neg _ _).trans (FPS.neg_congr (FPS.right_distrib (FPS.deriv A) B B)))).trans ?_
      intro n
      have hcomm : FPS.mul B (FPS.deriv A) n = FPS.mul (FPS.deriv A) B n := FPS.mul_comm B (FPS.deriv A) n
      change (FPS.mul (FPS.deriv A) (FPS.deriv A) n + FPS.mul B (FPS.deriv A) n) +
          (-(FPS.mul (FPS.deriv A) B n + FPS.mul B B n)) = 0
      rw [hsq_eq n, hcomm, RatQ.add_comm (FPS.mul B B n), RatQ.add_neg_cancel]
    exact ((FPS.smulQ_congr _ hdiff).trans (fun n => RatQ.mul_zero _)).trans (FPS.mul_zero _).symm
  exact FPS.eqv_of_sub_eqv_zero (FPS.eqv_of_unit_mul_eqv hsum0 hprod0)

/-- **All-`n` Exact Constant-Term Closed Form for `Ψ_{2n+1, n}`:**
    For EVERY `n : Nat`,
    `evalConst(Ψ_{2n+1, n}) = (-1)^n · C(2n, n) / 16^n`. -/
theorem evalConst_psiCoeff_odd_all_n (n : Nat) :
    QMod.evalConst (psiCoeff (2 * n + 1) n) =
      altSign n * RatQ.ofNat (binomNat (2 * n) n) * RatQ.inv (RatQ.ofNat (16 ^ n)) := by
  let U := embedEvenQ hConst
  let A := LagrangeBurgers.compInv sinhHalf
  have hU0 : U 0 = 1 := hConst_zero_at
  have hG_eq : FPS.Eqv sinhHalf (FPS.mul FPS.X U) := sinhHalf_eq_X_embedEven_hConst
  have hGA : FPS.Eqv (FPS.comp sinhHalf A) FPS.X :=
    LagrangeBurgers.comp_compInv sinhHalf sinhHalf_zero_at sinhHalf_one_at
  have hAG : FPS.Eqv (FPS.comp A sinhHalf) FPS.X :=
    LagrangeBurgers.comp_right_inv_of_left_inv sinhHalf_zero_at sinhHalf_one_at
      (LagrangeBurgers.compInv_zero_at sinhHalf) hGA
  have hcomp : FPS.Eqv (FPS.X : FPS RatQ) (FPS.comp A (FPS.mul FPS.X U)) :=
    hAG.symm.trans (FPS.comp_congr (FPS.Eqv.refl A) hG_eq)
  have hLB := LagrangeBurgers.lagrange_burmann_inv hU0 hcomp (2 * n)
  -- RHS of Lagrange–Bürmann is `evalConst (psiCoeff (2 * n + 1) n)`:
  have hRHS : FPS.mul (FPS.deriv (FPS.X : FPS RatQ)) (FPS.pow (FPS.invUnit U) (2 * n + 1)) (2 * n) =
      QMod.evalConst (psiCoeff (2 * n + 1) n) := by
    have h1 : FPS.Eqv (FPS.mul (FPS.deriv (FPS.X : FPS RatQ)) (FPS.pow (FPS.invUnit U) (2 * n + 1)))
        (embedEvenQ (FPS.pow (FPS.invUnit hConst) (2 * n + 1))) :=
      ((FPS.mul_congr FPS.deriv_X (FPS.Eqv.refl _)).trans (FPS.one_mul _)).trans
        ((FPS.pow_congr (invUnit_embedEvenQ hConst hConst_zero_at) (2 * n + 1)).trans
          (embedEvenQ_pow (FPS.invUnit hConst) (2 * n + 1)).symm)
    rw [h1 (2 * n)]
    unfold embedEvenQ
    have hev : (2 * n) % 2 = 0 := nat_two_mul_mod n
    have hdiv : (2 * n) / 2 = n := nat_two_mul_div n
    simp only [hev, ↓reduceIte, hdiv]
    exact (evalConst_psiCoeff_eq_hConst (2 * n + 1) n).symm
  -- LHS of Lagrange–Bürmann is `deriv A (2 * n) = B (2 * n)`:
  have hLHS : CommQAlg.smulQ (RatQ.ofNat (2 * n + 1)) (A (2 * n + 1)) =
      binomQ (-RatQ.ofFrac 1 2) n * RatQ.inv (RatQ.ofNat (4 ^ n)) := by
    change FPS.deriv A (2 * n) = _
    rw [deriv_compInv_sinhHalf (2 * n)]
    change CommQAlg.finSum (2 * n + 1) (fun j =>
        (LagrangeBurgers.oneAddPow (R := RatQ) (-RatQ.ofFrac 1 2) j) * FPS.pow quarterX2 j (2 * n)) = _
    have hn_lt : n < 2 * n + 1 := Nat.lt_succ_of_le (by rw [Nat.two_mul]; exact Nat.le_add_right n n)
    rw [CommQAlg.finSum_single hn_lt]
    · rw [pow_quarterX2_coeff n (2 * n)]
      simp only [↓reduceIte]
      change (binomQ (-RatQ.ofFrac 1 2) n * 1) * RatQ.inv (RatQ.ofNat (4 ^ n)) = _
      rw [RatQ.mul_one]
    · intro j _ hne
      rw [pow_quarterX2_coeff j (2 * n)]
      have h2ne : 2 * n ≠ 2 * j := fun h => hne (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h).symm
      simp only [h2ne, ↓reduceIte, RatQ.mul_zero]
      rfl
  rw [← hRHS, ← hLB, hLHS, binomQ_neg_half n, RatQ.mul_assoc,
      ← ratQ_inv_mul_of_ne_zero
        (RatQ.ofNat_ne_zero (pow_pos_of_pos 4 n (by decide)))
        (RatQ.ofNat_ne_zero (pow_pos_of_pos 4 n (by decide))),
      ← RatQ.ofNat_mul, pow_four_mul_four n]

/-- **All-`r` Top-Weight Slice of `masterFormula r (2*n+1)`:**
    For EVERY `r ∈ ℚ` and EVERY `n : Nat`,
    `weightProj (2n) (F_{r, 2n+1}) = (1 / (2n+1)) · Ψ_{2n+1, n}` (strictly `r`-independent!). -/
theorem weightProj_top_masterFormula_odd (r : RatQ) (n : Nat) :
    QMod.weightProj (2 * n) (masterFormula r (2 * n + 1)) =
      QMod.smulQ (RatQ.inv (RatQ.ofNat (2 * n + 1))) (psiCoeff (2 * n + 1) n) := by
  have hj : n ≤ (2 * n) / 2 := by rw [nat_two_mul_div]; exact Nat.le_refl n
  have h := masterFormula_weight_slice r (2 * n) n hj
  rw [Nat.sub_self] at h
  have hcoef : (betaK r (2 * n + 1) ^ 0) * RatQ.inv (RatQ.ofNat ((2 * n + 1) * fact 0)) =
      RatQ.inv (RatQ.ofNat (2 * n + 1)) := by
    change 1 * RatQ.inv (RatQ.ofNat ((2 * n + 1) * 1)) = RatQ.inv (RatQ.ofNat (2 * n + 1))
    rw [Nat.mul_one, RatQ.one_mul]
  rw [hcoef] at h
  exact h

/-- **All-`r`, All-`n` Closed Form for the Eisenstein Constant Term `a_E`:**
    For EVERY `r ∈ ℚ` and EVERY `n : Nat`,
    `evalConst(weightProj (2n) (F_{r, 2n+1})) = (-1)^n · C(2n, n) / ((2n+1) · 16^n)`. -/
theorem evalConst_weightProj_masterFormula_odd_all_r (r : RatQ) (n : Nat) :
    QMod.evalConst (QMod.weightProj (2 * n) (masterFormula r (2 * n + 1))) =
      altSign n * RatQ.ofNat (binomNat (2 * n) n) * RatQ.inv (RatQ.ofNat ((2 * n + 1) * 16 ^ n)) := by
  rw [weightProj_top_masterFormula_odd r n, QMod.evalConst_smulQ, evalConst_psiCoeff_odd_all_n n]
  rw [RatQ.ofNat_mul,
      ratQ_inv_mul_of_ne_zero (RatQ.ofNat_ne_zero (Nat.succ_pos (2 * n)))
        (RatQ.ofNat_ne_zero (pow_pos_of_pos 16 n (by decide)))]
  simp only [RatQ.mul_assoc, RatQ.mul_comm]

/-! ### 4. All-Primes `p ≥ 5` Modulo-`p²` Partition Congruence and Kaneko–Zagier `+2` Valuation Gap -/

/-! #### 4A. Primality, Euclid's Lemma, and Bézout Coprimality (Pure-`Init`) -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Zero-recursion Bézout coprimality certificate (`O(1)` kernel depth for arbitrarily large `a, b`). -/
theorem myGcd_eq_one_of_bezout {a b : Nat} (x y : Int)
    (h : x * (a : Int) + y * (b : Int) = 1) : myGcd a b = 1 := by
  have ha : myGcd a b ∣ a := myGcd_dvd_left a b
  have hb : myGcd a b ∣ b := myGcd_dvd_right a b
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  have h1 : ((myGcd a b : Nat) : Int) * (x * (ka : Int) + y * (kb : Int)) = 1 := by
    have hka' : (a : Int) = ((myGcd a b : Nat) : Int) * (ka : Int) := by
      rw [← Int.natCast_mul, ← hka]
    have hkb' : (b : Int) = ((myGcd a b : Nat) : Int) * (kb : Int) := by
      rw [← Int.natCast_mul, ← hkb]
    rw [hka', hkb'] at h
    calc
      ((myGcd a b : Nat) : Int) * (x * (ka : Int) + y * (kb : Int))
          = ((myGcd a b : Nat) : Int) * (x * (ka : Int)) +
              ((myGcd a b : Nat) : Int) * (y * (kb : Int)) := Int.mul_add _ _ _
      _ = x * (((myGcd a b : Nat) : Int) * (ka : Int)) +
            y * (((myGcd a b : Nat) : Int) * (kb : Int)) := by
            rw [← Int.mul_assoc ((myGcd a b : Nat) : Int) x, Int.mul_comm ((myGcd a b : Nat) : Int) x,
                Int.mul_assoc x,
                ← Int.mul_assoc ((myGcd a b : Nat) : Int) y, Int.mul_comm ((myGcd a b : Nat) : Int) y,
                Int.mul_assoc y]
      _ = 1 := h
  have hnat : myGcd a b * (x * (ka : Int) + y * (kb : Int)).natAbs = 1 := by
    have hna := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
    exact hna
  exact Nat.eq_one_of_mul_eq_one_right hnat

/-- Euclid's lemma in Pure-`Init`: if `p` is prime and `p ∣ a * b`, then `p ∣ a` or `p ∣ b`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg : myGcd p a ∣ p := myGcd_dvd_left p a
  rcases hp.2 (myGcd p a) hg with h1 | hp_eq
  · right
    rcases myGcd_bezout p a with ⟨u, v, huv⟩
    rw [h1] at huv
    rcases h with ⟨k, hk⟩
    have hEq : (p : Int) * (u * (b : Int) + v * (k : Int)) = (b : Int) := by
      have hmul : (u * (p : Int) + v * (a : Int)) * (b : Int) = 1 * (b : Int) :=
        congrArg (· * (b : Int)) huv.symm
      rw [Int.one_mul, Int.add_mul] at hmul
      have hkab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        rw [← Int.natCast_mul, hk, Int.natCast_mul]
      calc
        (p : Int) * (u * (b : Int) + v * (k : Int))
            = (p : Int) * (u * (b : Int)) + (p : Int) * (v * (k : Int)) := Int.mul_add _ _ _
        _ = (u * (p : Int)) * (b : Int) + v * ((p : Int) * (k : Int)) := by
              rw [← Int.mul_assoc (p : Int) u, Int.mul_comm (p : Int) u,
                  ← Int.mul_assoc (p : Int) v, Int.mul_comm (p : Int) v, Int.mul_assoc v]
        _ = (u * (p : Int)) * (b : Int) + (v * (a : Int)) * (b : Int) := by
              rw [← hkab, ← Int.mul_assoc]
        _ = (b : Int) := hmul
    have hna := congrArg Int.natAbs hEq
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hna
    exact ⟨(u * (b : Int) + v * (k : Int)).natAbs, hna.symm⟩
  · left
    rw [← hp_eq]
    exact myGcd_dvd_right p a

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    rcases h with ⟨m, hm⟩
    have h1 : p = 1 := Nat.eq_one_of_mul_eq_one_right hm.symm
    have h2 : 2 ≤ p := hp.1
    rw [h1] at h2; exact absurd h2 (by decide)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.not_dvd_of_lt_pos {p a : Nat} (ha0 : 0 < a) (hlt : a < p) : ¬ (p ∣ a) := by
  intro ⟨k, hk⟩
  cases k with
  | zero => rw [Nat.mul_zero] at hk; rw [hk] at ha0; exact Nat.lt_irrefl 0 ha0
  | succ k =>
    have hle : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
    rw [← hk] at hle
    exact Nat.not_lt_of_ge hle hlt

theorem IsPrime.not_dvd_fact_of_lt {p n : Nat} (hp : IsPrime p) (hn : n < p) : ¬ (p ∣ fact n) := by
  induction n with
  | zero =>
    intro h
    exact IsPrime.not_dvd_of_lt_pos Nat.zero_lt_one (Nat.lt_of_lt_of_le (by decide) hp.1) h
  | succ n ih =>
    intro h
    change p ∣ (n + 1) * fact n at h
    rcases hp.dvd_mul h with h1 | h2
    · exact IsPrime.not_dvd_of_lt_pos (Nat.succ_pos n) hn h1
    · exact ih (Nat.lt_trans (Nat.lt_succ_self n) hn) h2

theorem IsPrime.not_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) : ¬ (p ∣ a * b) := fun h =>
  (hp.dvd_mul h).elim ha hb

theorem IsPrime.not_dvd_pow {p a k : Nat} (hp : IsPrime p) (ha : ¬ (p ∣ a)) : ¬ (p ∣ a ^ k) :=
  fun h => ha (hp.dvd_pow h)

theorem IsPrime.odd_of_ge3 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2 2 h2 with h1 | h2p
    · exact absurd h1 (by decide)
    · rw [← h2p] at h3; exact absurd h3 (by decide)
  · exact nat_mod_two_eq_one_of_ne_zero h

theorem IsPrime.not_dvd_2_of_ge5 {p : Nat} (h5 : 5 ≤ p) : ¬ (p ∣ 2) :=
  IsPrime.not_dvd_of_lt_pos (by decide) (Nat.lt_of_lt_of_le (by decide) h5)

theorem IsPrime.not_dvd_3_of_ge5 {p : Nat} (h5 : 5 ≤ p) : ¬ (p ∣ 3) :=
  IsPrime.not_dvd_of_lt_pos (by decide) (Nat.lt_of_lt_of_le (by decide) h5)

theorem IsPrime.not_dvd_12_of_ge5 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : ¬ (p ∣ 12) := by
  have h12 : (12 : Nat) = 2 * (2 * 3) := rfl
  rw [h12]
  exact hp.not_dvd_mul (IsPrime.not_dvd_2_of_ge5 h5)
    (hp.not_dvd_mul (IsPrime.not_dvd_2_of_ge5 h5) (IsPrime.not_dvd_3_of_ge5 h5))

theorem IsPrime.not_dvd_24_of_ge5 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : ¬ (p ∣ 24) := by
  have h24 : (24 : Nat) = 2 * 12 := rfl
  rw [h24]
  exact hp.not_dvd_mul (IsPrime.not_dvd_2_of_ge5 h5) (hp.not_dvd_12_of_ge5 h5)

theorem IsPrime.not_dvd_16_of_ge5 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : ¬ (p ∣ 16) := by
  have h16 : (16 : Nat) = 2 ^ 4 := rfl
  rw [h16]
  exact hp.not_dvd_pow (IsPrime.not_dvd_2_of_ge5 h5)

theorem IsPrime.not_dvd_240_of_ge7 {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p) : ¬ (p ∣ 240) := by
  have h5 : 5 ≤ p := Nat.le_trans (by decide) h7
  have h240 : (240 : Nat) = 24 * (2 * 5) := rfl
  rw [h240]
  exact hp.not_dvd_mul (hp.not_dvd_24_of_ge5 h5)
    (hp.not_dvd_mul (IsPrime.not_dvd_2_of_ge5 h5)
      (IsPrime.not_dvd_of_lt_pos (by decide) (Nat.lt_of_lt_of_le (by decide) h7)))

theorem IsPrime.not_dvd_6048_of_ge11 {p : Nat} (hp : IsPrime p) (h11 : 11 ≤ p) : ¬ (p ∣ 6048) := by
  have h5 : 5 ≤ p := Nat.le_trans (by decide) h11
  have h6048 : (6048 : Nat) = 24 * (12 * (3 * 7)) := rfl
  rw [h6048]
  exact hp.not_dvd_mul (hp.not_dvd_24_of_ge5 h5)
    (hp.not_dvd_mul (hp.not_dvd_12_of_ge5 h5)
      (hp.not_dvd_mul (IsPrime.not_dvd_3_of_ge5 h5)
        (IsPrime.not_dvd_of_lt_pos (by decide) (Nat.lt_of_lt_of_le (by decide) h11))))

theorem IsPrime.ge11_of_ge8 {p : Nat} (hp : IsPrime p) (h8 : 8 ≤ p) : 11 ≤ p := by
  have hodd := hp.odd_of_ge3 (Nat.le_trans (by decide) h8)
  by_cases h9 : p = 9
  · subst h9
    have h3 : 3 ∣ 9 := ⟨3, rfl⟩
    rcases hp.2 3 h3 with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · have hp8 : p ≠ 8 := fun h => by rw [h] at hodd; exact absurd hodd (by decide)
    have h9le : 9 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h8 (Ne.symm hp8))
    have h10le : 10 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h9le (Ne.symm h9))
    have hp10 : p ≠ 10 := fun h => by rw [h] at hodd; exact absurd hodd (by decide)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h10le (Ne.symm hp10))

theorem IsPrime.pow_dvd_of_pow_dvd_mul_right {p k a b : Nat} (hp : IsPrime p)
    (hb : ¬ (p ∣ b)) (h : p ^ k ∣ a * b) : p ^ k ∣ a := by
  induction k generalizing a with
  | zero => exact Nat.one_dvd a
  | succ k ih =>
    have hp_dvd : p ∣ a * b := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ k)) h
    rcases hp.dvd_mul hp_dvd with ha | hb'
    · rcases ha with ⟨a', ha'⟩
      rw [ha', Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc] at h
      rcases h with ⟨q, hq⟩
      have hq' : a' * b = p ^ k * q := by
        have h1 : p * (a' * b) = p * (p ^ k * q) := by rw [← Nat.mul_assoc p (p ^ k) q]; exact hq
        exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (by decide) hp.1) h1
      rcases ih ⟨q, hq'⟩ with ⟨m, hm⟩
      exact ⟨m, by rw [ha', hm, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]⟩
    · exact False.elim (hb hb')

/-! #### 4B. `p`-adic Localization `ℤ_(p)`, Ideal `p^k ℤ_(p)`, Units `ℤ_(p)^×`, and Exact Valuation `HasPadicVal` -/

/-- `q ∈ ℤ_(p)` (denominator not divisible by `p`). -/
def IsZLoc (p : Nat) (q : RatQ) : Prop := ¬ (p ∣ q.den)

/-- `q ∈ p^k ℤ_(p)` (`v_p(q) ≥ k`). -/
def IsZLocDiv (p k : Nat) (q : RatQ) : Prop := p ^ k ∣ q.num.natAbs ∧ ¬ (p ∣ q.den)

/-- `q ∈ ℤ_(p)^×` (`v_p(q) = 0`). -/
def IsZLocUnit (p : Nat) (q : RatQ) : Prop := ¬ (p ∣ q.num.natAbs) ∧ ¬ (p ∣ q.den)

/-- Exact signed `p`-adic valuation `v_p(q) = v ∈ ℤ` on reduced rationals `RatQ`. -/
def HasPadicVal (p : Nat) (v : Int) (q : RatQ) : Prop :=
  match v with
  | Int.ofNat k => (p ^ k ∣ q.num.natAbs) ∧ ¬ (p ^ (k + 1) ∣ q.num.natAbs) ∧ ¬ (p ∣ q.den)
  | Int.negSucc k => ¬ (p ∣ q.num.natAbs) ∧ (p ^ (k + 1) ∣ q.den) ∧ ¬ (p ^ (k + 2) ∣ q.den)

theorem hasPadicVal_zero_iff_isZLocUnit (p : Nat) (q : RatQ) :
    HasPadicVal p 0 q ↔ IsZLocUnit p q := by
  unfold HasPadicVal IsZLocUnit
  simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨Nat.one_dvd _, h1, h2⟩⟩

theorem isZLocDiv_zero_iff_isZLoc (p : Nat) (q : RatQ) :
    IsZLocDiv p 0 q ↔ IsZLoc p q := by
  unfold IsZLocDiv IsZLoc
  simp only [Nat.pow_zero]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.one_dvd _, h⟩⟩

theorem isZLoc_of_isZLocDiv {p k : Nat} {q : RatQ} (h : IsZLocDiv p k q) : IsZLoc p q := h.2

theorem isZLocDiv_of_le {p k₁ k₂ : Nat} {q : RatQ} (hle : k₁ ≤ k₂) (h : IsZLocDiv p k₂ q) :
    IsZLocDiv p k₁ q :=
  ⟨Nat.dvd_trans (Nat.pow_dvd_pow p hle) h.1, h.2⟩

theorem isZLocDiv_of_hasPadicVal_nat {p k : Nat} {q : RatQ}
    (h : HasPadicVal p (Int.ofNat k) q) : IsZLocDiv p k q :=
  ⟨h.1, h.2.2⟩

private theorem int_eq_of_natAbs_dvd {m : Nat} {z : Int} (h : m ∣ z.natAbs) :
    ∃ n : Int, z = (m : Int) * n := by
  rcases h with ⟨k, hk⟩
  cases z with
  | ofNat a =>
    refine ⟨(k : Int), ?_⟩
    change (a : Int) = (m : Int) * (k : Int)
    rw [← Int.natCast_mul]; exact congrArg Int.ofNat hk
  | negSucc a =>
    refine ⟨-((k : Int)), ?_⟩
    have hna : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
    have hk' : a + 1 = m * k := hk
    rw [hna, hk', Int.mul_neg, ← Int.natCast_mul]

/-- Exact cross-multiplication characterization of `q ∈ p^k ℤ_(p)` (avoids `gcd` reduction). -/
theorem isZLocDiv_iff_cross {p : Nat} (hp : IsPrime p) (k : Nat) (q : RatQ) :
    IsZLocDiv p k q ↔
      ∃ (n : Int) (d : Nat), 0 < d ∧ ¬ (p ∣ d) ∧
        q.num * (d : Int) = ((p ^ k : Nat) : Int) * n * (q.den : Int) := by
  constructor
  · intro ⟨hnum, hden⟩
    rcases int_eq_of_natAbs_dvd hnum with ⟨n, hn⟩
    refine ⟨n, q.den, q.den_pos, hden, ?_⟩
    rw [hn]
  · intro ⟨n, d, _, hd, hcross⟩
    have hna := congrArg Int.natAbs hcross
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at hna
    have hden : ¬ (p ∣ q.den) := by
      intro hpd
      have hmul : p ∣ q.num.natAbs * d := by
        rw [hna]
        exact Nat.dvd_mul_left_of_dvd hpd _
      rcases hp.dvd_mul hmul with hpn | hpd'
      · have hg : p ∣ myGcd q.num.natAbs q.den := dvd_myGcd hpn hpd
        rw [q.reduced] at hg
        rcases hg with ⟨m, hm⟩
        have h1 : p = 1 := Nat.eq_one_of_mul_eq_one_right hm.symm
        have h2 := hp.1; rw [h1] at h2; exact absurd h2 (by decide)
      · exact hd hpd'
    have hnum : p ^ k ∣ q.num.natAbs := by
      apply hp.pow_dvd_of_pow_dvd_mul_right hd
      rw [hna, Nat.mul_assoc]
      exact Nat.dvd_mul_right (p ^ k) _
    exact ⟨hnum, hden⟩

theorem isZLocDiv_zero {p : Nat} (hp : IsPrime p) (k : Nat) : IsZLocDiv p k (0 : RatQ) := by
  refine ⟨?_, ?_⟩
  · exact Nat.dvd_zero (p ^ k)
  · change ¬ (p ∣ 1); exact IsPrime.not_dvd_of_lt_pos Nat.zero_lt_one (Nat.lt_of_lt_of_le (by decide) hp.1)

theorem isZLoc_one {p : Nat} (hp : IsPrime p) : IsZLoc p (1 : RatQ) := by
  change ¬ (p ∣ 1); exact IsPrime.not_dvd_of_lt_pos Nat.zero_lt_one (Nat.lt_of_lt_of_le (by decide) hp.1)

theorem isZLocUnit_one {p : Nat} (hp : IsPrime p) : IsZLocUnit p (1 : RatQ) := by
  refine ⟨?_, isZLoc_one hp⟩
  change ¬ (p ∣ 1); exact IsPrime.not_dvd_of_lt_pos Nat.zero_lt_one (Nat.lt_of_lt_of_le (by decide) hp.1)

theorem isZLocDiv_ofNat {p k n : Nat} (hp : IsPrime p) (h : p ^ k ∣ n) :
    IsZLocDiv p k (RatQ.ofNat n) := by
  refine ⟨?_, ?_⟩
  · change p ^ k ∣ ((n : Int)).natAbs
    rw [Int.natAbs_natCast]; exact h
  · change ¬ (p ∣ 1)
    exact IsPrime.not_dvd_of_lt_pos Nat.zero_lt_one (Nat.lt_of_lt_of_le (by decide) hp.1)

theorem isZLoc_ofNat {p : Nat} (hp : IsPrime p) (n : Nat) : IsZLoc p (RatQ.ofNat n) :=
  (isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofNat hp (Nat.one_dvd n))

theorem isZLocUnit_ofNat {p n : Nat} (hp : IsPrime p) (hn : ¬ (p ∣ n)) :
    IsZLocUnit p (RatQ.ofNat n) := by
  refine ⟨?_, isZLoc_ofNat hp n⟩
  change ¬ (p ∣ ((n : Int)).natAbs)
  rw [Int.natAbs_natCast]; exact hn

theorem isZLocDiv_neg {p k : Nat} {q : RatQ} (h : IsZLocDiv p k q) : IsZLocDiv p k (-q) := by
  refine ⟨?_, h.2⟩
  change p ^ k ∣ (-q.num).natAbs
  rw [Int.natAbs_neg]; exact h.1

theorem isZLocUnit_neg {p : Nat} {q : RatQ} (h : IsZLocUnit p q) : IsZLocUnit p (-q) := by
  refine ⟨?_, h.2⟩
  change ¬ (p ∣ (-q.num).natAbs)
  rw [Int.natAbs_neg]; exact h.1

theorem isZLocUnit_altSign {p : Nat} (hp : IsPrime p) (n : Nat) : IsZLocUnit p (altSign n) := by
  unfold altSign
  split
  · exact isZLocUnit_one hp
  · exact isZLocUnit_neg (isZLocUnit_one hp)

theorem isZLocDiv_add {p k : Nat} (hp : IsPrime p) {a b : RatQ}
    (ha : IsZLocDiv p k a) (hb : IsZLocDiv p k b) : IsZLocDiv p k (a + b) := by
  rw [isZLocDiv_iff_cross hp]
  rcases int_eq_of_natAbs_dvd ha.1 with ⟨na, hna⟩
  rcases int_eq_of_natAbs_dvd hb.1 with ⟨nb, hnb⟩
  refine ⟨na * (b.den : Int) + nb * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos, hp.not_dvd_mul ha.2 hb.2, ?_⟩
  have hcr := RatQ.add_cross a b
  rw [hcr, hna, hnb]
  calc
    (((p ^ k : Nat) : Int) * na * (b.den : Int) + ((p ^ k : Nat) : Int) * nb * (a.den : Int)) *
        ((a + b).den : Int)
        = (((p ^ k : Nat) : Int) * (na * (b.den : Int)) +
            ((p ^ k : Nat) : Int) * (nb * (a.den : Int))) * ((a + b).den : Int) := by
            rw [Int.mul_assoc, Int.mul_assoc]
    _ = ((p ^ k : Nat) : Int) * (na * (b.den : Int) + nb * (a.den : Int)) * ((a + b).den : Int) := by
            rw [← Int.mul_add]

theorem isZLocDiv_sub {p k : Nat} (hp : IsPrime p) {a b : RatQ}
    (ha : IsZLocDiv p k a) (hb : IsZLocDiv p k b) : IsZLocDiv p k (a - b) :=
  isZLocDiv_add hp ha (isZLocDiv_neg hb)

theorem isZLocDiv_mul {p k₁ k₂ : Nat} (hp : IsPrime p) {a b : RatQ}
    (ha : IsZLocDiv p k₁ a) (hb : IsZLocDiv p k₂ b) : IsZLocDiv p (k₁ + k₂) (a * b) := by
  rw [isZLocDiv_iff_cross hp]
  rcases int_eq_of_natAbs_dvd ha.1 with ⟨na, hna⟩
  rcases int_eq_of_natAbs_dvd hb.1 with ⟨nb, hnb⟩
  refine ⟨na * nb, a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos, hp.not_dvd_mul ha.2 hb.2, ?_⟩
  have hcr := RatQ.mul_cross a b
  rw [hcr, hna, hnb, Nat.pow_add, Int.natCast_mul]
  calc
    (((p ^ k₁ : Nat) : Int) * na * (((p ^ k₂ : Nat) : Int) * nb)) * ((a * b).den : Int)
        = (((p ^ k₁ : Nat) : Int) * ((p ^ k₂ : Nat) : Int) * (na * nb)) * ((a * b).den : Int) := by
            congr 1
            rw [Int.mul_assoc ((p ^ k₁ : Nat) : Int) na,
                ← Int.mul_assoc na ((p ^ k₂ : Nat) : Int) nb,
                Int.mul_comm na ((p ^ k₂ : Nat) : Int),
                Int.mul_assoc ((p ^ k₂ : Nat) : Int) na nb,
                ← Int.mul_assoc ((p ^ k₁ : Nat) : Int)]

theorem isZLoc_mul {p : Nat} (hp : IsPrime p) {a b : RatQ}
    (ha : IsZLoc p a) (hb : IsZLoc p b) : IsZLoc p (a * b) :=
  (isZLocDiv_zero_iff_isZLoc p _).mp
    (isZLocDiv_mul hp ((isZLocDiv_zero_iff_isZLoc p a).mpr ha)
      ((isZLocDiv_zero_iff_isZLoc p b).mpr hb))

theorem isZLocUnit_mul {p : Nat} (hp : IsPrime p) {a b : RatQ}
    (ha : IsZLocUnit p a) (hb : IsZLocUnit p b) : IsZLocUnit p (a * b) := by
  have hden := isZLoc_mul hp ha.2 hb.2
  refine ⟨?_, hden⟩
  intro hnum
  have hcr := RatQ.mul_cross a b
  have hna := congrArg Int.natAbs hcr
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_natCast] at hna
  have hdiv : p ∣ (a.num.natAbs * b.num.natAbs) * (a * b).den := by
    rw [← hna]
    exact Nat.dvd_mul_right_of_dvd hnum _
  rcases hp.dvd_mul hdiv with hab | hbd
  · rcases hp.dvd_mul hab with ha' | hb'
    · exact ha.1 ha'
    · exact hb.1 hb'
  · exact hden hbd

theorem isZLocUnit_inv {p : Nat} (hp : IsPrime p) {q : RatQ} (hq : IsZLocUnit p q) :
    IsZLocUnit p (RatQ.inv q) := by
  have hq_ne : q ≠ 0 := by
    intro h0; apply hq.1; rw [h0]; exact Nat.dvd_zero p
  let r := RatQ.inv q
  have hmul : q * r = 1 := RatQ.mul_inv_cancel q hq_ne
  have hcr := RatQ.mul_cross q r
  rw [hmul] at hcr
  have hna := congrArg Int.natAbs hcr
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_natCast] at hna
  have h1n : (1 : RatQ).num.natAbs = 1 := rfl
  have h1d : (1 : RatQ).den = 1 := rfl
  rw [h1n, h1d, Nat.one_mul, Nat.mul_one] at hna
  have hcontra : ¬ (p ∣ r.num.natAbs ∧ p ∣ r.den) := by
    intro ⟨h1, h2⟩
    have hg : p ∣ myGcd r.num.natAbs r.den := dvd_myGcd h1 h2
    rw [r.reduced] at hg
    rcases hg with ⟨m, hm⟩
    have h1' : p = 1 := Nat.eq_one_of_mul_eq_one_right hm.symm
    have h2 := hp.1; rw [h1'] at h2; exact absurd h2 (by decide)
  refine ⟨fun hrn => hcontra ⟨hrn, ?_⟩, fun hrd => hcontra ⟨?_, hrd⟩⟩
  · have hdiv : p ∣ q.den * r.den := by rw [hna]; exact Nat.dvd_mul_left_of_dvd hrn _
    exact (hp.dvd_mul hdiv).elim (fun h => False.elim (hq.2 h)) id
  · have hdiv : p ∣ q.num.natAbs * r.num.natAbs := by rw [← hna]; exact Nat.dvd_mul_left_of_dvd hrd _
    exact (hp.dvd_mul hdiv).elim (fun h => False.elim (hq.1 h)) id

theorem isZLocDiv_ofFrac {p k : Nat} (hp : IsPrime p) {n : Int} {d : Nat}
    (hd0 : 0 < d) (hd : ¬ (p ∣ d)) (hn : p ^ k ∣ n.natAbs) :
    IsZLocDiv p k (RatQ.ofFrac n d) := by
  rw [isZLocDiv_iff_cross hp]
  rcases int_eq_of_natAbs_dvd hn with ⟨m, hm⟩
  refine ⟨m, d, hd0, hd, ?_⟩
  have hof : RatQ.ofFrac n d = RatQ.mkNorm n d hd0 := by
    unfold RatQ.ofFrac
    simp only [hd0, ↓reduceDIte]
  rw [hof, RatQ.mkNorm_cross n d hd0, hm]

theorem isZLocUnit_ofFrac {p : Nat} (hp : IsPrime p) {n : Int} {d : Nat}
    (hd0 : 0 < d) (hd : ¬ (p ∣ d)) (hn : ¬ (p ∣ n.natAbs)) :
    IsZLocUnit p (RatQ.ofFrac n d) := by
  have hof : RatQ.ofFrac n d = RatQ.mkNorm n d hd0 := by
    unfold RatQ.ofFrac
    simp only [hd0, ↓reduceDIte]
  have hloc : IsZLoc p (RatQ.ofFrac n d) :=
    (isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofFrac hp hd0 hd (Nat.one_dvd _))
  refine ⟨?_, hloc⟩
  intro hdiv
  have hcr := RatQ.mkNorm_cross n d hd0
  rw [← hof] at hcr
  have hna := congrArg Int.natAbs hcr
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hna
  have hmul : p ∣ n.natAbs * (RatQ.ofFrac n d).den := by
    rw [← hna]
    exact Nat.dvd_mul_right_of_dvd hdiv _
  rcases hp.dvd_mul hmul with h1 | h2
  · exact hn h1
  · exact hloc h2

theorem isZLocDiv_pow {p k j : Nat} (hp : IsPrime p) {a : RatQ}
    (ha : IsZLocDiv p k a) : IsZLocDiv p (k * j) (a ^ j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero]
    exact (isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp)
  | succ j ih =>
    have hmul : k * (j + 1) = k + k * j := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hmul]
    exact isZLocDiv_mul hp ha ih

theorem isZLocDiv_finSum {p k : Nat} (hp : IsPrime p) (n : Nat) (f : Nat → RatQ)
    (hf : ∀ i, i < n → IsZLocDiv p k (f i)) : IsZLocDiv p k (CommQAlg.finSum n f) := by
  induction n with
  | zero => exact isZLocDiv_zero hp k
  | succ n ih =>
    rw [CommQAlg.finSum_succ]
    exact isZLocDiv_add hp (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf n (Nat.lt_succ_self n))

theorem isZLocUnit_of_sub_isZLocDiv {p : Nat} (hp : IsPrime p) {a b : RatQ}
    (ha : IsZLocUnit p a) (hdiff : IsZLocDiv p 1 (a - b)) : IsZLocUnit p b := by
  have hb_eq : b = a + (-(a - b)) := by
    change b = a + (-(a + (-b)))
    have hneg : -(a + (-b)) = (-a) + b := by
      have h1 : (a + (-b)) + ((-a) + b) = 0 := by
        rw [RatQ.add_assoc, ratQ_add_left_comm (-b) (-a) b, RatQ.neg_add_cancel, RatQ.add_zero,
            RatQ.add_neg_cancel]
      calc
        -(a + (-b)) = -(a + (-b)) + 0 := (RatQ.add_zero _).symm
        _ = -(a + (-b)) + ((a + (-b)) + ((-a) + b)) := by rw [h1]
        _ = (-(a + (-b)) + (a + (-b))) + ((-a) + b) := (RatQ.add_assoc _ _ _).symm
        _ = (-a) + b := by rw [RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hneg, ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
  have hb_loc : IsZLoc p b := by
    rw [hb_eq]
    exact (isZLocDiv_zero_iff_isZLoc p _).mp
      (isZLocDiv_add hp ((isZLocDiv_zero_iff_isZLoc p a).mpr ha.2)
        (isZLocDiv_of_le (Nat.zero_le 1) (isZLocDiv_neg hdiff)))
  refine ⟨?_, hb_loc⟩
  intro hpb
  have ha_eq : a = (a - b) + b := by
    change a = (a + (-b)) + b
    rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
  have ha_div : IsZLocDiv p 1 a := by
    rw [ha_eq]
    exact isZLocDiv_add hp hdiff ⟨by rw [Nat.pow_one]; exact hpb, hb_loc⟩
  have hpa : p ∣ a.num.natAbs := by
    have := ha_div.1; rw [Nat.pow_one] at this; exact this
  exact ha.1 hpa

theorem hasPadicVal_neg_one_of_inv_prime_mul_unit {p : Nat} (hp : IsPrime p) {u : RatQ}
    (hu : IsZLocUnit p u) : HasPadicVal p (-1) (RatQ.inv (RatQ.ofNat p) * u) := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ofNat_ne_zero hp_pos
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hu.1
    rw [h0]
    exact Nat.dvd_zero p
  have hq_mul : RatQ.ofNat p * (RatQ.inv (RatQ.ofNat p) * u) = u := by
    rw [← RatQ.mul_assoc, RatQ.ofNat_mul_inv p hp_pos, RatQ.one_mul]
  let q := RatQ.inv (RatQ.ofNat p) * u
  have hcr := RatQ.mul_cross (RatQ.ofNat p) q
  rw [hq_mul] at hcr
  have hcr' : ((p : Int) * q.num) * (u.den : Int) = u.num * ((1 * q.den : Nat) : Int) := by
    change ((RatQ.ofNat p).num * q.num) * (u.den : Int) = u.num * ((RatQ.ofNat p).den * q.den : Nat)
    exact hcr.symm
  rw [Nat.one_mul] at hcr'
  have hna := congrArg Int.natAbs hcr'
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at hna
  -- `p * q.num.natAbs * u.den = u.num.natAbs * q.den`
  change ¬ (p ∣ q.num.natAbs) ∧ (p ^ 1 ∣ q.den) ∧ ¬ (p ^ 2 ∣ q.den)
  have hp_dvd_qden : p ∣ q.den := by
    have hdiv : p ∣ u.num.natAbs * q.den := by
      rw [← hna, Nat.mul_assoc]
      exact Nat.dvd_mul_right p _
    rcases hp.dvd_mul hdiv with h1 | h2
    · exact False.elim (hu.1 h1)
    · exact h2
  have hnot_qnum : ¬ (p ∣ q.num.natAbs) := by
    intro hqn
    have hg : p ∣ myGcd q.num.natAbs q.den := dvd_myGcd hqn hp_dvd_qden
    rw [q.reduced] at hg
    rcases hg with ⟨m, hm⟩
    have h1 : p = 1 := Nat.eq_one_of_mul_eq_one_right hm.symm
    have h2 := hp.1; rw [h1] at h2; exact absurd h2 (by decide)
  have hnot_p2 : ¬ (p ^ 2 ∣ q.den) := by
    intro hp2
    rcases hp2 with ⟨r, hr⟩
    rw [hr] at hna
    have hpow2 : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hpow2] at hna
    have hcancel : q.num.natAbs * u.den = p * (u.num.natAbs * r) := by
      apply Nat.eq_of_mul_eq_mul_left hp_pos
      calc
        p * (q.num.natAbs * u.den) = p * q.num.natAbs * u.den := (Nat.mul_assoc _ _ _).symm
        _ = u.num.natAbs * (p * p * r) := hna
        _ = p * (p * (u.num.natAbs * r)) := by
              rw [Nat.mul_assoc p p r, Nat.mul_left_comm (u.num.natAbs) p,
                  Nat.mul_left_comm (u.num.natAbs) p]
    have hdiv : p ∣ q.num.natAbs * u.den := ⟨u.num.natAbs * r, hcancel⟩
    rcases hp.dvd_mul hdiv with h1 | h2
    · exact hnot_qnum h1
    · exact hu.2 h2
  exact ⟨hnot_qnum, by rw [Nat.pow_one]; exact hp_dvd_qden, hnot_p2⟩

/-! #### 4C. `QMod` Coefficient Localization `QModIsZLocDiv p k f` -/

/-- Every monomial coefficient of `f ∈ ℚ[E₂, E₄, E₆]` lies in `p^k ℤ_(p)`. -/
def QModIsZLocDiv (p k : Nat) (f : QMod) : Prop :=
  ∀ m : Mon, IsZLocDiv p k (QMod.coeff f m)

/-- Every monomial coefficient of `f ∈ ℚ[E₂, E₄, E₆]` lies in `ℤ_(p)`. -/
abbrev QModIsZLoc (p : Nat) (f : QMod) : Prop := QModIsZLocDiv p 0 f

theorem qmodIsZLocDiv_of_le {p k₁ k₂ : Nat} {f : QMod} (hle : k₁ ≤ k₂)
    (hf : QModIsZLocDiv p k₂ f) : QModIsZLocDiv p k₁ f :=
  fun m => isZLocDiv_of_le hle (hf m)

theorem qmodIsZLocDiv_zero {p : Nat} (hp : IsPrime p) (k : Nat) :
    QModIsZLocDiv p k QMod.zero := fun _ => isZLocDiv_zero hp k

theorem qmodIsZLoc_one {p : Nat} (hp : IsPrime p) : QModIsZLoc p QMod.one := fun m => by
  rw [QMod.coeff_one]
  split
  · exact (isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp)
  · exact isZLocDiv_zero hp 0

theorem qmodIsZLocDiv_mono {p k : Nat} (hp : IsPrime p) (m₀ : Mon) {q : RatQ}
    (hq : IsZLocDiv p k q) : QModIsZLocDiv p k (QMod.mono m₀ q) := fun m => by
  rw [QMod.coeff_mono]
  split
  · exact hq
  · exact isZLocDiv_zero hp k

theorem qmodIsZLoc_E2 {p : Nat} (hp : IsPrime p) : QModIsZLoc p QMod.E2 :=
  qmodIsZLocDiv_mono hp (1, 0, 0) ((isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp))

theorem qmodIsZLoc_E4 {p : Nat} (hp : IsPrime p) : QModIsZLoc p QMod.E4 :=
  qmodIsZLocDiv_mono hp (0, 1, 0) ((isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp))

theorem qmodIsZLoc_E6 {p : Nat} (hp : IsPrime p) : QModIsZLoc p QMod.E6 :=
  qmodIsZLocDiv_mono hp (0, 0, 1) ((isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp))

theorem qmodIsZLocDiv_add {p k : Nat} (hp : IsPrime p) {f g : QMod}
    (hf : QModIsZLocDiv p k f) (hg : QModIsZLocDiv p k g) :
    QModIsZLocDiv p k (QMod.add f g) := fun m => by
  rw [QMod.coeff_add]; exact isZLocDiv_add hp (hf m) (hg m)

theorem qmodIsZLocDiv_neg {p k : Nat} {f : QMod} (hf : QModIsZLocDiv p k f) :
    QModIsZLocDiv p k (QMod.neg f) := fun m => by
  rw [QMod.coeff_neg]; exact isZLocDiv_neg (hf m)

theorem qmodIsZLocDiv_sub {p k : Nat} (hp : IsPrime p) {f g : QMod}
    (hf : QModIsZLocDiv p k f) (hg : QModIsZLocDiv p k g) :
    QModIsZLocDiv p k (QMod.sub f g) :=
  qmodIsZLocDiv_add hp hf (qmodIsZLocDiv_neg hg)

theorem qmodIsZLocDiv_smulQ {p k₁ k₂ : Nat} (hp : IsPrime p) {q : RatQ} {f : QMod}
    (hq : IsZLocDiv p k₁ q) (hf : QModIsZLocDiv p k₂ f) :
    QModIsZLocDiv p (k₁ + k₂) (QMod.smulQ q f) := fun m => by
  rw [QMod.coeff_smulQ]; exact isZLocDiv_mul hp hq (hf m)

theorem qmodIsZLocDiv_smulQ_loc {p k : Nat} (hp : IsPrime p) {q : RatQ} {f : QMod}
    (hq : IsZLoc p q) (hf : QModIsZLocDiv p k f) :
    QModIsZLocDiv p k (QMod.smulQ q f) := by
  have h := qmodIsZLocDiv_smulQ hp ((isZLocDiv_zero_iff_isZLoc p q).mpr hq) hf
  rw [Nat.zero_add] at h
  exact h

theorem qmodIsZLocDiv_mul {p k₁ k₂ : Nat} (hp : IsPrime p) {f g : QMod}
    (hf : QModIsZLocDiv p k₁ f) (hg : QModIsZLocDiv p k₂ g) :
    QModIsZLocDiv p (k₁ + k₂) (QMod.mul f g) := fun ⟨a, b, c⟩ => by
  rw [QMod.coeff_mul]
  unfold tripleConv
  dsimp only
  refine isZLocDiv_finSum hp _ _ (fun a₁ _ => ?_)
  refine isZLocDiv_finSum hp _ _ (fun b₁ _ => ?_)
  refine isZLocDiv_finSum hp _ _ (fun c₁ _ => ?_)
  exact isZLocDiv_mul hp (hf (a₁, b₁, c₁)) (hg (a - a₁, b - b₁, c - c₁))

theorem qmodIsZLocDiv_finSum {p k : Nat} (hp : IsPrime p) (n : Nat) (f : Nat → QMod)
    (hf : ∀ i, i < n → QModIsZLocDiv p k (f i)) :
    QModIsZLocDiv p k (CommQAlg.finSum n f) := by
  induction n with
  | zero => exact qmodIsZLocDiv_zero hp k
  | succ n ih =>
    rw [CommQAlg.finSum_succ]
    exact qmodIsZLocDiv_add hp (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf n (Nat.lt_succ_self n))

private theorem coeffList_isZLocDiv_head_tail {p k : Nat} {m : Mon} {c : RatQ}
    {rest : List (Mon × RatQ)} (hc : isCanon ((m, c) :: rest) = true)
    (hall : ∀ m', IsZLocDiv p k (coeffList ((m, c) :: rest) m')) :
    IsZLocDiv p k c ∧ ∀ m', IsZLocDiv p k (coeffList rest m') := by
  have hgt := isCanon_allGt hc
  have hhead : coeffList ((m, c) :: rest) m = c := by
    unfold coeffList
    simp only [↓reduceIte, coeffList_zero_of_allGt hgt m (Or.inl rfl), RatQ.add_zero]
  refine ⟨by rw [← hhead]; exact hall m, fun m' => ?_⟩
  by_cases heq : m = m'
  · subst heq
    rw [coeffList_zero_of_allGt hgt m (Or.inl rfl)]
    exact ⟨Nat.dvd_zero _, fun h => (hall m).2 (Nat.dvd_trans h (Nat.one_dvd _))⟩
  · have hstep : coeffList ((m, c) :: rest) m' = coeffList rest m' := by
      conv => lhs; unfold coeffList
      simp only [heq, ↓reduceIte]
    rw [← hstep]
    exact hall m'

theorem evalConst_isZLocDiv {p k : Nat} (hp : IsPrime p) {f : QMod}
    (hf : QModIsZLocDiv p k f) : IsZLocDiv p k (QMod.evalConst f) := by
  unfold QMod.evalConst
  have hall : ∀ (l : List (Mon × RatQ)), isCanon l = true →
      (∀ m, IsZLocDiv p k (coeffList l m)) → IsZLocDiv p k (QMod.evalConstList l) := by
    intro l
    induction l with
    | nil => intros; exact isZLocDiv_zero hp k
    | cons t rest ih =>
      intro hc hdiv
      rcases t with ⟨m, c⟩
      rcases coeffList_isZLocDiv_head_tail hc hdiv with ⟨hc_div, hrest_div⟩
      unfold QMod.evalConstList
      exact isZLocDiv_add hp hc_div (ih (isCanon_tail hc) hrest_div)
  exact hall f.terms f.canon hf

theorem qmodIsZLoc_dE2 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : QModIsZLoc p QMod.dE2 :=
  qmodIsZLocDiv_smulQ_loc hp
    ((isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofFrac hp (by decide) (hp.not_dvd_12_of_ge5 h5) (Nat.one_dvd _)))
    (qmodIsZLocDiv_sub hp (qmodIsZLocDiv_mul hp (qmodIsZLoc_E2 hp) (qmodIsZLoc_E2 hp)) (qmodIsZLoc_E4 hp))

theorem qmodIsZLoc_dE4 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : QModIsZLoc p QMod.dE4 :=
  qmodIsZLocDiv_smulQ_loc hp
    ((isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofFrac hp (by decide) (IsPrime.not_dvd_3_of_ge5 h5) (Nat.one_dvd _)))
    (qmodIsZLocDiv_sub hp (qmodIsZLocDiv_mul hp (qmodIsZLoc_E2 hp) (qmodIsZLoc_E4 hp)) (qmodIsZLoc_E6 hp))

theorem qmodIsZLoc_dE6 {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) : QModIsZLoc p QMod.dE6 :=
  qmodIsZLocDiv_smulQ_loc hp
    ((isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofFrac hp (by decide) (IsPrime.not_dvd_2_of_ge5 h5) (Nat.one_dvd _)))
    (qmodIsZLocDiv_sub hp (qmodIsZLocDiv_mul hp (qmodIsZLoc_E2 hp) (qmodIsZLoc_E6 hp))
      (qmodIsZLocDiv_mul hp (qmodIsZLoc_E4 hp) (qmodIsZLoc_E4 hp)))

theorem qmodIsZLoc_thetaMono {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) (m : Mon) :
    QModIsZLoc p (QMod.thetaMono m) := by
  rcases m with ⟨a, b, c⟩
  unfold QMod.thetaMono
  dsimp only
  apply qmodIsZLocDiv_add hp
  · apply qmodIsZLocDiv_add hp
    · cases a with
      | zero => exact qmodIsZLocDiv_zero hp 0
      | succ a' =>
        exact qmodIsZLocDiv_smulQ_loc hp (isZLoc_ofNat hp (a' + 1))
          (qmodIsZLocDiv_mul hp (qmodIsZLocDiv_mono hp _ ((isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp)))
            (qmodIsZLoc_dE2 hp h5))
    · cases b with
      | zero => exact qmodIsZLocDiv_zero hp 0
      | succ b' =>
        exact qmodIsZLocDiv_smulQ_loc hp (isZLoc_ofNat hp (b' + 1))
          (qmodIsZLocDiv_mul hp (qmodIsZLocDiv_mono hp _ ((isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp)))
            (qmodIsZLoc_dE4 hp h5))
  · cases c with
    | zero => exact qmodIsZLocDiv_zero hp 0
    | succ c' =>
      exact qmodIsZLocDiv_smulQ_loc hp (isZLoc_ofNat hp (c' + 1))
        (qmodIsZLocDiv_mul hp (qmodIsZLocDiv_mono hp _ ((isZLocDiv_zero_iff_isZLoc p 1).mpr (isZLoc_one hp)))
          (qmodIsZLoc_dE6 hp h5))

theorem theta_isZLocDiv {p k : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) {f : QMod}
    (hf : QModIsZLocDiv p k f) : QModIsZLocDiv p k (QMod.theta f) := by
  unfold QMod.theta
  have hall : ∀ (l : List (Mon × RatQ)), isCanon l = true →
      (∀ m, IsZLocDiv p k (coeffList l m)) → QModIsZLocDiv p k (QMod.thetaList l) := by
    intro l
    induction l with
    | nil => intros; exact qmodIsZLocDiv_zero hp k
    | cons t rest ih =>
      intro hc hdiv
      rcases t with ⟨m, c⟩
      rcases coeffList_isZLocDiv_head_tail hc hdiv with ⟨hc_div, hrest_div⟩
      unfold QMod.thetaList
      have hterm := qmodIsZLocDiv_smulQ hp hc_div (qmodIsZLoc_thetaMono hp h5 m)
      rw [Nat.add_zero] at hterm
      exact qmodIsZLocDiv_add hp hterm (ih (isCanon_tail hc) hrest_div)
  exact hall f.terms f.canon hf

/-! #### 4D. `p`-Integrality of `weierstrassLog` Below `(p - 1) / 2` and the `ℓ(λ) = 1` Main Term -/

private theorem nat_two_mul_half_sub_one {p : Nat} (hodd : p % 2 = 1) :
    2 * ((p - 1) / 2) = p - 1 := by
  have hp : p = 2 * (p / 2) + 1 := nat_eq_two_mul_div_add_one_of_odd (by rw [hodd]; decide)
  have hsub : p - 1 = 2 * (p / 2) := by
    conv => lhs; rw [hp]
    exact Nat.add_sub_cancel (2 * (p / 2)) 1
  rw [hsub, nat_two_mul_div]

private theorem nat_two_mul_half_sub_one_add_one {p : Nat} (hodd : p % 2 = 1) :
    2 * ((p - 1) / 2) + 1 = p := by
  have hp : p = 2 * (p / 2) + 1 := nat_eq_two_mul_div_add_one_of_odd (by rw [hodd]; decide)
  have hsub : p - 1 = 2 * (p / 2) := by
    conv => lhs; rw [hp]
    exact Nat.add_sub_cancel (2 * (p / 2)) 1
  rw [nat_two_mul_half_sub_one hodd, hsub, ← hp]

private theorem nat_two_mul_add_one_lt_of_lt_half {m p : Nat} (hodd : p % 2 = 1)
    (hlt : m < (p - 1) / 2) : 2 * m + 1 < p := by
  have h1 : 2 * (m + 1) ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 hlt
  rw [nat_two_mul_half_sub_one hodd, Nat.mul_succ] at h1
  have h2 : 2 * m + 1 < 2 * m + 2 := Nat.add_lt_add_left (by decide) (2 * m)
  exact Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.sub_le p 1))

private theorem nat_ge2_half_of_ge5 {p : Nat} (h5 : 5 ≤ p) : 2 ≤ (p - 1) / 2 :=
  Nat.div_le_div_right (c := 2) (Nat.sub_le_sub_right h5 1)

private theorem nat_ge4_half_of_ge11 {p : Nat} (h11 : 11 ≤ p) : 4 ≤ (p - 1) / 2 :=
  Nat.le_trans (by decide : 4 ≤ 10 / 2) (Nat.div_le_div_right (c := 2) (Nat.sub_le_sub_right h11 1))

private theorem nat_add_two_lt_of_lt_sub_three {i k : Nat} (h4 : 4 ≤ k)
    (hi : i < k - 3) : i + 2 < k := by
  have h1 : (i + 1) + 3 ≤ (k - 3) + 3 := Nat.add_le_add_right hi 3
  rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) h4)] at h1
  have h2 : (i + 2) + 1 ≤ (i + 1) + 3 := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) i
  exact Nat.le_trans h2 h1

private theorem nat_sub_three_add_two {p : Nat} (h3 : 3 ≤ p) : p - 3 + 2 = p - 1 := by
  have h1 : (p - 3 + 2) + 1 = p := by
    rw [Nat.add_assoc]; exact Nat.sub_add_cancel h3
  conv => rhs; rw [← h1]
  rw [Nat.add_sub_cancel]

theorem weierstrassD_isZLoc_below {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    ∀ m : Nat, m < (p - 1) / 2 → QModIsZLoc p (weierstrassD m) := by
  have hodd : p % 2 = 1 := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  have hstrong : ∀ N m, m ≤ N → m < (p - 1) / 2 → QModIsZLoc p (weierstrassD m) := by
    intro N
    induction N with
    | zero =>
      intro m hm _
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; rw [weierstrassD_0]; exact qmodIsZLocDiv_zero hp 0
    | succ N ih =>
      intro m hm hlt
      by_cases h4 : 4 ≤ m
      · rw [weierstrassD_rec m h4]
        have h2m1_lt : 2 * m + 1 < p := nat_two_mul_add_one_lt_of_lt_half hodd hlt
        have hm_lt_p : m < p := Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_mul_of_pos_left m (by decide)) (Nat.le_succ (2 * m))) h2m1_lt
        have hm3_lt : m - 3 < p := Nat.lt_of_le_of_lt (Nat.sub_le m 3) hm_lt_p
        have hm3_pos : 0 < m - 3 := Nat.sub_pos_of_lt h4
        have hden_pos : 0 < (2 * m + 1) * (m - 3) := Nat.mul_pos (Nat.succ_pos _) hm3_pos
        have hden_ndvd : ¬ (p ∣ (2 * m + 1) * (m - 3)) :=
          hp.not_dvd_mul (IsPrime.not_dvd_of_lt_pos (Nat.succ_pos _) h2m1_lt)
            (IsPrime.not_dvd_of_lt_pos hm3_pos hm3_lt)
        apply qmodIsZLocDiv_smulQ_loc hp
          ((isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofFrac hp hden_pos hden_ndvd (Nat.one_dvd _)))
        apply qmodIsZLocDiv_finSum hp
        intro i hi
        have h1 : i + 2 ≤ N := nat_add_two_le_of_lt_sub_three hm h4 hi
        have h2 : m - (i + 2) ≤ N := nat_sub_add_two_le hm
        have h1lt : i + 2 < (p - 1) / 2 := Nat.lt_trans (nat_add_two_lt_of_lt_sub_three h4 hi) hlt
        have h2lt : m - (i + 2) < (p - 1) / 2 :=
          Nat.lt_trans (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h4) (Nat.succ_pos _)) hlt
        exact qmodIsZLocDiv_mul hp (ih (i + 2) h1 h1lt) (ih (m - (i + 2)) h2 h2lt)
      · match m with
        | 0 => rw [weierstrassD_0]; exact qmodIsZLocDiv_zero hp 0
        | 1 => rw [weierstrassD_1]; exact qmodIsZLocDiv_zero hp 0
        | 2 =>
          have h7 : 7 ≤ p := by
            have h6 : 6 ≤ p - 1 := by
              rw [← nat_two_mul_half_sub_one hodd]; exact Nat.mul_le_mul_left 2 hlt
            have h7' : 7 ≤ (p - 1) + 1 := Nat.succ_le_succ h6
            rw [Nat.sub_add_cancel (Nat.le_trans (by decide) h5)] at h7'; exact h7'
          rw [weierstrassD_2]
          exact qmodIsZLocDiv_smulQ_loc hp
            ((isZLocDiv_zero_iff_isZLoc p _).mp
              (isZLocDiv_ofFrac hp (by decide) (hp.not_dvd_240_of_ge7 h7) (Nat.one_dvd _)))
            (qmodIsZLoc_E4 hp)
        | 3 =>
          have h8 : 8 ≤ p := by
            have h8' : 8 ≤ p - 1 := by
              rw [← nat_two_mul_half_sub_one hodd]; exact Nat.mul_le_mul_left 2 hlt
            exact Nat.le_trans h8' (Nat.sub_le p 1)
          have h11 : 11 ≤ p := hp.ge11_of_ge8 h8
          rw [weierstrassD_3]
          exact qmodIsZLocDiv_smulQ_loc hp
            ((isZLocDiv_zero_iff_isZLoc p _).mp
              (isZLocDiv_ofFrac hp (by decide) (hp.not_dvd_6048_of_ge11 h11) (Nat.one_dvd _)))
            (qmodIsZLoc_E6 hp)
        | n + 4 => exact False.elim (h4 (Nat.le_add_left 4 n))
  intro m hlt
  exact hstrong m m (Nat.le_refl m) hlt

theorem weierstrassLog_isZLoc_below {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    ∀ m : Nat, m < (p - 1) / 2 → QModIsZLoc p (weierstrassLog m) := by
  have hodd : p % 2 = 1 := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  intro m hlt
  match m with
  | 0 => exact qmodIsZLocDiv_zero hp 0
  | 1 =>
    change QModIsZLoc p (QMod.smulQ (RatQ.ofFrac 1 24) QMod.E2)
    exact qmodIsZLocDiv_smulQ_loc hp
      ((isZLocDiv_zero_iff_isZLoc p _).mp
        (isZLocDiv_ofFrac hp (by decide) (hp.not_dvd_24_of_ge5 h5) (Nat.one_dvd _)))
      (qmodIsZLoc_E2 hp)
  | k + 2 =>
    change QModIsZLoc p (QMod.smulQ (RatQ.ofFrac (-1) ((2 * (k + 2)) * (2 * (k + 2) - 1))) (weierstrassD (k + 2)))
    have h2m1 : 2 * (k + 2) + 1 < p := nat_two_mul_add_one_lt_of_lt_half hodd hlt
    have h1 : 2 * (k + 2) < p := Nat.lt_trans (Nat.lt_succ_self _) h2m1
    have h2 : 2 * (k + 2) - 1 < p := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h1
    have h1_pos : 0 < 2 * (k + 2) := Nat.mul_pos (by decide) (Nat.succ_pos _)
    have h2_pos : 0 < 2 * (k + 2) - 1 :=
      Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.mul_le_mul_left 2 (Nat.le_add_left 2 k)))
    have hden_pos : 0 < (2 * (k + 2)) * (2 * (k + 2) - 1) := Nat.mul_pos h1_pos h2_pos
    have hden_ndvd : ¬ (p ∣ (2 * (k + 2)) * (2 * (k + 2) - 1)) :=
      hp.not_dvd_mul (IsPrime.not_dvd_of_lt_pos h1_pos h1) (IsPrime.not_dvd_of_lt_pos h2_pos h2)
    exact qmodIsZLocDiv_smulQ_loc hp
      ((isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofFrac hp hden_pos hden_ndvd (Nat.one_dvd _)))
      (weierstrassD_isZLoc_below hp h5 (k + 2) hlt)

/-- The `ℓ(λ) = 1` main term `mainTerm p = -p · L_{(p-1)/2} = c_main · E_{p-1}`
    where `c_main = -p B_{p-1} / ((p - 1) (p - 1)!)`. -/
def mainTerm (p : Nat) : QMod :=
  QMod.smulQ (-(RatQ.ofNat p)) (weierstrassLog ((p - 1) / 2))

theorem mainTerm_isHolomorphic {p : Nat} (h5 : 5 ≤ p) : IsHolomorphic (mainTerm p) :=
  isHolomorphic_smulQ _ (weierstrassLog_isHolomorphic_ge2 ((p - 1) / 2) (nat_ge2_half_of_ge5 h5))

theorem mainTerm_isHomog {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    QMod.isHomog (p - 1) (mainTerm p) := by
  have hodd := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  have h2M : 2 * ((p - 1) / 2) = p - 1 := nat_two_mul_half_sub_one hodd
  rw [← h2M]
  exact QMod.isHomog_smulQ _ (isWeightGraded_weierstrassLog ((p - 1) / 2))

theorem mainTerm_isZLoc {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    QModIsZLoc p (mainTerm p) := by
  have hodd := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  by_cases hp5 : p = 5
  · subst hp5
    have h5eq : mainTerm 5 = QMod.smulQ (RatQ.ofFrac 1 576) QMod.E4 := by decide
    rw [h5eq]
    exact qmodIsZLocDiv_smulQ_loc hp
      ((isZLocDiv_zero_iff_isZLoc 5 _).mp (isZLocDiv_ofFrac hp (by decide) (by decide) (Nat.one_dvd _)))
      (qmodIsZLoc_E4 hp)
  · by_cases hp7 : p = 7
    · subst hp7
      have h7eq : mainTerm 7 = QMod.smulQ (RatQ.ofFrac (-1) 25920) QMod.E6 := by
        change QMod.smulQ (-(RatQ.ofNat 7)) (QMod.smulQ (RatQ.ofFrac (-1) 30) (weierstrassD 3)) = _
        rw [weierstrassD_3, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
        have hs : (-(RatQ.ofNat 7)) * (RatQ.ofFrac (-1) 30 * RatQ.ofFrac (-1) 6048) =
            RatQ.ofFrac (-1) 25920 := by
          have h1 : (-(RatQ.ofNat 7)) * RatQ.ofFrac (-1) 6048 = RatQ.ofFrac 1 864 := by decide
          rw [RatQ.mul_comm (RatQ.ofFrac (-1) 30), ← RatQ.mul_assoc, h1]; decide
        rw [RatQ.mul_assoc, hs]
      rw [h7eq]
      exact qmodIsZLocDiv_smulQ_loc hp
        ((isZLocDiv_zero_iff_isZLoc 7 _).mp (isZLocDiv_ofFrac hp (by decide) (by decide) (Nat.one_dvd _)))
        (qmodIsZLoc_E6 hp)
    · have h6 : 6 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h5 (Ne.symm hp5))
      have hp6 : p ≠ 6 := fun h => by rw [h] at hodd; exact absurd hodd (by decide)
      have h7 : 7 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h6 (Ne.symm hp6))
      have h8 : 8 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h7 (Ne.symm hp7))
      have h11 : 11 ≤ p := hp.ge11_of_ge8 h8
      let M := (p - 1) / 2
      have hM4 : 4 ≤ M := nat_ge4_half_of_ge11 h11
      have h2M1 : 2 * M + 1 = p := nat_two_mul_half_sub_one_add_one hodd
      have hM_succ : ∃ k, M = k + 2 := ⟨M - 2, (Nat.sub_add_cancel (Nat.le_trans (by decide) hM4)).symm⟩
      rcases hM_succ with ⟨k, hk⟩
      unfold mainTerm
      change QModIsZLoc p (QMod.smulQ (-(RatQ.ofNat p)) (weierstrassLog M))
      have hlog : weierstrassLog M =
          QMod.smulQ (RatQ.ofFrac (-1) ((2 * M) * (2 * M - 1))) (weierstrassD M) := by
        rw [hk]; rfl
      rw [hlog, weierstrassD_rec M hM4, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
      -- Simplify the scalar: `(-p) * ((-1 / (2M(2M-1))) * (3 / (p (M - 3)))) = 3 / (2M (2M-1) (M-3))`:
      have h2M_pos : 0 < 2 * M := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hM4)
      have h2M1_pos : 0 < 2 * M - 1 :=
        Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 8) (Nat.mul_le_mul_left 2 hM4))
      have hA_pos : 0 < (2 * M) * (2 * M - 1) := Nat.mul_pos h2M_pos h2M1_pos
      have hM3_pos : 0 < M - 3 := Nat.sub_pos_of_lt hM4
      have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) h5
      have hD_pos : 0 < ((2 * M) * (2 * M - 1)) * (M - 3) := Nat.mul_pos hA_pos hM3_pos
      have hscalar : (-(RatQ.ofNat p)) * (RatQ.ofFrac (-1) ((2 * M) * (2 * M - 1)) *
          RatQ.ofFrac 3 ((2 * M + 1) * (M - 3))) =
          RatQ.ofFrac 3 (((2 * M) * (2 * M - 1)) * (M - 3)) := by
        rw [← RatQ.mul_assoc, h2M1, ratQ_ofFrac_eq_mul_inv (-1) _ hA_pos,
            ratQ_ofFrac_eq_mul_inv 3 _ (Nat.mul_pos hp_pos hM3_pos),
            ratQ_ofFrac_eq_mul_inv 3 _ hD_pos,
            RatQ.ofNat_mul p (M - 3),
            ratQ_inv_mul_of_ne_zero (RatQ.ofNat_ne_zero hp_pos) (RatQ.ofNat_ne_zero hM3_pos),
            RatQ.ofNat_mul ((2 * M) * (2 * M - 1)) (M - 3),
            ratQ_inv_mul_of_ne_zero (RatQ.ofNat_ne_zero hA_pos) (RatQ.ofNat_ne_zero hM3_pos)]
        have hm1 : RatQ.ofInt (-1) = -1 := rfl
        rw [hm1]
        calc
          (-RatQ.ofNat p) * ((-1) * RatQ.inv (RatQ.ofNat ((2 * M) * (2 * M - 1)))) *
              (RatQ.ofInt 3 * (RatQ.inv (RatQ.ofNat p) * RatQ.inv (RatQ.ofNat (M - 3))))
              = (RatQ.ofNat p * RatQ.inv (RatQ.ofNat p)) *
                  (RatQ.ofInt 3 * (RatQ.inv (RatQ.ofNat ((2 * M) * (2 * M - 1))) *
                    RatQ.inv (RatQ.ofNat (M - 3)))) := by
                  rw [RatQ.neg_mul (RatQ.ofNat p), RatQ.neg_mul 1, RatQ.one_mul,
                      RatQ.mul_neg (RatQ.ofNat p), RatQ.neg_neg]
                  simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
          _ = RatQ.ofInt 3 * (RatQ.inv (RatQ.ofNat ((2 * M) * (2 * M - 1))) *
                RatQ.inv (RatQ.ofNat (M - 3))) := by
                  rw [RatQ.ofNat_mul_inv p hp_pos, RatQ.one_mul]
      rw [RatQ.mul_assoc, hscalar]
      have h2M_lt : 2 * M < p := by rw [← h2M1]; exact Nat.lt_succ_self (2 * M)
      have h2M1_lt : 2 * M - 1 < p := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h2M_lt
      have hM3_lt : M - 3 < p :=
        Nat.lt_of_le_of_lt (Nat.sub_le M 3)
          (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left M (by decide)) h2M_lt)
      have hD_ndvd : ¬ (p ∣ ((2 * M) * (2 * M - 1)) * (M - 3)) :=
        hp.not_dvd_mul
          (hp.not_dvd_mul (IsPrime.not_dvd_of_lt_pos h2M_pos h2M_lt)
            (IsPrime.not_dvd_of_lt_pos h2M1_pos h2M1_lt))
          (IsPrime.not_dvd_of_lt_pos hM3_pos hM3_lt)
      apply qmodIsZLocDiv_smulQ_loc hp
        ((isZLocDiv_zero_iff_isZLoc p _).mp (isZLocDiv_ofFrac hp hD_pos hD_ndvd (Nat.one_dvd _)))
      apply qmodIsZLocDiv_finSum hp
      intro i hi
      exact qmodIsZLocDiv_mul hp
        (weierstrassD_isZLoc_below hp h5 (i + 2) (nat_add_two_lt_of_lt_sub_three hM4 hi))
        (weierstrassD_isZLoc_below hp h5 (M - (i + 2))
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hM4) (Nat.succ_pos _)))

/-! #### 4E. Exact Partition-Length Expansion and All-Primes `p ≥ 5` Modulo-`p²` Congruence -/

/-- Exact power-series expansion of `FPS.expFPS A` for `A 0 = 0`:
    `(exp A)_n = ∑_{j=0}^{n} (1 / j!) • (A^j)_n`,
    identifying each `j` with partitions of `n` of exact length `ℓ(λ) = j`. -/
theorem expFPS_eq_finSum_pow (A : FPS QMod) (hA0 : A 0 = QMod.zero) (n : Nat) :
    FPS.expFPS A n =
      CommQAlg.finSum (n + 1)
        (fun j => QMod.smulQ (RatQ.inv (RatQ.ofNat (fact j))) (FPS.pow A j n)) := by
  have hcomp : FPS.Eqv (FPS.expFPS A) (FPS.comp (FPS.expFPS (FPS.X : FPS QMod)) A) :=
    (FPS.expFPS_congr (FPS.comp_X_left A hA0).symm).trans (FPS.expFPS_comp FPS.X A hA0)
  rw [hcomp n]
  change CommQAlg.finSum (n + 1) (fun j => QMod.mul (FPS.expFPS (FPS.X : FPS QMod) j) (FPS.pow A j n)) = _
  apply CommQAlg.finSum_congr
  intro j _
  have h1X : FPS.Eqv (FPS.X : FPS QMod) (FPS.smulQ 1 (FPS.X : FPS QMod)) := fun m => by
    change FPS.X m = QMod.smulQ 1 (FPS.X m)
    exact (QMod.one_smulQ _).symm
  have h1pow : ∀ m : Nat, (1 : RatQ) ^ m = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih => change (1 : RatQ) * (1 : RatQ) ^ k = 1; rw [ih, RatQ.one_mul]
  have hexpX : FPS.expFPS (FPS.X : FPS QMod) j =
      QMod.smulQ (RatQ.inv (RatQ.ofNat (fact j))) QMod.one := by
    rw [FPS.expFPS_congr h1X j, expFPS_smulQ_X_coeff (R := QMod) 1 j, h1pow j, RatQ.one_mul]; rfl
  rw [hexpX, QMod.smulQ_mul_left, QMod.one_mul]

private theorem fps_pow_smulQ (q : RatQ) (F : FPS QMod) (j : Nat) :
    FPS.Eqv (FPS.pow (FPS.smulQ q F) j) (FPS.smulQ (q ^ j) (FPS.pow F j)) := by
  induction j with
  | zero =>
    intro n
    change FPS.one n = QMod.smulQ 1 (FPS.one n)
    exact (QMod.one_smulQ _).symm
  | succ j ih =>
    refine (FPS.mul_congr (FPS.Eqv.refl _) ih).trans ?_
    refine (FPS.smulQ_mul_left _ _ _).trans ((FPS.smulQ_congr _ (FPS.smulQ_mul_right _ _ _)).trans ?_)
    intro n
    change QMod.smulQ q (QMod.smulQ (q ^ j) (FPS.pow F (j + 1) n)) =
      QMod.smulQ (q * q ^ j) (FPS.pow F (j + 1) n)
    exact (QMod.mul_smulQ q (q ^ j) _).symm

/-- Truncation of `weierstrassLog` strictly below `M`: `L_{<M}(w) = ∑_{1 ≤ m < M} L_m w^m`. -/
def weierstrassLogTrunc (M : Nat) : FPS QMod := fun n =>
  if n < M then weierstrassLog n else QMod.zero

private theorem weierstrassLogTrunc_zero_at (M : Nat) :
    weierstrassLogTrunc M 0 = QMod.zero := by
  unfold weierstrassLogTrunc
  split <;> rfl

private theorem fps_pow_eq_trunc_of_ge2 (F G : FPS QMod) (M : Nat)
    (hF0 : F 0 = QMod.zero) (hG0 : G 0 = QMod.zero)
    (hbelow : ∀ m, m < M → F m = G m) :
    ∀ j, 2 ≤ j → ∀ n, n ≤ M → FPS.pow F j n = FPS.pow G j n := by
  intro j hj
  induction j with
  | zero => exact absurd hj (by decide)
  | succ k ih =>
    cases k with
    | zero => exact absurd hj (by decide)
    | succ r =>
      intro n hn
      cases r with
      | zero =>
        -- `j = 2`: `(F^2)_n = ∑_{i=0}^n F_i F_{n-i}`, boundary terms `i=0, i=n` vanish!
        change CommQAlg.finSum (n + 1) (fun i => QMod.mul (F i) (FPS.pow F 1 (n - i))) =
            CommQAlg.finSum (n + 1) (fun i => QMod.mul (G i) (FPS.pow G 1 (n - i)))
        apply CommQAlg.finSum_congr
        intro i hi
        have hF1 : FPS.pow F 1 (n - i) = F (n - i) := FPS.mul_one F (n - i)
        have hG1 : FPS.pow G 1 (n - i) = G (n - i) := FPS.mul_one G (n - i)
        rw [hF1, hG1]
        by_cases hi0 : i = 0
        · subst hi0; rw [hF0, hG0, QMod.zero_mul, QMod.zero_mul]
        · by_cases hin : i = n
          · subst hin; rw [Nat.sub_self, hF0, hG0, QMod.mul_zero, QMod.mul_zero]
          · have hi_lt_n : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hin
            have hi_lt_M : i < M := Nat.lt_of_lt_of_le hi_lt_n hn
            have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt_n
            have hni_lt_M : n - i < M := Nat.lt_of_lt_of_le (Nat.sub_lt hn_pos (Nat.pos_of_ne_zero hi0)) hn
            rw [hbelow i hi_lt_M, hbelow (n - i) hni_lt_M]
      | succ r' =>
        -- `j = r' + 3 ≥ 3`: `(F^{j})_n = ∑_{i=0}^n F_i (F^{j-1})_{n-i}`
        change CommQAlg.finSum (n + 1) (fun i => QMod.mul (F i) (FPS.pow F (r' + 2) (n - i))) =
            CommQAlg.finSum (n + 1) (fun i => QMod.mul (G i) (FPS.pow G (r' + 2) (n - i)))
        apply CommQAlg.finSum_congr
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; rw [hF0, hG0, QMod.zero_mul, QMod.zero_mul]
        · by_cases hin : i = n
          · subst hin
            rw [Nat.sub_self, FPS.pow_vanishes_of_zero hF0 (r' + 2) 0 (Nat.succ_pos _),
                FPS.pow_vanishes_of_zero hG0 (r' + 2) 0 (Nat.succ_pos _)]
            change QMod.mul (F i) QMod.zero = QMod.mul (G i) QMod.zero
            rw [QMod.mul_zero, QMod.mul_zero]
          · have hi_lt_n : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hin
            have hi_lt_M : i < M := Nat.lt_of_lt_of_le hi_lt_n hn
            have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt_n
            have hni_le_M : n - i ≤ M := Nat.le_trans (Nat.sub_le n i) hn
            rw [hbelow i hi_lt_M, ih (Nat.le_add_left 2 r') (n - i) hni_le_M]

private theorem fps_pow_qmodIsZLoc {p : Nat} (hp : IsPrime p) (F : FPS QMod)
    (hF : ∀ n, QModIsZLoc p (F n)) (j n : Nat) :
    QModIsZLoc p (FPS.pow F j n) := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => exact qmodIsZLoc_one hp
    | succ _ => exact qmodIsZLocDiv_zero hp 0
  | succ j ih =>
    change QModIsZLoc p (CommQAlg.finSum (n + 1) (fun i => QMod.mul (F i) (FPS.pow F j (n - i))))
    apply qmodIsZLocDiv_finSum hp
    intro i _
    exact qmodIsZLocDiv_mul hp (hF i) (ih (n - i))

/-- **Exact Partition-Length Valuation Theorem (`ℓ(λ) = j ≥ 2`):**
    For EVERY prime `p ≥ 5` and EVERY partition length `2 ≤ j ≤ (p - 1) / 2`, the length-`j`
    contribution `(1 / j!) · ((-p) • L)^j_{(p-1)/2}` to `Ψ_{p, (p-1)/2}` lies in `p^j ℤ_(p)[E₂, E₄, E₆]`
    (and hence in `p² ℤ_(p)[E₂, E₄, E₆]`). -/
theorem partition_len_ge_two_p2_div {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p)
    {j : Nat} (hj2 : 2 ≤ j) (hjM : j ≤ (p - 1) / 2) :
    QModIsZLocDiv p j
      (QMod.smulQ (RatQ.inv (RatQ.ofNat (fact j)))
        (FPS.pow (FPS.smulQ (-(RatQ.ofNat p)) weierstrassLog) j ((p - 1) / 2))) := by
  let M := (p - 1) / 2
  have htrunc : FPS.pow (FPS.smulQ (-(RatQ.ofNat p)) weierstrassLog) j M =
      FPS.pow (FPS.smulQ (-(RatQ.ofNat p)) (weierstrassLogTrunc M)) j M := by
    apply fps_pow_eq_trunc_of_ge2 _ _ M
    · change QMod.smulQ _ QMod.zero = QMod.zero; exact QMod.smulQ_zero _
    · change QMod.smulQ _ (weierstrassLogTrunc M 0) = QMod.zero
      rw [weierstrassLogTrunc_zero_at, QMod.smulQ_zero]
    · intro m hm
      change QMod.smulQ _ (weierstrassLog m) = QMod.smulQ _ (if m < M then weierstrassLog m else QMod.zero)
      simp only [hm, ↓reduceIte]
    · exact hj2
    · exact Nat.le_refl M
  rw [htrunc, fps_pow_smulQ _ _ j M]
  change QModIsZLocDiv p j
    (QMod.smulQ (RatQ.inv (RatQ.ofNat (fact j)))
      (QMod.smulQ ((-(RatQ.ofNat p)) ^ j) (FPS.pow (weierstrassLogTrunc M) j M)))
  have hj_lt_p : j < p :=
    Nat.lt_of_le_of_lt hjM
      (Nat.lt_of_le_of_lt (Nat.div_le_self (p - 1) 2)
        (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h5) Nat.zero_lt_one))
  have hfac_unit : IsZLocUnit p (RatQ.ofNat (fact j)) :=
    isZLocUnit_ofNat hp (hp.not_dvd_fact_of_lt hj_lt_p)
  have hfac_inv_loc : IsZLoc p (RatQ.inv (RatQ.ofNat (fact j))) := (isZLocUnit_inv hp hfac_unit).2
  have hnegp_div : IsZLocDiv p 1 (-(RatQ.ofNat p)) :=
    isZLocDiv_neg (isZLocDiv_ofNat hp (by rw [Nat.pow_one]; exact Nat.dvd_refl p))
  have hpow_div : IsZLocDiv p j ((-(RatQ.ofNat p)) ^ j) := by
    have h := isZLocDiv_pow (j := j) hp hnegp_div
    rw [Nat.one_mul] at h
    exact h
  have htrunc_loc : ∀ n, QModIsZLoc p (weierstrassLogTrunc M n) := fun n => by
    unfold weierstrassLogTrunc
    by_cases hn : n < M
    · simp only [hn, ↓reduceIte]
      exact weierstrassLog_isZLoc_below hp h5 n hn
    · simp only [hn, ↓reduceIte]
      exact qmodIsZLocDiv_zero hp 0
  have hpow_loc : QModIsZLoc p (FPS.pow (weierstrassLogTrunc M) j M) :=
    fps_pow_qmodIsZLoc hp (weierstrassLogTrunc M) htrunc_loc j M
  apply qmodIsZLocDiv_smulQ_loc hp hfac_inv_loc
  have hres := qmodIsZLocDiv_smulQ hp hpow_div hpow_loc
  rw [Nat.add_zero] at hres
  exact hres

/-- Exact splitting of `Ψ_{p, (p-1)/2}` into `ℓ(λ) = 1` main term plus `ℓ(λ) ≥ 2` partition tail. -/
theorem psiCoeff_eq_mainTerm_add_partition_tail {p : Nat} (h5 : 5 ≤ p) :
    psiCoeff p ((p - 1) / 2) =
      QMod.add (mainTerm p)
        (CommQAlg.finSum ((p - 1) / 2 - 1)
          (fun t =>
            QMod.smulQ (RatQ.inv (RatQ.ofNat (fact (t + 2))))
              (FPS.pow (FPS.smulQ (-(RatQ.ofNat p)) weierstrassLog) (t + 2) ((p - 1) / 2)))) := by
  let M := (p - 1) / 2
  have hM2 : 2 ≤ M := nat_ge2_half_of_ge5 h5
  let A : FPS QMod := FPS.smulQ (-(RatQ.ofNat p)) weierstrassLog
  have hA0 : A 0 = QMod.zero := by
    change QMod.smulQ _ QMod.zero = QMod.zero; exact QMod.smulQ_zero _
  let term : Nat → QMod := fun j => QMod.smulQ (RatQ.inv (RatQ.ofNat (fact j))) (FPS.pow A j M)
  have hpsi : psiCoeff p M = CommQAlg.finSum (M + 1) term := by
    rw [psiCoeff_eq_exp_weierstrassLog p M]
    exact expFPS_eq_finSum_pow A hA0 M
  -- Split `finSum (M + 1) term = term 0 + term 1 + finSum (M - 1) (fun t => term (t + 2))`:
  have hsplit : ∀ k : Nat, CommQAlg.finSum (k + 2) term =
      QMod.add (QMod.add (term 0) (term 1)) (CommQAlg.finSum k (fun t => term (t + 2))) := by
    intro k
    induction k with
    | zero =>
      rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.finSum_zero]
      change QMod.add (QMod.add QMod.zero (term 0)) (term 1) = QMod.add (QMod.add (term 0) (term 1)) QMod.zero
      rw [QMod.zero_add, QMod.add_zero]
    | succ k ih =>
      have hk : (k + 1) + 2 = (k + 2) + 1 := by ac_rfl
      rw [hk, CommQAlg.finSum_succ, ih, CommQAlg.finSum_succ]
      change QMod.add (QMod.add (QMod.add (term 0) (term 1)) (CommQAlg.finSum k (fun t => term (t + 2)))) (term (k + 2)) =
          QMod.add (QMod.add (term 0) (term 1)) (QMod.add (CommQAlg.finSum k (fun t => term (t + 2))) (term (k + 2)))
      exact QMod.add_assoc _ _ _
  have hM_eq : M + 1 = (M - 1) + 2 := by
    have h1 : (M - 1) + 1 = M := Nat.sub_add_cancel (Nat.le_trans (by decide) hM2)
    calc M + 1 = ((M - 1) + 1) + 1 := by rw [h1]
      _ = (M - 1) + 2 := Nat.add_assoc (M - 1) 1 1
  rw [hpsi, hM_eq, hsplit (M - 1)]
  have ht0 : term 0 = QMod.zero := by
    change QMod.smulQ _ (FPS.one M) = QMod.zero
    cases hMe : M with
    | zero => rw [hMe] at hM2; exact absurd hM2 (by decide)
    | succ _ => exact QMod.smulQ_zero _
  have ht1 : term 1 = mainTerm p := by
    change QMod.smulQ (RatQ.inv (RatQ.ofNat 1)) (FPS.mul A FPS.one M) = mainTerm p
    have hinv1 : RatQ.inv (RatQ.ofNat 1) = 1 := by decide
    rw [hinv1, QMod.one_smulQ, FPS.mul_one A M]
    rfl
  rw [ht0, ht1, QMod.zero_add]

/-- **All-Primes `p ≥ 5` Modulo-`p²` Congruence Theorem:**
    For EVERY prime `p ≥ 5`,
    `Ψ_{p, (p-1)/2} ≡ mainTerm p  (mod p² ℤ_(p)[E₂, E₄, E₆])`. -/
theorem all_primes_p2_congruence {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    QModIsZLocDiv p 2 (QMod.sub (psiCoeff p ((p - 1) / 2)) (mainTerm p)) := by
  rw [psiCoeff_eq_mainTerm_add_partition_tail h5]
  have hcancel : ∀ a b : QMod, QMod.sub (QMod.add a b) a = b := fun a b => by
    change QMod.add (QMod.add a b) (QMod.neg a) = b
    rw [QMod.add_comm a b, QMod.add_assoc, qmod_add_neg, QMod.add_zero]
  rw [hcancel]
  apply qmodIsZLocDiv_finSum hp
  intro t ht
  have ht_le : t + 2 ≤ (p - 1) / 2 := by
    have h1 : (t + 1) + 1 ≤ ((p - 1) / 2 - 1) + 1 := Nat.add_le_add_right ht 1
    rw [Nat.sub_add_cancel (Nat.le_trans (by decide) (nat_ge2_half_of_ge5 h5)), Nat.add_assoc] at h1
    exact h1
  exact qmodIsZLocDiv_of_le (Nat.le_add_left 2 t)
    (partition_len_ge_two_p2_div hp h5 (Nat.le_add_left 2 t) ht_le)

/-! #### 4F. Exact `v_p = 0` Unit Valuation of `evalConst(Ψ_{p,(p-1)/2})` and `evalConst(mainTerm p)` -/

theorem evalConst_psiCoeff_prime_unit {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    HasPadicVal p 0 (QMod.evalConst (psiCoeff p ((p - 1) / 2))) := by
  have hodd := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  let M := (p - 1) / 2
  have hp_eq : 2 * M + 1 = p := nat_two_mul_half_sub_one_add_one hodd
  change HasPadicVal p 0 (QMod.evalConst (psiCoeff p M))
  rw [hasPadicVal_zero_iff_isZLocUnit]
  have hval : QMod.evalConst (psiCoeff p M) =
      altSign M * RatQ.ofNat (binomNat (2 * M) M) * RatQ.inv (RatQ.ofNat (16 ^ M)) := by
    rw [← hp_eq]; exact evalConst_psiCoeff_odd_all_n M
  rw [hval]
  have hbin_ndvd : ¬ (p ∣ binomNat (2 * M) M) := by
    intro hdiv
    have hmul := binomNat_mul_fact (2 * M) M (Nat.le_mul_of_pos_left M (by decide))
    have hfact_dvd : p ∣ fact (2 * M) := by
      rw [← hmul]
      exact Nat.dvd_mul_right_of_dvd hdiv _
    have h2M_lt : 2 * M < p := by rw [← hp_eq]; exact Nat.lt_succ_self (2 * M)
    exact hp.not_dvd_fact_of_lt h2M_lt hfact_dvd
  have h16_ndvd : ¬ (p ∣ 16 ^ M) := hp.not_dvd_pow (hp.not_dvd_16_of_ge5 h5)
  exact isZLocUnit_mul hp
    (isZLocUnit_mul hp (isZLocUnit_altSign hp M) (isZLocUnit_ofNat hp hbin_ndvd))
    (isZLocUnit_inv hp (isZLocUnit_ofNat hp h16_ndvd))

theorem evalConst_weightProj_masterFormula_prime_val {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p)
    (r : RatQ) :
    HasPadicVal p (-1) (QMod.evalConst (QMod.weightProj (p - 1) (masterFormula r p))) := by
  have hodd := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  let M := (p - 1) / 2
  have hp_eq : 2 * M + 1 = p := nat_two_mul_half_sub_one_add_one hodd
  have h2M : 2 * M = p - 1 := nat_two_mul_half_sub_one hodd
  rw [← h2M, ← hp_eq, weightProj_top_masterFormula_odd r M, QMod.evalConst_smulQ, hp_eq]
  exact hasPadicVal_neg_one_of_inv_prime_mul_unit hp
    ((hasPadicVal_zero_iff_isZLocUnit p _).mp (evalConst_psiCoeff_prime_unit hp h5))

theorem evalConst_mainTerm_prime_unit {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    HasPadicVal p 0 (QMod.evalConst (mainTerm p)) := by
  rw [hasPadicVal_zero_iff_isZLocUnit]
  have hpsi_unit : IsZLocUnit p (QMod.evalConst (psiCoeff p ((p - 1) / 2))) :=
    (hasPadicVal_zero_iff_isZLocUnit p _).mp (evalConst_psiCoeff_prime_unit hp h5)
  have hsub_div : IsZLocDiv p 1
      (QMod.evalConst (psiCoeff p ((p - 1) / 2)) - QMod.evalConst (mainTerm p)) := by
    have heq : QMod.evalConst (psiCoeff p ((p - 1) / 2)) - QMod.evalConst (mainTerm p) =
        QMod.evalConst (QMod.sub (psiCoeff p ((p - 1) / 2)) (mainTerm p)) := by
      change _ + (-(QMod.evalConst (mainTerm p))) =
        QMod.evalConst (QMod.add (psiCoeff p ((p - 1) / 2)) (QMod.neg (mainTerm p)))
      rw [QMod.evalConst_add, qmod_neg_eq_smulQ, QMod.evalConst_smulQ, RatQ.neg_mul, RatQ.one_mul]
    rw [heq]
    exact isZLocDiv_of_le (by decide) (evalConst_isZLocDiv hp (all_primes_p2_congruence hp h5))
  exact isZLocUnit_of_sub_isZLocDiv hp hpsi_unit hsub_div

/-! #### 4G. Constructive Kaneko–Zagier `E₂`-Reduction and All-Primes `+2` Cusp-vs-Eisenstein Valuation Gap -/

/-- Upper bound `deg_{E₂}(f) ≤ d` on the `E₂`-degree of `f ∈ ℚ[E₂, E₄, E₆]`. -/
def E2DegLe (d : Nat) (f : QMod) : Prop :=
  ∀ a b c : Nat, QMod.coeff f (a, b, c) ≠ 0 → a ≤ d

theorem e2DegLe_zero_iff_isHolomorphic (f : QMod) :
    E2DegLe 0 f ↔ IsHolomorphic f := by
  constructor
  · intro h a b c hne; exact Nat.eq_zero_of_le_zero (h a b c hne)
  · intro h a b c hne; rw [h a b c hne]; exact Nat.le_refl 0

theorem e2DegLe_of_isHomog {w : Nat} {f : QMod} (hf : QMod.isHomog w f) :
    E2DegLe (w / 2) f := fun a b c hne => by
  have hw := hf (a, b, c) hne
  unfold monWeight at hw
  dsimp only at hw
  have h2a : 2 * a ≤ w := by
    rw [← hw]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hdiv := Nat.div_le_div_right (c := 2) h2a
  rw [nat_two_mul_div] at hdiv
  exact hdiv

private theorem qmod_E2_mul_E2 : QMod.mul QMod.E2 QMod.E2 = QMod.mono (2, 0, 0) 1 := by decide
private theorem qmod_E4_mono : QMod.E4 = QMod.mono (0, 1, 0) 1 := by decide
private theorem qmod_E2_mul_E4 : QMod.mul QMod.E2 QMod.E4 = QMod.mono (1, 1, 0) 1 := by decide
private theorem qmod_E6_mono : QMod.E6 = QMod.mono (0, 0, 1) 1 := by decide
private theorem qmod_E2_mul_E6 : QMod.mul QMod.E2 QMod.E6 = QMod.mono (1, 0, 1) 1 := by decide
private theorem qmod_E4_mul_E4 : QMod.mul QMod.E4 QMod.E4 = QMod.mono (0, 2, 0) 1 := by decide

/-- Leading `E₂`-degree action of `θ` on a monomial `(a, b, c)`:
    for every `(a', b', c')` with `a' ≥ a + 1`,
    `coeff (θ (E₂^a E₄^b E₆^c)) (a', b', c') = if (a', b', c') = (a + 1, b, c) then (a + 4b + 6c)/12 else 0`. -/
theorem coeff_thetaMono_ge (a b c a' b' c' : Nat) (hge : a + 1 ≤ a') :
    QMod.coeff (QMod.thetaMono (a, b, c)) (a', b', c') =
      if (a + 1, b, c) = (a', b', c') then RatQ.ofNat (a + 4 * b + 6 * c) * RatQ.ofFrac 1 12 else 0 := by
  let t1 : QMod := match a with
    | 0 => QMod.zero
    | a₀ + 1 => QMod.smulQ (RatQ.ofNat (a₀ + 1)) (QMod.mul (QMod.mono (a₀, b, c) 1) QMod.dE2)
  let t2 : QMod := match b with
    | 0 => QMod.zero
    | b₀ + 1 => QMod.smulQ (RatQ.ofNat (b₀ + 1)) (QMod.mul (QMod.mono (a, b₀, c) 1) QMod.dE4)
  let t3 : QMod := match c with
    | 0 => QMod.zero
    | c₀ + 1 => QMod.smulQ (RatQ.ofNat (c₀ + 1)) (QMod.mul (QMod.mono (a, b, c₀) 1) QMod.dE6)
  have hdef : QMod.thetaMono (a, b, c) = QMod.add (QMod.add t1 t2) t3 := by
    unfold QMod.thetaMono; cases a <;> cases b <;> cases c <;> rfl
  rw [hdef, QMod.coeff_add, QMod.coeff_add]
  have ht1 : QMod.coeff t1 (a', b', c') =
      if (a + 1, b, c) = (a', b', c') then RatQ.ofNat a * RatQ.ofFrac 1 12 else 0 := by
    dsimp only [t1]
    cases a with
    | zero =>
      rw [QMod.coeff_zero]
      split
      · change (0 : RatQ) = 0 * _; exact (RatQ.zero_mul _).symm
      · rfl
    | succ a₀ =>
      dsimp only
      unfold QMod.dE2
      rw [qmod_E2_mul_E2, qmod_E4_mono, QMod.smulQ_mul_right, ← QMod.mul_smulQ]
      change QMod.coeff
        (QMod.smulQ (RatQ.ofNat (a₀ + 1) * RatQ.ofFrac 1 12)
          (QMod.mul (QMod.mono (a₀, b, c) 1)
            (QMod.add (QMod.mono (2, 0, 0) 1) (QMod.neg (QMod.mono (0, 1, 0) 1)))))
        (a', b', c') = _
      rw [QMod.left_distrib, QMod.mono_mul_mono, qmod_neg_eq_smulQ, QMod.smulQ_mul_right,
          QMod.mono_mul_mono, QMod.coeff_smulQ, QMod.coeff_add, QMod.coeff_smulQ,
          QMod.coeff_mono, QMod.coeff_mono]
      have hne2 : monAdd (a₀, b, c) (0, 1, 0) ≠ (a', b', c') := by
        intro h; injection h with h1 _; dsimp only at h1
        have hlt : a' < a₀ + 1 + 1 := by
          rw [← h1, Nat.add_zero]; exact Nat.lt_trans (Nat.lt_succ_self a₀) (Nat.lt_succ_self (a₀ + 1))
        exact Nat.not_lt_of_ge hge hlt
      have hadd1 : monAdd (a₀, b, c) (2, 0, 0) = (a₀ + 1 + 1, b, c) := rfl
      rw [hadd1]
      simp only [hne2, ↓reduceIte, RatQ.mul_zero, RatQ.add_zero]
      split
      · exact RatQ.mul_one _
      · exact RatQ.mul_zero _
  have ht2 : QMod.coeff t2 (a', b', c') =
      if (a + 1, b, c) = (a', b', c') then RatQ.ofNat (4 * b) * RatQ.ofFrac 1 12 else 0 := by
    dsimp only [t2]
    cases b with
    | zero =>
      rw [QMod.coeff_zero]
      split
      · change (0 : RatQ) = 0 * _; exact (RatQ.zero_mul _).symm
      · rfl
    | succ b₀ =>
      dsimp only
      unfold QMod.dE4
      rw [qmod_E2_mul_E4, qmod_E6_mono, QMod.smulQ_mul_right, ← QMod.mul_smulQ]
      change QMod.coeff
        (QMod.smulQ (RatQ.ofNat (b₀ + 1) * RatQ.ofFrac 1 3)
          (QMod.mul (QMod.mono (a, b₀, c) 1)
            (QMod.add (QMod.mono (1, 1, 0) 1) (QMod.neg (QMod.mono (0, 0, 1) 1)))))
        (a', b', c') = _
      rw [QMod.left_distrib, QMod.mono_mul_mono, qmod_neg_eq_smulQ, QMod.smulQ_mul_right,
          QMod.mono_mul_mono, QMod.coeff_smulQ, QMod.coeff_add, QMod.coeff_smulQ,
          QMod.coeff_mono, QMod.coeff_mono]
      have hne2 : monAdd (a, b₀, c) (0, 0, 1) ≠ (a', b', c') := by
        intro h; injection h with h1 _; dsimp only at h1
        have hlt : a' < a + 1 := by rw [← h1, Nat.add_zero]; exact Nat.lt_succ_self a
        exact Nat.not_lt_of_ge hge hlt
      have hadd1 : monAdd (a, b₀, c) (1, 1, 0) = (a + 1, b₀ + 1, c) := rfl
      rw [hadd1]
      simp only [hne2, ↓reduceIte, RatQ.mul_zero, RatQ.add_zero]
      split
      · rw [RatQ.mul_one, RatQ.ofNat_mul 4 (b₀ + 1), RatQ.mul_comm (RatQ.ofNat 4), RatQ.mul_assoc]
        have h412 : RatQ.ofNat 4 * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 3 := by decide
        rw [h412]
      · exact RatQ.mul_zero _
  have ht3 : QMod.coeff t3 (a', b', c') =
      if (a + 1, b, c) = (a', b', c') then RatQ.ofNat (6 * c) * RatQ.ofFrac 1 12 else 0 := by
    dsimp only [t3]
    cases c with
    | zero =>
      rw [QMod.coeff_zero]
      split
      · change (0 : RatQ) = 0 * _; exact (RatQ.zero_mul _).symm
      · rfl
    | succ c₀ =>
      dsimp only
      unfold QMod.dE6
      rw [qmod_E2_mul_E6, qmod_E4_mul_E4, QMod.smulQ_mul_right, ← QMod.mul_smulQ]
      change QMod.coeff
        (QMod.smulQ (RatQ.ofNat (c₀ + 1) * RatQ.ofFrac 1 2)
          (QMod.mul (QMod.mono (a, b, c₀) 1)
            (QMod.add (QMod.mono (1, 0, 1) 1) (QMod.neg (QMod.mono (0, 2, 0) 1)))))
        (a', b', c') = _
      rw [QMod.left_distrib, QMod.mono_mul_mono, qmod_neg_eq_smulQ, QMod.smulQ_mul_right,
          QMod.mono_mul_mono, QMod.coeff_smulQ, QMod.coeff_add, QMod.coeff_smulQ,
          QMod.coeff_mono, QMod.coeff_mono]
      have hne2 : monAdd (a, b, c₀) (0, 2, 0) ≠ (a', b', c') := by
        intro h; injection h with h1 _; dsimp only at h1
        have hlt : a' < a + 1 := by rw [← h1, Nat.add_zero]; exact Nat.lt_succ_self a
        exact Nat.not_lt_of_ge hge hlt
      have hadd1 : monAdd (a, b, c₀) (1, 0, 1) = (a + 1, b, c₀ + 1) := rfl
      rw [hadd1]
      simp only [hne2, ↓reduceIte, RatQ.mul_zero, RatQ.add_zero]
      split
      · rw [RatQ.mul_one, RatQ.ofNat_mul 6 (c₀ + 1), RatQ.mul_comm (RatQ.ofNat 6), RatQ.mul_assoc]
        have h612 : RatQ.ofNat 6 * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 2 := by decide
        rw [h612]
      · exact RatQ.mul_zero _
  rw [ht1, ht2, ht3]
  split
  · rw [← RatQ.right_distrib, ← RatQ.right_distrib, ← RatQ.ofNat_add, ← RatQ.ofNat_add]
  · rw [RatQ.add_zero, RatQ.add_zero]

/-- Extract the exact `E₂`-degree-`d` layer of `l` lowered to `E₂`-degree `d - 1` and scaled by `scale`. -/
private def extractE2Layer (d : Nat) (scale : RatQ) : List (Mon × RatQ) → QMod
  | [] => QMod.zero
  | ((a, b, c), q) :: rest =>
    if a = d then
      QMod.add (QMod.mono (d - 1, b, c) (q * scale)) (extractE2Layer d scale rest)
    else
      extractE2Layer d scale rest

private theorem extractE2Layer_isHomog {w d : Nat} (hd : 1 ≤ d) (_hw : 2 ≤ w) (scale : RatQ)
    {l : List (Mon × RatQ)} (hc : isCanon l = true)
    (hlw : ∀ m, coeffList l m ≠ 0 → monWeight m = w) :
    QMod.isHomog (w - 2) (extractE2Layer d scale l) := by
  induction l with
  | nil => exact QMod.isHomog_zero _
  | cons t rest ih =>
    rcases t with ⟨⟨a, b, c⟩, q⟩
    have hgt := isCanon_allGt hc
    have hqne := isCanon_head_ne_zero hc
    have hmw : monWeight (a, b, c) = w := by
      apply hlw (a, b, c)
      unfold coeffList
      simp only [↓reduceIte, coeffList_zero_of_allGt hgt _ (Or.inl rfl), RatQ.add_zero]
      exact hqne
    have hrest_w : ∀ m', coeffList rest m' ≠ 0 → monWeight m' = w := fun m' hm' => by
      apply hlw m'
      by_cases heq : (a, b, c) = m'
      · subst heq; rw [coeffList_zero_of_allGt hgt _ (Or.inl rfl)] at hm'; exact False.elim (hm' rfl)
      · unfold coeffList; simp only [heq, ↓reduceIte]; exact hm'
    unfold extractE2Layer
    split
    · rename_i had; subst had
      apply QMod.isHomog_add
      · have hw_low : monWeight (a - 1, b, c) = w - 2 := by
          unfold monWeight at hmw ⊢; dsimp only at hmw ⊢
          have ha_eq : 2 * a = 2 * (a - 1) + 2 := by
            conv => lhs; rw [← Nat.sub_add_cancel hd]
            rw [Nat.mul_succ]
          have hw_eq : (2 * (a - 1) + 4 * b + 6 * c) + 2 = w := by
            rw [← hmw, ha_eq]; ac_rfl
          rw [← hw_eq, Nat.add_sub_cancel]
        rw [← hw_low]
        exact QMod.isHomog_mono _ _
      · exact ih (isCanon_tail hc) hrest_w
    · exact ih (isCanon_tail hc) hrest_w

private theorem extractE2Layer_isZLocDiv {p k d : Nat} (hp : IsPrime p) {scale : RatQ}
    (hscale : IsZLoc p scale) {l : List (Mon × RatQ)} (hc : isCanon l = true)
    (hdiv : ∀ m, IsZLocDiv p k (coeffList l m)) :
    QModIsZLocDiv p k (extractE2Layer d scale l) := by
  induction l with
  | nil => exact qmodIsZLocDiv_zero hp k
  | cons t rest ih =>
    rcases t with ⟨⟨a, b, c⟩, q⟩
    rcases coeffList_isZLocDiv_head_tail hc hdiv with ⟨hq_div, hrest_div⟩
    unfold extractE2Layer
    split
    · apply qmodIsZLocDiv_add hp
      · have hmul := isZLocDiv_mul hp hq_div ((isZLocDiv_zero_iff_isZLoc p scale).mpr hscale)
        rw [Nat.add_zero] at hmul
        exact qmodIsZLocDiv_mono hp _ hmul
      · exact ih (isCanon_tail hc) hrest_div
    · exact ih (isCanon_tail hc) hrest_div

private theorem coeff_theta_extractE2Layer_ge {w d : Nat} (hd : 1 ≤ d) (hdw : d + 2 ≤ w)
    {l : List (Mon × RatQ)} (hc : isCanon l = true)
    (hlw : ∀ m, coeffList l m ≠ 0 → monWeight m = w)
    (a' b' c' : Nat) (hge : d ≤ a') :
    QMod.coeff (QMod.theta (extractE2Layer d (RatQ.inv (RatQ.ofNat (w - 1 - d) * RatQ.ofFrac 1 12)) l))
      (a', b', c') =
      if a' = d then coeffList l (a', b', c') else 0 := by
  let piv := RatQ.ofNat (w - 1 - d) * RatQ.ofFrac 1 12
  have hpiv_ne : piv ≠ 0 := by
    intro h0
    have h12 : RatQ.ofFrac 1 12 ≠ 0 := by decide
    have hpos : 0 < w - 1 - d := by
      rw [Nat.sub_sub]
      exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by rw [Nat.add_comm 1 d]; exact Nat.lt_succ_self (d + 1)) hdw)
    have hnum_ne : RatQ.ofNat (w - 1 - d) ≠ 0 := RatQ.ofNat_ne_zero hpos
    have hinv := congrArg (· * RatQ.inv (RatQ.ofFrac 1 12)) h0
    rw [RatQ.mul_assoc, RatQ.mul_inv_cancel _ h12, RatQ.mul_one, RatQ.zero_mul] at hinv
    exact hnum_ne hinv
  have hpiv_cancel : piv * RatQ.inv piv = 1 := RatQ.mul_inv_cancel piv hpiv_ne
  induction l with
  | nil =>
    have htz : QMod.theta QMod.zero = QMod.zero := by decide
    change QMod.coeff (QMod.theta QMod.zero) (a', b', c') = if a' = d then 0 else 0
    rw [htz, QMod.coeff_zero]; split <;> rfl
  | cons t rest ih =>
    rcases t with ⟨⟨a, b, c⟩, q⟩
    have hgt := isCanon_allGt hc
    have hqne := isCanon_head_ne_zero hc
    have hmw : monWeight (a, b, c) = w := by
      apply hlw (a, b, c)
      unfold coeffList
      simp only [↓reduceIte, coeffList_zero_of_allGt hgt _ (Or.inl rfl), RatQ.add_zero]
      exact hqne
    have hrest_w : ∀ m', coeffList rest m' ≠ 0 → monWeight m' = w := fun m' hm' => by
      apply hlw m'
      by_cases heq : (a, b, c) = m'
      · subst heq; rw [coeffList_zero_of_allGt hgt _ (Or.inl rfl)] at hm'; exact False.elim (hm' rfl)
      · unfold coeffList; simp only [heq, ↓reduceIte]; exact hm'
    have hih := ih (isCanon_tail hc) hrest_w
    unfold extractE2Layer
    by_cases had : a = d
    · simp only [had, ↓reduceIte]
      rw [QMod.theta_add, QMod.coeff_add, hih]
      -- Compute `coeff (theta (mono (d - 1, b, c) (q * inv piv))) (a', b', c')`:
      have hmono_smul : QMod.mono (d - 1, b, c) (q * RatQ.inv piv) =
          QMod.smulQ (q * RatQ.inv piv) (QMod.mono (d - 1, b, c) 1) := by
        apply QMod.ext_coeff; intro m
        rw [QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
        split
        · exact (RatQ.mul_one _).symm
        · exact (RatQ.mul_zero _).symm
      have htheta_mono1 : QMod.theta (QMod.mono (d - 1, b, c) 1) = QMod.thetaMono (d - 1, b, c) := by
        have h1ne : (1 : RatQ) ≠ 0 := by decide
        have h1 : QMod.mono (d - 1, b, c) 1 = ⟨[((d - 1, b, c), 1)], decide_eq_true h1ne⟩ := by
          unfold QMod.mono; split
          · rename_i h; exact False.elim (h1ne h)
          · rfl
        rw [h1]
        change QMod.add (QMod.smulQ 1 (QMod.thetaMono (d - 1, b, c))) QMod.zero = QMod.thetaMono (d - 1, b, c)
        rw [QMod.one_smulQ, QMod.add_zero]
      have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
      rw [hmono_smul, QMod.theta_smulQ, htheta_mono1, QMod.coeff_smulQ,
          coeff_thetaMono_ge (d - 1) b c a' b' c' (by rw [hd1]; exact hge)]
      have hlin : (d - 1) + 4 * b + 6 * c = w - 1 - d := by
        unfold monWeight at hmw; dsimp only at hmw
        have h2d : 2 * d = (d - 1) + (1 + d) := by
          rw [Nat.two_mul]
          calc d + d = ((d - 1) + 1) + d := by rw [hd1]
            _ = (d - 1) + (1 + d) := Nat.add_assoc (d - 1) 1 d
        have hw_eq : ((d - 1) + 4 * b + 6 * c) + (1 + d) = w := by
          rw [had] at hmw
          rw [← hmw, h2d]; ac_rfl
        rw [Nat.sub_sub, ← hw_eq, Nat.add_sub_cancel]
      rw [hd1, hlin]
      by_cases ha'd : a' = d
      · simp only [ha'd, ↓reduceIte]
        conv => rhs; unfold coeffList
        by_cases hmeq : (d, b, c) = (d, b', c')
        · simp only [hmeq, ↓reduceIte]
          change (q * RatQ.inv piv) * piv + coeffList rest (d, b', c') =
              q + coeffList rest (d, b', c')
          rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv piv) piv, hpiv_cancel, RatQ.mul_one]
        · simp only [hmeq, ↓reduceIte, RatQ.mul_zero, RatQ.zero_add]
      · have hne_t : (d, b, c) ≠ (a', b', c') := by intro h; injection h with h1 _; exact ha'd h1.symm
        simp only [ha'd, hne_t, ↓reduceIte, RatQ.mul_zero, RatQ.add_zero]
    · simp only [had, ↓reduceIte]
      rw [hih]
      by_cases ha'd : a' = d
      · simp only [ha'd, ↓reduceIte]
        conv => rhs; unfold coeffList
        have hne_t : (a, b, c) ≠ (d, b', c') := by intro h; injection h with h1 _; exact had h1
        simp only [hne_t, ↓reduceIte]
      · simp only [ha'd, ↓reduceIte]

/-- **Constructive Kaneko–Zagier `E₂`-Reduction Modulo `p^k` (All Primes `p ≥ 5`):**
    For EVERY prime `p ≥ 5`, EVERY `k : Nat`, and EVERY homogeneous weight-`(p-1)` quasimodular
    form `F ∈ p^k ℤ_(p)[E₂, E₄, E₆]`, there exist `R, P ∈ QMod` such that:
    - `F = R + θ(P)`,
    - `R` is holomorphic, homogeneous of weight `p - 1`, and `R ∈ p^k ℤ_(p)[E₂, E₄, E₆]`,
    - `P` is homogeneous of weight `p - 3` and `P ∈ p^k ℤ_(p)[E₂, E₄, E₆]`. -/
theorem kaneko_zagier_pk_splitting {p k : Nat} (hp : IsPrime p) (h5 : 5 ≤ p)
    {F : QMod} (hFh : QMod.isHomog (p - 1) F) (hFdiv : QModIsZLocDiv p k F) :
    ∃ R P : QMod,
      F = QMod.add R (QMod.theta P) ∧
      IsHolomorphic R ∧ QMod.isHomog (p - 1) R ∧ QModIsZLocDiv p k R ∧
      QMod.isHomog (p - 3) P ∧ QModIsZLocDiv p k P := by
  have hodd := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  have hM2 := nat_ge2_half_of_ge5 h5
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) h5
  have hstep : ∀ d : Nat, d ≤ (p - 1) / 2 →
      ∀ G : QMod, QMod.isHomog (p - 1) G → QModIsZLocDiv p k G → E2DegLe d G →
      ∃ R P : QMod,
        G = QMod.add R (QMod.theta P) ∧
        IsHolomorphic R ∧ QMod.isHomog (p - 1) R ∧ QModIsZLocDiv p k R ∧
        QMod.isHomog (p - 3) P ∧ QModIsZLocDiv p k P := by
    intro d
    induction d with
    | zero =>
      intro _ G hGh hGdiv hGdeg
      refine ⟨G, QMod.zero, ?_, (e2DegLe_zero_iff_isHolomorphic G).mp hGdeg, hGh, hGdiv,
        QMod.isHomog_zero _, qmodIsZLocDiv_zero hp k⟩
      have htz : QMod.theta QMod.zero = QMod.zero := by decide
      rw [htz, QMod.add_zero]
    | succ d ih =>
      intro hd G hGh hGdiv hGdeg
      have hdw : (d + 1) + 2 ≤ p - 1 := by
        rw [← nat_two_mul_half_sub_one hodd, Nat.two_mul]
        exact Nat.add_le_add hd hM2
      have hpiv_pos : 0 < p - 1 - 1 - (d + 1) := by
        rw [Nat.sub_sub (p - 1) 1 (d + 1)]
        exact Nat.sub_pos_of_lt
          (Nat.lt_of_lt_of_le (by rw [Nat.add_comm 1 (d + 1)]; exact Nat.lt_succ_self ((d + 1) + 1)) hdw)
      have hpiv_lt : p - 1 - 1 - (d + 1) < p :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp_pos Nat.zero_lt_one))
      let piv := RatQ.ofNat (p - 1 - 1 - (d + 1)) * RatQ.ofFrac 1 12
      let scale := RatQ.inv piv
      have hpiv_unit : IsZLocUnit p piv :=
        isZLocUnit_mul hp
          (isZLocUnit_ofNat hp (IsPrime.not_dvd_of_lt_pos hpiv_pos hpiv_lt))
          (isZLocUnit_ofFrac hp (by decide) (hp.not_dvd_12_of_ge5 h5)
            (IsPrime.not_dvd_of_lt_pos Nat.zero_lt_one (Nat.lt_of_lt_of_le (by decide) hp.1)))
      have hscale_loc : IsZLoc p scale := (isZLocUnit_inv hp hpiv_unit).2
      let P1 := extractE2Layer (d + 1) scale G.terms
      have hP1h : QMod.isHomog (p - 3) P1 := by
        have h := extractE2Layer_isHomog (w := p - 1) (d := d + 1)
          (Nat.succ_pos d) (Nat.le_trans (by decide) (Nat.sub_le_sub_right h5 1)) scale G.canon hGh
        have hsub : p - 1 - 2 = p - 3 := Nat.sub_sub p 1 2
        rw [hsub] at h; exact h
      have hP1div : QModIsZLocDiv p k P1 :=
        extractE2Layer_isZLocDiv hp hscale_loc G.canon hGdiv
      let G' := QMod.sub G (QMod.theta P1)
      have hG'h : QMod.isHomog (p - 1) G' := by
        apply QMod.isHomog_add hGh
        apply QMod.isHomog_neg
        have h := QMod.isHomog_theta hP1h
        have hadd : p - 3 + 2 = p - 1 := nat_sub_three_add_two (Nat.le_trans (by decide) h5)
        rw [hadd] at h; exact h
      have hG'div : QModIsZLocDiv p k G' :=
        qmodIsZLocDiv_sub hp hGdiv (theta_isZLocDiv hp h5 hP1div)
      have hG'deg : E2DegLe d G' := fun a' b' c' hne => by
        by_cases hle : a' ≤ d
        · exact hle
        · exfalso
          apply hne
          dsimp only [G']
          unfold QMod.sub
          rw [QMod.coeff_add, QMod.coeff_neg]
          rw [coeff_theta_extractE2Layer_ge (w := p - 1) (d := d + 1)
                (Nat.succ_pos d) hdw G.canon hGh a' b' c' (Nat.succ_le_of_lt (Nat.lt_of_not_ge hle))]
          by_cases ha' : a' = d + 1
          · simp only [ha', ↓reduceIte]
            exact RatQ.add_neg_cancel _
          · simp only [ha', ↓reduceIte, RatQ.neg_zero, RatQ.add_zero]
            by_cases h0 : QMod.coeff G (a', b', c') = 0
            · exact h0
            · have hbad := hGdeg a' b' c' h0
              exact False.elim (hle (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hbad ha')))
      rcases ih (Nat.le_trans (Nat.le_succ d) hd) G' hG'h hG'div hG'deg with ⟨R, P2, hEq', hRhol, hRh, hRdiv, hP2h, hP2div⟩
      refine ⟨R, QMod.add P2 P1, ?_, hRhol, hRh, hRdiv,
        QMod.isHomog_add hP2h hP1h, qmodIsZLocDiv_add hp hP2div hP1div⟩
      rw [QMod.theta_add, ← QMod.add_assoc, ← hEq']
      change G = QMod.add (QMod.add G (QMod.neg (QMod.theta P1))) (QMod.theta P1)
      rw [QMod.add_assoc, qmod_neg_add, QMod.add_zero]
  exact hstep ((p - 1) / 2) (Nat.le_refl _) F hFh hFdiv (e2DegLe_of_isHomog hFh)

/-- **All-Primes `p ≥ 5` Kaneko–Zagier Eisenstein + Cusp + `θ(P)` Decomposition & `+2` `p`-adic Gap:**
    For EVERY prime `p ≥ 5`, there exist:
    - a normalized holomorphic weight-`(p-1)` Eisenstein form `E_norm` (`evalConst E_norm = 1`, `E_norm ∈ ℤ_(p)[E₄, E₆]`),
    - exact scalar `a_E_psi = evalConst(Ψ_{p,(p-1)/2}) = (-1)^{(p-1)/2} C(p-1, (p-1)/2) / 16^{(p-1)/2}` with **`v_p(a_E_psi) = 0`**,
    - a true holomorphic weight-`(p-1)` **cusp form** `C_cusp` (`evalConst C_cusp = 0`) with **`C_cusp ∈ p² ℤ_(p)[E₄, E₆]`**,
    - a homogeneous weight-`(p-3)` quasimodular form `P` with **`P ∈ p² ℤ_(p)[E₂, E₄, E₆]`**,
    such that `Ψ_{p, (p-1)/2} = a_E_psi • E_norm + C_cusp + θ(P)`!

    Consequently, on `weightProj (p - 1) (masterFormula r p) = (1 / p) • Ψ_{p, (p-1)/2}`
    (for EVERY `r ∈ ℚ`), the Eisenstein coefficient has `v_p(a_E) = -1` while both the cusp piece
    `(1/p) • C_cusp` and derivative piece `(1/p) • P` lie in `p ℤ_(p)[E₂, E₄, E₆]` (`v_p ≥ +1`) —
    an exact `≥ +2` `p`-adic cusp-vs-Eisenstein valuation gap for ALL primes `p ≥ 5`! -/
theorem all_primes_cusp_eisenstein_p2_gap {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    ∃ (E_norm C_cusp P : QMod) (a_E_psi : RatQ),
      psiCoeff p ((p - 1) / 2) = QMod.add (QMod.add (QMod.smulQ a_E_psi E_norm) C_cusp) (QMod.theta P) ∧
      IsHolomorphic E_norm ∧ QMod.isHomog (p - 1) E_norm ∧ QMod.evalConst E_norm = 1 ∧ QModIsZLoc p E_norm ∧
      a_E_psi = QMod.evalConst (psiCoeff p ((p - 1) / 2)) ∧ HasPadicVal p 0 a_E_psi ∧
      IsHolomorphic C_cusp ∧ QMod.isHomog (p - 1) C_cusp ∧ QMod.evalConst C_cusp = 0 ∧ QModIsZLocDiv p 2 C_cusp ∧
      QMod.isHomog (p - 3) P ∧ QModIsZLocDiv p 2 P := by
  have hodd := hp.odd_of_ge3 (Nat.le_trans (by decide) h5)
  let M := (p - 1) / 2
  have h2M : 2 * M = p - 1 := nat_two_mul_half_sub_one hodd
  let F := QMod.sub (psiCoeff p M) (mainTerm p)
  have hFh : QMod.isHomog (p - 1) F := by
    apply QMod.isHomog_add
    · rw [← h2M]; exact psiCoeff_isHomog p M
    · exact QMod.isHomog_neg (mainTerm_isHomog hp h5)
  have hFdiv : QModIsZLocDiv p 2 F := all_primes_p2_congruence hp h5
  rcases kaneko_zagier_pk_splitting hp h5 hFh hFdiv with
    ⟨R, P, hFeq, hRhol, hRh, hRdiv, hPh, hPdiv⟩
  let u := QMod.evalConst (mainTerm p)
  have hu_unit : IsZLocUnit p u :=
    (hasPadicVal_zero_iff_isZLocUnit p u).mp (evalConst_mainTerm_prime_unit hp h5)
  have hu_ne : u ≠ 0 := by
    intro h0; apply hu_unit.1; rw [h0]; exact Nat.dvd_zero p
  let E_norm := QMod.smulQ (RatQ.inv u) (mainTerm p)
  have hE_hol : IsHolomorphic E_norm := isHolomorphic_smulQ _ (mainTerm_isHolomorphic h5)
  have hE_hom : QMod.isHomog (p - 1) E_norm := QMod.isHomog_smulQ _ (mainTerm_isHomog hp h5)
  have hE_const : QMod.evalConst E_norm = 1 := by
    dsimp only [E_norm]; rw [QMod.evalConst_smulQ]; exact RatQ.inv_mul_cancel u hu_ne
  have hE_loc : QModIsZLoc p E_norm :=
    qmodIsZLocDiv_smulQ_loc hp (isZLocUnit_inv hp hu_unit).2 (mainTerm_isZLoc hp h5)
  let cR := QMod.evalConst R
  have hcR_div : IsZLocDiv p 2 cR := evalConst_isZLocDiv hp hRdiv
  let a_E_psi := u + cR
  let C_cusp := QMod.sub R (QMod.smulQ cR E_norm)
  have hC_hol : IsHolomorphic C_cusp :=
    isHolomorphic_sub hRhol (isHolomorphic_smulQ _ hE_hol)
  have hC_hom : QMod.isHomog (p - 1) C_cusp :=
    QMod.isHomog_add hRh (QMod.isHomog_neg (QMod.isHomog_smulQ _ hE_hom))
  have hC_const : QMod.evalConst C_cusp = 0 := by
    change QMod.evalConst (QMod.add R (QMod.neg (QMod.smulQ cR E_norm))) = 0
    rw [QMod.evalConst_add, qmod_neg_eq_smulQ, QMod.evalConst_smulQ, QMod.evalConst_smulQ,
        hE_const, RatQ.mul_one, RatQ.neg_mul, RatQ.one_mul, RatQ.add_neg_cancel]
  have hC_div : QModIsZLocDiv p 2 C_cusp := by
    have hsm := qmodIsZLocDiv_smulQ hp hcR_div hE_loc
    rw [Nat.add_zero] at hsm
    exact qmodIsZLocDiv_sub hp hRdiv hsm
  have hpsi_eq : psiCoeff p M = QMod.add (QMod.add (QMod.smulQ a_E_psi E_norm) C_cusp) (QMod.theta P) := by
    have h1 : psiCoeff p M = QMod.add (mainTerm p) F := by
      change psiCoeff p M = QMod.add (mainTerm p) (QMod.add (psiCoeff p M) (QMod.neg (mainTerm p)))
      rw [QMod.add_comm (psiCoeff p M), ← QMod.add_assoc, qmod_add_neg, QMod.zero_add]
    have h2 : QMod.add (QMod.smulQ a_E_psi E_norm) C_cusp = QMod.add (mainTerm p) R := by
      dsimp only [a_E_psi, C_cusp]
      rw [QMod.add_smulQ]
      have huE : QMod.smulQ u E_norm = mainTerm p := by
        dsimp only [E_norm]
        rw [← QMod.mul_smulQ, RatQ.mul_inv_cancel u hu_ne, QMod.one_smulQ]
      rw [huE]
      change QMod.add (QMod.add (mainTerm p) (QMod.smulQ cR E_norm))
        (QMod.add R (QMod.neg (QMod.smulQ cR E_norm))) = QMod.add (mainTerm p) R
      rw [QMod.add_comm R (QMod.neg (QMod.smulQ cR E_norm)), QMod.add_assoc,
          ← QMod.add_assoc (QMod.smulQ cR E_norm), qmod_add_neg, QMod.zero_add]
    rw [h1, hFeq, ← QMod.add_assoc, h2]
  have haE_eq : a_E_psi = QMod.evalConst (psiCoeff p M) := by
    rw [hpsi_eq, QMod.evalConst_add, QMod.evalConst_add, QMod.evalConst_smulQ,
        hE_const, hC_const, QMod.evalConst_theta, RatQ.mul_one, RatQ.add_zero, RatQ.add_zero]
  have haE_val : HasPadicVal p 0 a_E_psi := by
    rw [haE_eq]; exact evalConst_psiCoeff_prime_unit hp h5
  exact ⟨E_norm, C_cusp, P, a_E_psi, hpsi_eq, hE_hol, hE_hom, hE_const, hE_loc,
    haE_eq, haE_val, hC_hol, hC_hom, hC_const, hC_div, hPh, hPdiv⟩

/-! ### Section 5: Verified Prime Witnesses (`p ∈ {13, 17, 19}`), `k = 15` (`dim S₁₄ = 0`),
    and Sharp Composite Counterexample (`k = 21`) -/

/-! #### 5A. Zero-Recursion Rational & Quasimodular Certification Engine (`RawQ` / `RawQMod`)

Constructing large reduced `RatQ` literals via Bézout certificates (`qBez`) and verifying
exact `QMod` identities via unreduced-fraction cross-multiplication (`RawQMod`) completely
eliminates Euclidean-GCD kernel recursion, verifying weights up to `w = 20` at default
`maxRecDepth` with zero extra axioms. -/

/-- Zero-recursion reduced rational literal certified by an explicit Bézout relation
    `x * |n| + y * d = 1` (`O(1)` kernel depth). -/
private def qBez (n : Int) (d : Nat) (x y : Int) (hd : 0 < d := by decide)
    (hb : x * (n.natAbs : Int) + y * (d : Int) = 1 := by decide) : RatQ :=
  ⟨n, d, hd, myGcd_eq_one_of_bezout x y hb⟩

private theorem ratQ_mul_eq_of_cross {a b c : RatQ}
    (h : a.num * b.num * (c.den : Int) = c.num * ((a.den * b.den : Nat) : Int)) :
    a * b = c := by
  apply RatQ.ext_equiv
  have hcr := RatQ.mul_cross a b
  have hden : ((a.den * b.den : Nat) : Int) ≠ 0 := by
    have hp := Nat.mul_pos a.den_pos b.den_pos
    exact int_ofNat_ne_zero_of_pos hp
  apply Int.eq_of_mul_eq_mul_right hden
  calc
    (a * b).num * (c.den : Int) * ((a.den * b.den : Nat) : Int)
        = (a * b).num * ((a.den * b.den : Nat) : Int) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
    _ = a.num * b.num * ((a * b).den : Int) * (c.den : Int) := by rw [hcr]
    _ = a.num * b.num * (c.den : Int) * ((a * b).den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((a * b).den : Int), ← Int.mul_assoc]
    _ = c.num * ((a.den * b.den : Nat) : Int) * ((a * b).den : Int) := by rw [h]
    _ = c.num * ((a * b).den : Int) * ((a.den * b.den : Nat) : Int) := by
            rw [Int.mul_assoc, Int.mul_comm ((a.den * b.den : Nat) : Int), ← Int.mul_assoc]

/-- Unreduced rational pair for GCD-free kernel verification. -/
private structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

private def RawQ.zero : RawQ := ⟨0, 1, Nat.zero_lt_one⟩
private def RawQ.one : RawQ := ⟨1, 1, Nat.zero_lt_one⟩
private def RawQ.ofInt (z : Int) : RawQ := ⟨z, 1, Nat.zero_lt_one⟩
private def RawQ.ofNat (n : Nat) : RawQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩
private def RawQ.ofRatQ (q : RatQ) : RawQ := ⟨q.num, q.den, q.den_pos⟩
private def RawQ.toRatQ (r : RawQ) : RatQ := RatQ.mkNorm r.num r.den r.den_pos

private def RawQ.add (a b : RawQ) : RawQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def RawQ.mul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def RawQ.neg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩

private def RawQ.eqv (a b : RawQ) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

private theorem RawQ.toRatQ_zero : RawQ.zero.toRatQ = 0 := by decide

private theorem RawQ.toRatQ_ofRatQ (q : RatQ) : (RawQ.ofRatQ q).toRatQ = q := by
  apply RatQ.ext_equiv
  exact RatQ.mkNorm_cross q.num q.den q.den_pos

private theorem RawQ.toRatQ_ofNat (n : Nat) : (RawQ.ofNat n).toRatQ = RatQ.ofNat n := by
  apply RatQ.ext_equiv
  have h := RatQ.mkNorm_cross (n : Int) 1 Nat.zero_lt_one
  exact h

private theorem RawQ.toRatQ_ofInt (z : Int) : (RawQ.ofInt z).toRatQ = RatQ.ofInt z := by
  apply RatQ.ext_equiv
  exact RatQ.mkNorm_cross z 1 Nat.zero_lt_one

private theorem RawQ.toRatQ_cross (a : RawQ) :
    a.toRatQ.num * (a.den : Int) = a.num * (a.toRatQ.den : Int) :=
  RatQ.mkNorm_cross a.num a.den a.den_pos

private theorem RawQ.toRatQ_eq_of_eqv {a b : RawQ} (h : a.eqv b = true) :
    a.toRatQ = b.toRatQ := by
  have heq : a.num * (b.den : Int) = b.num * (a.den : Int) := of_decide_eq_true h
  apply RatQ.ext_equiv
  have ha := a.toRatQ_cross
  have hb := b.toRatQ_cross
  have hd : ((a.den : Int) * (b.den : Int)) ≠ 0 := by
    have hp := Nat.mul_pos a.den_pos b.den_pos
    rw [← Int.natCast_mul]; exact int_ofNat_ne_zero_of_pos hp
  apply Int.eq_of_mul_eq_mul_right hd
  calc
    a.toRatQ.num * (b.toRatQ.den : Int) * ((a.den : Int) * (b.den : Int))
        = (a.toRatQ.num * (a.den : Int)) * ((b.toRatQ.den : Int) * (b.den : Int)) := by ac_rfl
    _ = (a.num * (a.toRatQ.den : Int)) * ((b.toRatQ.den : Int) * (b.den : Int)) := by rw [ha]
    _ = (a.num * (b.den : Int)) * ((a.toRatQ.den : Int) * (b.toRatQ.den : Int)) := by ac_rfl
    _ = (b.num * (a.den : Int)) * ((a.toRatQ.den : Int) * (b.toRatQ.den : Int)) := by rw [heq]
    _ = (b.num * (b.toRatQ.den : Int)) * ((a.toRatQ.den : Int) * (a.den : Int)) := by ac_rfl
    _ = (b.toRatQ.num * (b.den : Int)) * ((a.toRatQ.den : Int) * (a.den : Int)) := by rw [← hb]
    _ = b.toRatQ.num * (a.toRatQ.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl

private theorem RawQ.toRatQ_add (a b : RawQ) : (a.add b).toRatQ = a.toRatQ + b.toRatQ := by
  apply RatQ.ext_equiv
  have hl : (a.add b).toRatQ.num * ((a.den * b.den : Nat) : Int) =
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.add b).toRatQ.den : Int) :=
    (a.add b).toRatQ_cross
  have hr := RatQ.add_cross a.toRatQ b.toRatQ
  have ha := a.toRatQ_cross
  have hb := b.toRatQ_cross
  have hden : ((a.den * b.den : Nat) : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int) ≠ 0 := by
    have h1 := Nat.mul_pos a.den_pos b.den_pos
    have h2 := Nat.mul_pos a.toRatQ.den_pos b.toRatQ.den_pos
    have hp := Nat.mul_pos h1 h2
    rw [← Int.natCast_mul]; exact int_ofNat_ne_zero_of_pos hp
  apply Int.eq_of_mul_eq_mul_right hden
  have hbridge : (a.num * (b.den : Int) + b.num * (a.den : Int)) *
      ((a.toRatQ.den * b.toRatQ.den : Nat) : Int) =
      (a.toRatQ.num * (b.toRatQ.den : Int) + b.toRatQ.num * (a.toRatQ.den : Int)) *
      ((a.den * b.den : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
    have h1 : a.num * (b.den : Int) * ((a.toRatQ.den : Int) * (b.toRatQ.den : Int)) =
        a.toRatQ.num * (b.toRatQ.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      calc
        a.num * (b.den : Int) * ((a.toRatQ.den : Int) * (b.toRatQ.den : Int))
            = (a.num * (a.toRatQ.den : Int)) * ((b.den : Int) * (b.toRatQ.den : Int)) := by ac_rfl
        _ = (a.toRatQ.num * (a.den : Int)) * ((b.den : Int) * (b.toRatQ.den : Int)) := by rw [← ha]
        _ = a.toRatQ.num * (b.toRatQ.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
    have h2 : b.num * (a.den : Int) * ((a.toRatQ.den : Int) * (b.toRatQ.den : Int)) =
        b.toRatQ.num * (a.toRatQ.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      calc
        b.num * (a.den : Int) * ((a.toRatQ.den : Int) * (b.toRatQ.den : Int))
            = (b.num * (b.toRatQ.den : Int)) * ((a.den : Int) * (a.toRatQ.den : Int)) := by ac_rfl
        _ = (b.toRatQ.num * (b.den : Int)) * ((a.den : Int) * (a.toRatQ.den : Int)) := by rw [← hb]
        _ = b.toRatQ.num * (a.toRatQ.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
    rw [h1, h2]
  calc
    (a.add b).toRatQ.num * ((a.toRatQ + b.toRatQ).den : Int) *
        (((a.den * b.den : Nat) : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int))
        = ((a.add b).toRatQ.num * ((a.den * b.den : Nat) : Int)) *
            (((a.toRatQ + b.toRatQ).den : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) := by ac_rfl
    _ = ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.add b).toRatQ.den : Int)) *
          (((a.toRatQ + b.toRatQ).den : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) := by
          rw [hl]
    _ = ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) *
          (((a.add b).toRatQ.den : Int) * ((a.toRatQ + b.toRatQ).den : Int)) := by ac_rfl
    _ = ((a.toRatQ.num * (b.toRatQ.den : Int) + b.toRatQ.num * (a.toRatQ.den : Int)) *
          ((a.den * b.den : Nat) : Int)) *
          (((a.add b).toRatQ.den : Int) * ((a.toRatQ + b.toRatQ).den : Int)) := by
          rw [hbridge]
    _ = ((a.toRatQ.num * (b.toRatQ.den : Int) + b.toRatQ.num * (a.toRatQ.den : Int)) *
          ((a.toRatQ + b.toRatQ).den : Int)) *
          (((a.den * b.den : Nat) : Int) * ((a.add b).toRatQ.den : Int)) := by ac_rfl
    _ = ((a.toRatQ + b.toRatQ).num * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) *
          (((a.den * b.den : Nat) : Int) * ((a.add b).toRatQ.den : Int)) := by
          rw [← hr]
    _ = (a.toRatQ + b.toRatQ).num * ((a.add b).toRatQ.den : Int) *
          (((a.den * b.den : Nat) : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) := by ac_rfl

private theorem RawQ.toRatQ_mul (a b : RawQ) : (a.mul b).toRatQ = a.toRatQ * b.toRatQ := by
  apply RatQ.ext_equiv
  have hl : (a.mul b).toRatQ.num * ((a.den * b.den : Nat) : Int) =
      (a.num * b.num) * ((a.mul b).toRatQ.den : Int) :=
    (a.mul b).toRatQ_cross
  have hr := RatQ.mul_cross a.toRatQ b.toRatQ
  have ha := a.toRatQ_cross
  have hb := b.toRatQ_cross
  have hden : ((a.den * b.den : Nat) : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int) ≠ 0 := by
    have h1 := Nat.mul_pos a.den_pos b.den_pos
    have h2 := Nat.mul_pos a.toRatQ.den_pos b.toRatQ.den_pos
    have hp := Nat.mul_pos h1 h2
    rw [← Int.natCast_mul]; exact int_ofNat_ne_zero_of_pos hp
  apply Int.eq_of_mul_eq_mul_right hden
  have hbridge : (a.num * b.num) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int) =
      (a.toRatQ.num * b.toRatQ.num) * ((a.den * b.den : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]
    calc
      (a.num * b.num) * ((a.toRatQ.den : Int) * (b.toRatQ.den : Int))
          = (a.num * (a.toRatQ.den : Int)) * (b.num * (b.toRatQ.den : Int)) := by ac_rfl
      _ = (a.toRatQ.num * (a.den : Int)) * (b.toRatQ.num * (b.den : Int)) := by rw [← ha, ← hb]
      _ = (a.toRatQ.num * b.toRatQ.num) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  calc
    (a.mul b).toRatQ.num * ((a.toRatQ * b.toRatQ).den : Int) *
        (((a.den * b.den : Nat) : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int))
        = ((a.mul b).toRatQ.num * ((a.den * b.den : Nat) : Int)) *
            (((a.toRatQ * b.toRatQ).den : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) := by ac_rfl
    _ = ((a.num * b.num) * ((a.mul b).toRatQ.den : Int)) *
          (((a.toRatQ * b.toRatQ).den : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) := by
          rw [hl]
    _ = ((a.num * b.num) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) *
          (((a.mul b).toRatQ.den : Int) * ((a.toRatQ * b.toRatQ).den : Int)) := by ac_rfl
    _ = ((a.toRatQ.num * b.toRatQ.num) * ((a.den * b.den : Nat) : Int)) *
          (((a.mul b).toRatQ.den : Int) * ((a.toRatQ * b.toRatQ).den : Int)) := by
          rw [hbridge]
    _ = ((a.toRatQ.num * b.toRatQ.num) * ((a.toRatQ * b.toRatQ).den : Int)) *
          (((a.den * b.den : Nat) : Int) * ((a.mul b).toRatQ.den : Int)) := by ac_rfl
    _ = ((a.toRatQ * b.toRatQ).num * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) *
          (((a.den * b.den : Nat) : Int) * ((a.mul b).toRatQ.den : Int)) := by
          rw [← hr]
    _ = (a.toRatQ * b.toRatQ).num * ((a.mul b).toRatQ.den : Int) *
          (((a.den * b.den : Nat) : Int) * ((a.toRatQ.den * b.toRatQ.den : Nat) : Int)) := by ac_rfl

private theorem RawQ.toRatQ_neg (a : RawQ) : a.neg.toRatQ = -a.toRatQ := by
  have hneg1 : (-1 : RatQ) = (RawQ.ofInt (-1)).toRatQ := by decide
  have hm : a.neg.toRatQ = (RawQ.ofInt (-1)).toRatQ * a.toRatQ := by
    rw [← RawQ.toRatQ_mul]
    apply RawQ.toRatQ_eq_of_eqv
    unfold RawQ.eqv RawQ.neg RawQ.mul RawQ.ofInt
    dsimp only
    rw [decide_eq_true_eq, Nat.one_mul]
    have h1 : (-1 : Int) * a.num = -a.num := by rw [Int.neg_mul, Int.one_mul]
    rw [h1]
  rw [hm, ← hneg1, RatQ.neg_mul, RatQ.one_mul]

/-- Unreduced quasimodular polynomial over `RawQ` for GCD-free kernel identity checking. -/
private abbrev RawQMod := List (Mon × RawQ)

private def RawQMod.toQMod : RawQMod → QMod
  | [] => QMod.zero
  | (m, r) :: rest => QMod.add (QMod.mono m r.toRatQ) (RawQMod.toQMod rest)

private def RawQMod.coeff : RawQMod → Mon → RawQ
  | [], _ => RawQ.zero
  | (m', r) :: rest, m => if m' = m then r.add (RawQMod.coeff rest m) else RawQMod.coeff rest m

private theorem RawQMod.coeff_toRatQ (l : RawQMod) (m : Mon) :
    (RawQMod.coeff l m).toRatQ = QMod.coeff (RawQMod.toQMod l) m := by
  induction l with
  | nil => exact RawQ.toRatQ_zero
  | cons t rest ih =>
    rcases t with ⟨m', r⟩
    unfold RawQMod.coeff RawQMod.toQMod
    rw [QMod.coeff_add, QMod.coeff_mono]
    split
    · rw [RawQ.toRatQ_add, ih]
    · rw [RatQ.zero_add, ih]

private theorem RawQMod.coeff_zero_of_not_mem (l : RawQMod) (m : Mon)
    (h : m ∉ l.map Prod.fst) : RawQMod.coeff l m = RawQ.zero := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨m', r⟩
    have hne : m' ≠ m := fun heq => h (by subst heq; exact List.Mem.head _)
    have hrest : m ∉ rest.map Prod.fst := fun hm => h (List.Mem.tail _ hm)
    unfold RawQMod.coeff
    simp only [hne, ↓reduceIte]
    exact ih hrest

private def monBeq (x y : Mon) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2 y.2.2

private theorem monBeq_eq_true_iff {x y : Mon} : monBeq x y = true ↔ x = y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  unfold monBeq
  dsimp only
  constructor
  · intro h
    have h12 := (Bool.and_eq_true _ _).mp h
    have h1 := (Bool.and_eq_true _ _).mp h12.1
    rw [Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2, Nat.eq_of_beq_eq_true h12.2]
  · intro h
    have h1 : a = a' := congrArg Prod.fst h
    have h2 : b = b' := congrArg (fun p => p.2.1) h
    have h3 : c = c' := congrArg (fun p => p.2.2) h
    rw [h1, h2, h3]
    simp only [Nat.beq_refl, Bool.and_self]

private def monMem (m : Mon) : List Mon → Bool
  | [] => false
  | x :: rest => monBeq m x || monMem m rest

private theorem monMem_eq_true_iff {m : Mon} {l : List Mon} : monMem m l = true ↔ m ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons x rest ih =>
    unfold monMem
    rw [Bool.or_eq_true, monBeq_eq_true_iff, ih]
    constructor
    · intro h
      rcases h with rfl | hrest
      · exact List.Mem.head _
      · exact List.Mem.tail _ hrest
    · intro h
      cases h with
      | head => exact Or.inl rfl
      | tail _ hrest => exact Or.inr hrest

private def allCheck {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: rest => p x && allCheck p rest

private theorem allCheck_mem {α : Type} {p : α → Bool} {l : List α}
    (h : allCheck p l = true) {x : α} (hx : x ∈ l) : p x = true := by
  induction l with
  | nil => cases hx
  | cons y rest ih =>
    unfold allCheck at h
    have hp := (Bool.and_eq_true _ _).mp h
    cases hx with
    | head => exact hp.1
    | tail _ hrest => exact ih hp.2 hrest

private def dedupMon : List Mon → List Mon
  | [] => []
  | m :: rest =>
    let r := dedupMon rest
    if monMem m r then r else m :: r

private theorem mem_dedupMon {m : Mon} {l : List Mon} (h : m ∈ l) : m ∈ dedupMon l := by
  induction l with
  | nil => cases h
  | cons x rest ih =>
    unfold dedupMon
    dsimp only
    cases h with
    | head =>
      cases hmem : monMem m (dedupMon rest) with
      | true => simp only [↓reduceIte]; exact monMem_eq_true_iff.mp hmem
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.Mem.head _
    | tail _ hrest =>
      have hm := ih hrest
      cases monMem x (dedupMon rest) with
      | true => simp only [↓reduceIte]; exact hm
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.Mem.tail _ hm

private def rawEqCheck (a b : RawQMod) : Bool :=
  allCheck (fun m => (RawQMod.coeff a m).eqv (RawQMod.coeff b m))
    (dedupMon (a.map Prod.fst ++ b.map Prod.fst))

private theorem rawEqCheck_sound {a b : RawQMod} (h : rawEqCheck a b = true) :
    RawQMod.toQMod a = RawQMod.toQMod b := by
  apply QMod.ext_coeff
  intro m
  rw [← RawQMod.coeff_toRatQ, ← RawQMod.coeff_toRatQ]
  cases hmem : monMem m (a.map Prod.fst ++ b.map Prod.fst) with
  | true =>
    have hm : m ∈ a.map Prod.fst ++ b.map Prod.fst := monMem_eq_true_iff.mp hmem
    have hdedup : m ∈ dedupMon (a.map Prod.fst ++ b.map Prod.fst) := mem_dedupMon hm
    have heqv := allCheck_mem h hdedup
    exact RawQ.toRatQ_eq_of_eqv heqv
  | false =>
    have hm : m ∉ a.map Prod.fst ++ b.map Prod.fst :=
      fun h' => Bool.false_ne_true (hmem ▸ monMem_eq_true_iff.mpr h')
    have hna : m ∉ a.map Prod.fst := fun ha => hm (List.mem_append_left _ ha)
    have hnb : m ∉ b.map Prod.fst := fun hb => hm (List.mem_append_right _ hb)
    rw [RawQMod.coeff_zero_of_not_mem a m hna, RawQMod.coeff_zero_of_not_mem b m hnb]

private def rawAllIn (mons : List Mon) : RawQMod → Bool
  | [] => true
  | (m, _) :: rest => monMem m mons && rawAllIn mons rest

private theorem rawAllIn_not_mem {mons : List Mon} {l : RawQMod}
    (h : rawAllIn mons l = true) {m : Mon} (hm : m ∉ mons) :
    m ∉ l.map Prod.fst := by
  induction l with
  | nil => intro hx; cases hx
  | cons t rest ih =>
    rcases t with ⟨m', r⟩
    unfold rawAllIn at h
    have hp := (Bool.and_eq_true _ _).mp h
    have hmem : m' ∈ mons := monMem_eq_true_iff.mp hp.1
    intro hx
    cases hx with
    | head => exact hm hmem
    | tail _ hrest => exact ih hp.2 hrest

private def rawEqCheckOn (mons : List Mon) (a b : RawQMod) : Bool :=
  rawAllIn mons a && rawAllIn mons b &&
    allCheck (fun m => (RawQMod.coeff a m).eqv (RawQMod.coeff b m)) mons

private theorem rawEqCheckOn_sound {mons : List Mon} {a b : RawQMod}
    (h : rawEqCheckOn mons a b = true) :
    RawQMod.toQMod a = RawQMod.toQMod b := by
  unfold rawEqCheckOn at h
  have h12 := (Bool.and_eq_true _ _).mp h
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  apply QMod.ext_coeff
  intro m
  rw [← RawQMod.coeff_toRatQ, ← RawQMod.coeff_toRatQ]
  cases hmem : monMem m mons with
  | true =>
    exact RawQ.toRatQ_eq_of_eqv (allCheck_mem h12.2 (monMem_eq_true_iff.mp hmem))
  | false =>
    have hm : m ∉ mons := fun h' => Bool.false_ne_true (hmem ▸ monMem_eq_true_iff.mpr h')
    rw [RawQMod.coeff_zero_of_not_mem a m (rawAllIn_not_mem h1.1 hm),
        RawQMod.coeff_zero_of_not_mem b m (rawAllIn_not_mem h1.2 hm)]

private instance instDecidableHasPadicVal (p : Nat) (v : Int) (q : RatQ) :
    Decidable (HasPadicVal p v q) :=
  match v with
  | Int.ofNat k =>
      inferInstanceAs (Decidable ((p ^ k ∣ q.num.natAbs) ∧ ¬ (p ^ (k + 1) ∣ q.num.natAbs) ∧ ¬ (p ∣ q.den)))
  | Int.negSucc k =>
      inferInstanceAs (Decidable (¬ (p ∣ q.num.natAbs) ∧ (p ^ (k + 1) ∣ q.den) ∧ ¬ (p ^ (k + 2) ∣ q.den)))

private def RawQMod.ofQMod (f : QMod) : RawQMod :=
  f.terms.map (fun t => (t.1, RawQ.ofRatQ t.2))

private theorem RawQMod.toQMod_ofQMod (f : QMod) : RawQMod.toQMod (RawQMod.ofQMod f) = f := by
  apply QMod.ext_coeff
  intro m
  rw [← RawQMod.coeff_toRatQ]
  unfold RawQMod.ofQMod QMod.coeff
  induction f.terms with
  | nil => exact RawQ.toRatQ_zero
  | cons t rest ih =>
    rcases t with ⟨m', q⟩
    change (RawQMod.coeff ((m', RawQ.ofRatQ q) :: rest.map _) m).toRatQ = coeffList ((m', q) :: rest) m
    unfold RawQMod.coeff coeffList
    split
    · rw [RawQ.toRatQ_add, RawQ.toRatQ_ofRatQ, ih]
    · exact ih

private def RawQMod.add (a b : RawQMod) : RawQMod := a ++ b

private theorem RawQMod.toQMod_add (a b : RawQMod) :
    RawQMod.toQMod (RawQMod.add a b) = QMod.add (RawQMod.toQMod a) (RawQMod.toQMod b) := by
  unfold RawQMod.add
  induction a with
  | nil => exact (QMod.zero_add _).symm
  | cons t rest ih =>
    rcases t with ⟨m, r⟩
    change QMod.add (QMod.mono m r.toRatQ) (RawQMod.toQMod (rest ++ b)) = _
    rw [ih, ← QMod.add_assoc]; rfl

private def RawQMod.smul (s : RawQ) (a : RawQMod) : RawQMod :=
  a.map (fun t => (t.1, s.mul t.2))

private theorem RawQMod.toQMod_smul (s : RawQ) (a : RawQMod) :
    RawQMod.toQMod (RawQMod.smul s a) = QMod.smulQ s.toRatQ (RawQMod.toQMod a) := by
  unfold RawQMod.smul
  induction a with
  | nil => exact (QMod.smulQ_zero _).symm
  | cons t rest ih =>
    rcases t with ⟨m, r⟩
    change QMod.add (QMod.mono m (s.mul r).toRatQ) (RawQMod.toQMod (rest.map _)) =
      QMod.smulQ s.toRatQ (QMod.add (QMod.mono m r.toRatQ) (RawQMod.toQMod rest))
    rw [ih, QMod.smulQ_add, RawQ.toRatQ_mul]
    congr 1
    apply QMod.ext_coeff; intro m'
    rw [QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
    split
    · rfl
    · exact (RatQ.mul_zero _).symm

private theorem qmod_mono_eq_smulQ (m : Mon) (c : RatQ) :
    QMod.mono m c = QMod.smulQ c (QMod.mono m 1) := by
  apply QMod.ext_coeff; intro m'
  rw [QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
  split
  · exact (RatQ.mul_one _).symm
  · exact (RatQ.mul_zero _).symm

private theorem qmod_mono_mul_mono_q (m1 m2 : Mon) (c1 c2 : RatQ) :
    QMod.mul (QMod.mono m1 c1) (QMod.mono m2 c2) = QMod.mono (monAdd m1 m2) (c1 * c2) := by
  rw [qmod_mono_eq_smulQ m1 c1, qmod_mono_eq_smulQ m2 c2,
      QMod.smulQ_mul_left, QMod.smulQ_mul_right, QMod.mono_mul_mono,
      ← QMod.mul_smulQ, ← qmod_mono_eq_smulQ]

private def RawQMod.mulTerm (m1 : Mon) (r1 : RawQ) (b : RawQMod) : RawQMod :=
  b.map (fun t => (monAdd m1 t.1, r1.mul t.2))

private theorem RawQMod.toQMod_mulTerm (m1 : Mon) (r1 : RawQ) (b : RawQMod) :
    RawQMod.toQMod (RawQMod.mulTerm m1 r1 b) = QMod.mul (QMod.mono m1 r1.toRatQ) (RawQMod.toQMod b) := by
  unfold RawQMod.mulTerm
  induction b with
  | nil => exact (QMod.mul_zero _).symm
  | cons t rest ih =>
    rcases t with ⟨m2, r2⟩
    change QMod.add (QMod.mono (monAdd m1 m2) (r1.mul r2).toRatQ) (RawQMod.toQMod (rest.map _)) =
      QMod.mul (QMod.mono m1 r1.toRatQ) (QMod.add (QMod.mono m2 r2.toRatQ) (RawQMod.toQMod rest))
    rw [ih, QMod.left_distrib, qmod_mono_mul_mono_q, RawQ.toRatQ_mul]

private def RawQMod.mul : RawQMod → RawQMod → RawQMod
  | [], _ => []
  | (m1, r1) :: rest, b => RawQMod.mulTerm m1 r1 b ++ RawQMod.mul rest b

private theorem RawQMod.toQMod_mul (a b : RawQMod) :
    RawQMod.toQMod (RawQMod.mul a b) = QMod.mul (RawQMod.toQMod a) (RawQMod.toQMod b) := by
  induction a with
  | nil => exact (QMod.zero_mul _).symm
  | cons t rest ih =>
    rcases t with ⟨m1, r1⟩
    unfold RawQMod.mul
    change RawQMod.toQMod (RawQMod.add (RawQMod.mulTerm m1 r1 b) (RawQMod.mul rest b)) =
      QMod.mul (QMod.add (QMod.mono m1 r1.toRatQ) (RawQMod.toQMod rest)) (RawQMod.toQMod b)
    rw [RawQMod.toQMod_add, RawQMod.toQMod_mulTerm, ih, QMod.right_distrib]

private def rawThetaMono (m : Mon) (r : RawQ) : RawQMod :=
  let (a, b, c) := m
  let t1 : RawQMod := match a with
    | 0 => []
    | a₀ + 1 => [((a₀ + 2, b, c), r.mul ⟨((a₀ + 1 : Nat) : Int), 12, by decide⟩),
                 ((a₀, b + 1, c), r.mul ⟨-(((a₀ + 1 : Nat) : Int)), 12, by decide⟩)]
  let t2 : RawQMod := match b with
    | 0 => []
    | b₀ + 1 => [((a + 1, b₀ + 1, c), r.mul ⟨((b₀ + 1 : Nat) : Int), 3, by decide⟩),
                 ((a, b₀, c + 1), r.mul ⟨-(((b₀ + 1 : Nat) : Int)), 3, by decide⟩)]
  let t3 : RawQMod := match c with
    | 0 => []
    | c₀ + 1 => [((a + 1, b, c₀ + 1), r.mul ⟨((c₀ + 1 : Nat) : Int), 2, by decide⟩),
                 ((a, b + 2, c₀), r.mul ⟨-(((c₀ + 1 : Nat) : Int)), 2, by decide⟩)]
  (t1 ++ t2) ++ t3

private theorem toQMod_rawThetaMono (m : Mon) (r : RawQ) :
    RawQMod.toQMod (rawThetaMono m r) = QMod.theta (QMod.mono m r.toRatQ) := by
  rcases m with ⟨a, b, c⟩
  have hmono_smul := qmod_mono_eq_smulQ (a, b, c) r.toRatQ
  have htheta1 : QMod.theta (QMod.mono (a, b, c) 1) = QMod.thetaMono (a, b, c) := by
    have h1ne : (1 : RatQ) ≠ 0 := by decide
    have h1 : QMod.mono (a, b, c) 1 = ⟨[((a, b, c), 1)], decide_eq_true h1ne⟩ := by
      unfold QMod.mono; split
      · rename_i h; exact False.elim (h1ne h)
      · rfl
    rw [h1]
    change QMod.add (QMod.smulQ 1 (QMod.thetaMono (a, b, c))) QMod.zero = QMod.thetaMono (a, b, c)
    rw [QMod.one_smulQ, QMod.add_zero]
  rw [hmono_smul, QMod.theta_smulQ, htheta1]
  unfold rawThetaMono QMod.thetaMono
  dsimp only
  change RawQMod.toQMod (RawQMod.add (RawQMod.add _ _) _) = _
  rw [RawQMod.toQMod_add, RawQMod.toQMod_add, QMod.smulQ_add, QMod.smulQ_add]
  have hraw_div : ∀ (n d : Nat) (hd : 0 < d),
      (⟨(n : Int), d, hd⟩ : RawQ).toRatQ = RatQ.ofNat n * RatQ.ofFrac 1 d ∧
      (⟨-(n : Int), d, hd⟩ : RawQ).toRatQ = -(RatQ.ofNat n * RatQ.ofFrac 1 d) := by
    intro n d hd
    have hp : (⟨(n : Int), d, hd⟩ : RawQ).toRatQ = RatQ.ofNat n * RatQ.ofFrac 1 d := by
      have hof : RatQ.ofFrac 1 d = (⟨1, d, hd⟩ : RawQ).toRatQ := by
        unfold RatQ.ofFrac RawQ.toRatQ; simp only [hd, ↓reduceDIte]
      rw [hof, ← RawQ.toRatQ_ofNat, ← RawQ.toRatQ_mul]
      apply RawQ.toRatQ_eq_of_eqv
      unfold RawQ.eqv RawQ.mul RawQ.ofNat; dsimp only
      rw [decide_eq_true_eq, Int.mul_one, Nat.one_mul]
    refine ⟨hp, ?_⟩
    have hn : (⟨-(n : Int), d, hd⟩ : RawQ) = (⟨(n : Int), d, hd⟩ : RawQ).neg := rfl
    rw [hn, RawQ.toRatQ_neg, hp]
  congr 1
  · congr 1
    · cases a with
      | zero => exact (QMod.smulQ_zero _).symm
      | succ a₀ =>
        dsimp only
        simp only [RawQMod.toQMod, QMod.add_zero, QMod.dE2, QMod.sub]
        rw [qmod_E2_mul_E2, qmod_E4_mono, QMod.smulQ_mul_right,
            ← QMod.mul_smulQ, ← QMod.mul_smulQ, QMod.left_distrib, QMod.mono_mul_mono,
            qmod_neg_eq_smulQ, QMod.smulQ_mul_right, QMod.mono_mul_mono,
            QMod.smulQ_add, RawQ.toRatQ_mul, RawQ.toRatQ_mul,
            (hraw_div (a₀ + 1) 12 (by decide)).1, (hraw_div (a₀ + 1) 12 (by decide)).2]
        have hadd1 : monAdd (a₀, b, c) (2, 0, 0) = (a₀ + 2, b, c) := rfl
        have hadd2 : monAdd (a₀, b, c) (0, 1, 0) = (a₀, b + 1, c) := rfl
        rw [hadd1, hadd2]
        congr 1
        · apply QMod.ext_coeff; intro m'
          rw [QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
          split
          · rw [RatQ.mul_one, RatQ.mul_assoc]
          · exact (RatQ.mul_zero _).symm
        · apply QMod.ext_coeff; intro m'
          rw [QMod.coeff_smulQ, QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
          split
          · rw [RatQ.mul_one, RatQ.mul_neg, RatQ.mul_neg, RatQ.mul_one, RatQ.mul_assoc]
          · rw [RatQ.mul_zero, RatQ.mul_zero]
    · cases b with
      | zero => exact (QMod.smulQ_zero _).symm
      | succ b₀ =>
        dsimp only
        simp only [RawQMod.toQMod, QMod.add_zero, QMod.dE4, QMod.sub]
        rw [qmod_E2_mul_E4, qmod_E6_mono, QMod.smulQ_mul_right,
            ← QMod.mul_smulQ, ← QMod.mul_smulQ, QMod.left_distrib, QMod.mono_mul_mono,
            qmod_neg_eq_smulQ, QMod.smulQ_mul_right, QMod.mono_mul_mono,
            QMod.smulQ_add, RawQ.toRatQ_mul, RawQ.toRatQ_mul,
            (hraw_div (b₀ + 1) 3 (by decide)).1, (hraw_div (b₀ + 1) 3 (by decide)).2]
        have hadd1 : monAdd (a, b₀, c) (1, 1, 0) = (a + 1, b₀ + 1, c) := rfl
        have hadd2 : monAdd (a, b₀, c) (0, 0, 1) = (a, b₀, c + 1) := rfl
        rw [hadd1, hadd2]
        congr 1
        · apply QMod.ext_coeff; intro m'
          rw [QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
          split
          · rw [RatQ.mul_one, RatQ.mul_assoc]
          · exact (RatQ.mul_zero _).symm
        · apply QMod.ext_coeff; intro m'
          rw [QMod.coeff_smulQ, QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
          split
          · rw [RatQ.mul_one, RatQ.mul_neg, RatQ.mul_neg, RatQ.mul_one, RatQ.mul_assoc]
          · rw [RatQ.mul_zero, RatQ.mul_zero]
  · cases c with
    | zero => exact (QMod.smulQ_zero _).symm
    | succ c₀ =>
      dsimp only
      simp only [RawQMod.toQMod, QMod.add_zero, QMod.dE6, QMod.sub]
      rw [qmod_E2_mul_E6, qmod_E4_mul_E4, QMod.smulQ_mul_right,
          ← QMod.mul_smulQ, ← QMod.mul_smulQ, QMod.left_distrib, QMod.mono_mul_mono,
          qmod_neg_eq_smulQ, QMod.smulQ_mul_right, QMod.mono_mul_mono,
          QMod.smulQ_add, RawQ.toRatQ_mul, RawQ.toRatQ_mul,
          (hraw_div (c₀ + 1) 2 (by decide)).1, (hraw_div (c₀ + 1) 2 (by decide)).2]
      have hadd1 : monAdd (a, b, c₀) (1, 0, 1) = (a + 1, b, c₀ + 1) := rfl
      have hadd2 : monAdd (a, b, c₀) (0, 2, 0) = (a, b + 2, c₀) := rfl
      rw [hadd1, hadd2]
      congr 1
      · apply QMod.ext_coeff; intro m'
        rw [QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
        split
        · rw [RatQ.mul_one, RatQ.mul_assoc]
        · exact (RatQ.mul_zero _).symm
      · apply QMod.ext_coeff; intro m'
        rw [QMod.coeff_smulQ, QMod.coeff_smulQ, QMod.coeff_mono, QMod.coeff_mono]
        split
        · rw [RatQ.mul_one, RatQ.mul_neg, RatQ.mul_neg, RatQ.mul_one, RatQ.mul_assoc]
        · rw [RatQ.mul_zero, RatQ.mul_zero]

private def RawQMod.theta : RawQMod → RawQMod
  | [] => []
  | (m, r) :: rest => rawThetaMono m r ++ RawQMod.theta rest

private theorem RawQMod.toQMod_theta (a : RawQMod) :
    RawQMod.toQMod (RawQMod.theta a) = QMod.theta (RawQMod.toQMod a) := by
  induction a with
  | nil => exact (by decide : QMod.zero = QMod.theta QMod.zero)
  | cons t rest ih =>
    rcases t with ⟨m, r⟩
    unfold RawQMod.theta
    change RawQMod.toQMod (RawQMod.add (rawThetaMono m r) (RawQMod.theta rest)) =
      QMod.theta (QMod.add (QMod.mono m r.toRatQ) (RawQMod.toQMod rest))
    rw [RawQMod.toQMod_add, toQMod_rawThetaMono, ih, QMod.theta_add]

private theorem allGt_mem {m' : Mon} : ∀ {l : List (Mon × RatQ)},
    allGt m' l = true → ∀ {m c}, (m, c) ∈ l → monLt m' m = true
  | [], _, _, _, h => nomatch h
  | (_, _) :: _, hgt, _, _, List.Mem.head _ => by
    unfold allGt at hgt; exact ((Bool.and_eq_true _ _).mp hgt).1
  | (_, _) :: _, hgt, _, _, List.Mem.tail _ hrest => by
    unfold allGt at hgt; exact allGt_mem ((Bool.and_eq_true _ _).mp hgt).2 hrest

/-- Zero-`myGcd` lookup of a monomial coefficient in a canonical `QMod`. -/
private theorem coeff_eq_of_mem_terms (f : QMod) (m : Mon) (c : RatQ)
    (hmem : (m, c) ∈ f.terms) : QMod.coeff f m = c := by
  unfold QMod.coeff
  have hall : ∀ (l : List (Mon × RatQ)), isCanon l = true → (m, c) ∈ l → coeffList l m = c := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons t rest ih =>
      intro hc hm
      rcases t with ⟨m', c'⟩
      have hgt := isCanon_allGt hc
      cases hm with
      | head =>
        conv => lhs; unfold coeffList
        simp only [↓reduceIte, coeffList_zero_of_allGt hgt m (Or.inl rfl), RatQ.add_zero]
      | tail _ hrest =>
        have hlt : monLt m' m = true := allGt_mem hgt hrest
        have hne : m' ≠ m := by
          intro heq; subst heq
          have hirr : monLt m' m' = false := by
            rcases m' with ⟨x, y, z⟩
            unfold monLt
            simp only [Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, decide_false]
          rw [hirr] at hlt; cases hlt
        conv => lhs; unfold coeffList
        simp only [hne, ↓reduceIte]
        exact ih (isCanon_tail hc) hrest
  exact hall f.terms f.canon hmem

/-- Zero-`myGcd` check for `QMod.isHomog w f` on any concrete canonical `QMod`. -/
private theorem qmodIsHomog_of_terms (w : Nat) (f : QMod)
    (h : allCheck (fun t => decide (monWeight t.1 = w)) f.terms = true) :
    QMod.isHomog w f := by
  intro m hm
  unfold QMod.coeff at hm
  have hall : ∀ (l : List (Mon × RatQ)), allCheck (fun t => decide (monWeight t.1 = w)) l = true →
      coeffList l m ≠ 0 → monWeight m = w := by
    intro l
    induction l with
    | nil => intro _ h0; exact False.elim (h0 rfl)
    | cons t rest ih =>
      intro ha hne
      rcases t with ⟨m', c'⟩
      unfold allCheck at ha
      have hp := (Bool.and_eq_true _ _).mp ha
      have hhead : monWeight m' = w := of_decide_eq_true hp.1
      by_cases heq : m' = m
      · subst heq; exact hhead
      · unfold coeffList at hne
        simp only [heq, ↓reduceIte] at hne
        exact ih hp.2 hne
  exact hall f.terms h hm

/-- Zero-`myGcd` check for `QModIsZLocDiv p k f` on any concrete canonical `QMod`. -/
private theorem qmodIsZLocDiv_of_terms {p k : Nat} (hp : IsPrime p) (f : QMod)
    (h : allCheck (fun t => decide (p ^ k ∣ t.2.num.natAbs ∧ ¬ (p ∣ t.2.den))) f.terms = true) :
    QModIsZLocDiv p k f := by
  intro m
  unfold QMod.coeff
  have hall : ∀ (l : List (Mon × RatQ)),
      allCheck (fun t => decide (p ^ k ∣ t.2.num.natAbs ∧ ¬ (p ∣ t.2.den))) l = true →
      IsZLocDiv p k (coeffList l m) := by
    intro l
    induction l with
    | nil => intro _; exact isZLocDiv_zero hp k
    | cons t rest ih =>
      intro ha
      rcases t with ⟨m', c'⟩
      unfold allCheck at ha
      have hp' := (Bool.and_eq_true _ _).mp ha
      have hhead : p ^ k ∣ c'.num.natAbs ∧ ¬ (p ∣ c'.den) := of_decide_eq_true hp'.1
      conv => rhs; unfold coeffList
      split
      · exact isZLocDiv_add hp hhead (ih hp'.2)
      · exact ih hp'.2
  exact hall f.terms h

/-- Explicit `expFPS_succ` step for `(-K) • weierstrassLog`. -/
private theorem expFPS_negK_weierstrassLog_succ (K n : Nat) :
    FPS.expFPS (FPS.smulQ (-(RatQ.ofNat K)) weierstrassLog) (n + 1) =
      QMod.smulQ (RatQ.ofFrac 1 (n + 1))
        (CommQAlg.finSum (n + 1) (fun i =>
          QMod.mul (QMod.smulQ (-(RatQ.ofNat (K * (i + 1)))) (weierstrassLog (i + 1)))
            (FPS.expFPS (FPS.smulQ (-(RatQ.ofNat K)) weierstrassLog) (n - i)))) := by
  rw [FPS.expFPS_succ]
  have hinv : RatQ.inv (RatQ.ofNat (n + 1)) = RatQ.ofFrac 1 (n + 1) := by
    rw [ratQ_ofFrac_eq_mul_inv 1 (n + 1) (Nat.succ_pos n)]
    exact (RatQ.one_mul _).symm
  rw [hinv]
  apply congrArg (QMod.smulQ _)
  apply CommQAlg.finSum_congr
  intro i _
  change QMod.mul (QMod.smulQ (RatQ.ofNat (i + 1)) (QMod.smulQ (-(RatQ.ofNat K)) (weierstrassLog (i + 1)))) _ = _
  rw [← QMod.mul_smulQ, RatQ.mul_neg, RatQ.mul_comm (RatQ.ofNat (i + 1)) (RatQ.ofNat K), ← RatQ.ofNat_mul]

/-- Exact `RawQMod` representations of `weierstrassLog 1..10`, `E12..E20`, and canonical cusp forms. -/
private def rawLog1 : RawQMod := [((1, 0, 0), ⟨1, 24, by decide⟩)]
private def rawLog2 : RawQMod := [((0, 1, 0), ⟨-1, 2880, by decide⟩)]
private def rawLog3 : RawQMod := [((0, 0, 1), ⟨1, 181440, by decide⟩)]
private def rawLog4 : RawQMod := [((0, 2, 0), ⟨-1, 9676800, by decide⟩)]
private def rawLog5 : RawQMod := [((0, 1, 1), ⟨1, 479001600, by decide⟩)]
private def rawLog6 : RawQMod :=
  [((0, 0, 2), ⟨-1, 62768369664, by decide⟩), ((0, 3, 0), ⟨-1, 35582976000, by decide⟩)]
private def rawLog7 : RawQMod := [((0, 2, 1), ⟨1, 1046139494400, by decide⟩)]
private def rawLog8 : RawQMod :=
  [((0, 1, 2), ⟨-1, 85364982743040, by decide⟩), ((0, 4, 0), ⟨-1, 105584394240000, by decide⟩)]
private def rawLog9 : RawQMod :=
  [((0, 0, 3), ⟨1, 16720671983468544, by decide⟩), ((0, 3, 1), ⟨29, 69511485947904000, by decide⟩)]
private def rawLog10 : RawQMod :=
  [((0, 2, 2), ⟨-97, 12845722603172659200, by decide⟩), ((0, 5, 0), ⟨-1, 300915523584000000, by decide⟩)]

private theorem weierstrassLog_1_raw : weierstrassLog 1 = RawQMod.toQMod rawLog1 := by
  rw [← RawQMod.toQMod_ofQMod (weierstrassLog 1)]; exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_2_raw : weierstrassLog 2 = RawQMod.toQMod rawLog2 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 12) (weierstrassD 2) = _
  rw [weierstrassD_2_lit, ← RawQMod.toQMod_ofQMod d2_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 12),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_3_raw : weierstrassLog 3 = RawQMod.toQMod rawLog3 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 30) (weierstrassD 3) = _
  rw [weierstrassD_3_lit, ← RawQMod.toQMod_ofQMod d3_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 30),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_4_raw : weierstrassLog 4 = RawQMod.toQMod rawLog4 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 56) (weierstrassD 4) = _
  rw [weierstrassD_4_lit, ← RawQMod.toQMod_ofQMod d4_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 56),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_5_raw : weierstrassLog 5 = RawQMod.toQMod rawLog5 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 90) (weierstrassD 5) = _
  rw [weierstrassD_5_lit, ← RawQMod.toQMod_ofQMod d5_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 90),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_6_raw : weierstrassLog 6 = RawQMod.toQMod rawLog6 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 132) (weierstrassD 6) = _
  rw [weierstrassD_6_lit, ← RawQMod.toQMod_ofQMod d6_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 132),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_7_raw : weierstrassLog 7 = RawQMod.toQMod rawLog7 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 182) (weierstrassD 7) = _
  rw [weierstrassD_7_lit, ← RawQMod.toQMod_ofQMod d7_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 182),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_8_raw : weierstrassLog 8 = RawQMod.toQMod rawLog8 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 240) (weierstrassD 8) = _
  rw [weierstrassD_8_lit, ← RawQMod.toQMod_ofQMod d8_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 240),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_9_raw : weierstrassLog 9 = RawQMod.toQMod rawLog9 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 306) (weierstrassD 9) = _
  rw [weierstrassD_9_lit, ← RawQMod.toQMod_ofQMod d9_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 306),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)
private theorem weierstrassLog_10_raw : weierstrassLog 10 = RawQMod.toQMod rawLog10 := by
  change QMod.smulQ (RatQ.ofFrac (-1) 380) (weierstrassD 10) = _
  rw [weierstrassD_10_lit, ← RawQMod.toQMod_ofQMod d10_lit, ← RawQ.toRatQ_ofRatQ (RatQ.ofFrac (-1) 380),
      ← RawQMod.toQMod_smul]
  exact rawEqCheck_sound (by decide)

private def rawE2 : RawQMod := [((1, 0, 0), RawQ.one)]
private def rawE12 : RawQMod := [((0, 0, 2), ⟨250, 691, by decide⟩), ((0, 3, 0), ⟨441, 691, by decide⟩)]
private def rawE14 : RawQMod := [((0, 2, 1), RawQ.one)]
private def rawE16 : RawQMod := [((0, 1, 2), ⟨2000, 3617, by decide⟩), ((0, 4, 0), ⟨1617, 3617, by decide⟩)]
private def rawE18 : RawQMod := [((0, 0, 3), ⟨5500, 43867, by decide⟩), ((0, 3, 1), ⟨38367, 43867, by decide⟩)]
private def rawE20 : RawQMod := [((0, 2, 2), ⟨121250, 174611, by decide⟩), ((0, 5, 0), ⟨53361, 174611, by decide⟩)]
private def rawDelta12 : RawQMod := [((0, 0, 2), ⟨-1, 1728, by decide⟩), ((0, 3, 0), ⟨1, 1728, by decide⟩)]
private def rawE4Delta : RawQMod := [((0, 1, 2), ⟨-1, 1728, by decide⟩), ((0, 4, 0), ⟨1, 1728, by decide⟩)]
private def rawE6Delta : RawQMod := [((0, 0, 3), ⟨-1, 1728, by decide⟩), ((0, 3, 1), ⟨1, 1728, by decide⟩)]
private def rawE4SqDelta : RawQMod := [((0, 2, 2), ⟨-1, 1728, by decide⟩), ((0, 5, 0), ⟨1, 1728, by decide⟩)]

private theorem E2_raw : QMod.E2 = RawQMod.toQMod rawE2 := by
  rw [← RawQMod.toQMod_ofQMod QMod.E2]; exact rawEqCheck_sound (by decide)
private theorem E12_raw : E12 = RawQMod.toQMod rawE12 := by
  rw [← RawQMod.toQMod_ofQMod E12]; exact rawEqCheck_sound (by decide)
private theorem E14_raw : E14 = RawQMod.toQMod rawE14 := by
  rw [← RawQMod.toQMod_ofQMod E14]; exact rawEqCheck_sound (by decide)
private theorem E16_raw : E16 = RawQMod.toQMod rawE16 := by
  rw [← RawQMod.toQMod_ofQMod E16]; exact rawEqCheck_sound (by decide)
private theorem E18_raw : E18 = RawQMod.toQMod rawE18 := by
  rw [← RawQMod.toQMod_ofQMod E18]; exact rawEqCheck_sound (by decide)
private theorem E20_raw : E20 = RawQMod.toQMod rawE20 := by
  rw [← RawQMod.toQMod_ofQMod E20]; exact rawEqCheck_sound (by decide)
private theorem Delta_raw : Delta = RawQMod.toQMod rawDelta12 := by
  rw [← RawQMod.toQMod_ofQMod Delta]; exact rawEqCheck_sound (by decide)
private theorem E4Delta_raw : E4Delta = RawQMod.toQMod rawE4Delta := by
  rw [← RawQMod.toQMod_ofQMod E4Delta]; exact rawEqCheck_sound (by decide)
private theorem E6Delta_raw : E6Delta = RawQMod.toQMod rawE6Delta := by
  rw [← RawQMod.toQMod_ofQMod E6Delta]; exact rawEqCheck_sound (by decide)
private theorem E4SqDelta_raw : E4SqDelta = RawQMod.toQMod rawE4SqDelta := by
  rw [← RawQMod.toQMod_ofQMod E4SqDelta]; exact rawEqCheck_sound (by decide)

/-! #### 5B. Structural Proof that `dim M₁₄ = 1` and `dim S₁₄ = 0` (`k = 15` Sanity Baseline) -/

/-- Every holomorphic homogeneous weight-14 modular form is a scalar multiple of `E₁₄ = E₄² E₆`
    (`dim M₁₄ = 1`), since `(0, 2, 1)` is the unique solution to `4b + 6c = 14` in `ℕ`. -/
theorem holomorphic_wt14_eq_smul_E14 {f : QMod}
    (hhol : IsHolomorphic f) (hhom : QMod.isHomog 14 f) :
    f = QMod.smulQ (QMod.evalConst f) E14 := by
  have hcoeff : ∀ m : Mon, QMod.coeff f m = QMod.coeff (QMod.smulQ (QMod.coeff f (0, 2, 1)) E14) m := by
    intro ⟨a, b, c⟩
    rw [QMod.coeff_smulQ]
    unfold E14
    rw [QMod.coeff_mono]
    by_cases heq : (0, 2, 1) = (a, b, c)
    · simp only [heq, ↓reduceIte]; exact (RatQ.mul_one _).symm
    · simp only [heq, ↓reduceIte, RatQ.mul_zero]
      by_cases hz : QMod.coeff f (a, b, c) = 0
      · exact hz
      · have ha0 : a = 0 := hhol a b c hz
        have hw : monWeight (a, b, c) = 14 := hhom (a, b, c) hz
        unfold monWeight at hw; dsimp only at hw
        rw [ha0, Nat.mul_zero, Nat.zero_add] at hw
        have hbc : b = 2 ∧ c = 1 := by
          match c with
          | 0 =>
            rw [Nat.mul_zero, Nat.add_zero] at hw
            match b with
            | 0 => exact absurd hw (by decide)
            | 1 => exact absurd hw (by decide)
            | 2 => exact absurd hw (by decide)
            | 3 => exact absurd hw (by decide)
            | b' + 4 =>
              have hle : 16 ≤ 4 * (b' + 4) := Nat.mul_le_mul_left 4 (Nat.le_add_left 4 b')
              rw [hw] at hle; exact absurd hle (by decide)
          | 1 =>
            match b with
            | 0 => exact absurd hw (by decide)
            | 1 => exact absurd hw (by decide)
            | 2 => exact ⟨rfl, rfl⟩
            | b' + 3 =>
              have hle : 18 ≤ 4 * (b' + 3) + 6 * 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_add_left 3 b')) 6
              rw [hw] at hle; exact absurd hle (by decide)
          | 2 =>
            match b with
            | 0 => exact absurd hw (by decide)
            | b' + 1 =>
              have hle : 16 ≤ 4 * (b' + 1) + 6 * 2 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.succ_pos b')) 12
              rw [hw] at hle; exact absurd hle (by decide)
          | c' + 3 =>
            have hle : 18 ≤ 4 * b + 6 * (c' + 3) :=
              Nat.le_trans (Nat.mul_le_mul_left 6 (Nat.le_add_left 3 c')) (Nat.le_add_left _ _)
            rw [hw] at hle; exact absurd hle (by decide)
        exact False.elim (heq (by rw [ha0, hbc.1, hbc.2]))
  have hf_eq : f = QMod.smulQ (QMod.coeff f (0, 2, 1)) E14 := QMod.ext_coeff hcoeff
  have hev : QMod.evalConst f = QMod.coeff f (0, 2, 1) := by
    conv => lhs; rw [hf_eq]
    rw [QMod.evalConst_smulQ, evalConst_E14, RatQ.mul_one]
  rw [hev]
  exact hf_eq

/-- **`dim S₁₄ = 0`:** Every holomorphic weight-14 cusp form vanishes identically. -/
theorem cusp_space_wt14_trivial {f : QMod}
    (hhol : IsHolomorphic f) (hhom : QMod.isHomog 14 f) (hcusp : QMod.evalConst f = 0) :
    f = QMod.zero := by
  rw [holomorphic_wt14_eq_smul_E14 hhol hhom, hcusp, QMod.zero_smulQ]



/-! #### 5C. Verified Prime Witnesses (`p ∈ {13, 17, 19}`), `k = 15` Sanity Check, and Sharp Composite Counterexample (`k = 21`) -/

private def rawOne : RawQMod := [((0, 0, 0), RawQ.one)]

private theorem qmod_one_raw : QMod.one = RawQMod.toQMod rawOne := by
  rw [← RawQMod.toQMod_ofQMod QMod.one]; exact rawEqCheck_sound (by decide)

private def rawFinSum : Nat → (Nat → RawQMod) → RawQMod
  | 0, _ => []
  | n + 1, f => RawQMod.add (rawFinSum n f) (f n)

private theorem toQMod_rawFinSum (n : Nat) (f : Nat → RawQMod) :
    RawQMod.toQMod (rawFinSum n f) = CommQAlg.finSum n (fun i => RawQMod.toQMod (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold rawFinSum
    rw [RawQMod.toQMod_add, ih]
    rfl

private def rawLogAt : Nat → RawQMod
  | 1 => rawLog1 | 2 => rawLog2 | 3 => rawLog3 | 4 => rawLog4 | 5 => rawLog5
  | 6 => rawLog6 | 7 => rawLog7 | 8 => rawLog8 | 9 => rawLog9 | 10 => rawLog10
  | _ => []

private theorem weierstrassLog_eq_rawLogAt (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 10) :
    weierstrassLog m = RawQMod.toQMod (rawLogAt m) := by
  match m with
  | 1 => exact weierstrassLog_1_raw
  | 2 => exact weierstrassLog_2_raw
  | 3 => exact weierstrassLog_3_raw
  | 4 => exact weierstrassLog_4_raw
  | 5 => exact weierstrassLog_5_raw
  | 6 => exact weierstrassLog_6_raw
  | 7 => exact weierstrassLog_7_raw
  | 8 => exact weierstrassLog_8_raw
  | 9 => exact weierstrassLog_9_raw
  | 10 => exact weierstrassLog_10_raw
  | 0 => exact absurd h1 (by decide)
  | n + 11 => exact absurd (Nat.le_trans (Nat.le_add_left 11 n) h2) (by decide)

private def rawExpStep (K : Nat) (prev : Nat → RawQMod) (n : Nat) : RawQMod :=
  RawQMod.smul ⟨1, n + 1, Nat.succ_pos n⟩
    (rawFinSum (n + 1) (fun i =>
      RawQMod.mul (RawQMod.smul (RawQ.ofInt (-((K * (i + 1) : Nat) : Int))) (rawLogAt (i + 1)))
        (prev (n - i))))

private theorem ratQ_inv_ofNat_eq_raw (K : Nat) (hK : 0 < K) :
    RatQ.inv (RatQ.ofNat K) = (⟨1, K, hK⟩ : RawQ).toRatQ := by
  have h1 : RatQ.inv (RatQ.ofNat K) = RatQ.ofFrac 1 K := by
    rw [ratQ_ofFrac_eq_mul_inv 1 K hK]; exact (RatQ.one_mul _).symm
  rw [h1]; unfold RatQ.ofFrac RawQ.toRatQ; simp only [hK, ↓reduceDIte]

private def monsW : Nat → List Mon
  | 2 => [(1, 0, 0)]
  | 4 => [(0, 1, 0), (2, 0, 0)]
  | 6 => [(0, 0, 1), (1, 1, 0), (3, 0, 0)]
  | 8 => [(0, 2, 0), (1, 0, 1), (2, 1, 0), (4, 0, 0)]
  | 10 => [(0, 1, 1), (1, 2, 0), (2, 0, 1), (3, 1, 0), (5, 0, 0)]
  | 12 => [(0, 0, 2), (0, 3, 0), (1, 1, 1), (2, 2, 0), (3, 0, 1), (4, 1, 0), (6, 0, 0)]
  | 14 => [(0, 2, 1), (1, 0, 2), (1, 3, 0), (2, 1, 1), (3, 2, 0), (4, 0, 1), (5, 1, 0), (7, 0, 0)]
  | 16 => [(0, 1, 2), (0, 4, 0), (1, 2, 1), (2, 0, 2), (2, 3, 0), (3, 1, 1), (4, 2, 0), (5, 0, 1), (6, 1, 0), (8, 0, 0)]
  | 18 => [(0, 0, 3), (0, 3, 1), (1, 1, 2), (1, 4, 0), (2, 2, 1), (3, 0, 2), (3, 3, 0), (4, 1, 1), (5, 2, 0), (6, 0, 1), (7, 1, 0), (9, 0, 0)]
  | 20 => [(0, 2, 2), (0, 5, 0), (1, 0, 3), (1, 3, 1), (2, 1, 2), (2, 4, 0), (3, 2, 1), (4, 0, 2), (4, 3, 0), (5, 1, 1), (6, 2, 0), (7, 0, 1), (8, 1, 0), (10, 0, 0)]
  | _ => []

private theorem expFPS_negK_step_of_raw (K n : Nat) (hn : n < 10)
    (prev : Nat → RawQMod) (target : RawQMod)
    (hprev : ∀ i, i < n + 1 → psiCoeff K (n - i) = RawQMod.toQMod (prev (n - i)))
    (hchk : rawEqCheckOn (monsW (2 * (n + 1))) (rawExpStep K prev n) target = true) :
    psiCoeff K (n + 1) = RawQMod.toQMod target := by
  rw [psiCoeff_eq_exp_weierstrassLog, expFPS_negK_weierstrassLog_succ]
  have hsum : CommQAlg.finSum (n + 1) (fun i =>
      QMod.mul (QMod.smulQ (-(RatQ.ofNat (K * (i + 1)))) (weierstrassLog (i + 1)))
        (FPS.expFPS (FPS.smulQ (-(RatQ.ofNat K)) weierstrassLog) (n - i))) =
      CommQAlg.finSum (n + 1) (fun i =>
        RawQMod.toQMod (RawQMod.mul (RawQMod.smul (RawQ.ofInt (-((K * (i + 1) : Nat) : Int))) (rawLogAt (i + 1)))
          (prev (n - i)))) := by
    apply CommQAlg.finSum_congr; intro i hi
    rw [← psiCoeff_eq_exp_weierstrassLog, hprev i hi,
        weierstrassLog_eq_rawLogAt (i + 1) (Nat.succ_pos i) (Nat.le_trans hi hn),
        RawQMod.toQMod_mul, RawQMod.toQMod_smul, RawQ.toRatQ_ofInt]
    have hneg : RatQ.ofInt (-((K * (i + 1) : Nat) : Int)) = -(RatQ.ofNat (K * (i + 1))) := by
      apply RatQ.ext_equiv; rfl
    rw [hneg]
  rw [hsum, ← toQMod_rawFinSum]
  have hfrac : RatQ.ofFrac 1 (n + 1) = (⟨1, n + 1, Nat.succ_pos n⟩ : RawQ).toRatQ := by
    unfold RatQ.ofFrac RawQ.toRatQ; simp only [Nat.succ_pos, ↓reduceDIte]
  rw [hfrac, ← RawQMod.toQMod_smul]
  exact rawEqCheckOn_sound hchk

private theorem smulQ_eq_of_raw (mons : List Mon) (s : RawQ) (a b : QMod)
    (h : rawEqCheckOn mons (RawQMod.smul s (RawQMod.ofQMod a)) (RawQMod.ofQMod b) = true) :
    QMod.smulQ s.toRatQ a = b := by
  rw [← RawQMod.toQMod_ofQMod a, ← RawQMod.toQMod_ofQMod b, ← RawQMod.toQMod_smul]
  exact rawEqCheckOn_sound h

private theorem aE_closed_form_of_mul (aE : RatQ) (k M : Nat) (hk : 0 < k)
    (hmul : aE * RatQ.ofNat (k * 16 ^ M) = altSign M * RatQ.ofNat (binomNat (2 * M) M)) :
    aE = altSign M * RatQ.ofNat (binomNat (2 * M) M) * RatQ.inv (RatQ.ofNat (k * 16 ^ M)) := by
  have hpos : 0 < k * 16 ^ M := Nat.mul_pos hk (Nat.pow_pos (by decide : 0 < 16))
  have hne : RatQ.ofNat (k * 16 ^ M) ≠ 0 := RatQ.ofNat_ne_zero hpos
  rw [← hmul, RatQ.mul_assoc, RatQ.mul_inv_cancel _ hne, RatQ.mul_one]

private def checkPrimeAux (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d' + 2 => decide (¬ (d' + 2 ∣ p)) && checkPrimeAux p (d' + 1)

private theorem isPrime_of_check {p : Nat} (h2 : 2 ≤ p)
    (hchk : checkPrimeAux p (p - 1) = true) : IsPrime p := by
  refine ⟨h2, fun d hd => ?_⟩
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) h2
  have hle : d ≤ p := Nat.le_of_dvd hp_pos hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · have hpos : 0 < d := by
        cases d with
        | zero => rcases hd with ⟨k, hk⟩; rw [Nat.zero_mul] at hk; rw [hk] at h2; exact absurd h2 (by decide)
        | succ _ => exact Nat.succ_pos _
      have haux : ∀ m, checkPrimeAux p m = true → ∀ x, 2 ≤ x → x ≤ m → ¬ (x ∣ p) := by
        intro m
        induction m with
        | zero => intro _ x hx1 hx2; exact absurd (Nat.le_trans hx1 hx2) (by decide)
        | succ m' ih =>
          cases m' with
          | zero => intro _ x hx1 hx2; exact absurd (Nat.le_trans hx1 hx2) (by decide)
          | succ m'' =>
            intro hc x hx1 hx2
            unfold checkPrimeAux at hc
            have hp2 := (Bool.and_eq_true _ _).mp hc
            by_cases hxm : x = m'' + 2
            · subst hxm; exact of_decide_eq_true hp2.1
            · exact ih hp2.2 x hx1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hx2 hxm))
      have hd2 : 2 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hpos (Ne.symm h1))
      have hdm : d ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hle hp)
      exact False.elim (haux (p - 1) hchk d hd2 hdm hd)

private theorem nat_sub_ne_add_succ {n i m : Nat} (h : n - i = m + (n + 1)) : False :=
  Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.sub_le n i) (Nat.lt_succ_self n))
    (h ▸ Nat.le_add_left (n + 1) m)

/-- Primality certificates for the three verified prime cusp-form witnesses `p ∈ {13, 17, 19}`. -/
theorem isPrime_13 : IsPrime 13 := isPrime_of_check (by decide) (by decide)
theorem isPrime_17 : IsPrime 17 := isPrime_of_check (by decide) (by decide)
theorem isPrime_19 : IsPrime 19 := isPrime_of_check (by decide) (by decide)

/-! ##### Verified Exact Witness: `k = 13` (weight `12`, `n = 6`) -/

private def rawPsi_13_1 : RawQMod :=
  [
    ((1, 0, 0), ⟨(-13), 24, by decide⟩)
  ]
private def rawPsi_13_2 : RawQMod :=
  [
    ((0, 1, 0), ⟨13, 2880, by decide⟩),
    ((2, 0, 0), ⟨169, 1152, by decide⟩)
  ]
private def rawPsi_13_3 : RawQMod :=
  [
    ((0, 0, 1), ⟨(-13), 181440, by decide⟩),
    ((1, 1, 0), ⟨(-169), 69120, by decide⟩),
    ((3, 0, 0), ⟨(-2197), 82944, by decide⟩)
  ]
private def rawPsi_13_4 : RawQMod :=
  [
    ((0, 2, 0), ⟨1339, 116121600, by decide⟩),
    ((1, 0, 1), ⟨169, 4354560, by decide⟩),
    ((2, 1, 0), ⟨2197, 3317760, by decide⟩),
    ((4, 0, 0), ⟨28561, 7962624, by decide⟩)
  ]
private def rawPsi_13_5 : RawQMod :=
  [
    ((0, 1, 1), ⟨(-403), 1149603840, by decide⟩),
    ((1, 2, 0), ⟨(-17407), 2786918400, by decide⟩),
    ((2, 0, 1), ⟨(-2197), 209018880, by decide⟩),
    ((3, 1, 0), ⟨(-28561), 238878720, by decide⟩),
    ((5, 0, 0), ⟨(-371293), 955514880, by decide⟩)
  ]
private def rawPsi_13_6 : RawQMod :=
  [
    ((0, 0, 2), ⟨41, 14780620800, by decide⟩),
    ((0, 3, 0), ⟨1921, 88289574912, by decide⟩),
    ((1, 1, 1), ⟨5239, 27590492160, by decide⟩),
    ((2, 2, 0), ⟨226291, 133772083200, by decide⟩),
    ((3, 0, 1), ⟨28561, 15049359360, by decide⟩),
    ((4, 1, 0), ⟨371293, 22932357120, by decide⟩),
    ((6, 0, 0), ⟨4826809, 137594142720, by decide⟩)
  ]
private def rawPsi_13 : Nat → RawQMod
  | 0 => rawOne
  | 1 => rawPsi_13_1
  | 2 => rawPsi_13_2
  | 3 => rawPsi_13_3
  | 4 => rawPsi_13_4
  | 5 => rawPsi_13_5
  | 6 => rawPsi_13_6
  | _ => []

private theorem psiCoeff_13_0 : psiCoeff 13 0 = RawQMod.toQMod (rawPsi_13 0) := by
  rw [psiCoeff_eq_exp_weierstrassLog]; change QMod.one = _; exact qmod_one_raw
private theorem psiCoeff_13_1 : psiCoeff 13 1 = RawQMod.toQMod (rawPsi_13 1) := by
  apply expFPS_negK_step_of_raw 13 0 (by decide) rawPsi_13 (rawPsi_13 1)
  · intro i hi
    match h : 0 - i with
    | 0 => exact psiCoeff_13_0
    | _ + 1 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_13_2 : psiCoeff 13 2 = RawQMod.toQMod (rawPsi_13 2) := by
  apply expFPS_negK_step_of_raw 13 1 (by decide) rawPsi_13 (rawPsi_13 2)
  · intro i hi
    match h : 1 - i with
    | 0 => exact psiCoeff_13_0
    | 1 => exact psiCoeff_13_1
    | _ + 2 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_13_3 : psiCoeff 13 3 = RawQMod.toQMod (rawPsi_13 3) := by
  apply expFPS_negK_step_of_raw 13 2 (by decide) rawPsi_13 (rawPsi_13 3)
  · intro i hi
    match h : 2 - i with
    | 0 => exact psiCoeff_13_0
    | 1 => exact psiCoeff_13_1
    | 2 => exact psiCoeff_13_2
    | _ + 3 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_13_4 : psiCoeff 13 4 = RawQMod.toQMod (rawPsi_13 4) := by
  apply expFPS_negK_step_of_raw 13 3 (by decide) rawPsi_13 (rawPsi_13 4)
  · intro i hi
    match h : 3 - i with
    | 0 => exact psiCoeff_13_0
    | 1 => exact psiCoeff_13_1
    | 2 => exact psiCoeff_13_2
    | 3 => exact psiCoeff_13_3
    | _ + 4 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_13_5 : psiCoeff 13 5 = RawQMod.toQMod (rawPsi_13 5) := by
  apply expFPS_negK_step_of_raw 13 4 (by decide) rawPsi_13 (rawPsi_13 5)
  · intro i hi
    match h : 4 - i with
    | 0 => exact psiCoeff_13_0
    | 1 => exact psiCoeff_13_1
    | 2 => exact psiCoeff_13_2
    | 3 => exact psiCoeff_13_3
    | 4 => exact psiCoeff_13_4
    | _ + 5 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_13_6 : psiCoeff 13 6 = RawQMod.toQMod (rawPsi_13 6) := by
  apply expFPS_negK_step_of_raw 13 5 (by decide) rawPsi_13 (rawPsi_13 6)
  · intro i hi
    match h : 5 - i with
    | 0 => exact psiCoeff_13_0
    | 1 => exact psiCoeff_13_1
    | 2 => exact psiCoeff_13_2
    | 3 => exact psiCoeff_13_3
    | 4 => exact psiCoeff_13_4
    | 5 => exact psiCoeff_13_5
    | _ + 6 => exact False.elim (nat_sub_ne_add_succ h)
  · decide

def aE_13 : RatQ := qBez 231 54525952 (-17231145) 73
def aDelta_13 : RatQ := qBez (-109967) 150450048000 (-28201431697) 20613
def bE_13 : RatQ := qBez 162443 86082335539200 (-11819939881693) 22305
def bDelta_13 : RatQ := qBez 32539 40120012800 (-12972207341) 10521
def P_13 : QMod :=
  ⟨[
    ((0, 1, 1), qBez 203016229 44144787456000 (-7122712194131) 32756442),
    ((1, 2, 0), qBez 968539 200658124800 93449883859 (-451065)),
    ((2, 0, 1), qBez 577811 160526499840 (-52490165989) 188937),
    ((3, 1, 0), qBez 542659 80263249920 39970627819 (-270241)),
    ((5, 0, 0), qBez 371293 57330892800 (-27136722443) 175746)
  ], by decide⟩
def Q_13 : QMod :=
  ⟨[
    ((0, 1, 1), qBez 403 27590492160 12186371227 (-178)),
    ((1, 2, 0), qBez 17407 133772083200 (-35020358657) 4557),
    ((2, 0, 1), qBez 2197 15049359360 (-4651121987) 679),
    ((3, 1, 0), qBez 28561 22932357120 (-8792034959) 10950),
    ((5, 0, 0), qBez 371293 137594142720 41660348917 (-112419))
  ], by decide⟩

theorem isHomog_P_13 : QMod.isHomog 10 P_13 :=
  qmodIsHomog_of_terms 10 P_13 (by decide)
theorem isHomog_Q_13 : QMod.isHomog 10 Q_13 :=
  qmodIsHomog_of_terms 10 Q_13 (by decide)

theorem weightProj_masterFormula_13_decomp_a (r : RatQ) :
    QMod.weightProj 12 (masterFormula r 13) =
      QMod.add (QMod.add (QMod.smulQ aE_13 E12) (QMod.smulQ aDelta_13 Delta)) (QMod.theta P_13) := by
  have hwp := weightProj_top_masterFormula_odd r 6
  change QMod.weightProj 12 (masterFormula r 13) = _ at hwp
  rw [hwp, psiCoeff_13_6, ratQ_inv_ofNat_eq_raw 13 (by decide), ← RawQMod.toQMod_smul]
  rw [E12_raw, Delta_raw, ← RawQMod.toQMod_ofQMod P_13,
      ← RawQ.toRatQ_ofRatQ aE_13, ← RawQ.toRatQ_ofRatQ aDelta_13,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_theta,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 12) (by decide)

theorem weightProj_masterFormula_13_decomp_b (r : RatQ) :
    QMod.weightProj 12 (masterFormula r 13) =
      QMod.add (QMod.add (QMod.smulQ bE_13 E12) (QMod.smulQ bDelta_13 Delta)) (QMod.mul QMod.E2 Q_13) := by
  have hwp := weightProj_top_masterFormula_odd r 6
  change QMod.weightProj 12 (masterFormula r 13) = _ at hwp
  rw [hwp, psiCoeff_13_6, ratQ_inv_ofNat_eq_raw 13 (by decide), ← RawQMod.toQMod_smul]
  rw [E12_raw, Delta_raw, E2_raw, ← RawQMod.toQMod_ofQMod Q_13,
      ← RawQ.toRatQ_ofRatQ bE_13, ← RawQ.toRatQ_ofRatQ bDelta_13,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_mul,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 12) (by decide)

theorem aE_13_closed_form :
    aE_13 = altSign 6 * RatQ.ofNat (binomNat 12 6) * RatQ.inv (RatQ.ofNat (13 * 16 ^ 6)) := by
  apply aE_closed_form_of_mul aE_13 13 6 (by decide)
  have hrhs : altSign 6 * RatQ.ofNat (binomNat 12 6) = RatQ.ofInt (924) := by decide
  rw [hrhs]
  exact ratQ_mul_eq_of_cross (by decide)

private def p_aE_13 : RatQ := qBez 231 4194304 (-453929) 25
private def p_aDelta_13 : RatQ := qBez (-1429571) 150450048000 20976820331 (-199321)
private def p_bE_13 : RatQ := qBez 162443 6621718118400 1423496355107 (-34921)
private def p_bDelta_13 : RatQ := qBez 423007 40120012800 (-16428636257) 173216
private def pP_13 : QMod :=
  ⟨[
    ((0, 1, 1), qBez 2639210977 44144787456000 13035110586913 (-779308474)),
    ((1, 2, 0), qBez 12591007 200658124800 38058933343 (-2388143)),
    ((2, 0, 1), qBez 7511543 160526499840 (-65778666553) 3077992),
    ((3, 1, 0), qBez 7054567 80263249920 (-9273528617) 815077),
    ((5, 0, 0), qBez 4826809 57330892800 2322628489 (-195547))
  ], by decide⟩
private def pQ_13 : QMod :=
  ⟨[
    ((0, 1, 1), qBez 5239 27590492160 (-5429623481) 1031),
    ((1, 2, 0), qBez 226291 133772083200 (-12984033989) 21964),
    ((2, 0, 1), qBez 28561 15049359360 1957507441 (-3715)),
    ((3, 1, 0), qBez 371293 22932357120 (-4204365323) 68072),
    ((5, 0, 0), qBez 4826809 137594142720 13788807049 (-483712))
  ], by decide⟩

private theorem p_smul_P_13 : QMod.smulQ (RatQ.ofNat 13) P_13 = pP_13 := by
  rw [← RawQ.toRatQ_ofNat 13]; exact smulQ_eq_of_raw (monsW 10) (RawQ.ofNat 13) P_13 pP_13 (by decide)
private theorem p_smul_Q_13 : QMod.smulQ (RatQ.ofNat 13) Q_13 = pQ_13 := by
  rw [← RawQ.toRatQ_ofNat 13]; exact smulQ_eq_of_raw (monsW 10) (RawQ.ofNat 13) Q_13 pQ_13 (by decide)

/-- Exact verified `13`-adic witness (`p = 13`): `v_13(a_E, a_Δ, b_E, b_Δ) = (-1, +1, -1, +1)`
    on `(1/13)·Ψ_{13,6}`, `(0, +2, 0, +2)` on `Ψ_{13,6}`, and sharp `min v_13(13·P_{10}) = min v_13(13·Q_{10}) = 2`. -/
theorem witness_13_padic_valuations :
    HasPadicVal 13 (-1) aE_13 ∧ HasPadicVal 13 1 aDelta_13 ∧
    HasPadicVal 13 (-1) bE_13 ∧ HasPadicVal 13 1 bDelta_13 ∧
    HasPadicVal 13 0 (RatQ.ofNat 13 * aE_13) ∧ HasPadicVal 13 2 (RatQ.ofNat 13 * aDelta_13) ∧
    HasPadicVal 13 0 (RatQ.ofNat 13 * bE_13) ∧ HasPadicVal 13 2 (RatQ.ofNat 13 * bDelta_13) ∧
    QModIsZLocDiv 13 2 (QMod.smulQ (RatQ.ofNat 13) P_13) ∧
    (∃ m : Mon, HasPadicVal 13 2 (QMod.coeff (QMod.smulQ (RatQ.ofNat 13) P_13) m)) ∧
    QModIsZLocDiv 13 2 (QMod.smulQ (RatQ.ofNat 13) Q_13) ∧
    (∃ m : Mon, HasPadicVal 13 2 (QMod.coeff (QMod.smulQ (RatQ.ofNat 13) Q_13) m)) := by
  have hpaE : RatQ.ofNat 13 * aE_13 = p_aE_13 := ratQ_mul_eq_of_cross (by decide)
  have hpaD : RatQ.ofNat 13 * aDelta_13 = p_aDelta_13 := ratQ_mul_eq_of_cross (by decide)
  have hpbE : RatQ.ofNat 13 * bE_13 = p_bE_13 := ratQ_mul_eq_of_cross (by decide)
  have hpbD : RatQ.ofNat 13 * bDelta_13 = p_bDelta_13 := ratQ_mul_eq_of_cross (by decide)
  rw [hpaE, hpaD, hpbE, hpbD, p_smul_P_13, p_smul_Q_13]
  refine ⟨by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide,
          qmodIsZLocDiv_of_terms isPrime_13 pP_13 (by decide), ?_,
          qmodIsZLocDiv_of_terms isPrime_13 pQ_13 (by decide), ?_⟩
  · refine ⟨(0, 1, 1), ?_⟩
    have hc : QMod.coeff pP_13 (0, 1, 1) = qBez 2639210977 44144787456000 13035110586913 (-779308474) :=
      coeff_eq_of_mem_terms pP_13 (0, 1, 1) (qBez 2639210977 44144787456000 13035110586913 (-779308474)) (List.Mem.head _)
    rw [hc]; decide
  · refine ⟨(0, 1, 1), ?_⟩
    have hc : QMod.coeff pQ_13 (0, 1, 1) = qBez 5239 27590492160 (-5429623481) 1031 :=
      coeff_eq_of_mem_terms pQ_13 (0, 1, 1) (qBez 5239 27590492160 (-5429623481) 1031) (List.Mem.head _)
    rw [hc]; decide

/-! ##### Verified Exact Witness: `k = 15` (weight `14`, `n = 7`) -/

private def rawPsi_15_1 : RawQMod :=
  [
    ((1, 0, 0), ⟨(-5), 8, by decide⟩)
  ]
private def rawPsi_15_2 : RawQMod :=
  [
    ((0, 1, 0), ⟨1, 192, by decide⟩),
    ((2, 0, 0), ⟨25, 128, by decide⟩)
  ]
private def rawPsi_15_3 : RawQMod :=
  [
    ((0, 0, 1), ⟨(-1), 12096, by decide⟩),
    ((1, 1, 0), ⟨(-5), 1536, by decide⟩),
    ((3, 0, 0), ⟨(-125), 3072, by decide⟩)
  ]
private def rawPsi_15_4 : RawQMod :=
  [
    ((0, 2, 0), ⟨13, 860160, by decide⟩),
    ((1, 0, 1), ⟨5, 96768, by decide⟩),
    ((2, 1, 0), ⟨25, 24576, by decide⟩),
    ((4, 0, 0), ⟨625, 98304, by decide⟩)
  ]
private def rawPsi_15_5 : RawQMod :=
  [
    ((0, 1, 1), ⟨(-59), 127733760, by decide⟩),
    ((1, 2, 0), ⟨(-13), 1376256, by decide⟩),
    ((2, 0, 1), ⟨(-25), 1548288, by decide⟩),
    ((3, 1, 0), ⟨(-125), 589824, by decide⟩),
    ((5, 0, 0), ⟨(-625), 786432, by decide⟩)
  ]
private def rawPsi_15_6 : RawQMod :=
  [
    ((0, 0, 2), ⟨17, 4649508864, by decide⟩),
    ((0, 3, 0), ⟨11351, 354248294400, by decide⟩),
    ((1, 1, 1), ⟨59, 204374016, by decide⟩),
    ((2, 2, 0), ⟨65, 22020096, by decide⟩),
    ((3, 0, 1), ⟨125, 37158912, by decide⟩),
    ((4, 1, 0), ⟨625, 18874368, by decide⟩),
    ((6, 0, 0), ⟨3125, 37748736, by decide⟩)
  ]
private def rawPsi_15_7 : RawQMod :=
  [
    ((0, 2, 1), ⟨(-193), 135258439680, by decide⟩),
    ((1, 0, 2), ⟨(-85), 37196070912, by decide⟩),
    ((1, 3, 0), ⟨(-11351), 566797271040, by decide⟩),
    ((2, 1, 1), ⟨(-295), 3269984256, by decide⟩),
    ((3, 2, 0), ⟨(-325), 528482304, by decide⟩),
    ((4, 0, 1), ⟨(-625), 1189085184, by decide⟩),
    ((5, 1, 0), ⟨(-625), 150994944, by decide⟩),
    ((7, 0, 0), ⟨(-15625), 2113929216, by decide⟩)
  ]
private def rawPsi_15 : Nat → RawQMod
  | 0 => rawOne
  | 1 => rawPsi_15_1
  | 2 => rawPsi_15_2
  | 3 => rawPsi_15_3
  | 4 => rawPsi_15_4
  | 5 => rawPsi_15_5
  | 6 => rawPsi_15_6
  | 7 => rawPsi_15_7
  | _ => []

private theorem psiCoeff_15_0 : psiCoeff 15 0 = RawQMod.toQMod (rawPsi_15 0) := by
  rw [psiCoeff_eq_exp_weierstrassLog]; change QMod.one = _; exact qmod_one_raw
private theorem psiCoeff_15_1 : psiCoeff 15 1 = RawQMod.toQMod (rawPsi_15 1) := by
  apply expFPS_negK_step_of_raw 15 0 (by decide) rawPsi_15 (rawPsi_15 1)
  · intro i hi
    match h : 0 - i with
    | 0 => exact psiCoeff_15_0
    | _ + 1 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_15_2 : psiCoeff 15 2 = RawQMod.toQMod (rawPsi_15 2) := by
  apply expFPS_negK_step_of_raw 15 1 (by decide) rawPsi_15 (rawPsi_15 2)
  · intro i hi
    match h : 1 - i with
    | 0 => exact psiCoeff_15_0
    | 1 => exact psiCoeff_15_1
    | _ + 2 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_15_3 : psiCoeff 15 3 = RawQMod.toQMod (rawPsi_15 3) := by
  apply expFPS_negK_step_of_raw 15 2 (by decide) rawPsi_15 (rawPsi_15 3)
  · intro i hi
    match h : 2 - i with
    | 0 => exact psiCoeff_15_0
    | 1 => exact psiCoeff_15_1
    | 2 => exact psiCoeff_15_2
    | _ + 3 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_15_4 : psiCoeff 15 4 = RawQMod.toQMod (rawPsi_15 4) := by
  apply expFPS_negK_step_of_raw 15 3 (by decide) rawPsi_15 (rawPsi_15 4)
  · intro i hi
    match h : 3 - i with
    | 0 => exact psiCoeff_15_0
    | 1 => exact psiCoeff_15_1
    | 2 => exact psiCoeff_15_2
    | 3 => exact psiCoeff_15_3
    | _ + 4 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_15_5 : psiCoeff 15 5 = RawQMod.toQMod (rawPsi_15 5) := by
  apply expFPS_negK_step_of_raw 15 4 (by decide) rawPsi_15 (rawPsi_15 5)
  · intro i hi
    match h : 4 - i with
    | 0 => exact psiCoeff_15_0
    | 1 => exact psiCoeff_15_1
    | 2 => exact psiCoeff_15_2
    | 3 => exact psiCoeff_15_3
    | 4 => exact psiCoeff_15_4
    | _ + 5 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_15_6 : psiCoeff 15 6 = RawQMod.toQMod (rawPsi_15 6) := by
  apply expFPS_negK_step_of_raw 15 5 (by decide) rawPsi_15 (rawPsi_15 6)
  · intro i hi
    match h : 5 - i with
    | 0 => exact psiCoeff_15_0
    | 1 => exact psiCoeff_15_1
    | 2 => exact psiCoeff_15_2
    | 3 => exact psiCoeff_15_3
    | 4 => exact psiCoeff_15_4
    | 5 => exact psiCoeff_15_5
    | _ + 6 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_15_7 : psiCoeff 15 7 = RawQMod.toQMod (rawPsi_15 7) := by
  apply expFPS_negK_step_of_raw 15 6 (by decide) rawPsi_15 (rawPsi_15 7)
  · intro i hi
    match h : 6 - i with
    | 0 => exact psiCoeff_15_0
    | 1 => exact psiCoeff_15_1
    | 2 => exact psiCoeff_15_2
    | 3 => exact psiCoeff_15_3
    | 4 => exact psiCoeff_15_4
    | 5 => exact psiCoeff_15_5
    | 6 => exact psiCoeff_15_6
    | _ + 7 => exact False.elim (nat_sub_ne_add_succ h)
  · decide

def aE_15 : RatQ := qBez (-143) 167772160 10559087 (-9)
def bE_15 : RatQ := qBez (-193) 2028876595200 (-315369418943) 30
def P_15 : QMod :=
  ⟨[
    ((0, 0, 2), qBez (-243453319) 942697221193728 316730083731511 (-81796136)),
    ((0, 3, 0), qBez (-1018641187) 1923871879987200 448838053776523 (-237648324)),
    ((1, 1, 1), qBez (-2673733) 3453103374336 (-886796163443) 686645),
    ((2, 2, 0), qBez (-48283) 57076088832 (-5312427629) 4494),
    ((3, 0, 1), qBez (-47875) 85614133248 5924587435 (-3313)),
    ((4, 1, 0), qBez (-1625) 1409286144 148300265 (-171)),
    ((6, 0, 0), qBez (-3125) 3170893824 (-557062627) 549)
  ], by decide⟩
def Q_15 : QMod :=
  ⟨[
    ((0, 0, 2), qBez (-17) 111588212736 (-52512100111) 8),
    ((0, 3, 0), qBez (-11351) 8501959065600 3191511547751 (-4261)),
    ((1, 1, 1), qBez (-59) 9809952768 1662703859 (-10)),
    ((2, 2, 0), qBez (-65) 1585446912 536612801 (-22)),
    ((3, 0, 1), qBez (-125) 3567255552 342456533 (-12)),
    ((4, 1, 0), qBez (-125) 452984832 115964117 (-32)),
    ((6, 0, 0), qBez (-3125) 6341787648 2613831197 (-1288))
  ], by decide⟩

theorem isHomog_P_15 : QMod.isHomog 12 P_15 :=
  qmodIsHomog_of_terms 12 P_15 (by decide)
theorem isHomog_Q_15 : QMod.isHomog 12 Q_15 :=
  qmodIsHomog_of_terms 12 Q_15 (by decide)

theorem weightProj_masterFormula_15_decomp_a (r : RatQ) :
    QMod.weightProj 14 (masterFormula r 15) =
      QMod.add (QMod.smulQ aE_15 E14) (QMod.theta P_15) := by
  have hwp := weightProj_top_masterFormula_odd r 7
  change QMod.weightProj 14 (masterFormula r 15) = _ at hwp
  rw [hwp, psiCoeff_15_7, ratQ_inv_ofNat_eq_raw 15 (by decide), ← RawQMod.toQMod_smul]
  rw [E14_raw, ← RawQMod.toQMod_ofQMod P_15, ← RawQ.toRatQ_ofRatQ aE_15,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_theta, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 14) (by decide)

theorem weightProj_masterFormula_15_decomp_b (r : RatQ) :
    QMod.weightProj 14 (masterFormula r 15) =
      QMod.add (QMod.smulQ bE_15 E14) (QMod.mul QMod.E2 Q_15) := by
  have hwp := weightProj_top_masterFormula_odd r 7
  change QMod.weightProj 14 (masterFormula r 15) = _ at hwp
  rw [hwp, psiCoeff_15_7, ratQ_inv_ofNat_eq_raw 15 (by decide), ← RawQMod.toQMod_smul]
  rw [E14_raw, E2_raw, ← RawQMod.toQMod_ofQMod Q_15, ← RawQ.toRatQ_ofRatQ bE_15,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_mul, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 14) (by decide)

theorem aE_15_closed_form :
    aE_15 = altSign 7 * RatQ.ofNat (binomNat 14 7) * RatQ.inv (RatQ.ofNat (15 * 16 ^ 7)) := by
  apply aE_closed_form_of_mul aE_15 15 7 (by decide)
  have hrhs : altSign 7 * RatQ.ofNat (binomNat 14 7) = RatQ.ofInt (-3432) := by decide
  rw [hrhs]
  exact ratQ_mul_eq_of_cross (by decide)

/-- Exact valuations at the `k = 15` (`dim S₁₄ = 0`) sanity baseline. -/
theorem witness_15_valuations :
    HasPadicVal 3 0 aE_15 ∧ HasPadicVal 5 (-1) aE_15 ∧
    HasPadicVal 3 (-5) bE_15 ∧ HasPadicVal 5 (-2) bE_15 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ##### Verified Exact Witness: `k = 17` (weight `16`, `n = 8`) -/

private def rawPsi_17_1 : RawQMod :=
  [
    ((1, 0, 0), ⟨(-17), 24, by decide⟩)
  ]
private def rawPsi_17_2 : RawQMod :=
  [
    ((0, 1, 0), ⟨17, 2880, by decide⟩),
    ((2, 0, 0), ⟨289, 1152, by decide⟩)
  ]
private def rawPsi_17_3 : RawQMod :=
  [
    ((0, 0, 1), ⟨(-17), 181440, by decide⟩),
    ((1, 1, 0), ⟨(-289), 69120, by decide⟩),
    ((3, 0, 0), ⟨(-4913), 82944, by decide⟩)
  ]
private def rawPsi_17_4 : RawQMod :=
  [
    ((0, 2, 0), ⟨2227, 116121600, by decide⟩),
    ((1, 0, 1), ⟨289, 4354560, by decide⟩),
    ((2, 1, 0), ⟨4913, 3317760, by decide⟩),
    ((4, 0, 0), ⟨83521, 7962624, by decide⟩)
  ]
private def rawPsi_17_5 : RawQMod :=
  [
    ((0, 1, 1), ⟨(-3383), 5748019200, by decide⟩),
    ((1, 2, 0), ⟨(-37859), 2786918400, by decide⟩),
    ((2, 0, 1), ⟨(-4913), 209018880, by decide⟩),
    ((3, 1, 0), ⟨(-83521), 238878720, by decide⟩),
    ((5, 0, 0), ⟨(-1419857), 955514880, by decide⟩)
  ]
private def rawPsi_17_6 : RawQMod :=
  [
    ((0, 0, 2), ⟨43877, 9415255449600, by decide⟩),
    ((0, 3, 0), ⟨6474229, 143470559232000, by decide⟩),
    ((1, 1, 1), ⟨57511, 137952460800, by decide⟩),
    ((2, 2, 0), ⟨643603, 133772083200, by decide⟩),
    ((3, 0, 1), ⟨83521, 15049359360, by decide⟩),
    ((4, 1, 0), ⟨1419857, 22932357120, by decide⟩),
    ((6, 0, 0), ⟨24137569, 137594142720, by decide⟩)
  ]
private def rawPsi_17_7 : RawQMod :=
  [
    ((0, 2, 1), ⟨(-6093973), 3012881743872000, by decide⟩),
    ((1, 0, 2), ⟨(-745909), 225966130790400, by decide⟩),
    ((1, 3, 0), ⟨(-110061893), 3443293421568000, by decide⟩),
    ((2, 1, 1), ⟨(-977687), 6621718118400, by decide⟩),
    ((3, 2, 0), ⟨(-10941251), 9631589990400, by decide⟩),
    ((4, 0, 1), ⟨(-1419857), 1444738498560, by decide⟩),
    ((5, 1, 0), ⟨(-24137569), 2751882854400, by decide⟩),
    ((7, 0, 0), ⟨(-410338673), 23115815976960, by decide⟩)
  ]
private def rawPsi_17_8 : RawQMod :=
  [
    ((0, 1, 2), ⟨1321, 42568187904000, by decide⟩),
    ((0, 4, 0), ⟨122051, 1423934264180736, by decide⟩),
    ((1, 2, 1), ⟨103597541, 72309161852928000, by decide⟩),
    ((2, 0, 2), ⟨12680453, 10846374277939200, by decide⟩),
    ((2, 3, 0), ⟨1871052181, 165278084235264000, by decide⟩),
    ((3, 1, 1), ⟨16620679, 476763704524800, by decide⟩),
    ((4, 2, 0), ⟨186001267, 924632639078400, by decide⟩),
    ((5, 0, 1), ⟨24137569, 173368619827200, by decide⟩),
    ((6, 1, 0), ⟨410338673, 396271131033600, by decide⟩),
    ((8, 0, 0), ⟨6975757441, 4438236667576320, by decide⟩)
  ]
private def rawPsi_17 : Nat → RawQMod
  | 0 => rawOne
  | 1 => rawPsi_17_1
  | 2 => rawPsi_17_2
  | 3 => rawPsi_17_3
  | 4 => rawPsi_17_4
  | 5 => rawPsi_17_5
  | 6 => rawPsi_17_6
  | 7 => rawPsi_17_7
  | 8 => rawPsi_17_8
  | _ => []

private theorem psiCoeff_17_0 : psiCoeff 17 0 = RawQMod.toQMod (rawPsi_17 0) := by
  rw [psiCoeff_eq_exp_weierstrassLog]; change QMod.one = _; exact qmod_one_raw
private theorem psiCoeff_17_1 : psiCoeff 17 1 = RawQMod.toQMod (rawPsi_17 1) := by
  apply expFPS_negK_step_of_raw 17 0 (by decide) rawPsi_17 (rawPsi_17 1)
  · intro i hi
    match h : 0 - i with
    | 0 => exact psiCoeff_17_0
    | _ + 1 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_17_2 : psiCoeff 17 2 = RawQMod.toQMod (rawPsi_17 2) := by
  apply expFPS_negK_step_of_raw 17 1 (by decide) rawPsi_17 (rawPsi_17 2)
  · intro i hi
    match h : 1 - i with
    | 0 => exact psiCoeff_17_0
    | 1 => exact psiCoeff_17_1
    | _ + 2 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_17_3 : psiCoeff 17 3 = RawQMod.toQMod (rawPsi_17 3) := by
  apply expFPS_negK_step_of_raw 17 2 (by decide) rawPsi_17 (rawPsi_17 3)
  · intro i hi
    match h : 2 - i with
    | 0 => exact psiCoeff_17_0
    | 1 => exact psiCoeff_17_1
    | 2 => exact psiCoeff_17_2
    | _ + 3 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_17_4 : psiCoeff 17 4 = RawQMod.toQMod (rawPsi_17 4) := by
  apply expFPS_negK_step_of_raw 17 3 (by decide) rawPsi_17 (rawPsi_17 4)
  · intro i hi
    match h : 3 - i with
    | 0 => exact psiCoeff_17_0
    | 1 => exact psiCoeff_17_1
    | 2 => exact psiCoeff_17_2
    | 3 => exact psiCoeff_17_3
    | _ + 4 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_17_5 : psiCoeff 17 5 = RawQMod.toQMod (rawPsi_17 5) := by
  apply expFPS_negK_step_of_raw 17 4 (by decide) rawPsi_17 (rawPsi_17 5)
  · intro i hi
    match h : 4 - i with
    | 0 => exact psiCoeff_17_0
    | 1 => exact psiCoeff_17_1
    | 2 => exact psiCoeff_17_2
    | 3 => exact psiCoeff_17_3
    | 4 => exact psiCoeff_17_4
    | _ + 5 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_17_6 : psiCoeff 17 6 = RawQMod.toQMod (rawPsi_17 6) := by
  apply expFPS_negK_step_of_raw 17 5 (by decide) rawPsi_17 (rawPsi_17 6)
  · intro i hi
    match h : 5 - i with
    | 0 => exact psiCoeff_17_0
    | 1 => exact psiCoeff_17_1
    | 2 => exact psiCoeff_17_2
    | 3 => exact psiCoeff_17_3
    | 4 => exact psiCoeff_17_4
    | 5 => exact psiCoeff_17_5
    | _ + 6 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_17_7 : psiCoeff 17 7 = RawQMod.toQMod (rawPsi_17 7) := by
  apply expFPS_negK_step_of_raw 17 6 (by decide) rawPsi_17 (rawPsi_17 7)
  · intro i hi
    match h : 6 - i with
    | 0 => exact psiCoeff_17_0
    | 1 => exact psiCoeff_17_1
    | 2 => exact psiCoeff_17_2
    | 3 => exact psiCoeff_17_3
    | 4 => exact psiCoeff_17_4
    | 5 => exact psiCoeff_17_5
    | 6 => exact psiCoeff_17_6
    | _ + 7 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_17_8 : psiCoeff 17 8 = RawQMod.toQMod (rawPsi_17 8) := by
  apply expFPS_negK_step_of_raw 17 7 (by decide) rawPsi_17 (rawPsi_17 8)
  · intro i hi
    match h : 7 - i with
    | 0 => exact psiCoeff_17_0
    | 1 => exact psiCoeff_17_1
    | 2 => exact psiCoeff_17_2
    | 3 => exact psiCoeff_17_3
    | 4 => exact psiCoeff_17_4
    | 5 => exact psiCoeff_17_5
    | 6 => exact psiCoeff_17_6
    | 7 => exact psiCoeff_17_7
    | _ + 8 => exact False.elim (nat_sub_ne_add_succ h)
  · decide

def aE_17 : RatQ := qBez 6435 36507222016 4674739851 (-824)
def aDelta_17 : RatQ := qBez (-102267937) 3531627447828480 (-1171145300555807) 33913717
def bE_17 : RatQ := qBez 62339749 9077580934152192000 (-3329117339698455251) 22862516
def bDelta_17 : RatQ := qBez 8815843 2587272855552000 (-441381466218293) 1503958
def P_17 : QMod :=
  ⟨[
    ((0, 2, 1), qBez 178091295991937 1263385675894358016000 440829744303142655873 (-62140913873481)),
    ((1, 0, 2), qBez 4312935139 102547538627788800 16915988451846859 (-711451118)),
    ((1, 3, 0), qBez 1711471180423 17188920760467456000 (-1056868710968333513) 105230593911),
    ((2, 1, 1), qBez 104111383 762821927239680 (-256395023848793) 34993279),
    ((3, 2, 0), qBez 9509951623 61025754179174400 (-10105711269581513) 1574824049),
    ((4, 0, 1), qBez 254154403 2773897917235200 750788605005067 (-68789925)),
    ((5, 1, 0), qBez 1134465743 5547795834470400 671597444674607 (-137334595)),
    ((7, 0, 0), qBez 410338673 2588971389419520 812478425258897 (-128773659))
  ], by decide⟩
def Q_17 : QMod :=
  ⟨[
    ((0, 2, 1), qBez 6093973 72309161852928000 23860337416335037 (-2010869)),
    ((1, 0, 2), qBez 745909 10846374277939200 (-5111737528531811) 351536),
    ((1, 3, 0), qBez 110061893 165278084235264000 (-64322808415600243) 42833810),
    ((2, 1, 1), qBez 977687 476763704524800 126157537606823 (-258708)),
    ((3, 2, 0), qBez 10941251 924632639078400 (-897146048149) 10616),
    ((4, 0, 1), qBez 1419857 173368619827200 30479929826993 (-249625)),
    ((5, 1, 0), qBez 24137569 396271131033600 (-136610582981471) 8321190),
    ((7, 0, 0), qBez 410338673 4438236667576320 1922037592152977 (-177702636))
  ], by decide⟩

theorem isHomog_P_17 : QMod.isHomog 14 P_17 :=
  qmodIsHomog_of_terms 14 P_17 (by decide)
theorem isHomog_Q_17 : QMod.isHomog 14 Q_17 :=
  qmodIsHomog_of_terms 14 Q_17 (by decide)

theorem weightProj_masterFormula_17_decomp_a (r : RatQ) :
    QMod.weightProj 16 (masterFormula r 17) =
      QMod.add (QMod.add (QMod.smulQ aE_17 E16) (QMod.smulQ aDelta_17 E4Delta)) (QMod.theta P_17) := by
  have hwp := weightProj_top_masterFormula_odd r 8
  change QMod.weightProj 16 (masterFormula r 17) = _ at hwp
  rw [hwp, psiCoeff_17_8, ratQ_inv_ofNat_eq_raw 17 (by decide), ← RawQMod.toQMod_smul]
  rw [E16_raw, E4Delta_raw, ← RawQMod.toQMod_ofQMod P_17,
      ← RawQ.toRatQ_ofRatQ aE_17, ← RawQ.toRatQ_ofRatQ aDelta_17,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_theta,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 16) (by decide)

theorem weightProj_masterFormula_17_decomp_b (r : RatQ) :
    QMod.weightProj 16 (masterFormula r 17) =
      QMod.add (QMod.add (QMod.smulQ bE_17 E16) (QMod.smulQ bDelta_17 E4Delta)) (QMod.mul QMod.E2 Q_17) := by
  have hwp := weightProj_top_masterFormula_odd r 8
  change QMod.weightProj 16 (masterFormula r 17) = _ at hwp
  rw [hwp, psiCoeff_17_8, ratQ_inv_ofNat_eq_raw 17 (by decide), ← RawQMod.toQMod_smul]
  rw [E16_raw, E4Delta_raw, E2_raw, ← RawQMod.toQMod_ofQMod Q_17,
      ← RawQ.toRatQ_ofRatQ bE_17, ← RawQ.toRatQ_ofRatQ bDelta_17,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_mul,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 16) (by decide)

theorem aE_17_closed_form :
    aE_17 = altSign 8 * RatQ.ofNat (binomNat 16 8) * RatQ.inv (RatQ.ofNat (17 * 16 ^ 8)) := by
  apply aE_closed_form_of_mul aE_17 17 8 (by decide)
  have hrhs : altSign 8 * RatQ.ofNat (binomNat 16 8) = RatQ.ofInt (12870) := by decide
  rw [hrhs]
  exact ratQ_mul_eq_of_cross (by decide)

private def p_aE_17 : RatQ := qBez 6435 2147483648 379772555 (-1138)
private def p_aDelta_17 : RatQ := qBez (-1738554929) 3531627447828480 (-899862064227631) 442985465
private def p_bE_17 : RatQ := qBez 62339749 533975349067776000 (-125265245291799251) 14624278
private def p_bDelta_17 : RatQ := qBez 149869331 2587272855552000 430613947084571 (-24943571)
private def pP_17 : QMod :=
  ⟨[
    ((0, 2, 1), qBez 3027552031862929 1263385675894358016000 (-419969665356647378831) 1006406862078141),
    ((1, 0, 2), qBez 73319897363 102547538627788800 (-29165982628652773) 20853224577),
    ((1, 3, 0), qBez 29095010067191 17188920760467456000 (-7139959649072972089) 12085528856872),
    ((2, 1, 1), qBez 1769893511 762821927239680 (-194569572518089) 451438811),
    ((3, 2, 0), qBez 161669177591 61025754179174400 17354297625075911 (-45974934066)),
    ((4, 0, 1), qBez 4320624851 2773897917235200 207334501308251 (-322944328)),
    ((5, 1, 0), qBez 19285917631 5547795834470400 (-1918539856596929) 6669459863),
    ((7, 0, 0), qBez 6975757441 2588971389419520 47792848544641 (-128773659))
  ], by decide⟩
private def pQ_17 : QMod :=
  ⟨[
    ((0, 2, 1), qBez 103597541 72309161852928000 (-28370811503185939) 40646942),
    ((1, 0, 2), qBez 12680453 10846374277939200 975353589843917 (-1140282)),
    ((1, 3, 0), qBez 1871052181 165278084235264000 (-81561616605747779) 923328954),
    ((2, 1, 1), qBez 16620679 476763704524800 (-216938358740681) 7562788),
    ((3, 2, 0), qBez 186001267 924632639078400 (-435174015216197) 87540624),
    ((4, 0, 1), qBez 24137569 173368619827200 11991091156129 (-1669482)),
    ((5, 1, 0), qBez 410338673 396271131033600 178444615605137 (-184779362)),
    ((7, 0, 0), qBez 6975757441 4438236667576320 1157352015438721 (-1819057328))
  ], by decide⟩

private theorem p_smul_P_17 : QMod.smulQ (RatQ.ofNat 17) P_17 = pP_17 := by
  rw [← RawQ.toRatQ_ofNat 17]; exact smulQ_eq_of_raw (monsW 14) (RawQ.ofNat 17) P_17 pP_17 (by decide)
private theorem p_smul_Q_17 : QMod.smulQ (RatQ.ofNat 17) Q_17 = pQ_17 := by
  rw [← RawQ.toRatQ_ofNat 17]; exact smulQ_eq_of_raw (monsW 14) (RawQ.ofNat 17) Q_17 pQ_17 (by decide)

/-- Exact verified `17`-adic witness (`p = 17`): `v_17(a_E, a_Δ, b_E, b_Δ) = (-1, +1, -1, +1)`
    on `(1/17)·Ψ_{17,8}`, `(0, +2, 0, +2)` on `Ψ_{17,8}`, and sharp `min v_17(17·P_{14}) = min v_17(17·Q_{14}) = 2`. -/
theorem witness_17_padic_valuations :
    HasPadicVal 17 (-1) aE_17 ∧ HasPadicVal 17 1 aDelta_17 ∧
    HasPadicVal 17 (-1) bE_17 ∧ HasPadicVal 17 1 bDelta_17 ∧
    HasPadicVal 17 0 (RatQ.ofNat 17 * aE_17) ∧ HasPadicVal 17 2 (RatQ.ofNat 17 * aDelta_17) ∧
    HasPadicVal 17 0 (RatQ.ofNat 17 * bE_17) ∧ HasPadicVal 17 2 (RatQ.ofNat 17 * bDelta_17) ∧
    QModIsZLocDiv 17 2 (QMod.smulQ (RatQ.ofNat 17) P_17) ∧
    (∃ m : Mon, HasPadicVal 17 2 (QMod.coeff (QMod.smulQ (RatQ.ofNat 17) P_17) m)) ∧
    QModIsZLocDiv 17 2 (QMod.smulQ (RatQ.ofNat 17) Q_17) ∧
    (∃ m : Mon, HasPadicVal 17 2 (QMod.coeff (QMod.smulQ (RatQ.ofNat 17) Q_17) m)) := by
  have hpaE : RatQ.ofNat 17 * aE_17 = p_aE_17 := ratQ_mul_eq_of_cross (by decide)
  have hpaD : RatQ.ofNat 17 * aDelta_17 = p_aDelta_17 := ratQ_mul_eq_of_cross (by decide)
  have hpbE : RatQ.ofNat 17 * bE_17 = p_bE_17 := ratQ_mul_eq_of_cross (by decide)
  have hpbD : RatQ.ofNat 17 * bDelta_17 = p_bDelta_17 := ratQ_mul_eq_of_cross (by decide)
  rw [hpaE, hpaD, hpbE, hpbD, p_smul_P_17, p_smul_Q_17]
  refine ⟨by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide,
          qmodIsZLocDiv_of_terms isPrime_17 pP_17 (by decide), ?_,
          qmodIsZLocDiv_of_terms isPrime_17 pQ_17 (by decide), ?_⟩
  · refine ⟨(0, 2, 1), ?_⟩
    have hc : QMod.coeff pP_17 (0, 2, 1) = qBez 3027552031862929 1263385675894358016000 (-419969665356647378831) 1006406862078141 :=
      coeff_eq_of_mem_terms pP_17 (0, 2, 1) (qBez 3027552031862929 1263385675894358016000 (-419969665356647378831) 1006406862078141) (List.Mem.head _)
    rw [hc]; decide
  · refine ⟨(0, 2, 1), ?_⟩
    have hc : QMod.coeff pQ_17 (0, 2, 1) = qBez 103597541 72309161852928000 (-28370811503185939) 40646942 :=
      coeff_eq_of_mem_terms pQ_17 (0, 2, 1) (qBez 103597541 72309161852928000 (-28370811503185939) 40646942) (List.Mem.head _)
    rw [hc]; decide

/-! ##### Verified Exact Witness: `k = 19` (weight `18`, `n = 9`) -/

private def rawPsi_19_1 : RawQMod :=
  [
    ((1, 0, 0), ⟨(-19), 24, by decide⟩)
  ]
private def rawPsi_19_2 : RawQMod :=
  [
    ((0, 1, 0), ⟨19, 2880, by decide⟩),
    ((2, 0, 0), ⟨361, 1152, by decide⟩)
  ]
private def rawPsi_19_3 : RawQMod :=
  [
    ((0, 0, 1), ⟨(-19), 181440, by decide⟩),
    ((1, 1, 0), ⟨(-361), 69120, by decide⟩),
    ((3, 0, 0), ⟨(-6859), 82944, by decide⟩)
  ]
private def rawPsi_19_4 : RawQMod :=
  [
    ((0, 2, 0), ⟨551, 23224320, by decide⟩),
    ((1, 0, 1), ⟨361, 4354560, by decide⟩),
    ((2, 1, 0), ⟨6859, 3317760, by decide⟩),
    ((4, 0, 0), ⟨130321, 7962624, by decide⟩)
  ]
private def rawPsi_19_5 : RawQMod :=
  [
    ((0, 1, 1), ⟨(-4199), 5748019200, by decide⟩),
    ((1, 2, 0), ⟨(-10469), 557383680, by decide⟩),
    ((2, 0, 1), ⟨(-6859), 209018880, by decide⟩),
    ((3, 1, 0), ⟨(-130321), 238878720, by decide⟩),
    ((5, 0, 0), ⟨(-2476099), 955514880, by decide⟩)
  ]
private def rawPsi_19_6 : RawQMod :=
  [
    ((0, 0, 2), ⟨54473, 9415255449600, by decide⟩),
    ((0, 3, 0), ⟨1760179, 28694111846400, by decide⟩),
    ((1, 1, 1), ⟨79781, 137952460800, by decide⟩),
    ((2, 2, 0), ⟨198911, 26754416640, by decide⟩),
    ((3, 0, 1), ⟨130321, 15049359360, by decide⟩),
    ((4, 1, 0), ⟨2476099, 22932357120, by decide⟩),
    ((6, 0, 0), ⟨47045881, 137594142720, by decide⟩)
  ]
private def rawPsi_19_7 : RawQMod :=
  [
    ((0, 2, 1), ⟨(-8328479), 3012881743872000, by decide⟩),
    ((1, 0, 2), ⟨(-1034987), 225966130790400, by decide⟩),
    ((1, 3, 0), ⟨(-33443401), 688658684313600, by decide⟩),
    ((2, 1, 1), ⟨(-1515839), 6621718118400, by decide⟩),
    ((3, 2, 0), ⟨(-3779309), 1926317998080, by decide⟩),
    ((4, 0, 1), ⟨(-2476099), 1444738498560, by decide⟩),
    ((5, 1, 0), ⟨(-47045881), 2751882854400, by decide⟩),
    ((7, 0, 0), ⟨(-893871739), 23115815976960, by decide⟩)
  ]
private def rawPsi_19_8 : RawQMod :=
  [
    ((0, 1, 2), ⟨19612123, 460970906812416000, by decide⟩),
    ((0, 4, 0), ⟨1001394943, 7867236809598566400, by decide⟩),
    ((1, 2, 1), ⟨158241101, 72309161852928000, by decide⟩),
    ((2, 0, 2), ⟨19664753, 10846374277939200, by decide⟩),
    ((2, 3, 0), ⟨635424619, 33055616847052800, by decide⟩),
    ((3, 1, 1), ⟨28800941, 476763704524800, by decide⟩),
    ((4, 2, 0), ⟨71806871, 184926527815680, by decide⟩),
    ((5, 0, 1), ⟨47045881, 173368619827200, by decide⟩),
    ((6, 1, 0), ⟨893871739, 396271131033600, by decide⟩),
    ((8, 0, 0), ⟨16983563041, 4438236667576320, by decide⟩)
  ]
private def rawPsi_19_9 : RawQMod :=
  [
    ((0, 0, 3), ⟨(-4381), 19538798247936000, by decide⟩),
    ((0, 3, 1), ⟨(-132627097), 17701282821596774400, by decide⟩),
    ((1, 1, 2), ⟨(-372630337), 11063301763497984000, by decide⟩),
    ((1, 4, 0), ⟨(-19026503917), 188813683430365593600, by decide⟩),
    ((2, 2, 1), ⟨(-3006580919), 3470839768940544000, by decide⟩),
    ((3, 0, 2), ⟨(-373630307), 780938948011622400, by decide⟩),
    ((3, 3, 0), ⟨(-12073067761), 2380004412987801600, by decide⟩),
    ((4, 1, 1), ⟨(-547217879), 45769315634380800, by decide⟩),
    ((5, 2, 0), ⟨(-1364330549), 22191183337881600, by decide⟩),
    ((6, 0, 1), ⟨(-893871739), 24965081255116800, by decide⟩),
    ((7, 1, 0), ⟨(-16983563041), 66573550013644800, by decide⟩),
    ((9, 0, 0), ⟨(-322687697779), 958659120196485120, by decide⟩)
  ]
private def rawPsi_19 : Nat → RawQMod
  | 0 => rawOne
  | 1 => rawPsi_19_1
  | 2 => rawPsi_19_2
  | 3 => rawPsi_19_3
  | 4 => rawPsi_19_4
  | 5 => rawPsi_19_5
  | 6 => rawPsi_19_6
  | 7 => rawPsi_19_7
  | 8 => rawPsi_19_8
  | 9 => rawPsi_19_9
  | _ => []

private theorem psiCoeff_19_0 : psiCoeff 19 0 = RawQMod.toQMod (rawPsi_19 0) := by
  rw [psiCoeff_eq_exp_weierstrassLog]; change QMod.one = _; exact qmod_one_raw
private theorem psiCoeff_19_1 : psiCoeff 19 1 = RawQMod.toQMod (rawPsi_19 1) := by
  apply expFPS_negK_step_of_raw 19 0 (by decide) rawPsi_19 (rawPsi_19 1)
  · intro i hi
    match h : 0 - i with
    | 0 => exact psiCoeff_19_0
    | _ + 1 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_2 : psiCoeff 19 2 = RawQMod.toQMod (rawPsi_19 2) := by
  apply expFPS_negK_step_of_raw 19 1 (by decide) rawPsi_19 (rawPsi_19 2)
  · intro i hi
    match h : 1 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | _ + 2 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_3 : psiCoeff 19 3 = RawQMod.toQMod (rawPsi_19 3) := by
  apply expFPS_negK_step_of_raw 19 2 (by decide) rawPsi_19 (rawPsi_19 3)
  · intro i hi
    match h : 2 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | 2 => exact psiCoeff_19_2
    | _ + 3 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_4 : psiCoeff 19 4 = RawQMod.toQMod (rawPsi_19 4) := by
  apply expFPS_negK_step_of_raw 19 3 (by decide) rawPsi_19 (rawPsi_19 4)
  · intro i hi
    match h : 3 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | 2 => exact psiCoeff_19_2
    | 3 => exact psiCoeff_19_3
    | _ + 4 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_5 : psiCoeff 19 5 = RawQMod.toQMod (rawPsi_19 5) := by
  apply expFPS_negK_step_of_raw 19 4 (by decide) rawPsi_19 (rawPsi_19 5)
  · intro i hi
    match h : 4 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | 2 => exact psiCoeff_19_2
    | 3 => exact psiCoeff_19_3
    | 4 => exact psiCoeff_19_4
    | _ + 5 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_6 : psiCoeff 19 6 = RawQMod.toQMod (rawPsi_19 6) := by
  apply expFPS_negK_step_of_raw 19 5 (by decide) rawPsi_19 (rawPsi_19 6)
  · intro i hi
    match h : 5 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | 2 => exact psiCoeff_19_2
    | 3 => exact psiCoeff_19_3
    | 4 => exact psiCoeff_19_4
    | 5 => exact psiCoeff_19_5
    | _ + 6 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_7 : psiCoeff 19 7 = RawQMod.toQMod (rawPsi_19 7) := by
  apply expFPS_negK_step_of_raw 19 6 (by decide) rawPsi_19 (rawPsi_19 7)
  · intro i hi
    match h : 6 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | 2 => exact psiCoeff_19_2
    | 3 => exact psiCoeff_19_3
    | 4 => exact psiCoeff_19_4
    | 5 => exact psiCoeff_19_5
    | 6 => exact psiCoeff_19_6
    | _ + 7 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_8 : psiCoeff 19 8 = RawQMod.toQMod (rawPsi_19 8) := by
  apply expFPS_negK_step_of_raw 19 7 (by decide) rawPsi_19 (rawPsi_19 8)
  · intro i hi
    match h : 7 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | 2 => exact psiCoeff_19_2
    | 3 => exact psiCoeff_19_3
    | 4 => exact psiCoeff_19_4
    | 5 => exact psiCoeff_19_5
    | 6 => exact psiCoeff_19_6
    | 7 => exact psiCoeff_19_7
    | _ + 8 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_19_9 : psiCoeff 19 9 = RawQMod.toQMod (rawPsi_19 9) := by
  apply expFPS_negK_step_of_raw 19 8 (by decide) rawPsi_19 (rawPsi_19 9)
  · intro i hi
    match h : 8 - i with
    | 0 => exact psiCoeff_19_0
    | 1 => exact psiCoeff_19_1
    | 2 => exact psiCoeff_19_2
    | 3 => exact psiCoeff_19_3
    | 4 => exact psiCoeff_19_4
    | 5 => exact psiCoeff_19_5
    | 6 => exact psiCoeff_19_6
    | 7 => exact psiCoeff_19_7
    | 8 => exact psiCoeff_19_8
    | _ + 9 => exact False.elim (nat_sub_ne_add_succ h)
  · decide

def aE_19 : RatQ := qBez (-12155) 326417514496 (-79382161485) 2956
def aDelta_19 : RatQ := qBez 140463325571 24475200640450560000 6196372819757356331 (-35561021359)
def bE_19 : RatQ := qBez (-6146823973) 15134596812465242112000 1689813104370956709037 (-686307262)
def bDelta_19 : RatQ := qBez (-2233632913) 33041520864608256000 (-14576122825041627023) 985357418
def P_19 : QMod :=
  ⟨[
    ((0, 1, 2), qBez (-2381832540495329) 169932315087329034240000 58517187467074834228769 (-820197978328708)),
    ((0, 4, 0), qBez (-25949971958098369) 2114713254420094648320000 (-294211852789026023758271) 3610318946863098),
    ((1, 2, 1), qBez (-23544654047491) 897078586433863680000 251800783025740253611 (-6608743553668)),
    ((2, 0, 2), qBez (-1248400739273) 174930324354603417600 (-78527580645378589063) 560416783612),
    ((2, 3, 0), qBez (-344745281519) 17770699616975585280 1164568830513284879 (-22592223040)),
    ((3, 1, 1), qBez (-177803586671) 7140013238963404800 2113129472363033231 (-52622031180)),
    ((4, 2, 0), qBez (-6970218685) 234338896048029696 (-114888015057935723) 3417249986),
    ((5, 0, 1), qBez (-171858603293) 10984635752251392000 (-871234853401264843) 13630784709),
    ((6, 1, 0), qBez (-149276580413) 3994413000818688000 1955011354931891477 (-73061400930)),
    ((8, 0, 0), qBez (-16983563041) 639106080130990080 (-89161888086185759) 2369382164)
  ], by decide⟩
def Q_19 : QMod :=
  ⟨[
    ((0, 1, 2), qBez (-19612123) 11063301763497984000 (-1489277376383888813) 2640070),
    ((0, 4, 0), qBez (-1001394943) 188813683430365593600 (-94273455600361345793) 499990043),
    ((1, 2, 1), qBez (-158241101) 3470839768940544000 1325802412941184901 (-60445439)),
    ((2, 0, 2), qBez (-19664753) 780938948011622400 122765462306083217 (-3091346)),
    ((2, 3, 0), qBez (-635424619) 2380004412987801600 (-930098794963999421) 248322091),
    ((3, 1, 1), qBez (-28800941) 45769315634380800 16847997542401061 (-10601823)),
    ((4, 2, 0), qBez (-71806871) 22191183337881600 (-3026611878903769) 9793598),
    ((5, 0, 1), qBez (-47045881) 24965081255116800 2534171234542921 (-4775563)),
    ((6, 1, 0), qBez (-893871739) 66573550013644800 10207006711777459 (-137047744)),
    ((8, 0, 0), qBez (-16983563041) 958659120196485120 230391151979309281 (-4081599571))
  ], by decide⟩

theorem isHomog_P_19 : QMod.isHomog 16 P_19 :=
  qmodIsHomog_of_terms 16 P_19 (by decide)
theorem isHomog_Q_19 : QMod.isHomog 16 Q_19 :=
  qmodIsHomog_of_terms 16 Q_19 (by decide)

theorem weightProj_masterFormula_19_decomp_a (r : RatQ) :
    QMod.weightProj 18 (masterFormula r 19) =
      QMod.add (QMod.add (QMod.smulQ aE_19 E18) (QMod.smulQ aDelta_19 E6Delta)) (QMod.theta P_19) := by
  have hwp := weightProj_top_masterFormula_odd r 9
  change QMod.weightProj 18 (masterFormula r 19) = _ at hwp
  rw [hwp, psiCoeff_19_9, ratQ_inv_ofNat_eq_raw 19 (by decide), ← RawQMod.toQMod_smul]
  rw [E18_raw, E6Delta_raw, ← RawQMod.toQMod_ofQMod P_19,
      ← RawQ.toRatQ_ofRatQ aE_19, ← RawQ.toRatQ_ofRatQ aDelta_19,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_theta,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 18) (by decide)

theorem weightProj_masterFormula_19_decomp_b (r : RatQ) :
    QMod.weightProj 18 (masterFormula r 19) =
      QMod.add (QMod.add (QMod.smulQ bE_19 E18) (QMod.smulQ bDelta_19 E6Delta)) (QMod.mul QMod.E2 Q_19) := by
  have hwp := weightProj_top_masterFormula_odd r 9
  change QMod.weightProj 18 (masterFormula r 19) = _ at hwp
  rw [hwp, psiCoeff_19_9, ratQ_inv_ofNat_eq_raw 19 (by decide), ← RawQMod.toQMod_smul]
  rw [E18_raw, E6Delta_raw, E2_raw, ← RawQMod.toQMod_ofQMod Q_19,
      ← RawQ.toRatQ_ofRatQ bE_19, ← RawQ.toRatQ_ofRatQ bDelta_19,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_mul,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 18) (by decide)

theorem aE_19_closed_form :
    aE_19 = altSign 9 * RatQ.ofNat (binomNat 18 9) * RatQ.inv (RatQ.ofNat (19 * 16 ^ 9)) := by
  apply aE_closed_form_of_mul aE_19 19 9 (by decide)
  have hrhs : altSign 9 * RatQ.ofNat (binomNat 18 9) = RatQ.ofInt (-48620) := by decide
  rw [hrhs]
  exact ratQ_mul_eq_of_cross (by decide)

private def p_aE_19 : RatQ := qBez (-12155) 17179869184 6517184435 (-4611)
private def p_aDelta_19 : RatQ := qBez 2668803185849 24475200640450560000 (-8691054298073503351) 947682257638
private def p_bE_19 : RatQ := qBez (-6146823973) 796557726971854848000 96697650427247013037 (-746190032)
private def p_bDelta_19 : RatQ := qBez (-42439025347) 33041520864608256000 9667000124347784683 (-12416440060)
private def pP_19 : QMod :=
  ⟨[
    ((0, 1, 2), qBez (-45254818269411251) 169932315087329034240000 65686494372546214416251 (-17493025761796011)),
    ((0, 4, 0), qBez (-493049467203869011) 2114713254420094648320000 986221444052201358480091 (-229939428676022223)),
    ((1, 2, 1), qBez (-447348426902329) 897078586433863680000 (-270035301872496938231) 134659180731278),
    ((2, 0, 2), qBez (-23719614046187) 174930324354603417600 (-40960467266515382077) 5554019740704),
    ((2, 3, 0), qBez (-6550160348861) 17770699616975585280 2867193035865265301 (-1056828067597)),
    ((3, 1, 1), qBez (-3378268146749) 7140013238963404800 1614378022537718549 (-763836377864)),
    ((4, 2, 0), qBez (-132434155015) 234338896048029696 (-104715746496956489) 59178999466),
    ((5, 0, 1), qBez (-3265313462567) 10984635752251392000 1688561705439626903 (-501945025170)),
    ((6, 1, 0), qBez (-2836255027847) 3994413000818688000 1784753440077968183 (-1267274044234)),
    ((8, 0, 0), qBez (-322687697779) 639106080130990080 28944431160252859 (-14614180877))
  ], by decide⟩
private def pQ_19 : QMod :=
  ⟨[
    ((0, 1, 2), qBez (-372630337) 11063301763497984000 (-4736615341282513727) 159537054),
    ((0, 4, 0), qBez (-19026503917) 188813683430365593600 (-74524696821732657947) 7509754644),
    ((1, 2, 1), qBez (-3006580919) 3470839768940544000 (-660924034885315321) 572518965),
    ((2, 0, 2), qBez (-373630307) 780938948011622400 129767489807418443 (-62085605)),
    ((2, 3, 0), qBez (-12073067761) 2380004412987801600 827891162944769041 (-4199650242)),
    ((3, 1, 1), qBez (-547217879) 45769315634380800 (-20793465429843481) 248606646),
    ((4, 2, 0), qBez (-1364330549) 22191183337881600 (-2495209397614051) 153407340),
    ((5, 0, 1), qBez (-893871739) 24965081255116800 (-6436380791633741) 230453842),
    ((6, 1, 0), qBez (-16983563041) 66573550013644800 4041081932916961 (-1030919483)),
    ((8, 0, 0), qBez (-322687697779) 958659120196485120 (-290608608905242181) 97819778675)
  ], by decide⟩

private theorem p_smul_P_19 : QMod.smulQ (RatQ.ofNat 19) P_19 = pP_19 := by
  rw [← RawQ.toRatQ_ofNat 19]; exact smulQ_eq_of_raw (monsW 16) (RawQ.ofNat 19) P_19 pP_19 (by decide)
private theorem p_smul_Q_19 : QMod.smulQ (RatQ.ofNat 19) Q_19 = pQ_19 := by
  rw [← RawQ.toRatQ_ofNat 19]; exact smulQ_eq_of_raw (monsW 16) (RawQ.ofNat 19) Q_19 pQ_19 (by decide)

/-- Exact verified `19`-adic witness (`p = 19`): `v_19(a_E, a_Δ, b_E, b_Δ) = (-1, +1, -1, +1)`
    on `(1/19)·Ψ_{19,9}`, `(0, +2, 0, +2)` on `Ψ_{19,9}`, and sharp `min v_19(19·P_{16}) = min v_19(19·Q_{16}) = 2`. -/
theorem witness_19_padic_valuations :
    HasPadicVal 19 (-1) aE_19 ∧ HasPadicVal 19 1 aDelta_19 ∧
    HasPadicVal 19 (-1) bE_19 ∧ HasPadicVal 19 1 bDelta_19 ∧
    HasPadicVal 19 0 (RatQ.ofNat 19 * aE_19) ∧ HasPadicVal 19 2 (RatQ.ofNat 19 * aDelta_19) ∧
    HasPadicVal 19 0 (RatQ.ofNat 19 * bE_19) ∧ HasPadicVal 19 2 (RatQ.ofNat 19 * bDelta_19) ∧
    QModIsZLocDiv 19 2 (QMod.smulQ (RatQ.ofNat 19) P_19) ∧
    (∃ m : Mon, HasPadicVal 19 2 (QMod.coeff (QMod.smulQ (RatQ.ofNat 19) P_19) m)) ∧
    QModIsZLocDiv 19 2 (QMod.smulQ (RatQ.ofNat 19) Q_19) ∧
    (∃ m : Mon, HasPadicVal 19 2 (QMod.coeff (QMod.smulQ (RatQ.ofNat 19) Q_19) m)) := by
  have hpaE : RatQ.ofNat 19 * aE_19 = p_aE_19 := ratQ_mul_eq_of_cross (by decide)
  have hpaD : RatQ.ofNat 19 * aDelta_19 = p_aDelta_19 := ratQ_mul_eq_of_cross (by decide)
  have hpbE : RatQ.ofNat 19 * bE_19 = p_bE_19 := ratQ_mul_eq_of_cross (by decide)
  have hpbD : RatQ.ofNat 19 * bDelta_19 = p_bDelta_19 := ratQ_mul_eq_of_cross (by decide)
  rw [hpaE, hpaD, hpbE, hpbD, p_smul_P_19, p_smul_Q_19]
  refine ⟨by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide,
          qmodIsZLocDiv_of_terms isPrime_19 pP_19 (by decide), ?_,
          qmodIsZLocDiv_of_terms isPrime_19 pQ_19 (by decide), ?_⟩
  · refine ⟨(0, 1, 2), ?_⟩
    have hc : QMod.coeff pP_19 (0, 1, 2) = qBez (-45254818269411251) 169932315087329034240000 65686494372546214416251 (-17493025761796011) :=
      coeff_eq_of_mem_terms pP_19 (0, 1, 2) (qBez (-45254818269411251) 169932315087329034240000 65686494372546214416251 (-17493025761796011)) (List.Mem.head _)
    rw [hc]; decide
  · refine ⟨(0, 1, 2), ?_⟩
    have hc : QMod.coeff pQ_19 (0, 1, 2) = qBez (-372630337) 11063301763497984000 (-4736615341282513727) 159537054 :=
      coeff_eq_of_mem_terms pQ_19 (0, 1, 2) (qBez (-372630337) 11063301763497984000 (-4736615341282513727) 159537054) (List.Mem.head _)
    rw [hc]; decide

/-! ##### Verified Exact Witness: `k = 21` (weight `20`, `n = 10`) -/

private def rawPsi_21_1 : RawQMod :=
  [
    ((1, 0, 0), ⟨(-7), 8, by decide⟩)
  ]
private def rawPsi_21_2 : RawQMod :=
  [
    ((0, 1, 0), ⟨7, 960, by decide⟩),
    ((2, 0, 0), ⟨49, 128, by decide⟩)
  ]
private def rawPsi_21_3 : RawQMod :=
  [
    ((0, 0, 1), ⟨(-1), 8640, by decide⟩),
    ((1, 1, 0), ⟨(-49), 7680, by decide⟩),
    ((3, 0, 0), ⟨(-343), 3072, by decide⟩)
  ]
private def rawPsi_21_4 : RawQMod :=
  [
    ((0, 2, 0), ⟨53, 1843200, by decide⟩),
    ((1, 0, 1), ⟨7, 69120, by decide⟩),
    ((2, 1, 0), ⟨343, 122880, by decide⟩),
    ((4, 0, 0), ⟨2401, 98304, by decide⟩)
  ]
private def rawPsi_21_5 : RawQMod :=
  [
    ((0, 1, 1), ⟨(-1), 1126400, by decide⟩),
    ((1, 2, 0), ⟨(-371), 14745600, by decide⟩),
    ((2, 0, 1), ⟨(-49), 1105920, by decide⟩),
    ((3, 1, 0), ⟨(-2401), 2949120, by decide⟩),
    ((5, 0, 0), ⟨(-16807), 3932160, by decide⟩)
  ]
private def rawPsi_21_6 : RawQMod :=
  [
    ((0, 0, 2), ⟨1051, 149448499200, by decide⟩),
    ((0, 3, 0), ⟨20503, 253034496000, by decide⟩),
    ((1, 1, 1), ⟨7, 9011200, by decide⟩),
    ((2, 2, 0), ⟨2597, 235929600, by decide⟩),
    ((3, 0, 1), ⟨343, 26542080, by decide⟩),
    ((4, 1, 0), ⟨16807, 94371840, by decide⟩),
    ((6, 0, 0), ⟨117649, 188743680, by decide⟩)
  ]
private def rawPsi_21_7 : RawQMod :=
  [
    ((0, 2, 1), ⟨(-58469), 15941173248000, by decide⟩),
    ((1, 0, 2), ⟨(-1051), 170798284800, by decide⟩),
    ((1, 3, 0), ⟨(-143521), 2024275968000, by decide⟩),
    ((2, 1, 1), ⟨(-49), 144179200, by decide⟩),
    ((3, 2, 0), ⟨(-18179), 5662310400, by decide⟩),
    ((4, 0, 1), ⟨(-2401), 849346560, by decide⟩),
    ((5, 1, 0), ⟨(-117649), 3774873600, by decide⟩),
    ((7, 0, 0), ⟨(-117649), 1509949440, by decide⟩)
  ]
private def rawPsi_21_8 : RawQMod :=
  [
    ((0, 1, 2), ⟨9203, 162599967129600, by decide⟩),
    ((0, 4, 0), ⟨9035479, 49554275696640000, by decide⟩),
    ((1, 2, 1), ⟨58469, 18218483712000, by decide⟩),
    ((2, 0, 2), ⟨7357, 2732772556800, by decide⟩),
    ((2, 3, 0), ⟨1004647, 32388415488000, by decide⟩),
    ((3, 1, 1), ⟨343, 3460300800, by decide⟩),
    ((4, 2, 0), ⟨127253, 181193932800, by decide⟩),
    ((5, 0, 1), ⟨16807, 33973862400, by decide⟩),
    ((6, 1, 0), ⟨823543, 181193932800, by decide⟩),
    ((8, 0, 0), ⟨823543, 96636764160, by decide⟩)
  ]
private def rawPsi_21_9 : RawQMod :=
  [
    ((0, 0, 3), ⟨(-96793), 324386934423552000, by decide⟩),
    ((0, 3, 1), ⟨(-22866611), 2118445286031360000, by decide⟩),
    ((1, 1, 2), ⟨(-9203), 185828533862400, by decide⟩),
    ((1, 4, 0), ⟨(-63248353), 396434205573120000, by decide⟩),
    ((2, 2, 1), ⟨(-409283), 291495739392000, by decide⟩),
    ((3, 0, 2), ⟨(-51499), 65586541363200, by decide⟩),
    ((3, 3, 0), ⟨(-7032529), 777321971712000, by decide⟩),
    ((4, 1, 1), ⟨(-2401), 110729625600, by decide⟩),
    ((5, 2, 0), ⟨(-890771), 7247757312000, by decide⟩),
    ((6, 0, 1), ⟨(-117649), 1630745395200, by decide⟩),
    ((7, 1, 0), ⟨(-823543), 1449551462400, by decide⟩),
    ((9, 0, 0), ⟨(-5764801), 6957847019520, by decide⟩)
  ]
private def rawPsi_21_10 : RawQMod :=
  [
    ((0, 2, 2), ⟨142157, 581534000087040000, by decide⟩),
    ((0, 5, 0), ⟨455, 1308771024371712, by decide⟩),
    ((1, 0, 3), ⟨96793, 370727925055488000, by decide⟩),
    ((1, 3, 1), ⟨160066277, 16947562288250880000, by decide⟩),
    ((2, 1, 2), ⟨64421, 2973256541798400, by decide⟩),
    ((2, 4, 0), ⟨442738471, 6342947289169920000, by decide⟩),
    ((3, 2, 1), ⟨2864981, 6995897745408000, by decide⟩),
    ((4, 0, 2), ⟨360493, 2098769323622400, by decide⟩),
    ((4, 3, 0), ⟨49227703, 24874303094784000, by decide⟩),
    ((5, 1, 1), ⟨16807, 4429185024000, by decide⟩),
    ((6, 2, 0), ⟨6235397, 347892350976000, by decide⟩),
    ((7, 0, 1), ⟨117649, 13045963161600, by decide⟩),
    ((8, 1, 0), ⟨5764801, 92771293593600, by decide⟩),
    ((10, 0, 0), ⟨40353607, 556627761561600, by decide⟩)
  ]
private def rawPsi_21 : Nat → RawQMod
  | 0 => rawOne
  | 1 => rawPsi_21_1
  | 2 => rawPsi_21_2
  | 3 => rawPsi_21_3
  | 4 => rawPsi_21_4
  | 5 => rawPsi_21_5
  | 6 => rawPsi_21_6
  | 7 => rawPsi_21_7
  | 8 => rawPsi_21_8
  | 9 => rawPsi_21_9
  | 10 => rawPsi_21_10
  | _ => []

private theorem psiCoeff_21_0 : psiCoeff 21 0 = RawQMod.toQMod (rawPsi_21 0) := by
  rw [psiCoeff_eq_exp_weierstrassLog]; change QMod.one = _; exact qmod_one_raw
private theorem psiCoeff_21_1 : psiCoeff 21 1 = RawQMod.toQMod (rawPsi_21 1) := by
  apply expFPS_negK_step_of_raw 21 0 (by decide) rawPsi_21 (rawPsi_21 1)
  · intro i hi
    match h : 0 - i with
    | 0 => exact psiCoeff_21_0
    | _ + 1 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_2 : psiCoeff 21 2 = RawQMod.toQMod (rawPsi_21 2) := by
  apply expFPS_negK_step_of_raw 21 1 (by decide) rawPsi_21 (rawPsi_21 2)
  · intro i hi
    match h : 1 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | _ + 2 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_3 : psiCoeff 21 3 = RawQMod.toQMod (rawPsi_21 3) := by
  apply expFPS_negK_step_of_raw 21 2 (by decide) rawPsi_21 (rawPsi_21 3)
  · intro i hi
    match h : 2 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | _ + 3 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_4 : psiCoeff 21 4 = RawQMod.toQMod (rawPsi_21 4) := by
  apply expFPS_negK_step_of_raw 21 3 (by decide) rawPsi_21 (rawPsi_21 4)
  · intro i hi
    match h : 3 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | 3 => exact psiCoeff_21_3
    | _ + 4 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_5 : psiCoeff 21 5 = RawQMod.toQMod (rawPsi_21 5) := by
  apply expFPS_negK_step_of_raw 21 4 (by decide) rawPsi_21 (rawPsi_21 5)
  · intro i hi
    match h : 4 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | 3 => exact psiCoeff_21_3
    | 4 => exact psiCoeff_21_4
    | _ + 5 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_6 : psiCoeff 21 6 = RawQMod.toQMod (rawPsi_21 6) := by
  apply expFPS_negK_step_of_raw 21 5 (by decide) rawPsi_21 (rawPsi_21 6)
  · intro i hi
    match h : 5 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | 3 => exact psiCoeff_21_3
    | 4 => exact psiCoeff_21_4
    | 5 => exact psiCoeff_21_5
    | _ + 6 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_7 : psiCoeff 21 7 = RawQMod.toQMod (rawPsi_21 7) := by
  apply expFPS_negK_step_of_raw 21 6 (by decide) rawPsi_21 (rawPsi_21 7)
  · intro i hi
    match h : 6 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | 3 => exact psiCoeff_21_3
    | 4 => exact psiCoeff_21_4
    | 5 => exact psiCoeff_21_5
    | 6 => exact psiCoeff_21_6
    | _ + 7 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_8 : psiCoeff 21 8 = RawQMod.toQMod (rawPsi_21 8) := by
  apply expFPS_negK_step_of_raw 21 7 (by decide) rawPsi_21 (rawPsi_21 8)
  · intro i hi
    match h : 7 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | 3 => exact psiCoeff_21_3
    | 4 => exact psiCoeff_21_4
    | 5 => exact psiCoeff_21_5
    | 6 => exact psiCoeff_21_6
    | 7 => exact psiCoeff_21_7
    | _ + 8 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_9 : psiCoeff 21 9 = RawQMod.toQMod (rawPsi_21 9) := by
  apply expFPS_negK_step_of_raw 21 8 (by decide) rawPsi_21 (rawPsi_21 9)
  · intro i hi
    match h : 8 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | 3 => exact psiCoeff_21_3
    | 4 => exact psiCoeff_21_4
    | 5 => exact psiCoeff_21_5
    | 6 => exact psiCoeff_21_6
    | 7 => exact psiCoeff_21_7
    | 8 => exact psiCoeff_21_8
    | _ + 9 => exact False.elim (nat_sub_ne_add_succ h)
  · decide
private theorem psiCoeff_21_10 : psiCoeff 21 10 = RawQMod.toQMod (rawPsi_21 10) := by
  apply expFPS_negK_step_of_raw 21 9 (by decide) rawPsi_21 (rawPsi_21 10)
  · intro i hi
    match h : 9 - i with
    | 0 => exact psiCoeff_21_0
    | 1 => exact psiCoeff_21_1
    | 2 => exact psiCoeff_21_2
    | 3 => exact psiCoeff_21_3
    | 4 => exact psiCoeff_21_4
    | 5 => exact psiCoeff_21_5
    | 6 => exact psiCoeff_21_6
    | 7 => exact psiCoeff_21_7
    | 8 => exact psiCoeff_21_8
    | 9 => exact psiCoeff_21_9
    | _ + 10 => exact False.elim (nat_sub_ne_add_succ h)
  · decide

def aE_21 : RatQ := qBez 46189 5772436045824 395043632485 (-3161)
def aDelta_21 : RatQ := qBez (-3910439609) 2349155194660454400 (-968298658493115511) 1611844733
def bE_21 : RatQ := qBez 14691407 521054464077987840000 39162270862782458543 (-1104201)
def bDelta_21 : RatQ := qBez 1163673887 84830604251627520000 5560067123886553823 (-76270881)
def P_21 : QMod :=
  ⟨[
    ((0, 0, 3), qBez 106398533422759 184808544690933596160000 84747070392761427343639 (-48790839280428)),
    ((0, 3, 1), qBez 5944778002151321 1327604239412420935680000 337550042231952516263081 (-1511489648883526)),
    ((1, 1, 2), qBez 419035810213 161745155873832960000 2996340278869407277 (-7762667572)),
    ((1, 4, 0), qBez 797362824881 323490311747665920000 32972200405326717521 (-81272316057)),
    ((2, 2, 1), qBez 135246112099 26864247342366720000 (-6455389733239602101) 32499193161),
    ((3, 0, 2), qBez 2521460767 2014818550677504000 (-921086063814308897) 1152700511),
    ((3, 3, 0), qBez 1581517777 407034050641920000 116371890716945713 (-452159257)),
    ((4, 1, 1), qBez 30966383 6633147491942400 (-1898343661495153) 8862284),
    ((5, 2, 0), qBez 1739642149 298491637137408000 96763877929074349 (-563950542)),
    ((6, 0, 1), qBez 38034241 13776537098649600 1572124232660161 (-4340318)),
    ((7, 1, 0), qBez 10706059 1530726344294400 733407612840739 (-5129529)),
    ((9, 0, 0), qBez 5764801 1252412463513600 (-128924508907199) 593434)
  ], by decide⟩
def Q_21 : QMod :=
  ⟨[
    ((0, 0, 3), qBez 96793 7785286426165248000 1125650445116719657 (-13995)),
    ((0, 3, 1), qBez 22866611 50842686864752640000 14894750457099834491 (-6698947)),
    ((1, 1, 2), qBez 9203 8919769625395200 325659306110267 (-336)),
    ((1, 4, 0), qBez 63248353 19028841867509760000 510611126177066017 (-1697177)),
    ((2, 2, 1), qBez 409283 20987693236224000 (-5399337827180053) 105293),
    ((3, 0, 2), qBez 51499 6296307970867200 (-652016746123901) 5333),
    ((3, 3, 0), qBez 7032529 74622909284352000 25785560101931569 (-2430054)),
    ((4, 1, 1), qBez 2401 13287555072000 586622589601 (-106)),
    ((5, 2, 0), qBez 890771 1043677052928000 197501339967131 (-168566)),
    ((6, 0, 1), qBez 16807 39137889484800 4708562654743 (-2022)),
    ((7, 1, 0), qBez 823543 278313880780800 (-67529920007993) 199824),
    ((9, 0, 0), qBez 5764801 1669883284684800 706017133435201 (-2437325))
  ], by decide⟩

theorem isHomog_P_21 : QMod.isHomog 18 P_21 :=
  qmodIsHomog_of_terms 18 P_21 (by decide)
theorem isHomog_Q_21 : QMod.isHomog 18 Q_21 :=
  qmodIsHomog_of_terms 18 Q_21 (by decide)

theorem weightProj_masterFormula_21_decomp_a (r : RatQ) :
    QMod.weightProj 20 (masterFormula r 21) =
      QMod.add (QMod.add (QMod.smulQ aE_21 E20) (QMod.smulQ aDelta_21 E4SqDelta)) (QMod.theta P_21) := by
  have hwp := weightProj_top_masterFormula_odd r 10
  change QMod.weightProj 20 (masterFormula r 21) = _ at hwp
  rw [hwp, psiCoeff_21_10, ratQ_inv_ofNat_eq_raw 21 (by decide), ← RawQMod.toQMod_smul]
  rw [E20_raw, E4SqDelta_raw, ← RawQMod.toQMod_ofQMod P_21,
      ← RawQ.toRatQ_ofRatQ aE_21, ← RawQ.toRatQ_ofRatQ aDelta_21,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_theta,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 20) (by decide)

theorem weightProj_masterFormula_21_decomp_b (r : RatQ) :
    QMod.weightProj 20 (masterFormula r 21) =
      QMod.add (QMod.add (QMod.smulQ bE_21 E20) (QMod.smulQ bDelta_21 E4SqDelta)) (QMod.mul QMod.E2 Q_21) := by
  have hwp := weightProj_top_masterFormula_odd r 10
  change QMod.weightProj 20 (masterFormula r 21) = _ at hwp
  rw [hwp, psiCoeff_21_10, ratQ_inv_ofNat_eq_raw 21 (by decide), ← RawQMod.toQMod_smul]
  rw [E20_raw, E4SqDelta_raw, E2_raw, ← RawQMod.toQMod_ofQMod Q_21,
      ← RawQ.toRatQ_ofRatQ bE_21, ← RawQ.toRatQ_ofRatQ bDelta_21,
      ← RawQMod.toQMod_smul, ← RawQMod.toQMod_smul, ← RawQMod.toQMod_mul,
      ← RawQMod.toQMod_add, ← RawQMod.toQMod_add]
  exact rawEqCheckOn_sound (mons := monsW 20) (by decide)

theorem aE_21_closed_form :
    aE_21 = altSign 10 * RatQ.ofNat (binomNat 20 10) * RatQ.inv (RatQ.ofNat (21 * 16 ^ 10)) := by
  apply aE_closed_form_of_mul aE_21 21 10 (by decide)
  have hrhs : altSign 10 * RatQ.ofNat (binomNat 20 10) = RatQ.ofInt (184756) := by decide
  rw [hrhs]
  exact ratQ_mul_eq_of_cross (by decide)

private def k21_aDelta_21 : RatQ := qBez (-27373077263) 783051731553484800 85400686373407727 (-2985345019)
private def k21_bDelta_21 : RatQ := qBez 8145717209 28276868083875840000 12912953053644867689 (-3719834304)

/-- **Sharp composite counterexample (`k = 21 = 3 · 7`):** the modulo-`p²` cusp-form congruence
    fails at composite `k`: `v₇(a_Δ) = v₇(b_Δ) = 0` (`v₇(21·a_Δ) = v₇(21·b_Δ) = 1 < 2`),
    `v₃(a_Δ) = -6`, `v₅(a_Δ) = -2`, `v₃(b_Δ) = -4`, and `v₅(b_Δ) = -4`. -/
theorem composite_k21_counterexample :
    HasPadicVal 7 0 aDelta_21 ∧ HasPadicVal 7 0 bDelta_21 ∧
    HasPadicVal 7 1 (RatQ.ofNat 21 * aDelta_21) ∧ HasPadicVal 7 1 (RatQ.ofNat 21 * bDelta_21) ∧
    HasPadicVal 3 (-6) aDelta_21 ∧ HasPadicVal 5 (-2) aDelta_21 ∧
    HasPadicVal 3 (-4) bDelta_21 ∧ HasPadicVal 5 (-4) bDelta_21 := by
  have h21a : RatQ.ofNat 21 * aDelta_21 = k21_aDelta_21 := ratQ_mul_eq_of_cross (by decide)
  have h21b : RatQ.ofNat 21 * bDelta_21 = k21_bDelta_21 := ratQ_mul_eq_of_cross (by decide)
  rw [h21a, h21b]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩


end WeierstrassPadic
end AllRFussCatalan
