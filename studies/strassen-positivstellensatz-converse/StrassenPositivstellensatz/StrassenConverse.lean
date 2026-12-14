/-
SPDX-License-Identifier: MIT

Exact Strassen Positivstellensatz Converse on `TensorProfile`, `Z2Semiring`, and finite
catalytic move cones, braiding `StrassenSpectrum` with constructive rational Farkas
duality (`FarkasStrong`).

Honest scope: every converse theorem below is an exact theorem over finite-dimensional
coordinate profiles (`TensorProfile = ℕ^4`), `Z2Semiring = ℕ[ℤ/2ℤ]`, and finite rational
catalytic move cones. We do NOT claim Strassen's full infinite-dimensional real asymptotic
spectrum theorem.

Zero `Classical.choice`, zero `sorry`, pure Lean 4 `Init`.
-/

import StrassenPositivstellensatz.FarkasStrong

namespace StrassenPositivstellensatz

/-! ### Part 1: Preordered Commutative Semirings & Rational Spectral Points -/

/-- A preordered commutative semiring (compatible with `StrassenSpectrum.lean`). -/
structure PreorderedCommSemiring (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  le : α → α → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  mul_le_mul : ∀ {a b c d}, le a b → le c d → le (mul a c) (mul b d)

namespace PreorderedCommSemiring

def pow {α : Type} (S : PreorderedCommSemiring α) (a : α) : Nat → α
  | 0 => S.one
  | n + 1 => S.mul (pow S a n) a

def smul {α : Type} (S : PreorderedCommSemiring α) : Nat → α → α
  | 0, _ => S.zero
  | n + 1, a => S.add (smul S n a) a

theorem add_zero {α : Type} (S : PreorderedCommSemiring α) (a : α) : S.add a S.zero = a := by
  rw [S.add_comm, S.zero_add]

theorem mul_one {α : Type} (S : PreorderedCommSemiring α) (a : α) : S.mul a S.one = a := by
  rw [S.mul_comm, S.one_mul]

theorem pow_le_pow {α : Type} (S : PreorderedCommSemiring α) {a b : α} (h : S.le a b) :
    ∀ n : Nat, S.le (S.pow a n) (S.pow b n)
  | 0 => S.le_refl S.one
  | n + 1 => S.mul_le_mul (pow_le_pow S h n) h

end PreorderedCommSemiring

/-- A rational-valued point in the asymptotic spectrum of a preordered commutative semiring. -/
structure RatSpectralPoint {α : Type} (S : PreorderedCommSemiring α) where
  eval : α → RatQ
  nonneg : ∀ a, RatQ.le RatQ.zero (eval a)
  map_zero : RatQ.eqv (eval S.zero) RatQ.zero
  map_one : RatQ.eqv (eval S.one) RatQ.one
  map_add : ∀ a b, RatQ.eqv (eval (S.add a b)) (RatQ.add (eval a) (eval b))
  map_mul : ∀ a b, RatQ.eqv (eval (S.mul a b)) (RatQ.mul (eval a) (eval b))
  monotone : ∀ {a b}, S.le a b → RatQ.le (eval a) (eval b)

namespace RatSpectralPoint

theorem map_pow {α : Type} {S : PreorderedCommSemiring α} (φ : RatSpectralPoint S) (a : α) :
    ∀ n : Nat, RatQ.eqv (φ.eval (S.pow a n)) (RatQ.pow (φ.eval a) n)
  | 0 => φ.map_one
  | n + 1 =>
    RatQ.eqv_trans (φ.map_mul (S.pow a n) a)
      (RatQ.mul_congr (map_pow φ a n) (RatQ.eqv_refl (φ.eval a)))

theorem map_smul {α : Type} {S : PreorderedCommSemiring α} (φ : RatSpectralPoint S) (a : α) :
    ∀ n : Nat, RatQ.eqv (φ.eval (S.smul n a)) (RatQ.mul (RatQ.ofNat n) (φ.eval a))
  | 0 => RatQ.eqv_trans φ.map_zero (RatQ.eqv_symm (RatQ.zero_mul (φ.eval a)))
  | n + 1 => by
    have ih := map_smul φ a n
    have h1 := RatQ.eqv_trans (φ.map_add (S.smul n a) a)
      (RatQ.add_congr ih (RatQ.eqv_symm (RatQ.one_mul (φ.eval a))))
    have h2 : RatQ.eqv
        (RatQ.add (RatQ.mul (RatQ.ofNat n) (φ.eval a)) (RatQ.mul RatQ.one (φ.eval a)))
        (RatQ.mul (RatQ.add (RatQ.ofNat n) RatQ.one) (φ.eval a)) :=
      RatQ.eqv_symm (RatQ.add_mul (RatQ.ofNat n) RatQ.one (φ.eval a))
    have h3 : RatQ.eqv (RatQ.ofNat (n + 1)) (RatQ.add (RatQ.ofNat n) RatQ.one) :=
      RatQ.ofNat_add n 1
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.mul_congr (RatQ.eqv_symm h3) (RatQ.eqv_refl _)))

end RatSpectralPoint

/-- Single-step catalytic soundness: if `x * z ≤ y * z` and `φ(z) > 0`, then `φ(x) ≤ φ(y)`. -/
theorem catalytic_obstruction_sound {α : Type} {S : PreorderedCommSemiring α}
    (φ : RatSpectralPoint S) {x y z : α}
    (hcat : S.le (S.mul x z) (S.mul y z))
    (hz : RatQ.lt RatQ.zero (φ.eval z)) :
    RatQ.le (φ.eval x) (φ.eval y) := by
  have h1 := φ.monotone hcat
  have h2 : RatQ.le (RatQ.mul (φ.eval x) (φ.eval z)) (RatQ.mul (φ.eval y) (φ.eval z)) :=
    RatQ.le_of_eqv_right (φ.map_mul y z) (RatQ.le_of_eqv_left (φ.map_mul x z) h1)
  exact RatQ.le_of_mul_le_mul_right hz h2

/-- Finite-power catalytic soundness: if `x^n * z ≤ y^n * z` for some `n ≥ 1` and `φ(z) > 0`,
then `φ(x) ≤ φ(y)`. -/
theorem single_power_catalyst_sound {α : Type} {S : PreorderedCommSemiring α}
    (φ : RatSpectralPoint S) {x y z : α} {n : Nat} (hn : 1 ≤ n)
    (hpow : S.le (S.mul (S.pow x n) z) (S.mul (S.pow y n) z))
    (hz : RatQ.lt RatQ.zero (φ.eval z)) :
    RatQ.le (φ.eval x) (φ.eval y) := by
  have hpow_le : RatQ.le (φ.eval (S.pow x n)) (φ.eval (S.pow y n)) :=
    catalytic_obstruction_sound φ hpow hz
  have hq : RatQ.le (RatQ.pow (φ.eval x) n) (RatQ.pow (φ.eval y) n) :=
    RatQ.le_of_eqv_right (φ.map_pow y n) (RatQ.le_of_eqv_left (φ.map_pow x n) hpow_le)
  exact RatQ.le_of_pow_le_pow_nonneg (φ.nonneg x) (φ.nonneg y) hn hq

/-- Asymptotic amortization soundness: if `x^n * z ≤ y^n * w` for all `n ≥ 1` with `φ(z) > 0`,
then `φ(x) ≤ φ(y)` (proved via the rational Bernoulli/Archimedean principle, `0` `Classical.choice`). -/
theorem asymptotic_amortization_sound {α : Type} {S : PreorderedCommSemiring α}
    (φ : RatSpectralPoint S) {x y z w : α}
    (hz : RatQ.lt RatQ.zero (φ.eval z))
    (hamort : ∀ n : Nat, 1 ≤ n → S.le (S.mul (S.pow x n) z) (S.mul (S.pow y n) w)) :
    RatQ.le (φ.eval x) (φ.eval y) := by
  if hle : RatQ.le (φ.eval x) (φ.eval y) then
    exact hle
  else
    exfalso
    have hlt : RatQ.lt (φ.eval y) (φ.eval x) := RatQ.lt_of_not_le hle
    have hy_nn : RatQ.le RatQ.zero (φ.eval y) := φ.nonneg y
    if hy0 : RatQ.eqv (φ.eval y) RatQ.zero then
      -- At `n = 1`: `φ(x) * φ(z) ≤ φ(y) * φ(w) = 0`, contradicting `0 < φ(x) * φ(z)`.
      have h1 := φ.monotone (hamort 1 (Nat.le_refl 1))
      have hx_pos : RatQ.lt RatQ.zero (φ.eval x) := RatQ.lt_of_eqv_left hy0 hlt
      have hpowx : RatQ.eqv (φ.eval (S.mul (S.pow x 1) z)) (RatQ.mul (φ.eval x) (φ.eval z)) :=
        RatQ.eqv_trans (φ.map_mul (S.pow x 1) z)
          (RatQ.mul_congr (RatQ.eqv_trans (φ.map_pow x 1) (RatQ.one_mul (φ.eval x))) (RatQ.eqv_refl _))
      have hpowy : RatQ.eqv (φ.eval (S.mul (S.pow y 1) w)) RatQ.zero :=
        RatQ.eqv_trans (φ.map_mul (S.pow y 1) w)
          (RatQ.eqv_trans
            (RatQ.mul_congr (RatQ.eqv_trans (φ.map_pow y 1) (RatQ.eqv_trans (RatQ.one_mul _) hy0))
                            (RatQ.eqv_refl _))
            (RatQ.zero_mul _))
      have hle0 : RatQ.le (RatQ.mul (φ.eval x) (φ.eval z)) RatQ.zero :=
        RatQ.le_of_eqv_right hpowy (RatQ.le_of_eqv_left hpowx h1)
      exact RatQ.not_le_of_lt (RatQ.mul_pos hx_pos hz) hle0
    else
      have hy_pos : RatQ.lt RatQ.zero (φ.eval y) := by
        have hyn : 0 ≤ (φ.eval y).num := (RatQ.nonneg_iff_num_nonneg _).mp hy_nn
        have hyne : (φ.eval y).num ≠ 0 := fun h0 => hy0 ((RatQ.eqv_zero_iff_num_zero _).mpr h0)
        exact (RatQ.pos_iff_num_pos _).mpr (by omega)
      let d : RatQ := RatQ.div (RatQ.sub (φ.eval x) (φ.eval y)) (φ.eval y)
      let B : RatQ := RatQ.div (φ.eval w) (φ.eval z)
      have hd_pos : RatQ.lt RatQ.zero d :=
        RatQ.mul_pos ((RatQ.sub_pos_iff_lt _ _).mpr hlt) (RatQ.inv_pos_of_pos hy_pos)
      have hB_nn : RatQ.le RatQ.zero B :=
        RatQ.div_nonneg (φ.nonneg w) (RatQ.le_of_lt hz)
      rcases RatQ.archimedean_pow_gt hd_pos hB_nn with ⟨n, hn, hpow_gt⟩
      -- Observe `1 + d ≈ φ(x) / φ(y)`
      have h1d : RatQ.eqv (RatQ.add RatQ.one d) (RatQ.div (φ.eval x) (φ.eval y)) := by
        have h1 : RatQ.eqv RatQ.one (RatQ.div (φ.eval y) (φ.eval y)) :=
          RatQ.eqv_symm (RatQ.mul_inv_cancel hy0)
        have h2 := RatQ.eqv_trans
          (RatQ.add_congr h1 (RatQ.eqv_refl d))
          (RatQ.div_add_div_same (φ.eval y) (RatQ.sub (φ.eval x) (φ.eval y)) (φ.eval y))
        have hnum : RatQ.eqv (RatQ.add (φ.eval y) (RatQ.sub (φ.eval x) (φ.eval y))) (φ.eval x) :=
          RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.sub_add_cancel (φ.eval x) (φ.eval y))
        exact RatQ.eqv_trans h2 (RatQ.div_congr hnum (RatQ.eqv_refl (φ.eval y)))
      have hpow_ratio : RatQ.eqv (RatQ.pow (RatQ.add RatQ.one d) n)
          (RatQ.mul (RatQ.pow (φ.eval x) n) (RatQ.pow (RatQ.inv (φ.eval y)) n)) :=
        RatQ.eqv_trans (RatQ.pow_congr h1d n) (RatQ.pow_mul_distrib (φ.eval x) (RatQ.inv (φ.eval y)) n)
      have hgt' : RatQ.lt B
          (RatQ.mul (RatQ.pow (φ.eval x) n) (RatQ.pow (RatQ.inv (φ.eval y)) n)) :=
        RatQ.lt_of_eqv_right hpow_ratio hpow_gt
      -- Multiply both sides by `φ(z) * φ(y)^n > 0`
      have hpy_pos : RatQ.lt RatQ.zero (RatQ.pow (φ.eval y) n) := RatQ.pow_pos hy_pos n
      have hfac_pos : RatQ.lt RatQ.zero (RatQ.mul (φ.eval z) (RatQ.pow (φ.eval y) n)) :=
        RatQ.mul_pos hz hpy_pos
      have hmul_lt := RatQ.mul_lt_mul_of_pos_right hfac_pos hgt'
      have hz_ne : ¬ RatQ.eqv (φ.eval z) RatQ.zero := RatQ.ne_zero_of_pos hz
      have hL : RatQ.eqv
          (RatQ.mul B (RatQ.mul (φ.eval z) (RatQ.pow (φ.eval y) n)))
          (RatQ.mul (RatQ.pow (φ.eval y) n) (φ.eval w)) :=
        RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc B (φ.eval z) (RatQ.pow (φ.eval y) n)))
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.div_mul_cancel hz_ne) (RatQ.eqv_refl _))
            (RatQ.mul_comm (φ.eval w) (RatQ.pow (φ.eval y) n)))
      have hinv_pow : RatQ.eqv
          (RatQ.mul (RatQ.pow (RatQ.inv (φ.eval y)) n) (RatQ.pow (φ.eval y) n))
          RatQ.one := by
        have hp := RatQ.eqv_symm (RatQ.pow_mul_distrib (RatQ.inv (φ.eval y)) (φ.eval y) n)
        have h1 : RatQ.eqv (RatQ.pow (RatQ.mul (RatQ.inv (φ.eval y)) (φ.eval y)) n) (RatQ.pow RatQ.one n) :=
          RatQ.pow_congr (RatQ.inv_mul_cancel hy0) n
        have hone : ∀ k : Nat, RatQ.eqv (RatQ.pow RatQ.one k) RatQ.one := by
          intro k
          induction k with
          | zero => exact RatQ.eqv_refl RatQ.one
          | succ k ih => exact RatQ.eqv_trans (RatQ.mul_congr ih (RatQ.eqv_refl RatQ.one)) (RatQ.mul_one RatQ.one)
        exact RatQ.eqv_trans hp (RatQ.eqv_trans h1 (hone n))
      have hR : RatQ.eqv
          (RatQ.mul (RatQ.mul (RatQ.pow (φ.eval x) n) (RatQ.pow (RatQ.inv (φ.eval y)) n))
                    (RatQ.mul (φ.eval z) (RatQ.pow (φ.eval y) n)))
          (RatQ.mul (RatQ.pow (φ.eval x) n) (φ.eval z)) := by
        let Xn := RatQ.pow (φ.eval x) n
        let IYn := RatQ.pow (RatQ.inv (φ.eval y)) n
        let Yn := RatQ.pow (φ.eval y) n
        let Z := φ.eval z
        have e1 : RatQ.eqv (RatQ.mul (RatQ.mul Xn IYn) (RatQ.mul Z Yn))
            (RatQ.mul (RatQ.mul Xn Z) (RatQ.mul IYn Yn)) := by
          exact RatQ.eqv_trans (RatQ.mul_assoc Xn IYn (RatQ.mul Z Yn))
            (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl Xn)
              (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc IYn Z Yn))
                (RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_comm IYn Z) (RatQ.eqv_refl Yn))
                  (RatQ.mul_assoc Z IYn Yn))))
              (RatQ.eqv_symm (RatQ.mul_assoc Xn Z (RatQ.mul IYn Yn))))
        exact RatQ.eqv_trans e1
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hinv_pow) (RatQ.mul_one _))
      have hstrict : RatQ.lt
          (RatQ.mul (RatQ.pow (φ.eval y) n) (φ.eval w))
          (RatQ.mul (RatQ.pow (φ.eval x) n) (φ.eval z)) :=
        RatQ.lt_of_eqv_right hR (RatQ.lt_of_eqv_left hL hmul_lt)
      have hmono := φ.monotone (hamort n hn)
      have hmono' : RatQ.le
          (RatQ.mul (RatQ.pow (φ.eval x) n) (φ.eval z))
          (RatQ.mul (RatQ.pow (φ.eval y) n) (φ.eval w)) :=
        RatQ.le_of_eqv_right
          (RatQ.eqv_trans (φ.map_mul (S.pow y n) w) (RatQ.mul_congr (φ.map_pow y n) (RatQ.eqv_refl _)))
          (RatQ.le_of_eqv_left
            (RatQ.eqv_trans (φ.map_mul (S.pow x n) z) (RatQ.mul_congr (φ.map_pow x n) (RatQ.eqv_refl _)))
            hmono)
      exact RatQ.not_le_of_lt hstrict hmono'

/-! ### Part 2: `Z2Semiring = ℕ[ℤ/2ℤ]` — Complete Classification & Catalytic Converse -/

/-- The group semiring `ℕ[ℤ/2ℤ]` with coordinatewise preorder. -/
structure Z2Semiring where
  even : Nat
  odd : Nat
  deriving DecidableEq, Repr

namespace Z2Semiring

def zero : Z2Semiring := ⟨0, 0⟩
def one : Z2Semiring := ⟨1, 0⟩
def gen : Z2Semiring := ⟨0, 1⟩
def catalyst : Z2Semiring := ⟨1, 1⟩

def add (x y : Z2Semiring) : Z2Semiring :=
  ⟨x.even + y.even, x.odd + y.odd⟩

def mul (x y : Z2Semiring) : Z2Semiring :=
  ⟨x.even * y.even + x.odd * y.odd, x.even * y.odd + x.odd * y.even⟩

def le (x y : Z2Semiring) : Prop :=
  x.even ≤ y.even ∧ x.odd ≤ y.odd

def semiring : PreorderedCommSemiring Z2Semiring where
  zero := zero
  one := one
  add := add
  mul := mul
  le := le
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [add, Nat.add_assoc]
  add_comm := fun a b => by
    cases a; cases b
    simp only [add, Nat.add_comm]
  zero_add := fun a => by
    cases a
    simp only [zero, add, Nat.zero_add]
  mul_assoc := fun a b c => by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    cases c with | mk c0 c1 =>
    simp only [mul, Z2Semiring.mk.injEq]
    constructor
    · simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    · simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  mul_comm := fun a b => by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    simp only [mul, Z2Semiring.mk.injEq]
    constructor
    · rw [Nat.mul_comm a0 b0, Nat.mul_comm a1 b1]
    · rw [Nat.mul_comm a0 b1, Nat.mul_comm a1 b0, Nat.add_comm]
  one_mul := fun a => by
    cases a
    simp only [one, mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  zero_mul := fun a => by
    cases a
    simp only [zero, mul, Nat.zero_mul, Nat.add_zero]
  left_distrib := fun a b c => by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    cases c with | mk c0 c1 =>
    simp only [add, mul, Z2Semiring.mk.injEq]
    constructor
    · simp only [Nat.mul_add]; omega
    · simp only [Nat.mul_add]; omega
  le_refl := fun a => ⟨Nat.le_refl a.even, Nat.le_refl a.odd⟩
  le_trans := fun hab hbc => ⟨Nat.le_trans hab.1 hbc.1, Nat.le_trans hab.2 hbc.2⟩
  add_le_add := fun hab hcd => ⟨Nat.add_le_add hab.1 hcd.1, Nat.add_le_add hab.2 hcd.2⟩
  mul_le_mul := fun hab hcd =>
    ⟨Nat.add_le_add (Nat.mul_le_mul hab.1 hcd.1) (Nat.mul_le_mul hab.2 hcd.2),
     Nat.add_le_add (Nat.mul_le_mul hab.1 hcd.2) (Nat.mul_le_mul hab.2 hcd.1)⟩

theorem smul_one_eq : ∀ n : Nat, semiring.smul n one = ⟨n, 0⟩
  | 0 => rfl
  | n + 1 => by
    change add (semiring.smul n one) one = ⟨n + 1, 0⟩
    rw [smul_one_eq n]; rfl

theorem smul_gen_eq : ∀ n : Nat, semiring.smul n gen = ⟨0, n⟩
  | 0 => rfl
  | n + 1 => by
    change add (semiring.smul n gen) gen = ⟨0, n + 1⟩
    rw [smul_gen_eq n]; rfl

theorem decomp (x : Z2Semiring) :
    x = semiring.add (semiring.smul x.even one) (semiring.smul x.odd gen) := by
  cases x with | mk a b =>
  rw [smul_one_eq a, smul_gen_eq b]
  simp only [semiring, add, Nat.add_zero, Nat.zero_add]

theorem gen_sq : semiring.mul gen gen = one := rfl

theorem mul_catalyst (x : Z2Semiring) :
    semiring.mul x catalyst = ⟨x.even + x.odd, x.even + x.odd⟩ := by
  cases x with | mk a b =>
  simp only [semiring, mul, catalyst, Nat.mul_one]

/-- The augmentation spectral point `⟨a, b⟩ ↦ a + b` on `ℕ[ℤ/2ℤ]`. -/
def augSpectralPoint : RatSpectralPoint semiring where
  eval := fun x => RatQ.ofNat (x.even + x.odd)
  nonneg := fun x => (RatQ.ofNat_le_ofNat 0 (x.even + x.odd)).mpr (Nat.zero_le _)
  map_zero := RatQ.eqv_refl RatQ.zero
  map_one := RatQ.eqv_refl RatQ.one
  map_add := fun a b => by
    have heq : (a.even + b.even) + (a.odd + b.odd) = (a.even + a.odd) + (b.even + b.odd) := by omega
    show RatQ.eqv (RatQ.ofNat ((a.even + b.even) + (a.odd + b.odd)))
                  (RatQ.add (RatQ.ofNat (a.even + a.odd)) (RatQ.ofNat (b.even + b.odd)))
    rw [heq]
    exact RatQ.ofNat_add (a.even + a.odd) (b.even + b.odd)
  map_mul := fun a b => by
    have heq : (a.even * b.even + a.odd * b.odd) + (a.even * b.odd + a.odd * b.even) =
        (a.even + a.odd) * (b.even + b.odd) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    show RatQ.eqv
      (RatQ.ofNat ((a.even * b.even + a.odd * b.odd) + (a.even * b.odd + a.odd * b.even)))
      (RatQ.mul (RatQ.ofNat (a.even + a.odd)) (RatQ.ofNat (b.even + b.odd)))
    rw [heq]
    exact RatQ.ofNat_mul (a.even + a.odd) (b.even + b.odd)
  monotone := fun hab => (RatQ.ofNat_le_ofNat _ _).mpr (Nat.add_le_add hab.1 hab.2)

/-- Complete spectral classification of `ℕ[ℤ/2ℤ]`: every rational spectral point equals
augmentation `⟨a, b⟩ ↦ a + b`. -/
theorem spectral_classification (φ : RatSpectralPoint semiring) (x : Z2Semiring) :
    RatQ.eqv (φ.eval x) (augSpectralPoint.eval x) := by
  have hsq : RatQ.eqv (RatQ.mul (φ.eval gen) (φ.eval gen)) RatQ.one :=
    RatQ.eqv_trans (RatQ.eqv_symm (φ.map_mul gen gen))
      (by rw [gen_sq]; exact φ.map_one)
  have hgen1 : RatQ.eqv (φ.eval gen) RatQ.one :=
    RatQ.sq_eq_one_of_nonneg (φ.nonneg gen) hsq
  have hdec := decomp x
  have h1 : RatQ.eqv (φ.eval x)
      (RatQ.add (φ.eval (semiring.smul x.even one)) (φ.eval (semiring.smul x.odd gen))) := by
    conv => lhs; rw [hdec]
    exact φ.map_add _ _
  have h2 : RatQ.eqv (φ.eval (semiring.smul x.even one)) (RatQ.ofNat x.even) :=
    RatQ.eqv_trans (φ.map_smul one x.even)
      (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) φ.map_one) (RatQ.mul_one _))
  have h3 : RatQ.eqv (φ.eval (semiring.smul x.odd gen)) (RatQ.ofNat x.odd) :=
    RatQ.eqv_trans (φ.map_smul gen x.odd)
      (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hgen1) (RatQ.mul_one _))
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans (RatQ.add_congr h2 h3) (RatQ.eqv_symm (RatQ.ofNat_add x.even x.odd)))

theorem catalyst_spectrally_positive (φ : RatSpectralPoint semiring) :
    RatQ.lt RatQ.zero (φ.eval catalyst) := by
  have h := spectral_classification φ catalyst
  have h2 : RatQ.lt RatQ.zero (RatQ.ofNat 2) := by decide
  exact RatQ.lt_of_eqv_right (RatQ.eqv_symm h) h2

/-- **Exact Catalytic Strassen Positivstellensatz Converse on `ℕ[ℤ/2ℤ]`**:
spectral dominance is equivalent to catalytic dominance with universal catalyst `c = ⟨1, 1⟩`,
to all-powers catalytic dominance, and to single-power positive-catalyst dominance. -/
theorem catalytic_positivstellensatz_converse (x y : Z2Semiring) :
    (∀ φ : RatSpectralPoint semiring, RatQ.le (φ.eval x) (φ.eval y)) ↔
    (∀ n : Nat, semiring.le (semiring.mul (semiring.pow x n) catalyst)
                            (semiring.mul (semiring.pow y n) catalyst)) := by
  constructor
  · intro hall n
    have haug : RatQ.le (augSpectralPoint.eval x) (augSpectralPoint.eval y) := hall augSpectralPoint
    have hpow_le : RatQ.le (augSpectralPoint.eval (semiring.pow x n))
                           (augSpectralPoint.eval (semiring.pow y n)) :=
      RatQ.le_of_eqv_right (RatQ.eqv_symm (augSpectralPoint.map_pow y n))
        (RatQ.le_of_eqv_left (RatQ.eqv_symm (augSpectralPoint.map_pow x n))
          (RatQ.pow_le_pow_of_nonneg (augSpectralPoint.nonneg x) haug n))
    have hnat : (semiring.pow x n).even + (semiring.pow x n).odd ≤
                (semiring.pow y n).even + (semiring.pow y n).odd :=
      (RatQ.ofNat_le_ofNat _ _).mp hpow_le
    rw [mul_catalyst, mul_catalyst]
    exact ⟨hnat, hnat⟩
  · intro hcat φ
    exact single_power_catalyst_sound φ (Nat.le_refl 1) (hcat 1) (catalyst_spectrally_positive φ)

/-- Immediate `n = 1` catalytic converse on `ℕ[ℤ/2ℤ]`. -/
theorem one_step_catalytic_converse (x y : Z2Semiring) :
    (∀ φ : RatSpectralPoint semiring, RatQ.le (φ.eval x) (φ.eval y)) ↔
    semiring.le (semiring.mul x catalyst) (semiring.mul y catalyst) := by
  constructor
  · intro hall
    have hnat : x.even + x.odd ≤ y.even + y.odd :=
      (RatQ.ofNat_le_ofNat _ _).mp (hall augSpectralPoint)
    rw [mul_catalyst, mul_catalyst]
    exact ⟨hnat, hnat⟩
  · intro hcat φ
    exact catalytic_obstruction_sound φ hcat (catalyst_spectrally_positive φ)

end Z2Semiring

/-! ### Part 3: `TensorProfile = ℕ^4` — Spectral Classification & Strassen Converse -/

/-- Exact 4-coordinate tensor profile `(r1, r2, r3, rankBound)` (matching `StrassenSpectrum.lean`). -/
structure TensorProfile where
  r1 : Nat
  r2 : Nat
  r3 : Nat
  rankBound : Nat
  deriving DecidableEq, Repr

namespace TensorProfile

def zero : TensorProfile := ⟨0, 0, 0, 0⟩
def one : TensorProfile := ⟨1, 1, 1, 1⟩

def add (a b : TensorProfile) : TensorProfile :=
  ⟨a.r1 + b.r1, a.r2 + b.r2, a.r3 + b.r3, a.rankBound + b.rankBound⟩

def mul (a b : TensorProfile) : TensorProfile :=
  ⟨a.r1 * b.r1, a.r2 * b.r2, a.r3 * b.r3, a.rankBound * b.rankBound⟩

def le (a b : TensorProfile) : Prop :=
  a.r1 ≤ b.r1 ∧ a.r2 ≤ b.r2 ∧ a.r3 ≤ b.r3 ∧ a.rankBound ≤ b.rankBound

def smul (k : Nat) (a : TensorProfile) : TensorProfile :=
  ⟨k * a.r1, k * a.r2, k * a.r3, k * a.rankBound⟩

def pow (a : TensorProfile) : Nat → TensorProfile
  | 0 => one
  | n + 1 => mul (pow a n) a

def semiring : PreorderedCommSemiring TensorProfile where
  zero := zero
  one := one
  add := add
  mul := mul
  le := le
  add_assoc := fun a b c => by
    cases a; cases b; cases c; simp only [add, Nat.add_assoc]
  add_comm := fun a b => by
    cases a; cases b; simp only [add, Nat.add_comm]
  zero_add := fun a => by
    cases a; simp only [zero, add, Nat.zero_add]
  mul_assoc := fun a b c => by
    cases a; cases b; cases c; simp only [mul, Nat.mul_assoc]
  mul_comm := fun a b => by
    cases a; cases b; simp only [mul, Nat.mul_comm]
  one_mul := fun a => by
    cases a; simp only [one, mul, Nat.one_mul]
  zero_mul := fun a => by
    cases a; simp only [zero, mul, Nat.zero_mul]
  left_distrib := fun a b c => by
    cases a; cases b; cases c; simp only [add, mul, Nat.mul_add]
  le_refl := fun a => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun hab hbc =>
    ⟨Nat.le_trans hab.1 hbc.1, Nat.le_trans hab.2.1 hbc.2.1,
     Nat.le_trans hab.2.2.1 hbc.2.2.1, Nat.le_trans hab.2.2.2 hbc.2.2.2⟩
  add_le_add := fun hab hcd =>
    ⟨Nat.add_le_add hab.1 hcd.1, Nat.add_le_add hab.2.1 hcd.2.1,
     Nat.add_le_add hab.2.2.1 hcd.2.2.1, Nat.add_le_add hab.2.2.2 hcd.2.2.2⟩
  mul_le_mul := fun hab hcd =>
    ⟨Nat.mul_le_mul hab.1 hcd.1, Nat.mul_le_mul hab.2.1 hcd.2.1,
     Nat.mul_le_mul hab.2.2.1 hcd.2.2.1, Nat.mul_le_mul hab.2.2.2 hcd.2.2.2⟩

theorem semiring_pow_eq (a : TensorProfile) : ∀ n : Nat, semiring.pow a n = pow a n
  | 0 => rfl
  | n + 1 => by
    change mul (semiring.pow a n) a = mul (pow a n) a
    rw [semiring_pow_eq a n]

theorem semiring_smul_eq (a : TensorProfile) : ∀ k : Nat, semiring.smul k a = smul k a
  | 0 => by cases a; simp only [PreorderedCommSemiring.smul, semiring, zero, smul, Nat.zero_mul]
  | k + 1 => by
    change add (semiring.smul k a) a = smul (k + 1) a
    rw [semiring_smul_eq a k]
    cases a
    simp only [add, smul, Nat.add_mul, Nat.one_mul]

/-- Coordinate vector view `Fin 4 → Nat` of a `TensorProfile`. -/
def coordVec (x : TensorProfile) : Fin 4 → Nat
  | ⟨0, _⟩ => x.r1
  | ⟨1, _⟩ => x.r2
  | ⟨2, _⟩ => x.r3
  | ⟨3, _⟩ => x.rankBound

/-- Inverse map from `Fin 4 → Nat` to `TensorProfile`. -/
def ofCoordVec (v : Fin 4 → Nat) : TensorProfile :=
  ⟨v ⟨0, by decide⟩, v ⟨1, by decide⟩, v ⟨2, by decide⟩, v ⟨3, by decide⟩⟩

theorem le_iff_coordVec (x y : TensorProfile) :
    le x y ↔ ∀ j : Fin 4, coordVec x j ≤ coordVec y j := by
  constructor
  · intro h j
    match j with
    | ⟨0, _⟩ => exact h.1
    | ⟨1, _⟩ => exact h.2.1
    | ⟨2, _⟩ => exact h.2.2.1
    | ⟨3, _⟩ => exact h.2.2.2
  · intro h
    exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩⟩

theorem coordVec_add (x y : TensorProfile) (j : Fin 4) :
    coordVec (add x y) j = coordVec x j + coordVec y j := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

theorem coordVec_mul (x y : TensorProfile) (j : Fin 4) :
    coordVec (mul x y) j = coordVec x j * coordVec y j := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

theorem coordVec_smul (k : Nat) (x : TensorProfile) (j : Fin 4) :
    coordVec (smul k x) j = k * coordVec x j := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

theorem coordVec_pow (x : TensorProfile) :
    ∀ (n : Nat) (j : Fin 4), coordVec (pow x n) j = (coordVec x j) ^ n
  | 0, j => by match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  | n + 1, j => by
    rw [pow, coordVec_mul, coordVec_pow x n j, Nat.pow_succ]

/-- The 4 canonical coordinate spectral points on `TensorProfile`. -/
def coordPoint (i : Fin 4) : RatSpectralPoint semiring where
  eval := fun x => RatQ.ofNat (coordVec x i)
  nonneg := fun x => (RatQ.ofNat_le_ofNat 0 (coordVec x i)).mpr (Nat.zero_le _)
  map_zero := by match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact RatQ.eqv_refl RatQ.zero
  map_one := by match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact RatQ.eqv_refl RatQ.one
  map_add := fun a b => by
    show RatQ.eqv (RatQ.ofNat (coordVec (add a b) i))
                  (RatQ.add (RatQ.ofNat (coordVec a i)) (RatQ.ofNat (coordVec b i)))
    rw [coordVec_add]
    exact RatQ.ofNat_add _ _
  map_mul := fun a b => by
    show RatQ.eqv (RatQ.ofNat (coordVec (mul a b) i))
                  (RatQ.mul (RatQ.ofNat (coordVec a i)) (RatQ.ofNat (coordVec b i)))
    rw [coordVec_mul]
    exact RatQ.ofNat_mul _ _
  monotone := fun hab => (RatQ.ofNat_le_ofNat _ _).mpr ((le_iff_coordVec _ _).mp hab i)

def r1Point : RatSpectralPoint semiring := coordPoint ⟨0, by decide⟩
def r2Point : RatSpectralPoint semiring := coordPoint ⟨1, by decide⟩
def r3Point : RatSpectralPoint semiring := coordPoint ⟨2, by decide⟩
def rankBoundPoint : RatSpectralPoint semiring := coordPoint ⟨3, by decide⟩

/-- The 4 orthogonal idempotents generating `TensorProfile`. -/
def e0 : TensorProfile := ⟨1, 0, 0, 0⟩
def e1 : TensorProfile := ⟨0, 1, 0, 0⟩
def e2 : TensorProfile := ⟨0, 0, 1, 0⟩
def e3 : TensorProfile := ⟨0, 0, 0, 1⟩

theorem profile_decomp (x : TensorProfile) :
    x = add (add (add (semiring.smul x.r1 e0) (semiring.smul x.r2 e1))
                 (semiring.smul x.r3 e2))
            (semiring.smul x.rankBound e3) := by
  rw [semiring_smul_eq, semiring_smul_eq, semiring_smul_eq, semiring_smul_eq]
  cases x
  simp only [e0, e1, e2, e3, smul, add, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

private theorem eval_decomp (φ : RatSpectralPoint semiring) (x : TensorProfile) :
    RatQ.eqv (φ.eval x)
      (RatQ.add
        (RatQ.add
          (RatQ.add (RatQ.mul (RatQ.ofNat x.r1) (φ.eval e0))
                    (RatQ.mul (RatQ.ofNat x.r2) (φ.eval e1)))
          (RatQ.mul (RatQ.ofNat x.r3) (φ.eval e2)))
        (RatQ.mul (RatQ.ofNat x.rankBound) (φ.eval e3))) := by
  conv => lhs; rw [profile_decomp x]
  have h1 := φ.map_add
    (add (add (semiring.smul x.r1 e0) (semiring.smul x.r2 e1)) (semiring.smul x.r3 e2))
    (semiring.smul x.rankBound e3)
  have h2 := φ.map_add
    (add (semiring.smul x.r1 e0) (semiring.smul x.r2 e1))
    (semiring.smul x.r3 e2)
  have h3 := φ.map_add (semiring.smul x.r1 e0) (semiring.smul x.r2 e1)
  exact RatQ.eqv_trans h1
    (RatQ.add_congr
      (RatQ.eqv_trans h2
        (RatQ.add_congr
          (RatQ.eqv_trans h3 (RatQ.add_congr (φ.map_smul e0 x.r1) (φ.map_smul e1 x.r2)))
          (φ.map_smul e2 x.r3)))
      (φ.map_smul e3 x.rankBound))

private theorem eval_idem_zero_or_one (φ : RatSpectralPoint semiring) {e : TensorProfile}
    (he : mul e e = e) :
    RatQ.eqv (φ.eval e) RatQ.zero ∨ RatQ.eqv (φ.eval e) RatQ.one := by
  have hmul : RatQ.eqv (RatQ.mul (φ.eval e) (φ.eval e)) (φ.eval e) :=
    RatQ.eqv_trans (RatQ.eqv_symm (φ.map_mul e e)) (by change RatQ.eqv (φ.eval (mul e e)) (φ.eval e); rw [he]; exact RatQ.eqv_refl _)
  exact RatQ.idem_eq_zero_or_one hmul

private theorem eval_orthog_not_both_one (φ : RatSpectralPoint semiring) {a b : TensorProfile}
    (hab : mul a b = zero) (ha : RatQ.eqv (φ.eval a) RatQ.one) (hb : RatQ.eqv (φ.eval b) RatQ.one) :
    False := by
  have h0 : RatQ.eqv (RatQ.mul (φ.eval a) (φ.eval b)) RatQ.zero :=
    RatQ.eqv_trans (RatQ.eqv_symm (φ.map_mul a b))
      (by change RatQ.eqv (φ.eval (mul a b)) RatQ.zero; rw [hab]; exact φ.map_zero)
  have h1 : RatQ.eqv (RatQ.mul (φ.eval a) (φ.eval b)) RatQ.one :=
    RatQ.eqv_trans (RatQ.mul_congr ha hb) (RatQ.one_mul RatQ.one)
  have h10 : RatQ.eqv RatQ.one RatQ.zero := RatQ.eqv_trans (RatQ.eqv_symm h1) h0
  exact (by decide : ¬ RatQ.eqv RatQ.one RatQ.zero) h10

private theorem collapse_add4_0 {a b c d : RatQ}
    (hb : RatQ.eqv b RatQ.zero) (hc : RatQ.eqv c RatQ.zero) (hd : RatQ.eqv d RatQ.zero) :
    RatQ.eqv (RatQ.add (RatQ.add (RatQ.add a b) c) d) a :=
  RatQ.eqv_trans (RatQ.add_congr
    (RatQ.eqv_trans (RatQ.add_congr
      (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl a) hb) (RatQ.add_zero a)) hc) (RatQ.add_zero a)) hd)
    (RatQ.add_zero a)

private theorem collapse_add4_1 {a b c d : RatQ}
    (ha : RatQ.eqv a RatQ.zero) (hc : RatQ.eqv c RatQ.zero) (hd : RatQ.eqv d RatQ.zero) :
    RatQ.eqv (RatQ.add (RatQ.add (RatQ.add a b) c) d) b :=
  RatQ.eqv_trans (RatQ.add_congr
    (RatQ.eqv_trans (RatQ.add_congr
      (RatQ.eqv_trans (RatQ.add_congr ha (RatQ.eqv_refl b)) (RatQ.zero_add b)) hc) (RatQ.add_zero b)) hd)
    (RatQ.add_zero b)

private theorem collapse_add4_2 {a b c d : RatQ}
    (ha : RatQ.eqv a RatQ.zero) (hb : RatQ.eqv b RatQ.zero) (hd : RatQ.eqv d RatQ.zero) :
    RatQ.eqv (RatQ.add (RatQ.add (RatQ.add a b) c) d) c :=
  RatQ.eqv_trans (RatQ.add_congr
    (RatQ.eqv_trans (RatQ.add_congr
      (RatQ.eqv_trans (RatQ.add_congr ha hb) (RatQ.add_zero RatQ.zero)) (RatQ.eqv_refl c)) (RatQ.zero_add c)) hd)
    (RatQ.add_zero c)

private theorem collapse_add4_3 {a b c d : RatQ}
    (ha : RatQ.eqv a RatQ.zero) (hb : RatQ.eqv b RatQ.zero) (hc : RatQ.eqv c RatQ.zero) :
    RatQ.eqv (RatQ.add (RatQ.add (RatQ.add a b) c) d) d :=
  RatQ.eqv_trans (RatQ.add_congr
    (RatQ.eqv_trans (RatQ.add_congr
      (RatQ.eqv_trans (RatQ.add_congr ha hb) (RatQ.add_zero RatQ.zero)) hc) (RatQ.add_zero RatQ.zero))
    (RatQ.eqv_refl d))
    (RatQ.zero_add d)

/-- **Complete Spectral Classification of `TensorProfile`**:
every rational spectral point on `TensorProfile` is equivalent to one of the 4 canonical
coordinate projections `coordPoint i` (`i : Fin 4`). -/
theorem spectral_classification (φ : RatSpectralPoint semiring) :
    ∃ i : Fin 4, ∀ x : TensorProfile, RatQ.eqv (φ.eval x) ((coordPoint i).eval x) := by
  have h0 := eval_idem_zero_or_one φ (e := e0) rfl
  have h1 := eval_idem_zero_or_one φ (e := e1) rfl
  have h2 := eval_idem_zero_or_one φ (e := e2) rfl
  have h3 := eval_idem_zero_or_one φ (e := e3) rfl
  rcases h0 with h0z | h0o
  · rcases h1 with h1z | h1o
    · rcases h2 with h2z | h2o
      · rcases h3 with h3z | h3o
        · -- All four zero contradicts `φ(1) = 1`
          exfalso
          have hsum := eval_decomp φ one
          have hall0 : RatQ.eqv (φ.eval one) RatQ.zero := by
            refine RatQ.eqv_trans hsum ?_
            exact RatQ.eqv_trans (collapse_add4_3
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0z) (RatQ.mul_zero _))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1z) (RatQ.mul_zero _))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h2z) (RatQ.mul_zero _)))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h3z) (RatQ.mul_zero _))
          have h10 : RatQ.eqv RatQ.one RatQ.zero := RatQ.eqv_trans (RatQ.eqv_symm φ.map_one) hall0
          exact (by decide : ¬ RatQ.eqv RatQ.one RatQ.zero) h10
        · refine ⟨⟨3, by decide⟩, fun x => ?_⟩
          exact RatQ.eqv_trans (eval_decomp φ x)
            (RatQ.eqv_trans (collapse_add4_3
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0z) (RatQ.mul_zero _))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1z) (RatQ.mul_zero _))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h2z) (RatQ.mul_zero _)))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h3o) (RatQ.mul_one _)))
      · have h3z : RatQ.eqv (φ.eval e3) RatQ.zero :=
          h3.resolve_right (fun h3o => eval_orthog_not_both_one φ (a := e2) (b := e3) rfl h2o h3o)
        refine ⟨⟨2, by decide⟩, fun x => ?_⟩
        exact RatQ.eqv_trans (eval_decomp φ x)
          (RatQ.eqv_trans (collapse_add4_2
            (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0z) (RatQ.mul_zero _))
            (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1z) (RatQ.mul_zero _))
            (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h3z) (RatQ.mul_zero _)))
            (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h2o) (RatQ.mul_one _)))
    · have h2z : RatQ.eqv (φ.eval e2) RatQ.zero :=
        h2.resolve_right (fun h2o => eval_orthog_not_both_one φ (a := e1) (b := e2) rfl h1o h2o)
      have h3z : RatQ.eqv (φ.eval e3) RatQ.zero :=
        h3.resolve_right (fun h3o => eval_orthog_not_both_one φ (a := e1) (b := e3) rfl h1o h3o)
      refine ⟨⟨1, by decide⟩, fun x => ?_⟩
      exact RatQ.eqv_trans (eval_decomp φ x)
        (RatQ.eqv_trans (collapse_add4_1
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0z) (RatQ.mul_zero _))
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h2z) (RatQ.mul_zero _))
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h3z) (RatQ.mul_zero _)))
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1o) (RatQ.mul_one _)))
  · have h1z : RatQ.eqv (φ.eval e1) RatQ.zero :=
      h1.resolve_right (fun h1o => eval_orthog_not_both_one φ (a := e0) (b := e1) rfl h0o h1o)
    have h2z : RatQ.eqv (φ.eval e2) RatQ.zero :=
      h2.resolve_right (fun h2o => eval_orthog_not_both_one φ (a := e0) (b := e2) rfl h0o h2o)
    have h3z : RatQ.eqv (φ.eval e3) RatQ.zero :=
      h3.resolve_right (fun h3o => eval_orthog_not_both_one φ (a := e0) (b := e3) rfl h0o h3o)
    refine ⟨⟨0, by decide⟩, fun x => ?_⟩
    exact RatQ.eqv_trans (eval_decomp φ x)
      (RatQ.eqv_trans (collapse_add4_0
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1z) (RatQ.mul_zero _))
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h2z) (RatQ.mul_zero _))
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h3z) (RatQ.mul_zero _)))
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0o) (RatQ.mul_one _)))

/-- **Exact Strassen Positivstellensatz Converse on `TensorProfile`**:
spectral dominance is equivalent to coordinatewise order and to finite-power amortized
catalytic domination with a spectrally positive catalyst. -/
theorem positivstellensatz_converse_le (x y : TensorProfile) :
    (∀ φ : RatSpectralPoint semiring, RatQ.le (φ.eval x) (φ.eval y)) ↔ le x y := by
  constructor
  · intro hall
    rw [le_iff_coordVec]
    intro j
    exact (RatQ.ofNat_le_ofNat _ _).mp (hall (coordPoint j))
  · intro hle φ
    exact φ.monotone hle

theorem positivstellensatz_converse_amortized (x y : TensorProfile) :
    (∀ φ : RatSpectralPoint semiring, RatQ.le (φ.eval x) (φ.eval y)) ↔
    (∃ z w : TensorProfile,
      (∀ φ : RatSpectralPoint semiring, RatQ.lt RatQ.zero (φ.eval z)) ∧
      ∀ n : Nat, 1 ≤ n → semiring.le (semiring.mul (semiring.pow x n) z)
                                     (semiring.mul (semiring.pow y n) w)) := by
  constructor
  · intro hall
    have hle : le x y := (positivstellensatz_converse_le x y).mp hall
    refine ⟨one, one, ?_, ?_⟩
    · intro φ
      exact RatQ.lt_of_eqv_right (RatQ.eqv_symm φ.map_one) RatQ.zero_lt_one
    · intro n _
      exact semiring.mul_le_mul (semiring.pow_le_pow hle n) (semiring.le_refl one)
  · rintro ⟨z, w, hz, hamort⟩ φ
    exact asymptotic_amortization_sound φ (hz φ) hamort

/-! ### Part 4: The Braid — Catalytic Move-Cone Positivstellensatz (`StrassenSpectrum × FarkasStrong`) -/

/-- Exact finite sum of `TensorProfile` elements over `Fin m`. -/
def sumProfile : (m : Nat) → (Fin m → TensorProfile) → TensorProfile
  | 0, _ => zero
  | m + 1, f => add (sumProfile m (fun k => f k.castSucc)) (f (Fin.last m))

theorem coordVec_sumProfile : ∀ {m : Nat} (f : Fin m → TensorProfile) (j : Fin 4),
    coordVec (sumProfile m f) j = sumNat m (fun k => coordVec (f k) j)
  | 0, _, j => by match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  | m + 1, f, j => by
    simp only [sumProfile, sumNat, coordVec_add]
    rw [coordVec_sumProfile (fun k => f k.castSucc) j]

/-- Nonnegative spectral measure on `Spec(TensorProfile) ≅ Fin 4`:
`Φ_w(x) = ∑_{j < 4} w_j · (coordPoint j).eval x`. -/
def weightedSpectral (w : Fin 4 → RatQ) (x : TensorProfile) : RatQ :=
  RatQ.sumFin 4 (fun j => RatQ.mul (w j) ((coordPoint j).eval x))

theorem weightedSpectral_eqv_dotNatRat (w : Fin 4 → RatQ) (x : TensorProfile) :
    RatQ.eqv (weightedSpectral w x) (dotNatRat 4 (coordVec x) w) := by
  unfold weightedSpectral dotNatRat RatQ.dotFin
  exact RatQ.sumFin_congr (n := 4)
    (f := fun j => RatQ.mul (w j) ((coordPoint j).eval x))
    (g := fun j => RatQ.mul (RatQ.ofNat (coordVec x j)) (w j))
    (fun j => RatQ.mul_comm (w j) (RatQ.ofNat (coordVec x j)))

/-- Exact finite catalytic move-cone domination on `TensorProfile`:
given allowed moves `u_k ⪯ v_k` (`k < m`), `x ⪯_cone y` iff there exist `D ≥ 1` and
natural multiplicities `q_k` with `D·x + ∑ q_k·v_k ≤ D·y + ∑ q_k·u_k`. -/
def CatalyticConeDom {m : Nat} (u v : Fin m → TensorProfile) (x y : TensorProfile) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∃ q : Fin m → Nat,
    le (add (smul D x) (sumProfile m (fun k => smul (q k) (v k))))
       (add (smul D y) (sumProfile m (fun k => smul (q k) (u k))))

/-- Exact separating spectral measure on `Spec(TensorProfile)` respecting `u_k ⪯ v_k`
yet strictly separating `Φ_w(y) < Φ_w(x)`. -/
def SpectralConeSeparator {m : Nat} (u v : Fin m → TensorProfile) (x y : TensorProfile) : Prop :=
  ∃ w : Fin 4 → RatQ,
    (∀ j : Fin 4, RatQ.le RatQ.zero (w j)) ∧
    (∀ k : Fin m, RatQ.le (weightedSpectral w (u k)) (weightedSpectral w (v k))) ∧
    RatQ.lt (weightedSpectral w y) (weightedSpectral w x)

private theorem catalyticConeDom_iff_natCert {m : Nat}
    (u v : Fin m → TensorProfile) (x y : TensorProfile) :
    CatalyticConeDom u v x y ↔
    NatCatalyticCert (fun k => coordVec (u k)) (fun k => coordVec (v k))
      (coordVec x) (coordVec y) := by
  constructor
  · rintro ⟨D, hD, q, hle⟩
    refine ⟨D, hD, q, ?_⟩
    intro j
    have hj := (le_iff_coordVec _ _).mp hle j
    rw [coordVec_add, coordVec_add, coordVec_smul, coordVec_smul,
        coordVec_sumProfile, coordVec_sumProfile] at hj
    have h1 : sumNat m (fun k => coordVec (smul (q k) (v k)) j) =
              sumNat m (fun k => q k * coordVec (v k) j) := by
      congr 1; funext k; exact coordVec_smul (q k) (v k) j
    have h2 : sumNat m (fun k => coordVec (smul (q k) (u k)) j) =
              sumNat m (fun k => q k * coordVec (u k) j) := by
      congr 1; funext k; exact coordVec_smul (q k) (u k) j
    rw [h1, h2] at hj
    exact hj
  · rintro ⟨D, hD, q, hle⟩
    refine ⟨D, hD, q, ?_⟩
    rw [le_iff_coordVec]
    intro j
    rw [coordVec_add, coordVec_add, coordVec_smul, coordVec_smul,
        coordVec_sumProfile, coordVec_sumProfile]
    have h1 : sumNat m (fun k => coordVec (smul (q k) (v k)) j) =
              sumNat m (fun k => q k * coordVec (v k) j) := by
      congr 1; funext k; exact coordVec_smul (q k) (v k) j
    have h2 : sumNat m (fun k => coordVec (smul (q k) (u k)) j) =
              sumNat m (fun k => q k * coordVec (u k) j) := by
      congr 1; funext k; exact coordVec_smul (q k) (u k) j
    rw [h1, h2]
    exact hle j

private theorem spectralConeSep_iff_natSep {m : Nat}
    (u v : Fin m → TensorProfile) (x y : TensorProfile) :
    SpectralConeSeparator u v x y ↔
    NatConeSeparator (fun k => coordVec (u k)) (fun k => coordVec (v k))
      (coordVec x) (coordVec y) := by
  constructor
  · rintro ⟨w, hnn, huv, hlt⟩
    refine ⟨w, hnn, ?_, ?_⟩
    · intro k
      exact RatQ.le_of_eqv_right (weightedSpectral_eqv_dotNatRat w (v k))
        (RatQ.le_of_eqv_left (weightedSpectral_eqv_dotNatRat w (u k)) (huv k))
    · exact RatQ.lt_of_eqv_right (weightedSpectral_eqv_dotNatRat w x)
        (RatQ.lt_of_eqv_left (weightedSpectral_eqv_dotNatRat w y) hlt)
  · rintro ⟨w, hnn, huv, hlt⟩
    refine ⟨w, hnn, ?_, ?_⟩
    · intro k
      exact RatQ.le_of_eqv_right (RatQ.eqv_symm (weightedSpectral_eqv_dotNatRat w (v k)))
        (RatQ.le_of_eqv_left (RatQ.eqv_symm (weightedSpectral_eqv_dotNatRat w (u k))) (huv k))
    · exact RatQ.lt_of_eqv_right (RatQ.eqv_symm (weightedSpectral_eqv_dotNatRat w x))
        (RatQ.lt_of_eqv_left (RatQ.eqv_symm (weightedSpectral_eqv_dotNatRat w y)) hlt)

/-- **Weak Duality for Catalytic Move Cones on `TensorProfile`**:
a catalytic cone certificate and a separating spectral measure cannot coexist. -/
theorem catalytic_cone_weak_duality {m : Nat}
    {u v : Fin m → TensorProfile} {x y : TensorProfile}
    (hSep : SpectralConeSeparator u v x y) (hDom : CatalyticConeDom u v x y) : False :=
  nat_cone_weak_duality
    ((spectralConeSep_iff_natSep u v x y).mp hSep)
    ((catalyticConeDom_iff_natCert u v x y).mp hDom)

/-- **Constructive Dichotomy for Catalytic Move Cones on `TensorProfile`**:
for any finite family of allowed moves `u_k ⪯ v_k` and target `(x, y)`, constructively
either an exact separating nonnegative measure `w` on `Spec(TensorProfile)` exists,
OR an exact natural catalytic cone certificate `(D ≥ 1, q)` exists. -/
theorem catalytic_cone_dichotomy {m : Nat}
    (u v : Fin m → TensorProfile) (x y : TensorProfile) :
    SpectralConeSeparator u v x y ∨ CatalyticConeDom u v x y := by
  cases nat_cone_farkas_dichotomy
      (fun k => coordVec (u k)) (fun k => coordVec (v k)) (coordVec x) (coordVec y) with
  | inl hSep => exact Or.inl ((spectralConeSep_iff_natSep u v x y).mpr hSep)
  | inr hCert => exact Or.inr ((catalyticConeDom_iff_natCert u v x y).mpr hCert)

/-- **Exact Braided Strassen Positivstellensatz Converse on Finite `TensorProfile` Move Cones**:
universal dominance across all move-respecting nonnegative spectral measures on
`Spec(TensorProfile)` holds IF AND ONLY IF an exact denominator-cleared natural
catalytic cone certificate `(D ≥ 1, q)` exists. -/
theorem catalytic_cone_positivstellensatz {m : Nat}
    (u v : Fin m → TensorProfile) (x y : TensorProfile) :
    (∀ w : Fin 4 → RatQ,
      (∀ j : Fin 4, RatQ.le RatQ.zero (w j)) →
      (∀ k : Fin m, RatQ.le (weightedSpectral w (u k)) (weightedSpectral w (v k))) →
      RatQ.le (weightedSpectral w x) (weightedSpectral w y)) ↔
    CatalyticConeDom u v x y := by
  constructor
  · intro hall
    cases catalytic_cone_dichotomy u v x y with
    | inr hDom => exact hDom
    | inl hSep =>
      rcases hSep with ⟨w, hnn, huv, hlt⟩
      exact absurd (hall w hnn huv) (RatQ.not_le_of_lt hlt)
  · intro hDom w hnn huv
    if hle : RatQ.le (weightedSpectral w x) (weightedSpectral w y) then
      exact hle
    else
      exact absurd ⟨w, hnn, huv, RatQ.lt_of_not_le hle⟩
        (fun hSep => catalytic_cone_weak_duality hSep hDom)

/-- **Finite-Power Catalytic Strassen Positivstellensatz Converse on `TensorProfile`**:
at any fixed finite Kronecker power `r ≥ 1`, universal spectral-measure dominance on `r`-th
powers relative to the `r`-th-power move cone `u_k^r ⪯ v_k^r` is equivalent to an exact
denominator-cleared catalytic certificate `D·x^r + ∑ q_k·v_k^r ≤ D·y^r + ∑ q_k·u_k^r`. -/
theorem finite_power_catalytic_positivstellensatz {m : Nat} (r : Nat)
    (u v : Fin m → TensorProfile) (x y : TensorProfile) :
    (∀ w : Fin 4 → RatQ,
      (∀ j : Fin 4, RatQ.le RatQ.zero (w j)) →
      (∀ k : Fin m, RatQ.le (weightedSpectral w (pow (u k) r))
                            (weightedSpectral w (pow (v k) r))) →
      RatQ.le (weightedSpectral w (pow x r)) (weightedSpectral w (pow y r))) ↔
    CatalyticConeDom (fun k => pow (u k) r) (fun k => pow (v k) r) (pow x r) (pow y r) :=
  catalytic_cone_positivstellensatz (fun k => pow (u k) r) (fun k => pow (v k) r) (pow x r) (pow y r)

end TensorProfile

end StrassenPositivstellensatz
