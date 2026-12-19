/-
SPDX-License-Identifier: MIT

Part A: Strassen-style preordered commutative semirings, rational spectral points,
finite-catalyst comparison SOUNDNESS, zero-log asymptotic amortization soundness, and a
rank-certificate bound for 2×2 matrix multiplication built on Strassen's 7-product identity.

Scope (what is and is not proved):
- Every main theorem here is a SOUNDNESS direction: an explicit algebraic certificate implies
  spectral domination `φ(X) ≤ φ(Y)`. The converse (Strassen's Positivstellensatz: spectral
  domination implies the asymptotic / catalytic preorder) is NOT proved.
- `PreorderedCommSemiring` omits two of Strassen's axioms: the order embedding of `ℕ`
  (`n ≤ m` in `S` iff `n ≤ m` in `ℕ`) and the Strassen (Archimedean) boundedness condition.
- `RatSpectralPoint` quantifies only over ℚ≥0-valued monotone homomorphisms; "every
  spectral point" below means every RATIONAL spectral point, not the real asymptotic spectrum.

Prior art (see `ATTRIBUTION.md`): Strassen (1969, 1988); Zuiddam (2018).

Uses only the axioms `propext` and `Quot.sound` (checked by `VerifyAxioms.lean`).
-/

import StrassenSpectrumDSI.RatQ

namespace StrassenSpectrumDSI

/-- A preordered commutative semiring `(S, +, *, 0, 1, ≤)` with `0 ≤ x`, compatible with `+`
and `*`. This is weaker than a Strassen preordered semiring: it does NOT require that `ℕ`
embeds order-faithfully (`n ≤ m` in `S` iff `n ≤ m` in `ℕ`), nor Strassen's boundedness
condition. All results below hold under these weaker hypotheses. -/
class PreorderedCommSemiring (S : Type) where
  zero : S
  one : S
  add : S → S → S
  mul : S → S → S
  le : S → S → Prop
  add_assoc : ∀ a b c : S, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : S, add a b = add b a
  zero_add : ∀ a : S, add zero a = a
  mul_assoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : S, mul a b = mul b a
  one_mul : ∀ a : S, mul one a = a
  zero_mul : ∀ a : S, mul zero a = zero
  mul_add : ∀ a b c : S, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : S, le a a
  le_trans : ∀ {a b c : S}, le a b → le b c → le a c
  zero_le : ∀ a : S, le zero a
  add_le_add : ∀ {a b c d : S}, le a b → le c d → le (add a c) (add b d)
  mul_le_mul : ∀ {a b c d : S}, le a b → le c d → le (mul a c) (mul b d)

namespace PreorderedCommSemiring

variable {S : Type} [PreorderedCommSemiring S]

def smul : Nat → S → S
  | 0, _ => zero
  | n + 1, x => add (smul n x) x

def pow (x : S) : Nat → S
  | 0 => one
  | n + 1 => mul (pow x n) x

theorem add_zero (a : S) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : S) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem mul_zero (a : S) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem add_mul (a b c : S) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem le_add_right (a b : S) : le a (add a b) := by
  have h := add_le_add (le_refl a) (zero_le b)
  rw [add_zero] at h
  exact h

theorem le_add_left (a b : S) : le b (add a b) := by
  rw [add_comm]
  exact le_add_right b a

theorem smul_add (m n : Nat) (x : S) : smul (m + n) x = add (smul m x) (smul n x) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, smul]
    rw [add_zero]
  | succ k ih =>
    change add (smul (m + k) x) x = add (smul m x) (add (smul k x) x)
    rw [ih, add_assoc]

theorem mul_smul_right (c : S) (n : Nat) (x : S) : mul c (smul n x) = smul n (mul c x) := by
  induction n with
  | zero => exact mul_zero c
  | succ k ih =>
    simp only [smul]
    rw [mul_add, ih]

theorem mul_smul_left (n : Nat) (x c : S) : mul (smul n x) c = smul n (mul x c) := by
  rw [mul_comm, mul_smul_right]
  induction n with
  | zero => rfl
  | succ k _ => simp only [smul, mul_comm c x]

theorem smul_mul (m n : Nat) (x : S) : smul (m * n) x = smul m (smul n x) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, smul]
  | succ k ih =>
    rw [Nat.succ_mul, smul_add, ih]
    rfl

theorem smul_le_smul {x y : S} (h : le x y) : ∀ n : Nat, le (smul n x) (smul n y)
  | 0 => le_refl zero
  | n + 1 => add_le_add (smul_le_smul h n) h

/-- Telescoping additive catalyst: `x + u ≤ y + u` implies `n·x + u ≤ n·y + u` for all `n`. -/
theorem add_catalyst_telescope {x y u : S} (h : le (add x u) (add y u)) :
    ∀ n : Nat, le (add (smul n x) u) (add (smul n y) u)
  | 0 => by
    simp only [smul, zero_add]
    exact le_refl u
  | n + 1 => by
    simp only [smul]
    have ih := add_catalyst_telescope h n
    have step1 : le (add (add (smul n x) x) u) (add (smul n x) (add y u)) := by
      rw [add_assoc]
      exact add_le_add (le_refl (smul n x)) h
    have step2 : le (add (smul n x) (add y u)) (add y (add (smul n x) u)) := by
      have heq : add (smul n x) (add y u) = add y (add (smul n x) u) := by
        rw [← add_assoc, add_comm (smul n x) y, add_assoc]
      rw [heq]
      exact le_refl _
    have step3 : le (add y (add (smul n x) u)) (add y (add (smul n y) u)) :=
      add_le_add (le_refl y) ih
    have step4 : add y (add (smul n y) u) = add (add (smul n y) y) u := by
      rw [← add_assoc, add_comm y (smul n y)]
    rw [step4] at step3
    exact le_trans step1 (le_trans step2 step3)

/-- Multiplicative catalyst power-lifting: `c·x ≤ c·y` implies `c·x^m ≤ c·y^m` for all `m`. -/
theorem catalytic_pow_lift {c x y : S} (h : le (mul c x) (mul c y)) :
    ∀ m : Nat, le (mul c (pow x m)) (mul c (pow y m))
  | 0 => le_refl (mul c one)
  | m + 1 => by
    simp only [pow]
    have ih := catalytic_pow_lift h m
    have step1 : le (mul c (mul (pow x m) x)) (mul (mul c (pow y m)) x) := by
      rw [← mul_assoc]
      exact mul_le_mul ih (le_refl x)
    have step2 : le (mul (mul c (pow y m)) x) (mul (mul c x) (pow y m)) := by
      have heq : mul (mul c (pow y m)) x = mul (mul c x) (pow y m) := by
        rw [mul_assoc, mul_comm (pow y m) x, ← mul_assoc]
      rw [heq]
      exact le_refl _
    have step3 : le (mul (mul c x) (pow y m)) (mul (mul c y) (pow y m)) :=
      mul_le_mul h (le_refl (pow y m))
    have step4 : mul (mul c y) (pow y m) = mul c (mul (pow y m) y) := by
      rw [mul_assoc, mul_comm y (pow y m)]
    rw [step4] at step3
    exact le_trans step1 (le_trans step2 step3)

end PreorderedCommSemiring

/-- A rational spectral point: a monotone semiring homomorphism `φ : S → ℚ≥0` (values in the
nonnegative rationals, up to `RatQ.eqv`). Real-valued spectral points are not covered. -/
structure RatSpectralPoint (S : Type) [PreorderedCommSemiring S] where
  eval : S → RatQ
  nonneg : ∀ x : S, RatQ.le RatQ.zero (eval x)
  map_zero : RatQ.eqv (eval PreorderedCommSemiring.zero) RatQ.zero
  map_one : RatQ.eqv (eval PreorderedCommSemiring.one) RatQ.one
  map_add : ∀ x y : S, RatQ.eqv (eval (PreorderedCommSemiring.add x y))
      (RatQ.add (eval x) (eval y))
  map_mul : ∀ x y : S, RatQ.eqv (eval (PreorderedCommSemiring.mul x y))
      (RatQ.mul (eval x) (eval y))
  monotone : ∀ {x y : S}, PreorderedCommSemiring.le x y → RatQ.le (eval x) (eval y)

namespace RatSpectralPoint

variable {S : Type} [PreorderedCommSemiring S]

theorem map_smul (φ : RatSpectralPoint S) (n : Nat) (x : S) :
    RatQ.eqv (φ.eval (PreorderedCommSemiring.smul n x))
      (RatQ.mul (RatQ.ofNat n) (φ.eval x)) := by
  induction n with
  | zero =>
    exact RatQ.eqv_trans φ.map_zero (RatQ.eqv_symm (RatQ.zero_mul (φ.eval x)))
  | succ k ih =>
    simp only [PreorderedCommSemiring.smul]
    have h1 := φ.map_add (PreorderedCommSemiring.smul k x) x
    have h2 := RatQ.add_congr ih (RatQ.eqv_symm (RatQ.one_mul (φ.eval x)))
    have h3 := RatQ.eqv_symm (RatQ.add_mul (RatQ.ofNat k) RatQ.one (φ.eval x))
    have h4 := RatQ.mul_congr (RatQ.eqv_symm (RatQ.ofNat_add k 1)) (RatQ.eqv_refl (φ.eval x))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))

theorem map_pow (φ : RatSpectralPoint S) (x : S) :
    ∀ n : Nat, RatQ.eqv (φ.eval (PreorderedCommSemiring.pow x n)) (RatQ.pow (φ.eval x) n)
  | 0 => φ.map_one
  | n + 1 => by
    simp only [PreorderedCommSemiring.pow, RatQ.pow]
    exact RatQ.eqv_trans (φ.map_mul (PreorderedCommSemiring.pow x n) x)
      (RatQ.mul_congr (map_pow φ x n) (RatQ.eqv_refl (φ.eval x)))

end RatSpectralPoint

/-! ### Core Part A Theorems (soundness directions only) -/

/-- **Theorem A1a (Catalytic Obstruction Soundness):**
If `x * c ≤ y * c` for any catalyst `c` with `φ(c) > 0`, then `φ(x) ≤ φ(y)`. -/
theorem catalytic_obstruction_sound {S : Type} [PreorderedCommSemiring S]
    (x y c : S) (hcat : PreorderedCommSemiring.le (PreorderedCommSemiring.mul x c)
      (PreorderedCommSemiring.mul y c))
    (φ : RatSpectralPoint S) (hc_pos : RatQ.lt RatQ.zero (φ.eval c)) :
    RatQ.le (φ.eval x) (φ.eval y) := by
  have hm := φ.monotone hcat
  have h1 := RatQ.le_of_eqv_left (φ.map_mul x c) hm
  have h2 := RatQ.le_of_eqv_right (φ.map_mul y c) h1
  exact RatQ.le_of_mul_le_mul_right hc_pos h2

/-- **Theorem A1b (Additive + Multiplicative Catalyst Soundness):**
If `x * c + w ≤ y * c + w` for any additive catalyst `w` and multiplicative catalyst `c`
with `φ(c) > 0`, then `φ(x) ≤ φ(y)`. -/
theorem additive_multiplicative_catalyst_sound {S : Type} [PreorderedCommSemiring S]
    (x y c w : S)
    (hcat : PreorderedCommSemiring.le
      (PreorderedCommSemiring.add (PreorderedCommSemiring.mul x c) w)
      (PreorderedCommSemiring.add (PreorderedCommSemiring.mul y c) w))
    (φ : RatSpectralPoint S) (hc_pos : RatQ.lt RatQ.zero (φ.eval c)) :
    RatQ.le (φ.eval x) (φ.eval y) := by
  have hm := φ.monotone hcat
  have h1 := RatQ.le_of_eqv_left
    (RatQ.eqv_trans (φ.map_add _ w) (RatQ.add_congr (φ.map_mul x c) (RatQ.eqv_refl _))) hm
  have h2 := RatQ.le_of_eqv_right
    (RatQ.eqv_trans (φ.map_add _ w) (RatQ.add_congr (φ.map_mul y c) (RatQ.eqv_refl _))) h1
  exact RatQ.le_of_mul_le_mul_right hc_pos (RatQ.le_of_add_le_add_right h2)

/-- **Theorem A2 (Finite-Catalyst Comparison Soundness):**
From an explicit additive/multiplicative finite-catalyst certificate
`c·(b·Y) + (a' + w) = c·((b+1)·X) + (a + w)` with `a' ≤ a`, `1 ≤ c·Y`, and `a' + w ≤ q·(c·Y)`,
we derive BOTH:
1. Uniform all-powers multiplicative catalytic domination
   `(q*(b+1)·c) · X^m ≤ (q*(b+1)·c) · Y^m` for every `m : Nat`;
2. Rational spectral domination `φ(X) ≤ φ(Y)` (in fact `(b+1)·φ(X) ≤ b·φ(Y)`)
   for every RATIONAL spectral point `φ : RatSpectralPoint S`.
Only this soundness direction (certificate ⇒ domination) is proved; the converse
Positivstellensatz direction is not. -/
theorem strassen_catalyst_comparison_sound {S : Type} [PreorderedCommSemiring S]
    (X Y c w a a' : S) (b q : Nat)
    (horder : PreorderedCommSemiring.le a' a)
    (hunit : PreorderedCommSemiring.le PreorderedCommSemiring.one (PreorderedCommSemiring.mul c Y))
    (hdom : PreorderedCommSemiring.le (PreorderedCommSemiring.add a' w)
      (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c Y)))
    (heq : PreorderedCommSemiring.add (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul b Y))
            (PreorderedCommSemiring.add a' w) =
           PreorderedCommSemiring.add (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X))
            (PreorderedCommSemiring.add a w)) :
    (∀ m : Nat, PreorderedCommSemiring.le
      (PreorderedCommSemiring.mul (PreorderedCommSemiring.smul (q * (b + 1)) c)
        (PreorderedCommSemiring.pow X m))
      (PreorderedCommSemiring.mul (PreorderedCommSemiring.smul (q * (b + 1)) c)
        (PreorderedCommSemiring.pow Y m))) ∧
    (∀ φ : RatSpectralPoint S, RatQ.le (φ.eval X) (φ.eval Y)) := by
  let u := PreorderedCommSemiring.add a' w
  have hstep : PreorderedCommSemiring.le
      (PreorderedCommSemiring.add (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X)) u)
      (PreorderedCommSemiring.add (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul b Y)) u) := by
    have h1 : PreorderedCommSemiring.le
        (PreorderedCommSemiring.add (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X))
          (PreorderedCommSemiring.add a' w))
        (PreorderedCommSemiring.add (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X))
          (PreorderedCommSemiring.add a w)) :=
      PreorderedCommSemiring.add_le_add (PreorderedCommSemiring.le_refl _)
        (PreorderedCommSemiring.add_le_add horder (PreorderedCommSemiring.le_refl w))
    rw [← heq] at h1
    exact h1
  have htele := PreorderedCommSemiring.add_catalyst_telescope hstep q
  have hdrop : PreorderedCommSemiring.le
      (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X)))
      (PreorderedCommSemiring.add
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X))) u) :=
    PreorderedCommSemiring.le_add_right _ u
  have habsorb : PreorderedCommSemiring.le
      (PreorderedCommSemiring.add
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul b Y))) u)
      (PreorderedCommSemiring.add
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul b Y)))
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c Y))) :=
    PreorderedCommSemiring.add_le_add (PreorderedCommSemiring.le_refl _) hdom
  have hbase_raw : PreorderedCommSemiring.le
      (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X)))
      (PreorderedCommSemiring.add
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul b Y)))
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c Y))) :=
    PreorderedCommSemiring.le_trans hdrop (PreorderedCommSemiring.le_trans htele habsorb)
  have hlhs_eq :
      PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X)) =
      PreorderedCommSemiring.mul (PreorderedCommSemiring.smul (q * (b + 1)) c) X := by
    rw [PreorderedCommSemiring.mul_smul_right, ← PreorderedCommSemiring.smul_mul,
      PreorderedCommSemiring.mul_smul_left]
  have hrhs_eq :
      PreorderedCommSemiring.add
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul b Y)))
        (PreorderedCommSemiring.smul q (PreorderedCommSemiring.mul c Y)) =
      PreorderedCommSemiring.mul (PreorderedCommSemiring.smul (q * (b + 1)) c) Y := by
    rw [PreorderedCommSemiring.mul_smul_right, ← PreorderedCommSemiring.smul_mul,
      ← PreorderedCommSemiring.smul_add, PreorderedCommSemiring.mul_smul_left]
    have hnat : q * b + q = q * (b + 1) := by rw [Nat.mul_succ]
    rw [hnat]
  rw [hlhs_eq, hrhs_eq] at hbase_raw
  constructor
  · exact PreorderedCommSemiring.catalytic_pow_lift hbase_raw
  · intro φ
    have h1_le : RatQ.le RatQ.one (RatQ.mul (φ.eval c) (φ.eval Y)) :=
      RatQ.le_of_eqv_right (φ.map_mul c Y) (RatQ.le_of_eqv_left φ.map_one (φ.monotone hunit))
    have hpos_prod : RatQ.lt RatQ.zero (RatQ.mul (φ.eval c) (φ.eval Y)) :=
      RatQ.lt_of_lt_of_le RatQ.zero_lt_one h1_le
    have hc_pos : RatQ.lt RatQ.zero (φ.eval c) := by
      if hcz : RatQ.eqv (φ.eval c) RatQ.zero then
        have h0 : RatQ.eqv (RatQ.mul (φ.eval c) (φ.eval Y)) RatQ.zero :=
          RatQ.eqv_trans (RatQ.mul_congr hcz (RatQ.eqv_refl _)) (RatQ.zero_mul _)
        exact absurd (RatQ.lt_of_eqv_right h0 hpos_prod) (fun h => RatQ.not_le_of_lt h (RatQ.le_refl _))
      else
        have hcnn := φ.nonneg c
        have hcnum : 0 ≤ (φ.eval c).num := (RatQ.nonneg_iff_num_nonneg _).mp hcnn
        have hcne : (φ.eval c).num ≠ 0 := fun h0 => hcz ((RatQ.eqv_zero_iff_num_zero _).mpr h0)
        exact (RatQ.pos_iff_num_pos _).mpr (by omega)
    have hspec_step : RatQ.le (φ.eval (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul (b + 1) X)))
        (φ.eval (PreorderedCommSemiring.mul c (PreorderedCommSemiring.smul b Y))) := by
      have hm := φ.monotone hstep
      have hl := RatQ.le_of_eqv_left (φ.map_add _ u) hm
      have hr := RatQ.le_of_eqv_right (φ.map_add _ u) hl
      exact RatQ.le_of_add_le_add_right hr
    have hcx_le : RatQ.le (RatQ.mul (φ.eval c) (RatQ.mul (RatQ.ofNat (b + 1)) (φ.eval X)))
        (RatQ.mul (φ.eval c) (RatQ.mul (RatQ.ofNat b) (φ.eval Y))) :=
      RatQ.le_of_eqv_right (RatQ.eqv_trans (φ.map_mul c _) (RatQ.mul_congr (RatQ.eqv_refl _) (φ.map_smul b Y)))
        (RatQ.le_of_eqv_left (RatQ.eqv_trans (φ.map_mul c _) (RatQ.mul_congr (RatQ.eqv_refl _) (φ.map_smul (b + 1) X)))
          hspec_step)
    have hbx_le_by : RatQ.le (RatQ.mul (RatQ.ofNat (b + 1)) (φ.eval X))
        (RatQ.mul (RatQ.ofNat b) (φ.eval Y)) :=
      RatQ.le_of_mul_le_mul_left hc_pos hcx_le
    have hb_le_b1 : RatQ.le (RatQ.ofNat b) (RatQ.ofNat (b + 1)) := by
      simp only [RatQ.le, RatQ.ofNat, Int.natCast_one, Int.mul_one]
      omega
    have hby_le_b1y : RatQ.le (RatQ.mul (RatQ.ofNat b) (φ.eval Y))
        (RatQ.mul (RatQ.ofNat (b + 1)) (φ.eval Y)) :=
      RatQ.mul_le_mul_of_nonneg_right (φ.nonneg Y) hb_le_b1
    have hb1_pos : RatQ.lt RatQ.zero (RatQ.ofNat (b + 1)) := by
      simp only [RatQ.lt, RatQ.zero, RatQ.ofNat, Int.natCast_one, Int.mul_one]
      omega
    exact RatQ.le_of_mul_le_mul_left hb1_pos (RatQ.le_trans hbx_le_by hby_le_b1y)

/-- **Theorem A3a (Finite-Power Amortization Soundness):**
If `x^n ≤ y^n * z` and `φ(z) ≤ B`, then `φ(x)^n ≤ φ(y)^n * B`. -/
theorem finite_power_amortization_sound {S : Type} [PreorderedCommSemiring S]
    (x y z : S) (n : Nat) (B : RatQ)
    (hpow : PreorderedCommSemiring.le (PreorderedCommSemiring.pow x n)
      (PreorderedCommSemiring.mul (PreorderedCommSemiring.pow y n) z))
    (φ : RatSpectralPoint S) (hB : RatQ.le (φ.eval z) B) :
    RatQ.le (RatQ.pow (φ.eval x) n) (RatQ.mul (RatQ.pow (φ.eval y) n) B) := by
  have hm := φ.monotone hpow
  have h1 := RatQ.le_of_eqv_left (φ.map_pow x n) hm
  have h2 := RatQ.le_of_eqv_right
    (RatQ.eqv_trans (φ.map_mul _ z) (RatQ.mul_congr (φ.map_pow y n) (RatQ.eqv_refl _))) h1
  exact RatQ.le_trans h2
    (RatQ.mul_le_mul_of_nonneg_left (RatQ.pow_nonneg (φ.nonneg y) n) hB)

/-- **Theorem A3b (Zero-Log Constructive Asymptotic Amortization Soundness):**
If `x^n ≤ y^n * z` for ALL `n ≥ 1`, then `φ(x) ≤ φ(y)` for every RATIONAL spectral point `φ`.
Proved over `ℚ` via Bernoulli's inequality and an explicit Archimedean witness (no logarithms,
no reals; case splits are on decidable rational comparisons). -/
theorem asymptotic_amortization_sound {S : Type} [PreorderedCommSemiring S]
    (x y z : S)
    (hall : ∀ n : Nat, 1 ≤ n →
      PreorderedCommSemiring.le (PreorderedCommSemiring.pow x n)
        (PreorderedCommSemiring.mul (PreorderedCommSemiring.pow y n) z))
    (φ : RatSpectralPoint S) :
    RatQ.le (φ.eval x) (φ.eval y) := by
  if hle : RatQ.le (φ.eval x) (φ.eval y) then
    exact hle
  else
    exfalso
    have hlt : RatQ.lt (φ.eval y) (φ.eval x) := RatQ.lt_of_not_le hle
    if hy0 : RatQ.eqv (φ.eval y) RatQ.zero then
      have h1 := finite_power_amortization_sound x y z 1 (φ.eval z) (hall 1 (Nat.le_refl 1)) φ
        (RatQ.le_refl _)
      have hlhs : RatQ.eqv (RatQ.pow (φ.eval x) 1) (φ.eval x) := RatQ.one_mul (φ.eval x)
      have hrhs : RatQ.eqv (RatQ.mul (RatQ.pow (φ.eval y) 1) (φ.eval z)) RatQ.zero :=
        RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_trans (RatQ.one_mul _) hy0) (RatQ.eqv_refl _))
          (RatQ.zero_mul _)
      have hx_le_0 : RatQ.le (φ.eval x) RatQ.zero :=
        RatQ.le_of_eqv_right hrhs (RatQ.le_of_eqv_left hlhs h1)
      have h0_lt_x : RatQ.lt RatQ.zero (φ.eval x) := RatQ.lt_of_eqv_left hy0 hlt
      exact RatQ.not_le_of_lt h0_lt_x hx_le_0
    else
      have hy_pos : RatQ.lt RatQ.zero (φ.eval y) := by
        have hynn : 0 ≤ (φ.eval y).num := (RatQ.nonneg_iff_num_nonneg _).mp (φ.nonneg y)
        have hyne : (φ.eval y).num ≠ 0 := fun h0 => hy0 ((RatQ.eqv_zero_iff_num_zero _).mpr h0)
        exact (RatQ.pos_iff_num_pos _).mpr (by omega)
      let d : RatQ := RatQ.div (RatQ.sub (φ.eval x) (φ.eval y)) (φ.eval y)
      have hd_pos : RatQ.lt RatQ.zero d :=
        RatQ.mul_pos ((RatQ.sub_pos_iff_lt _ _).mpr hlt) (RatQ.inv_pos_of_pos hy_pos)
      have h1d_eq : RatQ.eqv (RatQ.add RatQ.one d) (RatQ.div (φ.eval x) (φ.eval y)) := by
        have hyne := RatQ.ne_zero_of_pos hy_pos
        have h1 : RatQ.eqv RatQ.one (RatQ.div (φ.eval y) (φ.eval y)) :=
          RatQ.eqv_symm (RatQ.mul_inv_cancel hyne)
        have h2 : RatQ.eqv (RatQ.add (RatQ.div (φ.eval y) (φ.eval y)) d)
            (RatQ.div (RatQ.add (φ.eval y) (RatQ.sub (φ.eval x) (φ.eval y))) (φ.eval y)) :=
          RatQ.div_add_div_same (φ.eval y) (RatQ.sub (φ.eval x) (φ.eval y)) (φ.eval y)
        have h3 : RatQ.eqv (RatQ.add (φ.eval y) (RatQ.sub (φ.eval x) (φ.eval y))) (φ.eval x) :=
          RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.sub_add_cancel (φ.eval x) (φ.eval y))
        exact RatQ.eqv_trans (RatQ.add_congr h1 (RatQ.eqv_refl d))
          (RatQ.eqv_trans h2 (RatQ.div_congr h3 (RatQ.eqv_refl _)))
      obtain ⟨n, hn1, hgt⟩ := RatQ.archimedean_pow_gt hd_pos (φ.nonneg z)
      have hbound := finite_power_amortization_sound x y z n (φ.eval z) (hall n hn1) φ (RatQ.le_refl _)
      have hypow_pos : RatQ.lt RatQ.zero (RatQ.pow (φ.eval y) n) := RatQ.pow_pos hy_pos n
      have hmul_gt : RatQ.lt (RatQ.mul (φ.eval z) (RatQ.pow (φ.eval y) n))
          (RatQ.mul (RatQ.pow (RatQ.add RatQ.one d) n) (RatQ.pow (φ.eval y) n)) :=
        RatQ.mul_lt_mul_of_pos_right hypow_pos hgt
      have hrhs_eq : RatQ.eqv
          (RatQ.mul (RatQ.pow (RatQ.add RatQ.one d) n) (RatQ.pow (φ.eval y) n))
          (RatQ.pow (φ.eval x) n) := by
        have ha : RatQ.eqv (RatQ.pow (RatQ.add RatQ.one d) n)
            (RatQ.pow (RatQ.div (φ.eval x) (φ.eval y)) n) := RatQ.pow_congr h1d_eq n
        have hb : RatQ.eqv
            (RatQ.mul (RatQ.pow (RatQ.div (φ.eval x) (φ.eval y)) n) (RatQ.pow (φ.eval y) n))
            (RatQ.pow (RatQ.mul (RatQ.div (φ.eval x) (φ.eval y)) (φ.eval y)) n) :=
          RatQ.eqv_symm (RatQ.pow_mul_distrib _ _ n)
        have hc : RatQ.eqv
            (RatQ.pow (RatQ.mul (RatQ.div (φ.eval x) (φ.eval y)) (φ.eval y)) n)
            (RatQ.pow (φ.eval x) n) :=
          RatQ.pow_congr (RatQ.div_mul_cancel (RatQ.ne_zero_of_pos hy_pos)) n
        exact RatQ.eqv_trans (RatQ.mul_congr ha (RatQ.eqv_refl _)) (RatQ.eqv_trans hb hc)
      have hstrict : RatQ.lt (RatQ.mul (RatQ.pow (φ.eval y) n) (φ.eval z))
          (RatQ.pow (φ.eval x) n) :=
        RatQ.lt_of_eqv_right hrhs_eq
          (RatQ.lt_of_eqv_left (RatQ.mul_comm (φ.eval z) _) hmul_gt)
      exact RatQ.not_le_of_lt hstrict hbound

/-! ### Strassen's 7-Product Decomposition of `⟨2,2,2⟩` and the Rank-Certificate Bound -/

/-- Exact 7-product Strassen (1969) bilinear decomposition of 2x2 matrix multiplication over `ℤ`. -/
theorem strassen_mm222_exact_identity (a00 a01 a10 a11 b00 b01 b10 b11 : Int) :
    let m1 := (a00 + a11) * (b00 + b11)
    let m2 := (a10 + a11) * b00
    let m3 := a00 * (b01 - b11)
    let m4 := a11 * (b10 - b00)
    let m5 := (a00 + a01) * b11
    let m6 := (a10 - a00) * (b00 + b01)
    let m7 := (a01 - a11) * (b10 + b11)
    (m1 + m4 - m5 + m7 = a00 * b00 + a01 * b10) ∧
    (m3 + m5 = a00 * b01 + a01 * b11) ∧
    (m2 + m4 = a10 * b00 + a11 * b10) ∧
    (m1 - m2 + m3 + m6 = a10 * b01 + a11 * b11) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.mul_comm]; omega
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]; omega
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]; omega
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.mul_comm]; omega

/-- Finite integer sum `Σ_{t < n} f t` over `Fin n`. -/
def isum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Linear form `Σ_i c_i A_i` on `ℤ^4`; a 2×2 matrix is stored as `(A00, A01, A10, A11)`. -/
def lin4 (c A : Fin 4 → Int) : Int := isum 4 (fun i => c i * A i)

/-- The bilinear map of 2×2 matrix multiplication `(A, B) ↦ AB` on `ℤ^4 × ℤ^4`. -/
def matMul22 (A B : Fin 4 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => A 0 * B 0 + A 1 * B 2
  | ⟨1, _⟩ => A 0 * B 1 + A 1 * B 3
  | ⟨2, _⟩ => A 2 * B 0 + A 3 * B 2
  | ⟨3, _⟩ => A 2 * B 1 + A 3 * B 3

/-- A rank-`r` bilinear decomposition of 2×2 matrix multiplication over `ℤ`: `r` products
`m_t = (Σ_i u_{t,i} A_i) · (Σ_j v_{t,j} B_j)` and recombination coefficients `w_{k,t}` with
`(AB)_k = Σ_t w_{k,t} m_t` identically in the 8 integer entries of `A` and `B`. -/
structure MatMul22RankCert (r : Nat) where
  u : Fin r → Fin 4 → Int
  v : Fin r → Fin 4 → Int
  w : Fin 4 → Fin r → Int
  correct : ∀ (A B : Fin 4 → Int) (k : Fin 4),
    isum r (fun t => w k t * (lin4 (u t) A * lin4 (v t) B)) = matMul22 A B k

/-- The integer vector `(a, b, c, d) : Fin 4 → ℤ`. -/
def vec4 (a b c d : Int) : Fin 4 → Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- The integer vector `(a, ..., g) : Fin 7 → ℤ`. -/
def vec7 (a b c d e f g : Int) : Fin 7 → Int
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e
  | ⟨5, _⟩ => f
  | ⟨6, _⟩ => g

/-- Strassen's left linear forms: `m_t` uses `Σ_i strassenU t i · A_i`. -/
def strassenU : Fin 7 → Fin 4 → Int
  | ⟨0, _⟩ => vec4 1 0 0 1
  | ⟨1, _⟩ => vec4 0 0 1 1
  | ⟨2, _⟩ => vec4 1 0 0 0
  | ⟨3, _⟩ => vec4 0 0 0 1
  | ⟨4, _⟩ => vec4 1 1 0 0
  | ⟨5, _⟩ => vec4 (-1) 0 1 0
  | ⟨6, _⟩ => vec4 0 1 0 (-1)

/-- Strassen's right linear forms: `m_t` uses `Σ_j strassenV t j · B_j`. -/
def strassenV : Fin 7 → Fin 4 → Int
  | ⟨0, _⟩ => vec4 1 0 0 1
  | ⟨1, _⟩ => vec4 1 0 0 0
  | ⟨2, _⟩ => vec4 0 1 0 (-1)
  | ⟨3, _⟩ => vec4 (-1) 0 1 0
  | ⟨4, _⟩ => vec4 0 0 0 1
  | ⟨5, _⟩ => vec4 1 1 0 0
  | ⟨6, _⟩ => vec4 0 0 1 1

/-- Strassen's recombination coefficients: `(AB)_k = Σ_t strassenW k t · m_t`. -/
def strassenW : Fin 4 → Fin 7 → Int
  | ⟨0, _⟩ => vec7 1 0 0 1 (-1) 0 1
  | ⟨1, _⟩ => vec7 0 0 1 0 1 0 0
  | ⟨2, _⟩ => vec7 0 1 0 1 0 0 0
  | ⟨3, _⟩ => vec7 1 (-1) 1 0 0 1 0

/-- The seven Strassen products `m1, ..., m7`, exactly as in `strassen_mm222_exact_identity`. -/
def strassenProd (A B : Fin 4 → Int) : Fin 7 → Int
  | ⟨0, _⟩ => (A 0 + A 3) * (B 0 + B 3)
  | ⟨1, _⟩ => (A 2 + A 3) * B 0
  | ⟨2, _⟩ => A 0 * (B 1 - B 3)
  | ⟨3, _⟩ => A 3 * (B 2 - B 0)
  | ⟨4, _⟩ => (A 0 + A 1) * B 3
  | ⟨5, _⟩ => (A 2 - A 0) * (B 0 + B 1)
  | ⟨6, _⟩ => (A 1 - A 3) * (B 2 + B 3)

/-- The coefficient tables `strassenU`, `strassenV` produce exactly the seven products. -/
theorem strassen_products_eq (A B : Fin 4 → Int) (t : Fin 7) :
    lin4 (strassenU t) A * lin4 (strassenV t) B = strassenProd A B t := by
  match t with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ =>
    simp only [lin4, isum, strassenU, strassenV, strassenProd]
    congr 1 <;> simp [vec4, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> omega

/-- The seven products, recombined with `strassenW`, give the four entries of `AB`.
The proof uses `strassen_mm222_exact_identity` (it does not go through without it). -/
theorem strassen_recombination (A B : Fin 4 → Int) (k : Fin 4) :
    isum 7 (fun t => strassenW k t * strassenProd A B t) = matMul22 A B k := by
  have h := strassen_mm222_exact_identity (A 0) (A 1) (A 2) (A 3) (B 0) (B 1) (B 2) (B 3)
  dsimp only at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp only [isum, strassenW, matMul22]
    simp [vec7, strassenProd, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE]
    omega

/-- Strassen's rank-7 decomposition of 2×2 matrix multiplication, as a checked certificate. -/
def strassenCert : MatMul22RankCert 7 where
  u := strassenU
  v := strassenV
  w := strassenW
  correct := fun A B k => by
    have hfun : (fun t => strassenW k t * (lin4 (strassenU t) A * lin4 (strassenV t) B)) =
        (fun t => strassenW k t * strassenProd A B t) := by
      funext t; rw [strassen_products_eq]
    rw [hfun]
    exact strassen_recombination A B k

/-- The seven Strassen products sum (with coefficients `strassenW`) identically to the four
entries of the 2×2 matrix product, for all integer matrices `A`, `B`. -/
theorem strassen_cert_correct (A B : Fin 4 → Int) (k : Fin 4) :
    isum 7 (fun t => strassenCert.w k t *
      (lin4 (strassenCert.u t) A * lin4 (strassenCert.v t) B)) = matMul22 A B k :=
  strassenCert.correct A B k

/-- **Theorem A4 (Rank-Certificate Spectral Bound):**
Let `t : S` and suppose the interpretation of `t` turns a rank-`r` decomposition of 2×2 matrix
multiplication into the inequality `t ≤ r · 1` (hypothesis `hrank`). Then every rational spectral
point satisfies `φ(t) ≤ r` and `φ(t^k) ≤ r^k`.

Scope: `hrank` is an assumption about the semiring model. In Strassen's theory of tensors it is
the restriction `⟨2,2,2⟩ ≤ ⟨r⟩` obtained from a rank-`r` decomposition; that tensor-restriction
argument is NOT formalized here. What is formalized is the certificate itself
(`MatMul22RankCert`) and the monotone lift from `t ≤ r · 1` to the spectral bound. -/
theorem rank_cert_spectral_bound {S : Type} [PreorderedCommSemiring S]
    (t : S) {r : Nat} (cert : MatMul22RankCert r)
    (hrank : MatMul22RankCert r →
      PreorderedCommSemiring.le t (PreorderedCommSemiring.smul r PreorderedCommSemiring.one))
    (φ : RatSpectralPoint S) :
    RatQ.le (φ.eval t) (RatQ.ofNat r) ∧
    (∀ k : Nat, RatQ.le (φ.eval (PreorderedCommSemiring.pow t k)) (RatQ.pow (RatQ.ofNat r) k)) := by
  have hr : RatQ.le (φ.eval t) (RatQ.ofNat r) := by
    have hm := φ.monotone (hrank cert)
    have heqv : RatQ.eqv (φ.eval (PreorderedCommSemiring.smul r PreorderedCommSemiring.one))
        (RatQ.ofNat r) :=
      RatQ.eqv_trans (φ.map_smul r PreorderedCommSemiring.one)
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) φ.map_one) (RatQ.mul_one _))
    exact RatQ.le_of_eqv_right heqv hm
  refine ⟨hr, fun k => ?_⟩
  exact RatQ.le_of_eqv_left (RatQ.eqv_symm (φ.map_pow t k))
    (RatQ.pow_le_pow_of_nonneg (φ.nonneg t) hr k)

/-- **Theorem A4' (Strassen ⟨2,2,2⟩ Spectral Bound):** `rank_cert_spectral_bound` instantiated
with Strassen's certificate `strassenCert` (`r = 7`): under the same modelling hypothesis
`hrank`, every rational spectral point satisfies `φ(t) ≤ 7` and `φ(t^k) ≤ 7^k`. -/
theorem strassen_mm222_spectral_bound {S : Type} [PreorderedCommSemiring S]
    (t : S)
    (hrank : MatMul22RankCert 7 →
      PreorderedCommSemiring.le t (PreorderedCommSemiring.smul 7 PreorderedCommSemiring.one))
    (φ : RatSpectralPoint S) :
    RatQ.le (φ.eval t) (RatQ.ofNat 7) ∧
    (∀ k : Nat, RatQ.le (φ.eval (PreorderedCommSemiring.pow t k)) (RatQ.pow (RatQ.ofNat 7) k)) :=
  rank_cert_spectral_bound t strassenCert hrank φ

/-! ### Concrete Models & Non-Vacuity Witnesses -/

/-- Concrete Model 1: Group semiring `ℕ[ℤ/2ℤ]` exhibiting strict catalytic separation
(`X ≰ Y` directly, yet `X * C ≤ Y * C` with positive catalyst `C`). -/
structure Z2Semiring where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

namespace Z2Semiring

def add (x y : Z2Semiring) : Z2Semiring := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : Z2Semiring) : Z2Semiring := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a⟩
def le (x y : Z2Semiring) : Prop := x.a ≤ y.a ∧ x.b ≤ y.b

instance instPreorderedZ2 : PreorderedCommSemiring Z2Semiring where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := add
  mul := mul
  le := le
  add_assoc := fun x y z => by
    simp only [add]; congr 1 <;> omega
  add_comm := fun x y => by
    simp only [add]; congr 1 <;> omega
  zero_add := fun x => by
    simp only [add, Nat.zero_add]
  mul_assoc := fun x y z => by
    simp only [mul]; congr 1
    · simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]; omega
    · simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]; omega
  mul_comm := fun x y => by
    simp only [mul]; congr 1
    · simp only [Nat.mul_comm]
    · simp only [Nat.mul_comm]; omega
  one_mul := fun x => by
    simp only [mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  zero_mul := fun x => by
    simp only [mul, Nat.zero_mul, Nat.add_zero]
  mul_add := fun x y z => by
    simp only [mul, add]; congr 1
    · simp only [Nat.mul_add]; omega
    · simp only [Nat.mul_add]; omega
  le_refl := fun x => ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun h1 h2 => ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  zero_le := fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  add_le_add := fun h1 h2 => ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2 h2.2⟩
  mul_le_mul := fun h1 h2 =>
    ⟨Nat.add_le_add (Nat.mul_le_mul h1.1 h2.1) (Nat.mul_le_mul h1.2 h2.2),
     Nat.add_le_add (Nat.mul_le_mul h1.1 h2.2) (Nat.mul_le_mul h1.2 h2.1)⟩

/-- Canonical augmentation spectral point `φ₊(a, b) = a + b` on `ℕ[ℤ/2ℤ]`. -/
def augSpectralPoint : RatSpectralPoint Z2Semiring where
  eval := fun x => RatQ.ofNat (x.a + x.b)
  nonneg := fun x => by
    simp only [RatQ.le, RatQ.zero, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    omega
  map_zero := by decide
  map_one := by decide
  map_add := fun x y => by
    simp only [RatQ.eqv, RatQ.ofNat, RatQ.add, PreorderedCommSemiring.add, add,
      Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_add]
    omega
  map_mul := fun x y => by
    simp only [RatQ.eqv, RatQ.ofNat, RatQ.mul, PreorderedCommSemiring.mul, mul,
      Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_add, Int.natCast_mul,
      Int.add_mul, Int.mul_add, Int.mul_comm]
    omega
  monotone := fun h => by
    simp only [RatQ.le, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    have h1 := h.1
    have h2 := h.2
    omega

/-- Strict catalytic separation witness in `ℕ[ℤ/2ℤ]`:
`X = (0, 2) ≰ (3, 0) = Y`, yet `X * (1, 1) ≤ Y * (1, 1)`, certifying `φ(X) ≤ φ(Y)` for all `φ`. -/
theorem z2_strict_catalytic_separation :
    let X : Z2Semiring := ⟨0, 2⟩
    let Y : Z2Semiring := ⟨3, 0⟩
    let C : Z2Semiring := ⟨1, 1⟩
    ¬ PreorderedCommSemiring.le X Y ∧
    PreorderedCommSemiring.le (PreorderedCommSemiring.mul X C) (PreorderedCommSemiring.mul Y C) ∧
    RatQ.lt RatQ.zero (augSpectralPoint.eval C) ∧
    RatQ.le (augSpectralPoint.eval X) (augSpectralPoint.eval Y) := by
  have hcat : PreorderedCommSemiring.le
      (PreorderedCommSemiring.mul (⟨0, 2⟩ : Z2Semiring) ⟨1, 1⟩)
      (PreorderedCommSemiring.mul (⟨3, 0⟩ : Z2Semiring) ⟨1, 1⟩) :=
    ⟨by decide, by decide⟩
  refine ⟨?_, hcat, ?_, ?_⟩
  · intro h; exact absurd h.2 (by decide)
  · decide
  · exact catalytic_obstruction_sound (⟨0, 2⟩ : Z2Semiring) ⟨3, 0⟩ ⟨1, 1⟩ hcat
      augSpectralPoint (by decide)

/-- Non-vacuity witness for `strassen_catalyst_comparison_sound` in `ℕ[ℤ/2ℤ]` where `X ≰ Y`. -/
theorem z2_comparison_certificate_witness :
    let X : Z2Semiring := ⟨0, 1⟩
    let Y : Z2Semiring := ⟨2, 0⟩
    let c : Z2Semiring := ⟨1, 1⟩
    ¬ PreorderedCommSemiring.le X Y ∧
    (∀ m : Nat, PreorderedCommSemiring.le
      (PreorderedCommSemiring.mul (PreorderedCommSemiring.smul (1 * (1 + 1)) c)
        (PreorderedCommSemiring.pow X m))
      (PreorderedCommSemiring.mul (PreorderedCommSemiring.smul (1 * (1 + 1)) c)
        (PreorderedCommSemiring.pow Y m))) ∧
    (∀ φ : RatSpectralPoint Z2Semiring, RatQ.le (φ.eval X) (φ.eval Y)) := by
  have hmain := strassen_catalyst_comparison_sound
    (⟨0, 1⟩ : Z2Semiring) ⟨2, 0⟩ ⟨1, 1⟩ ⟨1, 1⟩ ⟨0, 0⟩ ⟨0, 0⟩ 1 1
    ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩
    rfl
  exact ⟨fun h => absurd h.2 (by decide), hmain.1, hmain.2⟩

/-- Powers of the generator `g = (0, 1)` of `ℕ[ℤ/2ℤ]` are `(1, 0)` or `(0, 1)`. -/
theorem z2_pow_gen_le_one : ∀ n : Nat,
    (PreorderedCommSemiring.pow (⟨0, 1⟩ : Z2Semiring) n).a ≤ 1 ∧
    (PreorderedCommSemiring.pow (⟨0, 1⟩ : Z2Semiring) n).b ≤ 1
  | 0 => ⟨by decide, by decide⟩
  | n + 1 => by
    have ih := z2_pow_gen_le_one n
    show (PreorderedCommSemiring.pow (⟨0, 1⟩ : Z2Semiring) n).a * 0 +
          (PreorderedCommSemiring.pow (⟨0, 1⟩ : Z2Semiring) n).b * 1 ≤ 1 ∧
        (PreorderedCommSemiring.pow (⟨0, 1⟩ : Z2Semiring) n).a * 1 +
          (PreorderedCommSemiring.pow (⟨0, 1⟩ : Z2Semiring) n).b * 0 ≤ 1
    rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    exact ⟨ih.2, ih.1⟩

/-- Powers of the unit `(1, 0)` of `ℕ[ℤ/2ℤ]` are `(1, 0)`. -/
theorem z2_pow_unit : ∀ n : Nat,
    PreorderedCommSemiring.pow (⟨1, 0⟩ : Z2Semiring) n = ⟨1, 0⟩
  | 0 => rfl
  | n + 1 => by
    show mul (PreorderedCommSemiring.pow (⟨1, 0⟩ : Z2Semiring) n) ⟨1, 0⟩ = ⟨1, 0⟩
    rw [z2_pow_unit n]
    rfl

/-- Non-vacuity witness for `asymptotic_amortization_sound` in `ℕ[ℤ/2ℤ]`:
`X = (0, 1) ≰ (1, 0) = Y`, yet `X^n ≤ Y^n · (1, 1)` for every `n ≥ 1`, so the theorem yields
`φ(X) ≤ φ(Y)` for every rational spectral point `φ`. -/
theorem z2_asymptotic_amortization_witness :
    let X : Z2Semiring := ⟨0, 1⟩
    let Y : Z2Semiring := ⟨1, 0⟩
    let Z : Z2Semiring := ⟨1, 1⟩
    ¬ PreorderedCommSemiring.le X Y ∧
    (∀ n : Nat, 1 ≤ n → PreorderedCommSemiring.le (PreorderedCommSemiring.pow X n)
      (PreorderedCommSemiring.mul (PreorderedCommSemiring.pow Y n) Z)) ∧
    (∀ φ : RatSpectralPoint Z2Semiring, RatQ.le (φ.eval X) (φ.eval Y)) := by
  have hall : ∀ n : Nat, 1 ≤ n →
      PreorderedCommSemiring.le (PreorderedCommSemiring.pow (⟨0, 1⟩ : Z2Semiring) n)
        (PreorderedCommSemiring.mul (PreorderedCommSemiring.pow (⟨1, 0⟩ : Z2Semiring) n) ⟨1, 1⟩) := by
    intro n _
    rw [z2_pow_unit n]
    exact z2_pow_gen_le_one n
  exact ⟨fun h => absurd h.2 (by decide), hall,
    fun φ => asymptotic_amortization_sound (⟨0, 1⟩ : Z2Semiring) ⟨1, 0⟩ ⟨1, 1⟩ hall φ⟩

end Z2Semiring

/-- Concrete Model 2: coordinatewise profile semiring `ℕ^4` with entries
`(r1, r2, r3, rankBound)`. It is a toy model, not a tensor semiring: the three "flattening"
coordinates of an element are inputs of the model and are not derived from any tensor. -/
structure TensorProfile where
  r1 : Nat
  r2 : Nat
  r3 : Nat
  rankBound : Nat
  deriving DecidableEq, Repr

namespace TensorProfile

def add (x y : TensorProfile) : TensorProfile :=
  ⟨x.r1 + y.r1, x.r2 + y.r2, x.r3 + y.r3, x.rankBound + y.rankBound⟩

def mul (x y : TensorProfile) : TensorProfile :=
  ⟨x.r1 * y.r1, x.r2 * y.r2, x.r3 * y.r3, x.rankBound * y.rankBound⟩

def le (x y : TensorProfile) : Prop :=
  x.r1 ≤ y.r1 ∧ x.r2 ≤ y.r2 ∧ x.r3 ≤ y.r3 ∧ x.rankBound ≤ y.rankBound

instance instPreorderedTensorProfile : PreorderedCommSemiring TensorProfile where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 1, 1, 1⟩
  add := add
  mul := mul
  le := le
  add_assoc := fun x y z => by simp only [add]; congr 1 <;> omega
  add_comm := fun x y => by simp only [add]; congr 1 <;> omega
  zero_add := fun x => by simp only [add, Nat.zero_add]
  mul_assoc := fun x y z => by
    simp only [mul]; congr 1 <;> exact Nat.mul_assoc _ _ _
  mul_comm := fun x y => by
    simp only [mul]; congr 1 <;> exact Nat.mul_comm _ _
  one_mul := fun x => by simp only [mul, Nat.one_mul]
  zero_mul := fun x => by simp only [mul, Nat.zero_mul]
  mul_add := fun x y z => by
    simp only [mul, add]; congr 1 <;> exact Nat.mul_add _ _ _
  le_refl := fun _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun h1 h2 =>
    ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1,
     Nat.le_trans h1.2.2.1 h2.2.2.1, Nat.le_trans h1.2.2.2 h2.2.2.2⟩
  zero_le := fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  add_le_add := fun h1 h2 =>
    ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2.1 h2.2.1,
     Nat.add_le_add h1.2.2.1 h2.2.2.1, Nat.add_le_add h1.2.2.2 h2.2.2.2⟩
  mul_le_mul := fun h1 h2 =>
    ⟨Nat.mul_le_mul h1.1 h2.1, Nat.mul_le_mul h1.2.1 h2.2.1,
     Nat.mul_le_mul h1.2.2.1 h2.2.2.1, Nat.mul_le_mul h1.2.2.2 h2.2.2.2⟩

theorem smul_one_eq : ∀ n : Nat,
    PreorderedCommSemiring.smul n (PreorderedCommSemiring.one : TensorProfile) = ⟨n, n, n, n⟩
  | 0 => rfl
  | n + 1 => by
    show add (PreorderedCommSemiring.smul n (PreorderedCommSemiring.one : TensorProfile))
      ⟨1, 1, 1, 1⟩ = ⟨n + 1, n + 1, n + 1, n + 1⟩
    rw [smul_one_eq n]
    rfl

/-- Profile attached to a rank-`r` certificate: rank coordinate `r` (the certificate's length)
and flattening coordinates `min 4 r`. The value `4` is the known flattening rank of `⟨2,2,2⟩`,
recorded here as a modelling input; it is not derived in Lean. -/
def profileOfCert {r : Nat} (_cert : MatMul22RankCert r) : TensorProfile :=
  ⟨Nat.min 4 r, Nat.min 4 r, Nat.min 4 r, r⟩

/-- In the profile model, every rank-`r` certificate gives `profileOfCert ≤ r · 1`. -/
theorem profileOfCert_le_smul {r : Nat} (cert : MatMul22RankCert r) :
    PreorderedCommSemiring.le (profileOfCert cert)
      (PreorderedCommSemiring.smul r PreorderedCommSemiring.one) := by
  rw [smul_one_eq r]
  exact ⟨Nat.min_le_right 4 r, Nat.min_le_right 4 r, Nat.min_le_right 4 r, Nat.le_refl r⟩

/-- The profile of Strassen's certificate: `(4, 4, 4, 7)`. -/
def mm222Profile : TensorProfile := profileOfCert strassenCert

def flattening1Point : RatSpectralPoint TensorProfile where
  eval := fun x => RatQ.ofNat x.r1
  nonneg := fun x => by
    simp only [RatQ.le, RatQ.zero, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    omega
  map_zero := by decide
  map_one := by decide
  map_add := fun x y => by
    simp only [RatQ.eqv, RatQ.ofNat, RatQ.add, PreorderedCommSemiring.add, add,
      Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_add]
  map_mul := fun x y => by
    simp only [RatQ.eqv, RatQ.ofNat, RatQ.mul, PreorderedCommSemiring.mul, mul,
      Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_mul]
  monotone := fun h => by
    simp only [RatQ.le, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    have := h.1; omega

def rankBoundPoint : RatSpectralPoint TensorProfile where
  eval := fun x => RatQ.ofNat x.rankBound
  nonneg := fun x => by
    simp only [RatQ.le, RatQ.zero, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    omega
  map_zero := by decide
  map_one := by decide
  map_add := fun x y => by
    simp only [RatQ.eqv, RatQ.ofNat, RatQ.add, PreorderedCommSemiring.add, add,
      Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_add]
  map_mul := fun x y => by
    simp only [RatQ.eqv, RatQ.ofNat, RatQ.mul, PreorderedCommSemiring.mul, mul,
      Int.natCast_one, Int.mul_one, Nat.mul_one, Int.natCast_mul]
  monotone := fun h => by
    simp only [RatQ.le, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    have := h.2.2.2; omega

/-- Profile-model consistency check for `⟨2,2,2⟩`: `mm222Profile` is `(4, 4, 4, 7)`; the
flattening point evaluates to `4` (a modelling input) and both points are bounded by `7`
through `strassen_mm222_spectral_bound`, whose rank hypothesis is discharged in this model by
`profileOfCert_le_smul` applied to the given certificate. This is NOT a lower-bound theorem
for the tensor `⟨2,2,2⟩`. -/
theorem mm222_profile_sandwich :
    mm222Profile = ⟨4, 4, 4, 7⟩ ∧
    RatQ.eqv (flattening1Point.eval mm222Profile) (RatQ.ofNat 4) ∧
    RatQ.le (flattening1Point.eval mm222Profile) (RatQ.ofNat 7) ∧
    RatQ.eqv (rankBoundPoint.eval mm222Profile) (RatQ.ofNat 7) ∧
    RatQ.le (rankBoundPoint.eval mm222Profile) (RatQ.ofNat 7) := by
  have hrank : MatMul22RankCert 7 →
      PreorderedCommSemiring.le mm222Profile
        (PreorderedCommSemiring.smul 7 PreorderedCommSemiring.one) :=
    fun cert => profileOfCert_le_smul cert
  exact ⟨rfl, by decide,
    (strassen_mm222_spectral_bound mm222Profile hrank flattening1Point).1,
    by decide,
    (strassen_mm222_spectral_bound mm222Profile hrank rankBoundPoint).1⟩

end TensorProfile

end StrassenSpectrumDSI
