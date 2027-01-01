import Std

/-!
# Effective Multiplicative Unlikely Intersections, S-Unit Descent, Skolem Vanishing, and Coercivity-Defect Equivalence

Standalone Lean 4.37.1 formalisation (`import Std` only; zero Mathlib, zero `sorry`,
zero custom `axiom`, zero `admit`, zero `native_decide`). Every theorem reduces strictly
to the standard Lean kernel foundations (`propext`, `Classical.choice`, `Quot.sound`) or
zero axioms where purely constructive.

## Mathematical Architecture

1. **Pillar I (Multiplicative Relation Lattices, Hermite Normal Form, and Anomalous Dichotomy):**
   Formalises integer exponent vectors in `Z^n`, `L^1` and `L^inf` norms, Holder duality,
   multiplicative relation lattices, Hermite normal form (HNF) pivot witnesses with
   kernel-proved linear independence, unimodular saturation matrices, unlikely-intersection
   codimension excess `(codim V + codim T) - n = codim T - dim V`, the general torsion-coset
   infinite intersection obstruction, and concrete counterexamples contrasting the anomalous
   locus `x * y = 1` (`z` free) and its non-torsion curve `x * y = 1, z = 2 * x` in `G_m^3`
   against the open-anomalous line `x + y = 1` in `G_m^2`.

2. **Pillar II (Finite-Place Valuation Heights, Minkowski-Pigeonhole Short Relations, and
   Unbounded `{2, 3}`-Unit Descent):**
   Formalises signed finite-place `S`-unit coordinates, prime-valuation plus sign-parity
   orthogonality, weighted Weil height isolation and Lehmer-type relation-norm lower bounds,
   constructive Minkowski-Siegel pigeonhole short-relation existence whenever
   `(2 * B + 1)^n > (2 * n * B * H + 1)^r`, unconditional Levi ben Gerson modular descent
   certifying all 7 positive and all 21 signed `{2, 3}`-unit solutions to `x + y = 1` across
   all of `Z^4`, and complete `{2, 3}`-unit classification of 2-relation unlikely
   intersections on `C_6 = {(x, 6 - x, x + 2)}` in `G_m^3`.

3. **Pillar III (Reduction of Skolem Vanishing to 1D Unlikely Intersections):**
   Proves the exact algebraic equivalence between zeros of exponential polynomials
   `sum_j c_j * alpha_j^k = 0` and hyperplane intersections of 1D multiplicative orbits in
   `G_m^m`, bijective normalisation of 3-term recurrences onto the `S`-unit line `x + y = 1`
   in `G_m^2`, equivalence between Skolem non-degeneracy and absence of diagonal torsion-coset
   fibres, infinite zeros in the degenerate `alpha_1 / alpha_2 = -1` case, uniqueness and
   `p`-adic valuation ceilings for non-degenerate 2-term recurrences, and complete zero
   certification (`k = 1` or `k = 2`) for the non-degenerate order-3 companion recurrence
   `u_{k+3} = 6 * u_{k+2} - 11 * u_{k+1} + 6 * u_k` (`u_0 = -1, u_1 = 0, u_2 = 0`).

4. **Pillar IV (Bidirectional Equivalence to `P1 + P2 + P4` Coercivity-Defect Trapping and
   Three-Way Boundary Sharpness):**
   Establishes mutually inverse morphisms between effective Zilber-Pink height-codimension
   gates and `P1 + P2 + P4` linear and quadratic coercivity systems (`4 * kappa_2 * B_lin <= M^2`
   and factor-1/2 contraction under `8 * kappa_2 * B_lin <= M^2`), Northcott finite-box
   closure on `S`-unit coordinates, and three sharp counterexamples proving that dropping any
   single hypothesis among `{open-anomalous restriction, height positivity, root-ratio
   non-degeneracy}` destroys finiteness.

## Scope Boundary

All theorems establish exact finite-lattice, valuation, `S`-unit descent, pigeonhole, and
conditional height-trapping implications inside Lean 4.37.1's kernel. They do not claim an
unconditional proof of the general Zilber-Pink conjecture on arbitrary mixed Shimura varieties
or an unconditional decision algorithm for the general Skolem problem of arbitrary order.
-/

namespace ZilberPinkUnlikelyIntersectionBridge

open Lean.Grind

/-! ## Section 0: Foundational Rational and Integer Helpers -/

theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

theorem ite_false_eq {α : Type} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b := by
  split
  · next hp => exact False.elim (h hp)
  · rfl

theorem rat_sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have hn : 0 < -x := by grind
    have hp := Rat.mul_pos hn hn
    grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : x = 0
  · rw [h]; grind
  · exact Rat.le_of_lt (rat_sq_pos h)

theorem rat_inv_pos {x : Rat} (hx : 0 < x) : 0 < 1 / x := by
  by_cases h : 0 < 1 / x
  · exact h
  · have hle : 1 / x ≤ 0 := by grind
    have hmul : (1 / x) * x ≤ 0 * x := Rat.mul_le_mul_of_nonneg_right hle (by grind)
    have h1 : (1 / x) * x = 1 := by grind
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h1 : a / b = a * (1 / b) := by grind
  rw [h1]
  exact Rat.mul_pos ha (rat_inv_pos hb)

theorem rat_le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    have h1 : (b / c) * c = b := by grind
    grind
  · intro h
    by_cases hle : a ≤ b / c
    · exact hle
    · have hgt : b / c < a := by grind
      have hm := Rat.mul_lt_mul_of_pos_right hgt hc
      have h1 : (b / c) * c = b := by grind
      grind

theorem rat_div_le_iff_le_mul {a b c : Rat} (hb : 0 < b) :
    a / b ≤ c ↔ a ≤ b * c := by
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hb)
    have h1 : b * (a / b) = a := by grind
    grind
  · intro h
    by_cases hc : a / b ≤ c
    · exact hc
    · have hgt : c < a / b := by grind
      have hm := Rat.mul_lt_mul_of_pos_left hgt hb
      have h1 : b * (a / b) = a := by grind
      grind

theorem rat_nonneg_of_pos_mul_nonneg {c x : Rat} (hc : 0 < c) (h : 0 ≤ c * x) :
    0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hlt : x < 0 := by grind
    have hm : c * x < c * 0 := Rat.mul_lt_mul_of_pos_left hlt hc
    grind

def ratPow (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * ratPow r n

theorem ratPow_ne_zero {r : Rat} (hr : r ≠ 0) : ∀ n : Nat, ratPow r n ≠ 0
  | 0 => by change (1 : Rat) ≠ 0; grind
  | n + 1 => by
    change r * ratPow r n ≠ 0
    have ih := ratPow_ne_zero hr n
    grind

theorem ratPow_pos {r : Rat} (hr : 0 < r) : ∀ n : Nat, 0 < ratPow r n
  | 0 => by change (0 : Rat) < 1; grind
  | n + 1 => by
    change 0 < r * ratPow r n
    exact Rat.mul_pos hr (ratPow_pos hr n)

theorem ratPow_gt_one {q : Rat} (hq : 1 < q) : ∀ m : Nat, 0 < m → (1 : Rat) < ratPow q m
  | 0, hm => by omega
  | 1, _ => by change (1 : Rat) < q * 1; grind
  | m + 2, _ => by
    have ih := ratPow_gt_one hq (m + 1) (by omega)
    have hpos : 0 < ratPow q (m + 1) := ratPow_pos (by grind) (m + 1)
    have hmul : 1 * ratPow q (m + 1) < q * ratPow q (m + 1) :=
      Rat.mul_lt_mul_of_pos_right hq hpos
    change (1 : Rat) < q * ratPow q (m + 1)
    grind

theorem ratPow_lt_one {q : Rat} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ m : Nat, 0 < m → ratPow q m < 1
  | 0, hm => by omega
  | 1, _ => by change q * 1 < 1; grind
  | m + 2, _ => by
    have ih := ratPow_lt_one hq0 hq1 (m + 1) (by omega)
    have hpos : 0 < ratPow q (m + 1) := ratPow_pos hq0 (m + 1)
    have hmul : q * ratPow q (m + 1) < 1 * ratPow q (m + 1) :=
      Rat.mul_lt_mul_of_pos_right hq1 hpos
    change q * ratPow q (m + 1) < 1
    grind

theorem ratPow_add (r : Rat) : ∀ m n : Nat, ratPow r (m + n) = ratPow r m * ratPow r n
  | 0, n => by simp only [Nat.zero_add, ratPow]; grind
  | m + 1, n => by
    simp only [Nat.succ_add, ratPow]
    rw [ratPow_add r m n]
    grind

theorem ratPow_mul_base (a b : Rat) : ∀ n : Nat, ratPow (a * b) n = ratPow a n * ratPow b n
  | 0 => by simp [ratPow]
  | n + 1 => by
    simp only [ratPow]
    rw [ratPow_mul_base a b n]
    grind

theorem ratPow_one : ∀ n : Nat, ratPow 1 n = 1
  | 0 => rfl
  | n + 1 => by simp [ratPow, ratPow_one n]

theorem ratPow_mul_exp (r : Rat) (m : Nat) : ∀ n : Nat, ratPow r (m * n) = ratPow (ratPow r m) n
  | 0 => by simp [ratPow]
  | n + 1 => by
    rw [Nat.mul_succ, ratPow_add]
    simp only [ratPow]
    rw [ratPow_mul_exp r m n]
    grind

/-- Exact integer power of a rational number, mapping `0` exponents to `1` and negative
    exponents to reciprocals. -/
def zpowRat (r : Rat) (e : Int) : Rat :=
  if 0 ≤ e then
    ratPow r e.toNat
  else
    1 / ratPow r (-e).toNat

theorem zpowRat_ofNat (r : Rat) (n : Nat) : zpowRat r (n : Int) = ratPow r n := by
  unfold zpowRat
  have h : (0 : Int) ≤ (n : Int) := by omega
  simp [h]

theorem zpowRat_zero (r : Rat) : zpowRat r 0 = 1 := rfl

theorem zpowRat_one_exp (r : Rat) : zpowRat r 1 = r := by
  change ratPow r 1 = r
  simp only [ratPow]; grind

theorem zpowRat_neg_one_exp (r : Rat) : zpowRat r (-1) = 1 / r := by
  unfold zpowRat
  rw [ite_false_eq (by omega)]
  change 1 / (r * 1) = 1 / r
  grind

theorem zpowRat_ne_zero {r : Rat} (hr : r ≠ 0) (e : Int) : zpowRat r e ≠ 0 := by
  unfold zpowRat
  split
  · exact ratPow_ne_zero hr e.toNat
  · have hp := ratPow_ne_zero hr (-e).toNat
    grind

theorem zpowRat_one (e : Int) : zpowRat 1 e = 1 := by
  unfold zpowRat
  split
  · exact ratPow_one e.toNat
  · rw [ratPow_one]; grind

theorem ratPow_sub_cancel {r : Rat} (hr : r ≠ 0) :
    ∀ a b : Nat, (if b ≤ a then ratPow r (a - b) else 1 / ratPow r (b - a)) =
      ratPow r a * (1 / ratPow r b)
  | a, 0 => by
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, ratPow]
    grind
  | 0, b + 1 => by
    rw [ite_false_eq (by omega)]
    simp only [Nat.sub_zero, ratPow]
    grind
  | a + 1, b + 1 => by
    have hsub1 : (a + 1) - (b + 1) = a - b := by omega
    have hsub2 : (b + 1) - (a + 1) = b - a := by omega
    have ih := ratPow_sub_cancel hr a b
    have hpb := ratPow_ne_zero hr b
    by_cases h : b ≤ a
    · rw [ite_true_eq (by omega : b + 1 ≤ a + 1), hsub1]
      rw [ite_true_eq h] at ih
      rw [ih]; simp only [ratPow]; grind
    · rw [ite_false_eq (by omega : ¬ (b + 1 ≤ a + 1)), hsub2]
      rw [ite_false_eq h] at ih
      rw [ih]; simp only [ratPow]; grind

theorem zpowRat_neg {r : Rat} (hr : r ≠ 0) (e : Int) :
    zpowRat r (-e) = 1 / zpowRat r e := by
  by_cases hz : e = 0
  · subst hz
    have hneg0 : -(0 : Int) = 0 := by omega
    rw [hneg0, zpowRat_zero]
    grind
  · by_cases hp : 0 ≤ e
    · have hlt : ¬ (0 ≤ -e) := by omega
      unfold zpowRat
      rw [ite_false_eq hlt, ite_true_eq hp]
      have hnat : (- -e).toNat = e.toNat := by omega
      rw [hnat]
    · have hpos : 0 ≤ -e := by omega
      unfold zpowRat
      rw [ite_true_eq hpos, ite_false_eq hp]
      have hne := ratPow_ne_zero hr (-e).toNat
      grind

theorem zpowRat_add {r : Rat} (hr : r ≠ 0) (e₁ e₂ : Int) :
    zpowRat r (e₁ + e₂) = zpowRat r e₁ * zpowRat r e₂ := by
  by_cases h1 : 0 ≤ e₁
  · by_cases h2 : 0 ≤ e₂
    · have h12 : 0 ≤ e₁ + e₂ := by omega
      have hnat : (e₁ + e₂).toNat = e₁.toNat + e₂.toNat := by omega
      unfold zpowRat
      simp [h1, h2, h12, hnat, ratPow_add]
    · let a := e₁.toNat
      let b := (-e₂).toNat
      have he1 : e₁ = (a : Int) := by omega
      have he2 : e₂ = -(b : Int) := by omega
      have hpb := ratPow_ne_zero hr b
      by_cases hle : b ≤ a
      · have h12 : 0 ≤ e₁ + e₂ := by omega
        have hnat : (e₁ + e₂).toNat = a - b := by omega
        have hkey := ratPow_sub_cancel hr a b
        simp [hle] at hkey
        unfold zpowRat
        simp [h1, h2, h12, hnat, a, b]
        exact hkey
      · have h12 : ¬ (0 ≤ e₁ + e₂) := by omega
        have hnat : (-(e₁ + e₂)).toNat = b - a := by omega
        have hkey := ratPow_sub_cancel hr a b
        simp [hle] at hkey
        unfold zpowRat
        simp [h1, h2, h12, hnat, a, b]
        exact hkey
  · by_cases h2 : 0 ≤ e₂
    · let a := e₂.toNat
      let b := (-e₁).toNat
      by_cases hle : b ≤ a
      · have h12 : 0 ≤ e₁ + e₂ := by omega
        have hnat : (e₁ + e₂).toNat = a - b := by omega
        have hkey := ratPow_sub_cancel hr a b
        simp [hle] at hkey
        unfold zpowRat
        simp [h1, h2, h12, hnat, a, b]
        rw [hkey]; grind
      · have h12 : ¬ (0 ≤ e₁ + e₂) := by omega
        have hnat : (-(e₁ + e₂)).toNat = b - a := by omega
        have hkey := ratPow_sub_cancel hr a b
        simp [hle] at hkey
        unfold zpowRat
        simp [h1, h2, h12, hnat, a, b]
        rw [hkey]; grind
    · have h12 : ¬ (0 ≤ e₁ + e₂) := by omega
      have hnat : (-(e₁ + e₂)).toNat = (-e₁).toNat + (-e₂).toNat := by omega
      have hp1 := ratPow_ne_zero hr (-e₁).toNat
      have hp2 := ratPow_ne_zero hr (-e₂).toNat
      unfold zpowRat
      simp [h1, h2, h12, hnat, ratPow_add]
      grind

theorem zpowRat_mul_base {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) (e : Int) :
    zpowRat (a * b) e = zpowRat a e * zpowRat b e := by
  unfold zpowRat
  split
  · exact ratPow_mul_base a b e.toNat
  · rw [ratPow_mul_base a b (-e).toNat]
    have hpa := ratPow_ne_zero ha (-e).toNat
    have hpb := ratPow_ne_zero hb (-e).toNat
    grind

theorem zpowRat_mul_exp {r : Rat} (hr : r ≠ 0) (e : Int) :
    ∀ k : Nat, zpowRat r (e * (k : Int)) = ratPow (zpowRat r e) k
  | 0 => by simp [zpowRat_zero, ratPow]
  | k + 1 => by
    have hexp : e * ((k + 1 : Nat) : Int) = e + e * (k : Int) := by
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [this]; grind
    rw [hexp, zpowRat_add hr, zpowRat_mul_exp hr e k]
    simp [ratPow]

theorem zpowRat_mul_int {r : Rat} (hr : r ≠ 0) (e c : Int) :
    zpowRat r (e * c) = zpowRat (zpowRat r e) c := by
  by_cases hc : 0 ≤ c
  · have heq : c = (c.toNat : Int) := by omega
    conv => lhs; rw [heq]
    rw [zpowRat_mul_exp hr e c.toNat]
    unfold zpowRat
    rw [ite_true_eq hc]
  · have hceq : c = -((-c).toNat : Int) := by omega
    have hmul : e * c = -(e * ((-c).toNat : Int)) := by rw [hceq]; grind
    rw [hmul, zpowRat_neg hr, zpowRat_mul_exp hr e (-c).toNat]
    unfold zpowRat
    rw [ite_false_eq hc]

/-! ## Section 1: Pillar I.A - Multiplicative Relation Lattices, HNF Witnesses, and Unimodular Saturation -/

abbrev ExpVec (n : Nat) := Fin n → Int

instance instDecidableEqExpVec : {n : Nat} → DecidableEq (ExpVec n)
  | 0, _, _ => isTrue (funext fun i => Fin.elim0 i)
  | n + 1, u, v =>
    match decEq (u 0) (v 0), @instDecidableEqExpVec n (fun i => u i.succ) (fun i => v i.succ) with
    | isTrue h0, isTrue ht => isTrue (funext fun j => by
        rcases j with ⟨jv, hj⟩
        cases jv with
        | zero => exact h0
        | succ j' => exact congrFun ht ⟨j', Nat.lt_of_succ_lt_succ hj⟩)
    | isFalse h0, _ => isFalse (fun heq => h0 (congrFun heq 0))
    | _, isFalse ht => isFalse (fun heq => ht (funext fun i => congrFun heq i.succ))

def zeroVec (n : Nat) : ExpVec n := fun _ => 0
def addVec {n : Nat} (u v : ExpVec n) : ExpVec n := fun i => u i + v i
def negVec {n : Nat} (u : ExpVec n) : ExpVec n := fun i => -(u i)
def subVec {n : Nat} (u v : ExpVec n) : ExpVec n := fun i => u i - v i
def smulVec {n : Nat} (c : Int) (u : ExpVec n) : ExpVec n := fun i => c * u i

def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumInt (fun i => f i.succ)

def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumNat (fun i => f i.succ)

def finMaxNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMaxNat (fun i => f i.succ))

def finProdNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => f 0 * finProdNat (fun i => f i.succ)

def finSumRat : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumRat (fun i => f i.succ)

theorem finSumInt_zero (n : Nat) : finSumInt (fun (_ : Fin n) => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSumInt, ih]

theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumInt, ih]
    omega

theorem finSumInt_sub {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumInt, ih]
    omega

theorem finSumInt_neg {n : Nat} (f : Fin n → Int) :
    finSumInt (fun i => -(f i)) = -finSumInt f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumInt, ih]
    omega

theorem finSumInt_smul {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih =>
    simp only [finSumInt, ih]
    grind

theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  have hfun : f = g := funext h
  rw [hfun]

theorem finSumInt_single {n : Nat} (f : Fin n → Int) (j : Fin n)
    (hzero : ∀ i : Fin n, i ≠ j → f i = 0) :
    finSumInt f = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rcases j with ⟨jval, hjlt⟩
    cases jval with
    | zero =>
      simp only [finSumInt]
      have htail : finSumInt (fun i : Fin k => f i.succ) = 0 := by
        rw [← finSumInt_zero k]
        apply finSumInt_congr
        intro i
        apply hzero
        intro heq
        have hv : i.succ.val = 0 := congrArg Fin.val heq
        simp at hv
      rw [htail]
      have hj0 : (⟨0, hjlt⟩ : Fin (k + 1)) = 0 := rfl
      rw [hj0]
      omega
    | succ j' =>
      simp only [finSumInt]
      have h0 : f 0 = 0 := by
        apply hzero
        intro heq
        have hv : (0 : Nat) = j' + 1 := congrArg Fin.val heq
        omega
      have htail := ih (fun i => f i.succ) ⟨j', Nat.lt_of_succ_lt_succ hjlt⟩ (by
        intro i hne
        apply hzero
        intro heq
        apply hne
        apply Fin.ext
        have hv := congrArg Fin.val heq
        simp at hv
        omega)
      rw [h0, htail]
      have hjs : (⟨j' + 1, hjlt⟩ : Fin (k + 1)) =
          (⟨j', Nat.lt_of_succ_lt_succ hjlt⟩ : Fin k).succ := rfl
      rw [hjs]
      omega

theorem finMaxNat_ge {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ finMaxNat f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rcases i with ⟨ival, hilt⟩
    cases ival with
    | zero =>
      change f 0 ≤ max (f 0) (finMaxNat (fun j => f j.succ))
      exact Nat.le_max_left _ _
    | succ i' =>
      change f ⟨i' + 1, hilt⟩ ≤ max (f 0) (finMaxNat (fun j => f j.succ))
      exact Nat.le_trans (ih (fun j => f j.succ) ⟨i', Nat.lt_of_succ_lt_succ hilt⟩)
        (Nat.le_max_right _ _)

theorem finMaxNat_le_iff {n : Nat} (f : Fin n → Nat) (B : Nat) :
    finMaxNat f ≤ B ↔ ∀ i : Fin n, f i ≤ B := by
  constructor
  · intro h i
    exact Nat.le_trans (finMaxNat_ge f i) h
  · intro h
    induction n with
    | zero => simp [finMaxNat]
    | succ k ih =>
      simp only [finMaxNat, Nat.max_le]
      exact ⟨h 0, ih (fun j => f j.succ) (fun j => h j.succ)⟩

theorem finSumInt_natAbs_le {n : Nat} (f : Fin n → Int) :
    (finSumInt f).natAbs ≤ finSumNat (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp [finSumInt, finSumNat]
  | succ k ih =>
    simp only [finSumInt, finSumNat]
    have htri : (f 0 + finSumInt (fun i => f i.succ)).natAbs ≤
        (f 0).natAbs + (finSumInt (fun i => f i.succ)).natAbs := by omega
    have hrec := ih (fun i => f i.succ)
    omega

theorem finSumNat_le_of_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih =>
    simp only [finSumNat]
    have h0 := h 0
    have ht := ih (fun i => h i.succ)
    omega

theorem finSumNat_const (n c : Nat) : finSumNat (fun (_ : Fin n) => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih =>
    simp only [finSumNat, ih]
    rw [Nat.succ_mul]
    omega

theorem finSumNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSumNat (fun i => f i * c) = finSumNat f * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih =>
    simp only [finSumNat, ih, Nat.add_mul]

def dotVec {n : Nat} (a v : ExpVec n) : Int :=
  finSumInt (fun i => a i * v i)

def l1Norm {n : Nat} (v : ExpVec n) : Nat :=
  finSumNat (fun i => (v i).natAbs)

def linfNorm {n : Nat} (v : ExpVec n) : Nat :=
  finMaxNat (fun i => (v i).natAbs)

theorem dotVec_comm {n : Nat} (a v : ExpVec n) : dotVec a v = dotVec v a := by
  unfold dotVec
  apply finSumInt_congr
  intro i; grind

theorem dotVec_zero_left {n : Nat} (v : ExpVec n) : dotVec (zeroVec n) v = 0 := by
  unfold dotVec zeroVec
  have : (fun i : Fin n => (0 : Int) * v i) = (fun _ => 0) := by funext i; simp
  rw [this, finSumInt_zero]

theorem dotVec_add_left {n : Nat} (a b v : ExpVec n) :
    dotVec (addVec a b) v = dotVec a v + dotVec b v := by
  unfold dotVec addVec
  have : (fun i : Fin n => (a i + b i) * v i) = (fun i => a i * v i + b i * v i) := by
    funext i; grind
  rw [this, finSumInt_add]

theorem dotVec_sub_left {n : Nat} (a b v : ExpVec n) :
    dotVec (subVec a b) v = dotVec a v - dotVec b v := by
  unfold dotVec subVec
  have : (fun i : Fin n => (a i - b i) * v i) = (fun i => a i * v i - b i * v i) := by
    funext i; grind
  rw [this, finSumInt_sub]

theorem dotVec_neg_left {n : Nat} (a v : ExpVec n) :
    dotVec (negVec a) v = -dotVec a v := by
  unfold dotVec negVec
  have : (fun i : Fin n => -(a i) * v i) = (fun i => -(a i * v i)) := by
    funext i; grind
  rw [this, finSumInt_neg]

theorem dotVec_smul_left {n : Nat} (c : Int) (a v : ExpVec n) :
    dotVec (smulVec c a) v = c * dotVec a v := by
  unfold dotVec smulVec
  have : (fun i : Fin n => (c * a i) * v i) = (fun i => c * (a i * v i)) := by
    funext i; grind
  rw [this, finSumInt_smul]

/-- Exact Holder `(L^1, L^inf)` duality bound on exponent inner products. -/
theorem dotVec_abs_le_l1_mul_linf {n : Nat} (a v : ExpVec n) :
    (dotVec a v).natAbs ≤ l1Norm a * linfNorm v := by
  unfold dotVec l1Norm linfNorm
  have h1 := finSumInt_natAbs_le (fun i => a i * v i)
  have h2 : finSumNat (fun i => (a i * v i).natAbs) ≤
      finSumNat (fun i => (a i).natAbs * finMaxNat (fun j => (v j).natAbs)) := by
    apply finSumNat_le_of_le
    intro i
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (finMaxNat_ge (fun j => (v j).natAbs) i)
  rw [finSumNat_mul_right] at h2
  exact Nat.le_trans h1 h2

theorem dotVec_abs_le_linf_mul_l1 {n : Nat} (a v : ExpVec n) :
    (dotVec a v).natAbs ≤ linfNorm a * l1Norm v := by
  rw [dotVec_comm, Nat.mul_comm]
  exact dotVec_abs_le_l1_mul_linf v a

theorem linfNorm_sub_le {n : Nat} (u v : ExpVec n) {B : Nat}
    (hu : linfNorm u ≤ B) (hv : linfNorm v ≤ B) :
    linfNorm (subVec u v) ≤ 2 * B := by
  unfold linfNorm at *
  rw [finMaxNat_le_iff] at *
  intro i
  have hui := hu i
  have hvi := hv i
  unfold subVec
  omega

theorem ne_zeroVec_of_ne {n : Nat} {u v : ExpVec n} (h : u ≠ v) :
    subVec u v ≠ zeroVec n := by
  intro hsub
  apply h
  funext i
  have hi : subVec u v i = zeroVec n i := congrFun hsub i
  unfold subVec zeroVec at hi
  omega

/-- Multiplicative relation lattice `Lambda <= Z^n` (closed under `0`, `+`, `-`). -/
structure RelationLattice (n : Nat) where
  mem : ExpVec n → Prop
  zero_mem : mem (zeroVec n)
  add_mem : ∀ {u v}, mem u → mem v → mem (addVec u v)
  neg_mem : ∀ {u}, mem u → mem (negVec u)

namespace RelationLattice

theorem sub_mem {n : Nat} (L : RelationLattice n) {u v : ExpVec n}
    (hu : L.mem u) (hv : L.mem v) : L.mem (subVec u v) := by
  have heq : subVec u v = addVec u (negVec v) := by
    funext i; unfold subVec addVec negVec; omega
  rw [heq]
  exact L.add_mem hu (L.neg_mem hv)

theorem nsmul_mem {n : Nat} (L : RelationLattice n) {u : ExpVec n} (hu : L.mem u) :
    ∀ k : Nat, L.mem (smulVec (k : Int) u)
  | 0 => by
    change L.mem (smulVec 0 u)
    have : smulVec (0 : Int) u = zeroVec n := by funext i; simp [smulVec, zeroVec]
    rw [this]; exact L.zero_mem
  | k + 1 => by
    have : smulVec ((k + 1 : Nat) : Int) u = addVec u (smulVec (k : Int) u) := by
      funext i; unfold smulVec addVec
      have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk]; grind
    rw [this]
    exact L.add_mem hu (L.nsmul_mem hu k)

theorem zsmul_mem {n : Nat} (L : RelationLattice n) {u : ExpVec n} (hu : L.mem u) (c : Int) :
    L.mem (smulVec c u) := by
  by_cases hc : 0 ≤ c
  · have : c = (c.toNat : Int) := by omega
    rw [this]
    exact L.nsmul_mem hu c.toNat
  · have : smulVec c u = negVec (smulVec ((-c).toNat : Int) u) := by
      funext i; unfold smulVec negVec
      have hc' : c = -((-c).toNat : Int) := by omega
      rw [hc']; grind
    rw [this]
    exact L.neg_mem (L.nsmul_mem hu (-c).toNat)

end RelationLattice

/-- Integer linear combination `sum_{r=0}^{d-1} c_r * B_r` of `d` lattice vectors in `Z^n`. -/
def latticeComb {d n : Nat} (B : Fin d → ExpVec n) (c : Fin d → Int) : ExpVec n :=
  fun j => finSumInt (fun r => c r * B r j)

/-- Hermite normal form (HNF) row-echelon rank-`d` basis certificate in `Z^n`.
    Row `i` has pivot column `piv i` with `B_i(piv i) > 0`, vanishes in earlier pivot
    columns `piv j` (`j < i`), and reduces earlier rows modulo `B_i(piv i)`. -/
structure HNFBasisWitness (d n : Nat) where
  basis : Fin d → ExpVec n
  piv : Fin d → Fin n
  piv_inj : ∀ i j : Fin d, piv i = piv j → i = j
  piv_pos : ∀ i : Fin d, 0 < basis i (piv i)
  echelon_zero : ∀ i j : Fin d, j.val < i.val → basis i (piv j) = 0
  reduced_above : ∀ r i : Fin d, r.val < i.val →
    0 ≤ basis r (piv i) ∧ basis r (piv i) < basis i (piv i)

def HNFBasisWitness.pivotTorsionIndex {d n : Nat} (W : HNFBasisWitness d n) : Nat :=
  finProdNat (fun i => (W.basis i (W.piv i)).natAbs)

theorem hnf_pivotTorsionIndex_pos {d n : Nat} (W : HNFBasisWitness d n) :
    0 < W.pivotTorsionIndex := by
  unfold HNFBasisWitness.pivotTorsionIndex
  have haux : ∀ (m : Nat) (f : Fin m → Nat), (∀ i, 0 < f i) → 0 < finProdNat f := by
    intro m
    induction m with
    | zero => intros; simp [finProdNat]
    | succ k ih =>
      intro f hf
      simp only [finProdNat]
      exact Nat.mul_pos (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
  apply haux
  intro i
  have hp := W.piv_pos i
  omega

/-- **Kernel Proof of HNF Basis Linear Independence:**
    Every `HNFBasisWitness d n` consists of `d` `Z`-linearly independent exponent vectors. -/
theorem hnf_basis_linear_independent {d n : Nat} (W : HNFBasisWitness d n)
    (c : Fin d → Int) (hcomb : latticeComb W.basis c = zeroVec n) :
    ∀ i : Fin d, c i = 0 := by
  have hstep : ∀ k : Nat, ∀ i : Fin d, i.val < k → c i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hlt : i.val < k
      · exact ih i hlt
      · have heq_k : i.val = k := by omega
        have heval : latticeComb W.basis c (W.piv i) = 0 := by
          have := congrFun hcomb (W.piv i)
          simpa [zeroVec] using this
        unfold latticeComb at heval
        have hsingle : finSumInt (fun r => c r * W.basis r (W.piv i)) =
            c i * W.basis i (W.piv i) := by
          apply finSumInt_single
          intro r hrne
          have hvalne : r.val ≠ i.val := fun hv => hrne (Fin.ext hv)
          by_cases hrlt : r.val < i.val
          · have hcr : c r = 0 := ih r (by omega)
            rw [hcr]; simp
          · have hilt : i.val < r.val := by omega
            have hbz : W.basis r (W.piv i) = 0 := W.echelon_zero r i hilt
            rw [hbz]; simp
        rw [hsingle] at heval
        have hp := W.piv_pos i
        by_cases hci : c i = 0
        · exact hci
        · exfalso
          by_cases hcpos : 0 < c i
          · have := Int.mul_pos hcpos hp; omega
          · have hneg : 0 < -(c i) := by omega
            have := Int.mul_pos hneg hp
            grind
  intro i
  exact hstep d i i.isLt

/-- Integer matrix algebra for unimodular saturation certificates on `Z^n`. -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

def matId (n : Nat) : IntMat n :=
  fun i j => if i = j then 1 else 0

def matMul {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i k => finSumInt (fun j => A i j * B j k)

def matVecMul {n : Nat} (A : IntMat n) (v : ExpVec n) : ExpVec n :=
  fun i => finSumInt (fun j => A i j * v j)

theorem matVecMul_id {n : Nat} (v : ExpVec n) : matVecMul (matId n) v = v := by
  funext i
  unfold matVecMul matId
  rw [finSumInt_single _ i]
  · simp
  · intro j hne
    have : (i = j) = False := propext ⟨fun h => hne h.symm, False.elim⟩
    simp [this]

theorem finSumInt_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    finSumInt (fun i => finSumInt (fun j => f i j)) =
      finSumInt (fun j => finSumInt (fun i => f i j)) := by
  induction n with
  | zero =>
    rw [finSumInt]
    symm
    have : (fun _ : Fin m => (0 : Int)) = (fun j => finSumInt (fun i : Fin 0 => f i j)) := by
      funext j; rfl
    rw [← this, finSumInt_zero]
  | succ k ih =>
    simp only [finSumInt]
    rw [ih (fun i j => f i.succ j), ← finSumInt_add]

theorem matVecMul_assoc {n : Nat} (A B : IntMat n) (v : ExpVec n) :
    matVecMul A (matVecMul B v) = matVecMul (matMul A B) v := by
  funext i
  unfold matVecMul matMul
  have h1 : (fun j => A i j * finSumInt (fun k => B j k * v k)) =
      (fun j => finSumInt (fun k => A i j * (B j k * v k))) := by
    funext j; rw [← finSumInt_smul]
  have h2 : (fun k => finSumInt (fun j => A i j * B j k) * v k) =
      (fun k => finSumInt (fun j => (A i j * B j k) * v k)) := by
    funext k
    have : finSumInt (fun j => A i j * B j k) * v k =
        v k * finSumInt (fun j => A i j * B j k) := by grind
    rw [this, ← finSumInt_smul]
    apply finSumInt_congr
    intro j; grind
  rw [h1, h2, finSumInt_comm]
  apply finSumInt_congr
  intro k
  apply finSumInt_congr
  intro j; grind

/-- Two-sided `GL_n(Z)` unimodular basis witness certifying primitive lattice saturation. -/
structure UnimodularWitness (n : Nat) where
  U : IntMat n
  Uinv : IntMat n
  right_inv : matMul U Uinv = matId n
  left_inv : matMul Uinv U = matId n

theorem unimodular_injective {n : Nat} (W : UnimodularWitness n) {v₁ v₂ : ExpVec n}
    (h : matVecMul W.U v₁ = matVecMul W.U v₂) : v₁ = v₂ := by
  have h1 := congrArg (matVecMul W.Uinv) h
  rw [matVecMul_assoc, matVecMul_assoc, W.left_inv, matVecMul_id, matVecMul_id] at h1
  exact h1

/-- Infinite family of `3 x 3` unimodular saturation witnesses `U_k in GL_3(Z)` (`k in Z`)
    extending the rank-2 lattice `Lambda_k = span{(1, 1, 0), (k + 1, 0, -k)}` to `Z^3`. -/
def anomalousRank2Matrix (k : Int) : IntMat 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => k + 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => -k
  | ⟨2, _⟩, ⟨0, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 1

def anomalousRank2MatrixInv (k : Int) : IntMat 3
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => k
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => -k
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => k + 1

/-- For every integer `k`, `anomalousRank2Matrix k` lies in `GL_3(Z)`, certifying that
    `ker(Lambda_k)` is a connected, torsion-free codimension-2 subtorus of `G_m^3`. -/
def anomalousRank2Unimodular (k : Int) : UnimodularWitness 3 where
  U := anomalousRank2Matrix k
  Uinv := anomalousRank2MatrixInv k
  right_inv := by
    funext i j
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    match iv, hi, jv, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      dsimp [matMul, finSumInt, anomalousRank2Matrix, anomalousRank2MatrixInv, matId]
      try grind
  left_inv := by
    funext i j
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    match iv, hi, jv, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      dsimp [matMul, finSumInt, anomalousRank2Matrix, anomalousRank2MatrixInv, matId]
      try grind

/-! ## Section 2: Pillar I.B - Codimension Excess, Torsion-Coset Obstruction, and `V^oa` Necessity -/

/-- Unlikely-intersection codimension excess `(codim V + codim T) - n` on `G_m^n`. -/
def unlikelyExcess (dimV codimT n : Int) : Int :=
  ((n - dimV) + codimT) - n

/-- Atypical intersection predicate: component dimension strictly exceeds `dim V + dim T - n`. -/
def isAtypicalIntersection (dimInter dimV dimT n : Int) : Prop :=
  dimV + dimT - n < dimInter

theorem unlikelyExcess_eq (dimV codimT n : Int) :
    unlikelyExcess dimV codimT n = codimT - dimV := by
  unfold unlikelyExcess; omega

theorem atypical_iff_dim_plus_excess_pos (dimInter dimV codimT n : Int) :
    isAtypicalIntersection dimInter dimV (n - codimT) n ↔
      0 < dimInter + unlikelyExcess dimV codimT n := by
  unfold isAtypicalIntersection unlikelyExcess; omega

/-- Whenever `unlikelyExcess dimV codimT n > 0` (`codim T > dim V`), every non-empty
    intersection component (`dimInter >= 0`) is strictly atypical. -/
theorem nonempty_atypical_of_unlikely_excess {dimInter dimV codimT n : Int}
    (hinter : 0 ≤ dimInter) (hexcess : 0 < unlikelyExcess dimV codimT n) :
    isAtypicalIntersection dimInter dimV (n - codimT) n := by
  rw [atypical_iff_dim_plus_excess_pos]
  omega

/-- Monomial evaluation `prod_{i=0}^{n-1} P_i^{a_i}` of `a in Z^n` at `P in (Q^*)^n`. -/
def evalMonomial : {n : Nat} → (Fin n → Rat) → ExpVec n → Rat
  | 0, _, _ => 1
  | _ + 1, P, a => zpowRat (P 0) (a 0) * evalMonomial (fun i => P i.succ) (fun i => a i.succ)

theorem evalMonomial_zeroVec : {n : Nat} → (P : Fin n → Rat) → evalMonomial P (zeroVec n) = 1
  | 0, _ => rfl
  | n + 1, P => by
    change zpowRat (P 0) 0 * evalMonomial (fun i => P i.succ) (zeroVec n) = 1
    rw [zpowRat_zero, evalMonomial_zeroVec]
    grind

theorem evalMonomial_ne_zero : {n : Nat} → {P : Fin n → Rat} →
    (∀ i, P i ≠ 0) → (a : ExpVec n) → evalMonomial P a ≠ 0
  | 0, _, _, _ => by change (1 : Rat) ≠ 0; grind
  | _ + 1, _, hP, a => by
    simp only [evalMonomial]
    have h0 := zpowRat_ne_zero (hP 0) (a 0)
    have ht := evalMonomial_ne_zero (fun i => hP i.succ) (fun i => a i.succ)
    grind

theorem evalMonomial_addVec : {n : Nat} → {P : Fin n → Rat} →
    (∀ i, P i ≠ 0) → (a b : ExpVec n) →
    evalMonomial P (addVec a b) = evalMonomial P a * evalMonomial P b
  | 0, _, _, _, _ => by change (1 : Rat) = 1 * 1; grind
  | _ + 1, _, hP, a, b => by
    change zpowRat _ (a 0 + b 0) *
        evalMonomial _ (addVec (fun i => a i.succ) (fun i => b i.succ)) =
      (zpowRat _ (a 0) * evalMonomial _ (fun i => a i.succ)) *
      (zpowRat _ (b 0) * evalMonomial _ (fun i => b i.succ))
    rw [zpowRat_add (hP 0), evalMonomial_addVec (fun i => hP i.succ)]
    grind

theorem evalMonomial_negVec : {n : Nat} → {P : Fin n → Rat} →
    (∀ i, P i ≠ 0) → (a : ExpVec n) →
    evalMonomial P (negVec a) = 1 / evalMonomial P a
  | 0, _, _, _ => by change (1 : Rat) = 1 / 1; grind
  | _ + 1, _, hP, a => by
    change zpowRat _ (-(a 0)) *
        evalMonomial _ (negVec (fun i => a i.succ)) =
      1 / (zpowRat _ (a 0) * evalMonomial _ (fun i => a i.succ))
    rw [zpowRat_neg (hP 0), evalMonomial_negVec (fun i => hP i.succ)]
    have h0 := zpowRat_ne_zero (hP 0) (a 0)
    have ht := evalMonomial_ne_zero (fun i => hP i.succ) (fun i => a i.succ)
    grind

/-- Exact multiplicative relation lattice `Lambda_P = { a in Z^n : prod P_i^{a_i} = 1 }`
    of any point `P in G_m^n(Q)`. -/
def pointRelationLattice {n : Nat} (P : Fin n → Rat) (hP : ∀ i, P i ≠ 0) : RelationLattice n where
  mem a := evalMonomial P a = 1
  zero_mem := evalMonomial_zeroVec P
  add_mem := by
    intro u v hu hv
    rw [evalMonomial_addVec hP, hu, hv]; grind
  neg_mem := by
    intro u hu
    rw [evalMonomial_negVec hP, hu]; grind

def vec3 (a b c : Int) : ExpVec 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

def pt3 (x y z : Rat) : Fin 3 → Rat
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

theorem evalMonomial_vec3 (x y z : Rat) (a b c : Int) :
    evalMonomial (pt3 x y z) (vec3 a b c) = zpowRat x a * zpowRat y b * zpowRat z c := by
  change zpowRat x a * (zpowRat y b * (zpowRat z c * 1)) = _
  grind

/-- **Torsion-Coset Obstruction in `G_m^3`:**
    Consider any 1D torsion coset `C_zeta(t) = (zeta_0 * t, zeta_1 * t^{-1}, zeta_2 * t^2)`
    with `zeta_i^2 = 1` (`zeta_i in {1, -1}`). For every integer `k >= 1`, `C_zeta` contains
    points lying on distinct rank-2 special subtori `ker{(2, 2, 0), (2*k, 0, -2)}` or, at
    evaluated rational points `t = 2`, distinct cosets, and on the anomalous surface
    `S_anom = {(x, y, z) in (Q^*)^3 : x * y = 1}` (`z` free, `dim = 2`), every rank-2 subtorus
    `T_k = ker{(1, 1, 0), (k, 0, -1)}` intersects `S_anom` in the full 1D subtorus
    `{(t, 1/t, t^k)}` (`dim = 1 > 2 + 1 - 3 = 0`, atypical!). -/
def anomalousSurfaceGm3 (P : Fin 3 → Rat) : Prop :=
  (∀ i, P i ≠ 0) ∧ P 0 * P 1 = 1

def subtorusTkRel1 : ExpVec 3 := vec3 1 1 0
def subtorusTkRel2 (k : Int) : ExpVec 3 := vec3 k 0 (-1)

def inSubtorusTk (k : Int) (P : Fin 3 → Rat) : Prop :=
  (∀ i, P i ≠ 0) ∧ evalMonomial P subtorusTkRel1 = 1 ∧ evalMonomial P (subtorusTkRel2 k) = 1

theorem subtorusTk_hnf_rank2 (k : Int) :
    ∃ W : HNFBasisWitness 2 3,
      W.basis 0 = subtorusTkRel1 ∧
      W.basis 1 = vec3 0 (-k) 1 ∧
      W.pivotTorsionIndex = 1 := by
  let B : Fin 2 → ExpVec 3
    | ⟨0, _⟩ => subtorusTkRel1
    | ⟨1, _⟩ => vec3 0 (-k) 1
  let piv : Fin 2 → Fin 3
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
  refine ⟨{
    basis := B
    piv := piv
    piv_inj := by
      intro i j hij
      rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
      match iv, hi, jv, hj with
      | 0, _, 0, _ | 1, _, 1, _ => rfl
      | 0, _, 1, _ | 1, _, 0, _ =>
        have hv := congrArg Fin.val hij; simp [piv] at hv
      | iv + 2, hi, _, _ => omega
      | _, _, jv + 2, hj => omega
    piv_pos := by
      intro i; rcases i with ⟨iv, hi⟩
      match iv, hi with
      | 0, _ | 1, _ => simp [B, piv, subtorusTkRel1, vec3]
      | iv + 2, hi => omega
    echelon_zero := by
      intro i j hlt
      rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
      dsimp at hlt
      match iv, hi, jv, hj with
      | 1, _, 0, _ => rfl
      | 0, _, _, _ => omega
      | 1, _, 1, _ => omega
      | iv + 2, hi, _, _ => omega
      | _, _, jv + 2, hj => omega
    reduced_above := by
      intro r i hlt
      rcases r with ⟨rv, hr⟩; rcases i with ⟨iv, hi⟩
      dsimp at hlt
      match rv, hr, iv, hi with
      | 0, _, 1, _ => simp [B, piv, subtorusTkRel1, vec3]
      | _, _, 0, _ => omega
      | 1, _, 1, _ => omega
      | rv + 2, hr, _, _ => omega
      | _, _, iv + 2, hi => omega
  }, rfl, rfl, ?_⟩
  simp [HNFBasisWitness.pivotTorsionIndex, finProdNat, B, piv, subtorusTkRel1, vec3]

/-- Every `T_k` (`k in Nat`) lies wholly inside `S_anom : x * y = 1` (`z` free), giving a
    1D atypical intersection (`dim = 1 > 2 + 1 - 3 = 0`), and `T_{k1} != T_{k2}` for `k1 != k2`. -/
theorem anomalous_surface_gm3_infinite_atypical_subtori :
    isAtypicalIntersection 1 2 1 3 ∧
    (∀ (k : Nat) (t : Rat), t ≠ 0 →
      let P := pt3 t (1 / t) (ratPow t k)
      anomalousSurfaceGm3 P ∧ inSubtorusTk (k : Int) P) ∧
    (∀ k₁ k₂ : Nat, k₁ ≠ k₂ →
      let P := pt3 2 (1 / 2) (ratPow 2 k₁)
      inSubtorusTk (k₁ : Int) P ∧ ¬ inSubtorusTk (k₂ : Int) P) := by
  refine ⟨by unfold isAtypicalIntersection; omega, ?_, ?_⟩
  · intro k t ht
    have hinv : (1 : Rat) / t ≠ 0 := by grind
    have hpow : ratPow t k ≠ 0 := ratPow_ne_zero ht k
    have hP : ∀ i : Fin 3, pt3 t (1 / t) (ratPow t k) i ≠ 0 := by
      intro i; rcases i with ⟨iv, hi⟩
      match iv, hi with
      | 0, _ => exact ht
      | 1, _ => exact hinv
      | 2, _ => exact hpow
      | iv + 3, hi => omega
    refine ⟨⟨hP, ?_⟩, ⟨hP, ?_, ?_⟩⟩
    · change t * (1 / t) = 1; grind
    · unfold subtorusTkRel1
      rw [evalMonomial_vec3, zpowRat_one_exp, zpowRat_one_exp, zpowRat_zero]
      grind
    · unfold subtorusTkRel2
      rw [evalMonomial_vec3, zpowRat_ofNat, zpowRat_zero, zpowRat_neg_one_exp]
      grind
  · intro k₁ k₂ hne
    have h2 : (2 : Rat) ≠ 0 := by grind
    have hpow1 : ratPow 2 k₁ ≠ 0 := ratPow_ne_zero h2 k₁
    have hP : ∀ i : Fin 3, pt3 2 (1 / 2) (ratPow 2 k₁) i ≠ 0 := by
      intro i; rcases i with ⟨iv, hi⟩
      match iv, hi with
      | 0, _ => exact h2
      | 1, _ => change (1 / 2 : Rat) ≠ 0; grind
      | 2, _ => exact hpow1
      | iv + 3, hi => omega
    refine ⟨⟨hP, ?_, ?_⟩, ?_⟩
    · unfold subtorusTkRel1
      rw [evalMonomial_vec3, zpowRat_one_exp, zpowRat_one_exp, zpowRat_zero]
      grind
    · unfold subtorusTkRel2
      rw [evalMonomial_vec3, zpowRat_ofNat, zpowRat_zero, zpowRat_neg_one_exp]
      grind
    · rintro ⟨_, _, hrel2⟩
      unfold subtorusTkRel2 at hrel2
      rw [evalMonomial_vec3, zpowRat_ofNat, zpowRat_zero, zpowRat_neg_one_exp] at hrel2
      have heqpow : ratPow 2 k₂ = ratPow 2 k₁ := by grind
      have hmono : ∀ a b : Nat, a < b → ratPow 2 a < ratPow 2 b := by
        intro a b hlt
        induction hlt with
        | refl =>
          simp only [ratPow]
          have hp := ratPow_pos (by grind : (0 : Rat) < 2) a
          grind
        | @step m _ ih =>
          have hp := ratPow_pos (by grind : (0 : Rat) < 2) m
          have hstep : ratPow 2 m < ratPow 2 (m + 1) := by simp only [ratPow]; grind
          grind
      by_cases hlt : k₁ < k₂
      · have := hmono k₁ k₂ hlt; grind
      · have hgt : k₂ < k₁ := by omega
        have := hmono k₂ k₁ hgt; grind

/-- **Non-Torsion Anomalous Curve Counterexample in `G_m^3` (`V^oa` Necessity):**
    The curve `C_anom = {(x, y, z) in (Q^*)^3 : x * y = 1 and z = 2 * x}` inside `S_anom`
    is NOT a torsion coset (it contains `(1, 1, 2)`, and `2^m != 1` for all `m >= 1`), yet
    because `C_anom` lies inside the proper subtorus `x * y = 1` (`C_anom^oa = empty`), it
    contains infinitely many distinct points `P_k = (2^k, 2^{-k}, 2^{k+1})` (`k >= 1`) lying
    on pairwise distinct, unimodularly saturated rank-2 subtori
    `Lambda_k = span{(1, 1, 0), (k + 1, 0, -k)}` (`unlikelyExcess 1 2 3 = 1 > 0`). -/
def anomalousCurveGm3 (P : Fin 3 → Rat) : Prop :=
  (∀ i, P i ≠ 0) ∧ P 0 * P 1 = 1 ∧ P 2 = 2 * P 0

def anomalousCurvePt (k : Nat) : Fin 3 → Rat :=
  pt3 (ratPow 2 k) (1 / ratPow 2 k) (ratPow 2 (k + 1))

theorem anomalous_curve_gm3_voa_necessity :
    unlikelyExcess 1 2 3 = 1 ∧
    (anomalousCurveGm3 (pt3 1 1 2) ∧ ∀ m : Nat, 0 < m → ratPow 2 m ≠ 1) ∧
    (∀ k : Nat, 0 < k →
      anomalousCurveGm3 (anomalousCurvePt k) ∧
      evalMonomial (anomalousCurvePt k) (vec3 1 1 0) = 1 ∧
      evalMonomial (anomalousCurvePt k) (vec3 ((k + 1 : Nat) : Int) 0 (-(k : Int))) = 1) ∧
    (∀ k₁ k₂ : Nat, 0 < k₁ → 0 < k₂ → k₁ ≠ k₂ →
      anomalousCurvePt k₁ ≠ anomalousCurvePt k₂ ∧
      evalMonomial (anomalousCurvePt k₁) (vec3 ((k₂ + 1 : Nat) : Int) 0 (-(k₂ : Int))) ≠ 1) := by
  have hmono : ∀ a b : Nat, a < b → ratPow 2 a < ratPow 2 b := by
    intro a b hlt
    induction hlt with
    | refl =>
      simp only [ratPow]
      have hp := ratPow_pos (by grind : (0 : Rat) < 2) a
      grind
    | @step m _ ih =>
      have hp := ratPow_pos (by grind : (0 : Rat) < 2) m
      have hstep : ratPow 2 m < ratPow 2 (m + 1) := by simp only [ratPow]; grind
      grind
  refine ⟨by rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i; rcases i with ⟨iv, hi⟩
      match iv, hi with
      | 0, _ => change (1 : Rat) ≠ 0; grind
      | 1, _ => change (1 : Rat) ≠ 0; grind
      | 2, _ => change (2 : Rat) ≠ 0; grind
      | iv + 3, hi => omega
    · change (1 : Rat) * 1 = 1; grind
    · change (2 : Rat) = 2 * 1; grind
  · intro m hm
    have hgt := hmono 0 m hm
    simp only [ratPow] at hgt
    grind
  · intro k _
    have h2 : (2 : Rat) ≠ 0 := by grind
    have hpk := ratPow_ne_zero h2 k
    have hpk1 := ratPow_ne_zero h2 (k + 1)
    have hP : ∀ i : Fin 3, anomalousCurvePt k i ≠ 0 := by
      intro i; rcases i with ⟨iv, hi⟩
      match iv, hi with
      | 0, _ => exact hpk
      | 1, _ => change 1 / ratPow 2 k ≠ 0; grind
      | 2, _ => exact hpk1
      | iv + 3, hi => omega
    refine ⟨⟨hP, ?_, ?_⟩, ?_, ?_⟩
    · change ratPow 2 k * (1 / ratPow 2 k) = 1; grind
    · change ratPow 2 (k + 1) = 2 * ratPow 2 k; rfl
    · unfold anomalousCurvePt
      rw [evalMonomial_vec3, zpowRat_one_exp, zpowRat_one_exp, zpowRat_zero]
      grind
    · unfold anomalousCurvePt
      rw [evalMonomial_vec3, zpowRat_ofNat, zpowRat_zero, zpowRat_neg hpk1, zpowRat_ofNat]
      rw [← ratPow_mul_exp 2 k (k + 1), ← ratPow_mul_exp 2 (k + 1) k, Nat.mul_comm k (k + 1)]
      have hne := ratPow_ne_zero h2 ((k + 1) * k)
      grind
  · intro k₁ k₂ hk1 hk2 hne
    have h2 : (2 : Rat) ≠ 0 := by grind
    constructor
    · intro heq
      have h0 : anomalousCurvePt k₁ 0 = anomalousCurvePt k₂ 0 := congrFun heq 0
      change ratPow 2 k₁ = ratPow 2 k₂ at h0
      by_cases hlt : k₁ < k₂
      · have := hmono k₁ k₂ hlt; grind
      · have := hmono k₂ k₁ (by omega); grind
    · unfold anomalousCurvePt
      have hpk1 := ratPow_ne_zero h2 (k₁ + 1)
      rw [evalMonomial_vec3, zpowRat_ofNat, zpowRat_zero, zpowRat_neg hpk1, zpowRat_ofNat]
      rw [← ratPow_mul_exp 2 k₁ (k₂ + 1), ← ratPow_mul_exp 2 (k₁ + 1) k₂]
      intro heq1
      have hden := ratPow_ne_zero h2 ((k₁ + 1) * k₂)
      have hpoweq : ratPow 2 (k₁ * (k₂ + 1)) = ratPow 2 ((k₁ + 1) * k₂) := by grind
      by_cases hlt : k₁ < k₂
      · have hexplt : (k₁ + 1) * k₂ > k₁ * (k₂ + 1) := by
          have : k₁ * (k₂ + 1) = k₁ * k₂ + k₁ := Nat.mul_succ k₁ k₂
          have : (k₁ + 1) * k₂ = k₁ * k₂ + k₂ := Nat.succ_mul k₁ k₂
          omega
        have := hmono _ _ hexplt; grind
      · have hexplt : (k₁ + 1) * k₂ < k₁ * (k₂ + 1) := by
          have : k₁ * (k₂ + 1) = k₁ * k₂ + k₁ := Nat.mul_succ k₁ k₂
          have : (k₁ + 1) * k₂ = k₁ * k₂ + k₂ := Nat.succ_mul k₁ k₂
          omega
        have := hmono _ _ hexplt; grind

/-- **Contrast in `G_m^2`: Open-Anomalous Line `L_2 : x + y = 1` (`L_2^oa = L_2`):**
    (1) `L_2` lies in no proper algebraic coset `x^a * y^b = c` (`(a, b) != (0, 0)`), and
    (2) `L_2` has ZERO rational torsion points (`x^2 = 1, y^2 = 1`), where `codim T = 2 > dim L_2 = 1`. -/
theorem line_gm2_open_anomalous_and_torsion_free :
    unlikelyExcess 1 2 2 = 1 ∧
    (∀ x y : Rat, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → x + y ≠ 1) ∧
    (∀ a b : Int,
      zpowRat (1 / 2) a * zpowRat (1 / 2) b = zpowRat (1 / 3) a * zpowRat (2 / 3) b →
      zpowRat (1 / 2) a * zpowRat (1 / 2) b = zpowRat (2 / 3) a * zpowRat (1 / 3) b →
      a = 0 ∧ b = 0) := by
  have hgt1_pow : ∀ (q : Rat), 1 < q → ∀ m : Nat, 0 < m → (1 : Rat) < ratPow q m :=
    fun _ hq m hm => ratPow_gt_one hq m hm
  have hzpow_eq_one_of_gt1 : ∀ (q : Rat), 1 < q → ∀ e : Int, zpowRat q e = 1 → e = 0 := by
    intro q hq e he
    have hqne : q ≠ 0 := by grind
    by_cases h0 : e = 0
    · exact h0
    · by_cases hp : 0 ≤ e
      · unfold zpowRat at he; rw [ite_true_eq hp] at he
        have := hgt1_pow q hq e.toNat (by omega); grind
      · unfold zpowRat at he; rw [ite_false_eq hp] at he
        have hgt := hgt1_pow q hq (-e).toNat (by omega)
        have hne := ratPow_ne_zero hqne (-e).toNat
        grind
  refine ⟨by rfl, ?_, ?_⟩
  · intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind
  · intro a b h1 h2
    have hhalf : ∀ e : Int, zpowRat (1 / 2) e = 1 / zpowRat 2 e := by
      intro e
      have : (1 : Rat) / 2 = zpowRat 2 (-1) := by rw [zpowRat_neg_one_exp]
      rw [this, ← zpowRat_mul_int (by grind : (2 : Rat) ≠ 0) (-1) e]
      have : (-1 : Int) * e = -e := by omega
      rw [this, zpowRat_neg (by grind : (2 : Rat) ≠ 0)]
    have h23 : ∀ e : Int, zpowRat (2 / 3) e = zpowRat 2 e * zpowRat (1 / 3) e := by
      intro e
      have : (2 : Rat) / 3 = 2 * (1 / 3) := by grind
      rw [this]
      exact zpowRat_mul_base (by grind) (by grind) e
    rw [h23 b] at h1
    rw [h23 a] at h2
    have h3a := zpowRat_ne_zero (by grind : (1 / 3 : Rat) ≠ 0) a
    have h3b := zpowRat_ne_zero (by grind : (1 / 3 : Rat) ≠ 0) b
    have h2a := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) a
    have h2b := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) b
    have hquot : zpowRat 2 b = zpowRat 2 a := by grind
    have hsub : zpowRat 2 (b - a) = 1 := by
      have : b - a = b + (-a) := by omega
      rw [this, zpowRat_add (by grind), zpowRat_neg (by grind), hquot]
      grind
    have hab_eq : a = b := by
      have := hzpow_eq_one_of_gt1 2 (by grind) (b - a) hsub; omega
    subst hab_eq
    have hlhs : zpowRat (1 / 2) a * zpowRat (1 / 2) a =
        (1 / zpowRat 2 a) * (1 / zpowRat 2 a) := by rw [hhalf]
    have h13 : zpowRat (1 / 3) a = 1 / zpowRat 3 a := by
      have : (1 : Rat) / 3 = zpowRat 3 (-1) := by rw [zpowRat_neg_one_exp]
      rw [this, ← zpowRat_mul_int (by grind : (3 : Rat) ≠ 0) (-1) a]
      have : (-1 : Int) * a = -a := by omega
      rw [this, zpowRat_neg (by grind : (3 : Rat) ≠ 0)]
    rw [hlhs, h13] at h1
    have h3pos := zpowRat_ne_zero (by grind : (3 : Rat) ≠ 0) a
    have h98 : zpowRat (9 / 8) a = 1 := by
      have h9 : zpowRat 9 a = zpowRat 3 a * zpowRat 3 a := by
        have : (9 : Rat) = 3 * 3 := by grind
        rw [this]; exact zpowRat_mul_base (by grind) (by grind) a
      have h8 : zpowRat 8 a = (zpowRat 2 a * zpowRat 2 a) * zpowRat 2 a := by
        have h4 : zpowRat 4 a = zpowRat 2 a * zpowRat 2 a := by
          have : (4 : Rat) = 2 * 2 := by grind
          rw [this]; exact zpowRat_mul_base (by grind) (by grind) a
        have : (8 : Rat) = 4 * 2 := by grind
        rw [this, zpowRat_mul_base (by grind) (by grind) a, h4]
      have hdiv : (9 : Rat) / 8 = 9 * (1 / 8) := by grind
      have h18 : zpowRat (1 / 8) a = 1 / zpowRat 8 a := by
        have : (1 : Rat) / 8 = zpowRat 8 (-1) := by rw [zpowRat_neg_one_exp]
        rw [this, ← zpowRat_mul_int (by grind : (8 : Rat) ≠ 0) (-1) a]
        have : (-1 : Int) * a = -a := by omega
        rw [this, zpowRat_neg (by grind : (8 : Rat) ≠ 0)]
      rw [hdiv, zpowRat_mul_base (by grind) (by grind) a, h9, h18, h8]
      grind
    have ha0 : a = 0 := hzpow_eq_one_of_gt1 (9 / 8) (by grind) a h98
    exact ⟨ha0, ha0⟩

/-! ## Section 3: Pillar II.A - Finite-Place Valuation Coordinates, Heights, and Minkowski-Pigeonhole Short Relations -/

/-- Exact signed `S`-unit coordinate over `r = |S|` prime places:
    `neg = false` encodes `+1`, `neg = true` encodes `-1`, and `val p = v_p(x) in Z`. -/
structure SUnitCoord (r : Nat) where
  neg : Bool
  val : ExpVec r
  deriving DecidableEq

def signToRat (b : Bool) : Rat := if b then -1 else 1

theorem signToRat_ne_zero (b : Bool) : signToRat b ≠ 0 := by
  cases b <;> (dsimp [signToRat]; grind)

theorem signToRat_xor (b₁ b₂ : Bool) :
    signToRat (xor b₁ b₂) = signToRat b₁ * signToRat b₂ := by
  cases b₁ <;> cases b₂ <;> (dsimp [signToRat]; grind)

def oddIntBool (e : Int) : Bool := decide (e % 2 ≠ 0)

theorem signToRat_zpow (b : Bool) (e : Int) :
    zpowRat (signToRat b) e = signToRat (b && oddIntBool e) := by
  have hdec0 : ∀ x : Int, x = 0 → decide (x ≠ 0) = false := by
    intro x hx; subst hx; rfl
  have hdec1 : ∀ x : Int, x ≠ 0 → decide (x ≠ 0) = true := by
    intro x hx; exact decide_eq_true hx
  cases b with
  | false =>
    simp [signToRat, zpowRat_one]
  | true =>
    have hpow_neg1 : ∀ m : Nat, ratPow (-1) m = if m % 2 = 0 then 1 else -1 := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [ratPow, ih]
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          rw [ite_true_eq hk, ite_false_eq hk1]; grind
        · have hk1 : (k + 1) % 2 = 0 := by omega
          rw [ite_false_eq hk, ite_true_eq hk1]; grind
    unfold zpowRat oddIntBool
    by_cases hp : 0 ≤ e
    · rw [ite_true_eq hp]
      simp only [Bool.true_and]
      rw [show signToRat true = -1 from rfl, hpow_neg1]
      by_cases hev : e % 2 = 0
      · have hnev : e.toNat % 2 = 0 := by omega
        rw [ite_true_eq hnev, hdec0 _ hev]; rfl
      · have hnev : e.toNat % 2 ≠ 0 := by omega
        rw [ite_false_eq hnev, hdec1 _ hev]; rfl
    · rw [ite_false_eq hp]
      simp only [Bool.true_and]
      rw [show signToRat true = -1 from rfl, hpow_neg1]
      by_cases hev : e % 2 = 0
      · have hnev : (-e).toNat % 2 = 0 := by omega
        rw [ite_true_eq hnev, hdec0 _ hev]; dsimp [signToRat]; grind
      · have hnev : (-e).toNat % 2 ≠ 0 := by omega
        rw [ite_false_eq hnev, hdec1 _ hev]; dsimp [signToRat]; grind

def evalPrimeProd : {r : Nat} → (Fin r → Nat) → ExpVec r → Rat
  | 0, _, _ => 1
  | _ + 1, ps, v => zpowRat (ps 0 : Rat) (v 0) * evalPrimeProd (fun j => ps j.succ) (fun j => v j.succ)

def evalSUnit {r : Nat} (primes : Fin r → Nat) (u : SUnitCoord r) : Rat :=
  signToRat u.neg * evalPrimeProd primes u.val

def sunitOne (r : Nat) : SUnitCoord r := ⟨false, zeroVec r⟩

def sunitMul {r : Nat} (u₁ u₂ : SUnitCoord r) : SUnitCoord r :=
  ⟨xor u₁.neg u₂.neg, addVec u₁.val u₂.val⟩

def sunitZPow {r : Nat} (u : SUnitCoord r) (a : Int) : SUnitCoord r :=
  ⟨u.neg && oddIntBool a, smulVec a u.val⟩

def sunitMonomial : {n r : Nat} → (Fin n → SUnitCoord r) → ExpVec n → SUnitCoord r
  | 0, r, _, _ => sunitOne r
  | _ + 1, _, P, a =>
    sunitMul (sunitZPow (P 0) (a 0)) (sunitMonomial (fun i => P i.succ) (fun i => a i.succ))

theorem evalPrimeProd_zero : {r : Nat} → (ps : Fin r → Nat) → evalPrimeProd ps (zeroVec r) = 1
  | 0, _ => rfl
  | r + 1, ps => by
    change zpowRat (ps 0 : Rat) 0 * evalPrimeProd (fun j => ps j.succ) (zeroVec r) = 1
    rw [zpowRat_zero, evalPrimeProd_zero]
    grind

theorem evalPrimeProd_ne_zero : {r : Nat} → {ps : Fin r → Nat} →
    (∀ j, 0 < ps j) → (v : ExpVec r) → evalPrimeProd ps v ≠ 0
  | 0, _, _, _ => by change (1 : Rat) ≠ 0; grind
  | _ + 1, ps, hps, v => by
    simp only [evalPrimeProd]
    have h0 : (ps 0 : Rat) ≠ 0 := by
      have hp0 := hps 0
      intro hz
      have : ps 0 = 0 := by exact_mod_cast hz
      omega
    have hz0 := zpowRat_ne_zero h0 (v 0)
    have hzt := evalPrimeProd_ne_zero (fun j => hps j.succ) (fun j => v j.succ)
    grind

theorem evalPrimeProd_add : {r : Nat} → {ps : Fin r → Nat} →
    (∀ j, 0 < ps j) → (v₁ v₂ : ExpVec r) →
    evalPrimeProd ps (addVec v₁ v₂) = evalPrimeProd ps v₁ * evalPrimeProd ps v₂
  | 0, _, _, _, _ => by change (1 : Rat) = 1 * 1; grind
  | _ + 1, ps, hps, v₁, v₂ => by
    change zpowRat (ps 0 : Rat) (v₁ 0 + v₂ 0) *
        evalPrimeProd (fun j => ps j.succ) (addVec (fun j => v₁ j.succ) (fun j => v₂ j.succ)) =
      (zpowRat (ps 0 : Rat) (v₁ 0) * evalPrimeProd (fun j => ps j.succ) (fun j => v₁ j.succ)) *
      (zpowRat (ps 0 : Rat) (v₂ 0) * evalPrimeProd (fun j => ps j.succ) (fun j => v₂ j.succ))
    have h0 : (ps 0 : Rat) ≠ 0 := by
      have hp0 := hps 0
      intro hz
      have : ps 0 = 0 := by exact_mod_cast hz
      omega
    rw [zpowRat_add h0, evalPrimeProd_add (fun j => hps j.succ)]
    grind

theorem evalPrimeProd_smul : {r : Nat} → {ps : Fin r → Nat} →
    (∀ j, 0 < ps j) → (a : Int) → (v : ExpVec r) →
    evalPrimeProd ps (smulVec a v) = zpowRat (evalPrimeProd ps v) a
  | 0, _, _, a, _ => by simp [evalPrimeProd, zpowRat_one]
  | _ + 1, ps, hps, a, v => by
    change zpowRat (ps 0 : Rat) (a * v 0) *
        evalPrimeProd (fun j => ps j.succ) (smulVec a (fun j => v j.succ)) =
      zpowRat (zpowRat (ps 0 : Rat) (v 0) * evalPrimeProd (fun j => ps j.succ) (fun j => v j.succ)) a
    have h0 : (ps 0 : Rat) ≠ 0 := by
      have hp0 := hps 0
      intro hz
      have : ps 0 = 0 := by exact_mod_cast hz
      omega
    have ht := evalPrimeProd_ne_zero (fun j => hps j.succ) (fun j => v j.succ)
    rw [Int.mul_comm a (v 0), zpowRat_mul_int h0 (v 0) a,
        evalPrimeProd_smul (fun j => hps j.succ) a (fun j => v j.succ),
        zpowRat_mul_base (zpowRat_ne_zero h0 (v 0)) ht a]

theorem evalSUnit_mul {r : Nat} {ps : Fin r → Nat} (hps : ∀ j, 0 < ps j)
    (u₁ u₂ : SUnitCoord r) :
    evalSUnit ps (sunitMul u₁ u₂) = evalSUnit ps u₁ * evalSUnit ps u₂ := by
  unfold evalSUnit sunitMul
  rw [signToRat_xor, evalPrimeProd_add hps]
  grind

theorem evalSUnit_zpow {r : Nat} {ps : Fin r → Nat} (hps : ∀ j, 0 < ps j)
    (u : SUnitCoord r) (a : Int) :
    evalSUnit ps (sunitZPow u a) = zpowRat (evalSUnit ps u) a := by
  unfold evalSUnit sunitZPow
  dsimp only
  rw [← signToRat_zpow, evalPrimeProd_smul hps]
  exact (zpowRat_mul_base (signToRat_ne_zero u.neg) (evalPrimeProd_ne_zero hps u.val) a).symm

theorem evalSUnit_monomial : {n r : Nat} → {ps : Fin r → Nat} → (∀ j, 0 < ps j) →
    (P : Fin n → SUnitCoord r) → (a : ExpVec n) →
    evalSUnit ps (sunitMonomial P a) = evalMonomial (fun i => evalSUnit ps (P i)) a
  | 0, _, ps, _, _, _ => by
    simp only [sunitMonomial, sunitOne, evalSUnit, signToRat, evalPrimeProd_zero, evalMonomial]
    grind
  | _ + 1, _, ps, hps, P, a => by
    simp only [sunitMonomial, evalMonomial]
    rw [evalSUnit_mul hps, evalSUnit_zpow hps, evalSUnit_monomial hps]

theorem sunitMonomial_val : {n r : Nat} → (P : Fin n → SUnitCoord r) → (a : ExpVec n) →
    (p : Fin r) → (sunitMonomial P a).val p = finSumInt (fun i => a i * (P i).val p)
  | 0, _, _, _, _ => rfl
  | _ + 1, _, P, a, p => by
    simp only [sunitMonomial, sunitMul, addVec, sunitZPow, smulVec, finSumInt]
    rw [sunitMonomial_val (fun i => P i.succ) (fun i => a i.succ) p]

def signParitySum {n r : Nat} (P : Fin n → SUnitCoord r) (a : ExpVec n) : Int :=
  finSumInt (fun i => if (P i).neg then a i else 0)

theorem bool_parity_step (b : Bool) (x y : Int) :
    ((b && oddIntBool x) ^^ decide (y % 2 ≠ 0)) =
      decide (((if b then x else 0) + y) % 2 ≠ 0) := by
  have hdec0 : ∀ z : Int, z = 0 → decide (z ≠ 0) = false := by intro z hz; subst hz; rfl
  have hdec1 : ∀ z : Int, z ≠ 0 → decide (z ≠ 0) = true := by intro z hz; exact decide_eq_true hz
  cases b with
  | false =>
    simp
  | true =>
    unfold oddIntBool
    simp only [Bool.true_and, ↓reduceIte]
    by_cases h1 : x % 2 = 0 <;> by_cases h2 : y % 2 = 0
    · rw [hdec0 _ h1, hdec0 _ h2, hdec0 _ (by omega : (x + y) % 2 = 0)]; rfl
    · rw [hdec0 _ h1, hdec1 _ h2, hdec1 _ (by omega : (x + y) % 2 ≠ 0)]; rfl
    · rw [hdec1 _ h1, hdec0 _ h2, hdec1 _ (by omega : (x + y) % 2 ≠ 0)]; rfl
    · rw [hdec1 _ h1, hdec1 _ h2, hdec0 _ (by omega : (x + y) % 2 = 0)]; rfl

theorem sunitMonomial_neg_iff_odd : {n r : Nat} → (P : Fin n → SUnitCoord r) → (a : ExpVec n) →
    (sunitMonomial P a).neg = decide (signParitySum P a % 2 ≠ 0)
  | 0, _, _, _ => rfl
  | _ + 1, _, P, a => by
    have hsp : signParitySum P a =
        (if (P 0).neg then a 0 else 0) +
          signParitySum (fun i => P i.succ) (fun i => a i.succ) := rfl
    rw [hsp]
    change (((P 0).neg && oddIntBool (a 0)) ^^
        (sunitMonomial (fun i => P i.succ) (fun i => a i.succ)).neg) = _
    rw [sunitMonomial_neg_iff_odd (fun i => P i.succ) (fun i => a i.succ)]
    exact bool_parity_step (P 0).neg (a 0) _

/-- **Valuation + Sign-Parity Orthogonality Sufficiency:**
    Whenever `sum_i a_i * v_p(x_i) = 0` for all `p in S` and `signParitySum P a` is even,
    `prod_i x_i^{a_i} = 1` in `Q^*`. -/
theorem multiplicative_relation_of_valuation_and_sign_orthog
    {n r : Nat} {ps : Fin r → Nat} (hps : ∀ j, 0 < ps j)
    (P : Fin n → SUnitCoord r) (a : ExpVec n)
    (hval : ∀ p : Fin r, finSumInt (fun i => a i * (P i).val p) = 0)
    (hsign : signParitySum P a % 2 = 0) :
    evalMonomial (fun i => evalSUnit ps (P i)) a = 1 := by
  rw [← evalSUnit_monomial hps P a]
  have hv : (sunitMonomial P a).val = zeroVec r := by
    funext p
    rw [sunitMonomial_val, hval p]; rfl
  have hn : (sunitMonomial P a).neg = false := by
    rw [sunitMonomial_neg_iff_odd]
    simp [hsign]
  unfold evalSUnit
  rw [hv, hn, evalPrimeProd_zero]
  dsimp [signToRat]; grind

/-- Weighted logarithmic / Weil valuation height `h_w(x) = sum_{p in S} w_p * |v_p(x)|`. -/
def weightedValHeight {r : Nat} (w : Fin r → Rat) (u : SUnitCoord r) : Rat :=
  finSumRat (fun p => w p * ((u.val p).natAbs : Rat))

def boxValHeight {r : Nat} (u : SUnitCoord r) : Nat :=
  linfNorm u.val

theorem finSumRat_nonneg : {m : Nat} → {f : Fin m → Rat} → (∀ i, 0 ≤ f i) → 0 ≤ finSumRat f
  | 0, _, _ => by change (0 : Rat) ≤ 0; grind
  | _ + 1, f, hf => by
    simp only [finSumRat]
    have h0 := hf 0
    have ht := finSumRat_nonneg (fun i => hf i.succ)
    grind

theorem finSumRat_le : {m : Nat} → {f g : Fin m → Rat} → (∀ i, f i ≤ g i) →
    finSumRat f ≤ finSumRat g
  | 0, _, _, _ => by change (0 : Rat) ≤ 0; grind
  | _ + 1, f, g, hfg => by
    simp only [finSumRat]
    have h0 := hfg 0
    have ht := finSumRat_le (fun i => hfg i.succ)
    grind

theorem finSumRat_smul : {m : Nat} → (c : Rat) → (f : Fin m → Rat) →
    finSumRat (fun i => c * f i) = c * finSumRat f
  | 0, _, _ => by simp only [finSumRat]; grind
  | _ + 1, c, f => by
    simp only [finSumRat, finSumRat_smul c (fun i => f i.succ)]
    grind

theorem finSumRat_comm : {n m : Nat} → (f : Fin n → Fin m → Rat) →
    finSumRat (fun i => finSumRat (fun j => f i j)) =
      finSumRat (fun j => finSumRat (fun i => f i j))
  | 0, m, f => by
    simp only [finSumRat]
    symm
    have hzero : ∀ k : Nat, finSumRat (fun (_ : Fin k) => (0 : Rat)) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih => simp only [finSumRat, ih]; grind
    exact hzero m
  | _ + 1, _, f => by
    simp only [finSumRat]
    rw [finSumRat_comm (fun i j => f i.succ j)]
    have hadd : ∀ {k : Nat} (g₁ g₂ : Fin k → Rat),
        finSumRat g₁ + finSumRat g₂ = finSumRat (fun j => g₁ j + g₂ j) := by
      intro k; induction k with
      | zero => intros; change (0 : Rat) + 0 = 0; grind
      | succ k' ih =>
        intro g₁ g₂; simp only [finSumRat, ← ih]; grind
    rw [hadd]

theorem nat_le_rat_cast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  exact_mod_cast h

theorem nat_mul_rat_cast (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  exact_mod_cast rfl

theorem nat_add_rat_cast (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  exact_mod_cast rfl

theorem finSumNat_rat_cast : {m : Nat} → (f : Fin m → Nat) →
    ((finSumNat f : Nat) : Rat) = finSumRat (fun i => (f i : Rat))
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [finSumNat, finSumRat, nat_add_rat_cast, finSumNat_rat_cast (fun i => f i.succ)]

theorem weightedValHeight_nonneg {r : Nat} {w : Fin r → Rat} (hw : ∀ p, 0 ≤ w p)
    (u : SUnitCoord r) : 0 ≤ weightedValHeight w u := by
  unfold weightedValHeight
  apply finSumRat_nonneg
  intro p
  have hnat : (0 : Rat) ≤ ((u.val p).natAbs : Rat) := nat_le_rat_cast (Nat.zero_le _)
  exact Rat.mul_nonneg (hw p) hnat

/-- Single-coordinate valuation isolation: if `sum_i a_i * v_i = 0`, then
    `|a_k| * |v_k| <= sum_{i != k} |a_i| * |v_i|`. -/
theorem int_orthog_coord_isolation {n : Nat} (a v : ExpVec n)
    (horth : finSumInt (fun i => a i * v i) = 0) (k : Fin n) :
    (a k).natAbs * (v k).natAbs ≤
      finSumNat (fun i => if i = k then 0 else (a i).natAbs * (v i).natAbs) := by
  have hsplit : finSumInt (fun i => a i * v i) =
      a k * v k + finSumInt (fun i => if i = k then 0 else a i * v i) := by
    have hfun : (fun i => a i * v i) =
        (fun i => (if i = k then a k * v k else 0) + (if i = k then 0 else a i * v i)) := by
      funext i
      by_cases hik : i = k <;> simp [hik]
    conv => lhs; rw [hfun]
    rw [finSumInt_add]
    have hsingle : finSumInt (fun i => if i = k then a k * v k else 0) = a k * v k := by
      rw [finSumInt_single _ k]
      · simp
      · intro i hne; simp [hne]
    rw [hsingle]
  rw [hsplit] at horth
  have heq : a k * v k = -finSumInt (fun i => if i = k then 0 else a i * v i) := by omega
  have habs : (a k * v k).natAbs =
      (finSumInt (fun i => if i = k then 0 else a i * v i)).natAbs := by omega
  rw [Int.natAbs_mul] at habs
  rw [habs]
  have hle := finSumInt_natAbs_le (fun i => if i = k then 0 else a i * v i)
  have hterm : (fun i => (if i = k then (0 : Int) else a i * v i).natAbs) =
      (fun i => if i = k then 0 else (a i).natAbs * (v i).natAbs) := by
    funext i
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Int.natAbs_mul]
  rw [hterm] at hle
  exact hle

/-- **Multiplicative-Relation Height Inequality (Upper Isolation and Lower Relation-Norm Bound):**
    Whenever `P = (x_0, ..., x_{n-1})` satisfies `sum_i a_i * v_p(x_i) = 0` for all `p in S`
    and `w_p >= 0`, every coordinate `k` obeys:
    1. `|a_k| * h_w(x_k) <= sum_{i != k} |a_i| * h_w(x_i)`
    2. `|a_k| * h_w(x_k) <= ||a||_inf * sum_{i != k} h_w(x_i)`
    3. If `a_k != 0` and `otherSum = sum_{i != k} h_w(x_i) > 0`, then
       `h_w(x_k) / otherSum <= ||a||_inf` (short relations cannot link a giant-height
       coordinate strictly to tiny-height coordinates). -/
theorem multiplicative_relation_height_inequality
    {n r : Nat} {w : Fin r → Rat} (hw : ∀ p, 0 ≤ w p)
    (P : Fin n → SUnitCoord r) (a : ExpVec n)
    (horth : ∀ p : Fin r, finSumInt (fun i => a i * (P i).val p) = 0)
    (k : Fin n) :
    let otherWeighted := finSumRat (fun i => if i = k then 0 else ((a i).natAbs : Rat) * weightedValHeight w (P i))
    let otherSum := finSumRat (fun i => if i = k then 0 else weightedValHeight w (P i))
    ((a k).natAbs : Rat) * weightedValHeight w (P k) ≤ otherWeighted ∧
    ((a k).natAbs : Rat) * weightedValHeight w (P k) ≤ (linfNorm a : Rat) * otherSum ∧
    (a k ≠ 0 → 0 < otherSum → weightedValHeight w (P k) / otherSum ≤ (linfNorm a : Rat)) := by
  intro otherWeighted otherSum
  have h1 : ((a k).natAbs : Rat) * weightedValHeight w (P k) ≤ otherWeighted := by
    unfold weightedValHeight
    rw [← finSumRat_smul]
    have hpt : ∀ p : Fin r,
        ((a k).natAbs : Rat) * (w p * (((P k).val p).natAbs : Rat)) ≤
        w p * finSumRat (fun i => if i = k then 0 else ((a i).natAbs : Rat) * (((P i).val p).natAbs : Rat)) := by
      intro p
      have hiso := int_orthog_coord_isolation a (fun i => (P i).val p) (horth p) k
      have hcast := nat_le_rat_cast hiso
      rw [nat_mul_rat_cast, finSumNat_rat_cast] at hcast
      have hrhs : (fun i => ((if i = k then 0 else (a i).natAbs * ((P i).val p).natAbs : Nat) : Rat)) =
          (fun i => if i = k then (0 : Rat) else ((a i).natAbs : Rat) * (((P i).val p).natAbs : Rat)) := by
        funext i
        by_cases hik : i = k
        · simp [hik]
        · simp only [hik, ↓reduceIte, nat_mul_rat_cast]
      rw [hrhs] at hcast
      have hmul := Rat.mul_le_mul_of_nonneg_left hcast (hw p)
      grind
    have hsum := finSumRat_le hpt
    have hrhs_eq : finSumRat (fun p => w p * finSumRat (fun i => if i = k then 0 else ((a i).natAbs : Rat) * (((P i).val p).natAbs : Rat))) =
        otherWeighted := by
      have hinner : (fun p => w p * finSumRat (fun i => if i = k then 0 else ((a i).natAbs : Rat) * (((P i).val p).natAbs : Rat))) =
          (fun p => finSumRat (fun i => w p * (if i = k then 0 else ((a i).natAbs : Rat) * (((P i).val p).natAbs : Rat)))) := by
        funext p; rw [finSumRat_smul]
      rw [hinner, finSumRat_comm]
      unfold otherWeighted weightedValHeight
      have houter : (fun i => finSumRat (fun p => w p * (if i = k then 0 else ((a i).natAbs : Rat) * (((P i).val p).natAbs : Rat)))) =
          (fun i => if i = k then 0 else ((a i).natAbs : Rat) * finSumRat (fun p => w p * (((P i).val p).natAbs : Rat))) := by
        funext i
        by_cases hik : i = k
        · simp [hik]
          have hzero : ∀ m : Nat, finSumRat (fun (_ : Fin m) => (0 : Rat)) = 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m' ih => simp only [finSumRat, ih]; grind
          exact hzero r
        · simp only [hik, ↓reduceIte]
          rw [← finSumRat_smul]
          have : (fun p => w p * (((a i).natAbs : Rat) * (((P i).val p).natAbs : Rat))) =
              (fun p => ((a i).natAbs : Rat) * (w p * (((P i).val p).natAbs : Rat))) := by
            funext p; grind
          rw [this]
      rw [houter]
    rw [← hrhs_eq]
    exact hsum
  have h2 : otherWeighted ≤ (linfNorm a : Rat) * otherSum := by
    unfold otherWeighted otherSum
    rw [← finSumRat_smul]
    apply finSumRat_le
    intro i
    by_cases hik : i = k
    · simp [hik]
    · simp only [hik, ↓reduceIte]
      have hle_a : ((a i).natAbs : Rat) ≤ (linfNorm a : Rat) :=
        nat_le_rat_cast (finMaxNat_ge (fun j => (a j).natAbs) i)
      exact Rat.mul_le_mul_of_nonneg_right hle_a (weightedValHeight_nonneg hw (P i))
  have h12 : ((a k).natAbs : Rat) * weightedValHeight w (P k) ≤ (linfNorm a : Rat) * otherSum :=
    by grind
  refine ⟨h1, h12, ?_⟩
  intro hak hpos
  rw [rat_div_le_iff_le_mul hpos]
  have hak1 : (1 : Rat) ≤ ((a k).natAbs : Rat) := by
    have : 1 ≤ (a k).natAbs := by omega
    exact nat_le_rat_cast this
  have hge := Rat.mul_le_mul_of_nonneg_right hak1 (weightedValHeight_nonneg hw (P k))
  have : 1 * weightedValHeight w (P k) = weightedValHeight w (P k) := by grind
  grind

/-! ### Constructive Pigeonhole and Minkowski-Siegel Short-Relation Existence -/

def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: removeFirst a xs

theorem length_removeFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → (removeFirst a ys).length + 1 = ys.length
  | [], h => by cases h
  | x :: xs, h => by
    simp only [removeFirst]
    by_cases hxa : x = a
    · simp [hxa]
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hxa rfl)
      · simp only [hxa, ↓reduceIte, List.length_cons]
        have ih := length_removeFirst_of_mem a hmem
        omega

theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hab : b ≠ a) :
    ∀ {ys : List α}, b ∈ ys → b ∈ removeFirst a ys
  | [], h => by cases h
  | x :: xs, h => by
    simp only [removeFirst]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hab rfl)
      · exact hmem
    · simp only [hxa, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact List.Mem.head _
      · exact List.Mem.tail _ (mem_removeFirst_of_ne hab hmem)

theorem nodup_length_le_of_subset {β : Type} [DecidableEq β] :
    ∀ {xs ys : List β}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hx_not_mem, hnd_xs⟩
    have hx_in_ys : x ∈ ys := hsub x (List.Mem.head _)
    have hsub' : ∀ z ∈ xs, z ∈ removeFirst x ys := by
      intro z hz
      have hne : z ≠ x := fun heq => hx_not_mem (heq ▸ hz)
      exact mem_removeFirst_of_ne hne (hsub z (List.Mem.tail _ hz))
    have ih := nodup_length_le_of_subset hnd_xs hsub'
    have hlen := length_removeFirst_of_mem x hx_in_ys
    simp only [List.length_cons]
    omega

/-- **Constructive Finite-List Pigeonhole Principle:**
    If `xs` has no duplicates, `f` maps `xs` into `ys`, and `ys.length < xs.length`,
    then two distinct elements `x1 != x2` in `xs` collide under `f`. -/
theorem list_pigeonhole_collision {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hnd : xs.Nodup) (himg : ∀ x ∈ xs, f x ∈ ys) (hcard : ys.length < xs.length) :
    ∃ x₁ ∈ xs, ∃ x₂ ∈ xs, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  induction xs generalizing ys with
  | nil => simp at hcard
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not_mem, hnd_xs⟩
    by_cases hhit : ∃ x₂ ∈ xs, f x = f x₂
    · rcases hhit with ⟨x₂, hx₂, hfeq⟩
      have hne : x ≠ x₂ := fun heq => hx_not_mem (heq ▸ hx₂)
      exact ⟨x, List.Mem.head _, x₂, List.Mem.tail _ hx₂, hne, hfeq⟩
    · have hmiss : ∀ z ∈ xs, f z ≠ f x := by
        intro z hz heq
        exact hhit ⟨z, hz, heq.symm⟩
      have himg' : ∀ z ∈ xs, f z ∈ removeFirst (f x) ys := by
        intro z hz
        exact mem_removeFirst_of_ne (hmiss z hz) (himg z (List.Mem.tail _ hz))
      have hlen_ys := length_removeFirst_of_mem (f x) (himg x (List.Mem.head _))
      have hcard' : (removeFirst (f x) ys).length < xs.length := by
        simp only [List.length_cons] at hcard
        omega
      rcases ih hnd_xs himg' hcard' with ⟨x₁, hx₁, x₂, hx₂, hne, hfeq⟩
      exact ⟨x₁, List.Mem.tail _ hx₁, x₂, List.Mem.tail _ hx₂, hne, hfeq⟩

/-- Symmetric integer interval `[-B, ..., B]` of exact cardinality `2 * B + 1`. -/
def intBox1D : Nat → List Int
  | 0 => [0]
  | B + 1 => (-((B + 1 : Nat) : Int)) :: (((B + 1 : Nat) : Int) :: intBox1D B)

theorem length_intBox1D (B : Nat) : (intBox1D B).length = 2 * B + 1 := by
  induction B with
  | zero => rfl
  | succ k ih =>
    simp only [intBox1D, List.length_cons, ih]
    omega

theorem mem_intBox1D_iff (B : Nat) (x : Int) :
    x ∈ intBox1D B ↔ x.natAbs ≤ B := by
  induction B with
  | zero =>
    simp only [intBox1D, List.mem_singleton]
    omega
  | succ k ih =>
    simp only [intBox1D, List.mem_cons, ih]
    omega

theorem nodup_intBox1D (B : Nat) : (intBox1D B).Nodup := by
  induction B with
  | zero => simp [intBox1D]
  | succ k ih =>
    simp only [intBox1D, List.nodup_cons, List.mem_cons, mem_intBox1D_iff]
    refine ⟨?_, ?_, ih⟩
    · rintro (heq | hle) <;> omega
    · intro hle; omega

def consExpVec {n : Nat} (x : Int) (v : ExpVec n) : ExpVec (n + 1) :=
  Fin.cases x v

theorem consExpVec_inj {n : Nat} {x₁ x₂ : Int} {v₁ v₂ : ExpVec n}
    (h : consExpVec x₁ v₁ = consExpVec x₂ v₂) : x₁ = x₂ ∧ v₁ = v₂ := by
  constructor
  · have h0 := congrFun h 0
    simpa [consExpVec] using h0
  · funext i
    have hi := congrFun h i.succ
    simpa [consExpVec] using hi

def prodConsVecs {n : Nat} : List Int → List (ExpVec n) → List (ExpVec (n + 1))
  | [], _ => []
  | x :: xs, vs => vs.map (consExpVec x) ++ prodConsVecs xs vs

theorem length_prodConsVecs {n : Nat} (xs : List Int) (vs : List (ExpVec n)) :
    (prodConsVecs xs vs).length = xs.length * vs.length := by
  induction xs with
  | nil => simp [prodConsVecs]
  | cons x xs ih =>
    simp only [prodConsVecs, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul]
    omega

theorem mem_prodConsVecs {n : Nat} (xs : List Int) (vs : List (ExpVec n)) (w : ExpVec (n + 1)) :
    w ∈ prodConsVecs xs vs ↔ w 0 ∈ xs ∧ (fun i => w i.succ) ∈ vs := by
  induction xs with
  | nil => simp [prodConsVecs]
  | cons x xs ih =>
    simp only [prodConsVecs, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨h0, htail⟩)
      · refine ⟨Or.inl rfl, ?_⟩
        have : (fun i : Fin n => consExpVec x v i.succ) = v := by funext i; rfl
        rw [this]; exact hv
      · exact ⟨Or.inr h0, htail⟩
    · rintro ⟨rfl | h0, htail⟩
      · left
        refine ⟨fun i => w i.succ, htail, ?_⟩
        funext j
        rcases j with ⟨jv, hj⟩
        cases jv with
        | zero => rfl
        | succ j' => rfl
      · exact Or.inr ⟨h0, htail⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: as, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd_as⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hnd_as⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
    exact ha (hinj a' a heq ▸ ha')

theorem nodup_append_disjoint {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h2, _ => h2
  | a :: as, l₂, h1, h2, hdisj => by
    rcases List.nodup_cons.mp h1 with ⟨ha, h1_as⟩
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, nodup_append_disjoint h1_as h2 (fun x hx => hdisj x (List.Mem.tail _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h_in_as | h_in_l2
    · exact ha h_in_as
    · exact hdisj a (List.Mem.head _) h_in_l2

theorem nodup_prodConsVecs {n : Nat} {xs : List Int} {vs : List (ExpVec n)}
    (hxs : xs.Nodup) (hvs : vs.Nodup) : (prodConsVecs xs vs).Nodup := by
  induction xs with
  | nil => simp [prodConsVecs]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hxs with ⟨hx, hxs_tail⟩
    simp only [prodConsVecs]
    apply nodup_append_disjoint
    · exact nodup_map_inj (fun v₁ v₂ h => (consExpVec_inj h).2) hvs
    · exact ih hxs_tail
    · intro w hw1 hw2
      rcases List.mem_map.mp hw1 with ⟨v, _, rfl⟩
      have hw2' := (mem_prodConsVecs xs vs (consExpVec x v)).mp hw2
      exact hx hw2'.1

/-- Full `n`-dimensional integer hypercube `[-B, B]^n` of exact cardinality `(2 * B + 1)^n`. -/
def intBoxVecs : (n B : Nat) → List (ExpVec n)
  | 0, _ => [zeroVec 0]
  | n + 1, B => prodConsVecs (intBox1D B) (intBoxVecs n B)

theorem length_intBoxVecs (n B : Nat) :
    (intBoxVecs n B).length = (2 * B + 1) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intBoxVecs, length_prodConsVecs, length_intBox1D, ih, Nat.pow_succ]
    exact Nat.mul_comm (2 * B + 1) ((2 * B + 1) ^ k)

theorem nodup_intBoxVecs (n B : Nat) : (intBoxVecs n B).Nodup := by
  induction n with
  | zero =>
    simp [intBoxVecs]
  | succ k ih =>
    exact nodup_prodConsVecs (nodup_intBox1D B) ih

theorem mem_intBoxVecs_iff (n B : Nat) (v : ExpVec n) :
    v ∈ intBoxVecs n B ↔ linfNorm v ≤ B := by
  induction n with
  | zero =>
    simp only [intBoxVecs, List.mem_singleton, linfNorm, finMaxNat, Nat.zero_le, iff_true]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [intBoxVecs, mem_prodConsVecs, mem_intBox1D_iff, ih]
    unfold linfNorm
    simp only [finMaxNat, Nat.max_le]

/-- **Minkowski / Siegel Pigeonhole Short-Relation Existence Theorem:**
    Let `V : Fin n -> Fin r -> Int` be the `r = |S|` prime-valuation table of `n` coordinates
    inside height box `|v_p(x_i)| <= H`. Whenever `(2 * B + 1)^n > (2 * (n * B * H) + 1)^r`,
    two distinct vectors in `[-B, B]^n` collide on the valuation map, producing a nonzero
    multiplicative relation `a != 0` with `||a||_inf <= 2 * B` and
    `sum_{i=0}^{n-1} a_i * v_p(x_i) = 0` for all `p in Fin r`. -/
theorem minkowski_pigeonhole_short_relation
    {n r B H : Nat} (V : Fin n → ExpVec r)
    (hH : ∀ i : Fin n, ∀ p : Fin r, (V i p).natAbs ≤ H)
    (hslack : (2 * (n * B * H) + 1) ^ r < (2 * B + 1) ^ n) :
    ∃ a : ExpVec n,
      a ≠ zeroVec n ∧
      linfNorm a ≤ 2 * B ∧
      ∀ p : Fin r, finSumInt (fun i => a i * V i p) = 0 := by
  let evalMap : ExpVec n → ExpVec r := fun c p => finSumInt (fun i => c i * V i p)
  have himg : ∀ c ∈ intBoxVecs n B, evalMap c ∈ intBoxVecs r (n * B * H) := by
    intro c hc
    rw [mem_intBoxVecs_iff] at hc ⊢
    rw [linfNorm, finMaxNat_le_iff]
    intro p
    have hnorm := dotVec_abs_le_linf_mul_l1 c (fun i => V i p)
    have hl1 : l1Norm (fun i => V i p) ≤ n * H := by
      unfold l1Norm
      have hle := finSumNat_le_of_le (f := fun i => (V i p).natAbs)
        (g := fun _ => H) (fun i => hH i p)
      rw [finSumNat_const] at hle
      exact hle
    have hmul : linfNorm c * l1Norm (fun i => V i p) ≤ B * (n * H) :=
      Nat.mul_le_mul hc hl1
    have hcomm : B * (n * H) = n * B * H := by
      rw [← Nat.mul_assoc, Nat.mul_comm B n]
    rw [hcomm] at hmul
    exact Nat.le_trans hnorm hmul
  have hcard : (intBoxVecs r (n * B * H)).length < (intBoxVecs n B).length := by
    rw [length_intBoxVecs, length_intBoxVecs]
    exact hslack
  rcases list_pigeonhole_collision evalMap (nodup_intBoxVecs n B) himg hcard with
    ⟨c₁, hc₁, c₂, hc₂, hne, hfeq⟩
  refine ⟨subVec c₁ c₂, ne_zeroVec_of_ne hne,
    linfNorm_sub_le c₁ c₂ ((mem_intBoxVecs_iff n B c₁).mp hc₁) ((mem_intBoxVecs_iff n B c₂).mp hc₂),
    ?_⟩
  intro p
  have hp : evalMap c₁ p = evalMap c₂ p := congrFun hfeq p
  have hdiff : finSumInt (fun i => (c₁ i - c₂ i) * V i p) =
      evalMap c₁ p - evalMap c₂ p := dotVec_sub_left c₁ c₂ (fun i => V i p)
  unfold subVec
  rw [hdiff, hp]
  omega

/-- **Signed-Torus Minkowski Short-Relation Refinement:**
    Adding the `Z / 2Z` sign-parity bucket (`2 * (2 * n * B * H + 1)^r < (2 * B + 1)^n`)
    yields a nonzero short vector `||a||_inf <= 2 * B` with `prod_{i=0}^{n-1} x_i^{a_i} = +1`. -/
theorem minkowski_pigeonhole_signed_short_relation
    {n r B H : Nat} {ps : Fin r → Nat} (hps : ∀ j, 0 < ps j)
    (P : Fin n → SUnitCoord r)
    (hH : ∀ i : Fin n, boxValHeight (P i) ≤ H)
    (hslack : 2 * ((2 * (n * B * H) + 1) ^ r) < (2 * B + 1) ^ n) :
    ∃ a : ExpVec n,
      a ≠ zeroVec n ∧
      linfNorm a ≤ 2 * B ∧
      (∀ p : Fin r, finSumInt (fun i => a i * (P i).val p) = 0) ∧
      signParitySum P a % 2 = 0 ∧
      evalMonomial (fun i => evalSUnit ps (P i)) a = 1 := by
  let baseBox := intBoxVecs r (n * B * H)
  let signedBox : List (Bool × ExpVec r) :=
    baseBox.map (fun y => (false, y)) ++ baseBox.map (fun y => (true, y))
  let evalSigned : ExpVec n → Bool × ExpVec r :=
    fun c => (decide (signParitySum P c % 2 ≠ 0), fun p => finSumInt (fun i => c i * (P i).val p))
  have himg : ∀ c ∈ intBoxVecs n B, evalSigned c ∈ signedBox := by
    intro c hc
    rw [mem_intBoxVecs_iff] at hc
    have hy : (fun p => finSumInt (fun i => c i * (P i).val p)) ∈ baseBox := by
      rw [mem_intBoxVecs_iff, linfNorm, finMaxNat_le_iff]
      intro p
      have hnorm := dotVec_abs_le_linf_mul_l1 c (fun i => (P i).val p)
      have hl1 : l1Norm (fun i => (P i).val p) ≤ n * H := by
        unfold l1Norm
        have hle := finSumNat_le_of_le (f := fun i => ((P i).val p).natAbs)
          (g := fun _ => H) (fun i =>
            Nat.le_trans (finMaxNat_ge (fun q => ((P i).val q).natAbs) p) (hH i))
        rw [finSumNat_const] at hle; exact hle
      have hmul : linfNorm c * l1Norm (fun i => (P i).val p) ≤ B * (n * H) :=
        Nat.mul_le_mul hc hl1
      have hcomm : B * (n * H) = n * B * H := by rw [← Nat.mul_assoc, Nat.mul_comm B n]
      rw [hcomm] at hmul
      exact Nat.le_trans hnorm hmul
    simp only [signedBox, List.mem_append, List.mem_map, evalSigned]
    cases decide (signParitySum P c % 2 ≠ 0)
    · exact Or.inl ⟨_, hy, rfl⟩
    · exact Or.inr ⟨_, hy, rfl⟩
  have hlen : signedBox.length = 2 * ((2 * (n * B * H) + 1) ^ r) := by
    simp only [signedBox, List.length_append, List.length_map, baseBox, length_intBoxVecs]
    omega
  have hcard : signedBox.length < (intBoxVecs n B).length := by
    rw [hlen, length_intBoxVecs]; exact hslack
  rcases list_pigeonhole_collision evalSigned (nodup_intBoxVecs n B) himg hcard with
    ⟨c₁, hc₁, c₂, hc₂, hne, hfeq⟩
  have hfst : decide (signParitySum P c₁ % 2 ≠ 0) = decide (signParitySum P c₂ % 2 ≠ 0) :=
    congrArg Prod.fst hfeq
  have hsnd := congrArg Prod.snd hfeq
  have horth : ∀ p : Fin r, finSumInt (fun i => subVec c₁ c₂ i * (P i).val p) = 0 := by
    intro p
    have hp : (finSumInt fun i => c₁ i * (P i).val p) =
        (finSumInt fun i => c₂ i * (P i).val p) := congrFun hsnd p
    have hdiff : finSumInt (fun i => subVec c₁ c₂ i * (P i).val p) =
        finSumInt (fun i => c₁ i * (P i).val p) -
        finSumInt (fun i => c₂ i * (P i).val p) := dotVec_sub_left c₁ c₂ (fun i => (P i).val p)
    rw [hdiff, hp]; omega
  have hsign_sub : signParitySum P (subVec c₁ c₂) = signParitySum P c₁ - signParitySum P c₂ := by
    unfold signParitySum subVec
    rw [← finSumInt_sub]
    apply finSumInt_congr
    intro i; cases (P i).neg <;> simp
  have hpar : signParitySum P (subVec c₁ c₂) % 2 = 0 := by
    rw [hsign_sub]
    by_cases h1 : signParitySum P c₁ % 2 ≠ 0 <;> by_cases h2 : signParitySum P c₂ % 2 ≠ 0
    · omega
    · simp [h1, h2] at hfst
    · simp [h1, h2] at hfst
    · omega
  refine ⟨subVec c₁ c₂, ne_zeroVec_of_ne hne,
    linfNorm_sub_le c₁ c₂ ((mem_intBoxVecs_iff n B c₁).mp hc₁) ((mem_intBoxVecs_iff n B c₂).mp hc₂),
    horth, hpar, multiplicative_relation_of_valuation_and_sign_orthog hps P _ horth hpar⟩

/-! ## Section 4: Pillar II.B - Unconditional `{2, 3}`-Unit Descent (`x + y = 1`) and 2-Relation `G_m^3` Certificates -/

/-- No odd integer `d >= 3` divides any power of `2` (`2^c`). -/
theorem odd_gt_one_not_dvd_pow2 {d : Nat} (hd3 : 3 ≤ d) (hodd : d % 2 = 1) :
    ∀ c : Nat, ¬ (d ∣ 2 ^ c)
  | 0 => by
    rintro ⟨q, hq⟩
    cases q with
    | zero => simp at hq
    | succ q' =>
      have : 3 ≤ d * (q' + 1) := by
        rw [Nat.mul_succ]; omega
      omega
  | c + 1 => by
    rintro ⟨q, hq⟩
    rw [Nat.pow_succ, Nat.mul_comm _ 2] at hq
    have hq_even : q % 2 = 0 := by
      have hm : (d * q) % 2 = (2 * 2 ^ c) % 2 := by rw [← hq]
      rw [Nat.mul_mod, hodd] at hm
      omega
    have hq_eq : q = 2 * (q / 2) := by omega
    rw [hq_eq, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc] at hq
    have hcancel : 2 ^ c = d * (q / 2) := by omega
    exact odd_gt_one_not_dvd_pow2 hd3 hodd c ⟨q / 2, hcancel⟩

theorem pow3_add_one_mod8 : ∀ b : Nat, (3 ^ b + 1) % 8 = 2 ∨ (3 ^ b + 1) % 8 = 4
  | 0 => Or.inl rfl
  | b + 1 => by
    rw [Nat.pow_succ]
    rcases pow3_add_one_mod8 b with h2 | h4
    · right; omega
    · left; omega

/-- **Levi ben Gerson Theorem I (1343):**
    Across all `a, b in Nat`, `3^b + 1 = 2^a` iff `(a, b) = (1, 0)` or `(a, b) = (2, 1)`. -/
theorem levi_ben_gerson_three_add_one (a b : Nat) :
    3 ^ b + 1 = 2 ^ a ↔ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
  constructor
  · intro heq
    match a with
    | 0 =>
      have : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
      omega
    | 1 =>
      have h3b : 3 ^ b = 1 := by omega
      cases b with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ b' =>
        have : 1 ≤ 3 ^ b' := Nat.one_le_pow b' 3 (by decide)
        rw [Nat.pow_succ] at h3b; omega
    | 2 =>
      have h3b : 3 ^ b = 3 := by omega
      match b with
      | 0 => omega
      | 1 => exact Or.inr ⟨rfl, rfl⟩
      | b' + 2 =>
        have : 1 ≤ 3 ^ b' := Nat.one_le_pow b' 3 (by decide)
        rw [Nat.pow_succ, Nat.pow_succ] at h3b; omega
    | a' + 3 =>
      exfalso
      have hdiv8 : (2 ^ (a' + 3)) % 8 = 0 := by
        have : 2 ^ (a' + 3) = 2 ^ a' * 8 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
        rw [this]; omega
      rw [← heq] at hdiv8
      rcases pow3_add_one_mod8 b with h2 | h4 <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

theorem pow3_mod16_cycle :
    ∀ b : Nat,
      3 ^ b % 16 =
        if b % 4 = 0 then 1
        else if b % 4 = 1 then 3
        else if b % 4 = 2 then 9
        else 11
  | 0 => rfl
  | b + 1 => by
    have ih := pow3_mod16_cycle b
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h0 : b % 4 = 0
    · have hb1 : (b + 1) % 4 = 1 := by omega
      have hn0 : ¬ ((b + 1) % 4 = 0) := by omega
      rw [ite_true_eq h0, ite_false_eq hn0, ite_true_eq hb1]
    · by_cases h1 : b % 4 = 1
      · have hb1 : (b + 1) % 4 = 2 := by omega
        have hn0 : ¬ ((b + 1) % 4 = 0) := by omega
        have hn1 : ¬ ((b + 1) % 4 = 1) := by omega
        rw [ite_false_eq h0, ite_true_eq h1, ite_false_eq hn0, ite_false_eq hn1, ite_true_eq hb1]
      · by_cases h2 : b % 4 = 2
        · have hb1 : (b + 1) % 4 = 3 := by omega
          have hn0 : ¬ ((b + 1) % 4 = 0) := by omega
          have hn1 : ¬ ((b + 1) % 4 = 1) := by omega
          have hn2 : ¬ ((b + 1) % 4 = 2) := by omega
          rw [ite_false_eq h0, ite_false_eq h1, ite_true_eq h2, ite_false_eq hn0, ite_false_eq hn1, ite_false_eq hn2]
        · have hb1 : (b + 1) % 4 = 0 := by omega
          rw [ite_false_eq h0, ite_false_eq h1, ite_false_eq h2, ite_true_eq hb1]

/-- **Levi ben Gerson Theorem II (1343):**
    Across all `a, b in Nat`, `2^a + 1 = 3^b` iff `(a, b) = (1, 1)` or `(a, b) = (3, 2)`. -/
theorem levi_ben_gerson_two_add_one (a b : Nat) :
    2 ^ a + 1 = 3 ^ b ↔ (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by
  constructor
  · intro heq
    match a with
    | 0 =>
      have : 2 ^ 0 + 1 = 2 := rfl
      cases b with
      | zero => omega
      | succ b' =>
        have : 1 ≤ 3 ^ b' := Nat.one_le_pow b' 3 (by decide)
        rw [Nat.pow_succ] at heq; omega
    | 1 =>
      have h3b : 3 ^ b = 3 := by
        have : 2 ^ 1 + 1 = 3 := rfl
        omega
      match b with
      | 0 => omega
      | 1 => exact Or.inl ⟨rfl, rfl⟩
      | b' + 2 =>
        have : 1 ≤ 3 ^ b' := Nat.one_le_pow b' 3 (by decide)
        rw [Nat.pow_succ, Nat.pow_succ] at h3b; omega
    | 2 =>
      have h5 : 3 ^ b = 5 := by
        have : 2 ^ 2 + 1 = 5 := rfl
        omega
      match b with
      | 0 | 1 => omega
      | b' + 2 =>
        have : 1 ≤ 3 ^ b' := Nat.one_le_pow b' 3 (by decide)
        rw [Nat.pow_succ, Nat.pow_succ] at h5; omega
    | 3 =>
      have h3b : 3 ^ b = 9 := by
        have : 2 ^ 3 + 1 = 9 := rfl
        omega
      match b with
      | 0 | 1 => omega
      | 2 => exact Or.inr ⟨rfl, rfl⟩
      | b' + 3 =>
        have : 1 ≤ 3 ^ b' := Nat.one_le_pow b' 3 (by decide)
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at h3b; omega
    | a' + 4 =>
      exfalso
      have hmod16 : 3 ^ b % 16 = 1 := by
        have : 2 ^ (a' + 4) = 2 ^ a' * 16 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
        rw [← heq, this]; omega
      have hcyc := pow3_mod16_cycle b
      rw [hmod16] at hcyc
      have hb_even : b % 2 = 0 := by
        by_cases h0 : b % 4 = 0
        · omega
        · rw [ite_false_eq h0] at hcyc
          by_cases h1 : b % 4 = 1
          · rw [ite_true_eq h1] at hcyc; omega
          · rw [ite_false_eq h1] at hcyc
            by_cases h2 : b % 4 = 2
            · rw [ite_true_eq h2] at hcyc; omega
            · rw [ite_false_eq h2] at hcyc; omega
      let m := b / 2
      have hb_eq : b = 2 * m := by omega
      have hm_pos : 1 ≤ m := by
        by_cases hm0 : m = 0
        · have : b = 0 := by omega
          subst this
          have : 1 ≤ 2 ^ a' := Nat.one_le_pow a' 2 (by decide)
          have : 16 ≤ 2 ^ (a' + 4) := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
          omega
        · omega
      let X := 3 ^ m
      have hX_ge : 3 ≤ X := by
        dsimp only [X]
        cases hm_eq : m with
        | zero => omega
        | succ m' =>
          have : 1 ≤ 3 ^ m' := Nat.one_le_pow m' 3 (by decide)
          rw [Nat.pow_succ]; omega
      have hX_sq : X * X = 3 ^ b := by
        dsimp only [X]
        have h2m : 2 * m = m + m := by omega
        rw [hb_eq, h2m, Nat.pow_add]
      have hfac : (X - 1) * (X + 1) = 2 ^ (a' + 4) := by
        have hsq_id : (X - 1) * (X + 1) + 1 = X * X := by
          have h1 : (X - 1) * (X + 1) = (X - 1) * X + (X - 1) := Nat.mul_succ (X - 1) X
          have h2 : (X - 1) * X + X = X * X := by
            have hsm := Nat.succ_mul (X - 1) X
            change (X - 1 + 1) * X = (X - 1) * X + X at hsm
            have hx : X - 1 + 1 = X := by omega
            rw [hx] at hsm; exact hsm.symm
          omega
        omega
      have hX_odd : X % 2 = 1 := by
        dsimp only [X]
        have h3odd : ∀ k : Nat, 3 ^ k % 2 = 1 := by
          intro k; induction k with
          | zero => rfl
          | succ k' ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
        exact h3odd m
      let Y := (X - 1) / 2
      have hX_Y : X = 2 * Y + 1 := by omega
      have hY_ge : 1 ≤ Y := by omega
      have hY_prod : Y * (Y + 1) = 2 ^ (a' + 2) := by
        have lhs_eq : (X - 1) * (X + 1) = 4 * (Y * (Y + 1)) := by
          have hx1 : X - 1 = 2 * Y := by omega
          have hx2 : X + 1 = 2 * (Y + 1) := by omega
          rw [hx1, hx2]
          calc (2 * Y) * (2 * (Y + 1))
            _ = 2 * (Y * (2 * (Y + 1))) := Nat.mul_assoc 2 Y _
            _ = 2 * ((Y * 2) * (Y + 1)) := by rw [Nat.mul_assoc Y 2]
            _ = 2 * ((2 * Y) * (Y + 1)) := by rw [Nat.mul_comm Y 2]
            _ = 2 * (2 * (Y * (Y + 1))) := by rw [Nat.mul_assoc 2 Y]
            _ = 4 * (Y * (Y + 1)) := by omega
        have rhs_eq : 2 ^ (a' + 4) = 4 * 2 ^ (a' + 2) := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        omega
      by_cases hY1 : Y = 1
      · rw [hY1] at hY_prod
        have : 1 ≤ 2 ^ a' := Nat.one_le_pow a' 2 (by decide)
        have : 4 ≤ 2 ^ (a' + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        omega
      · have hY2 : 2 ≤ Y := by omega
        by_cases hYodd : Y % 2 = 1
        · have hY3 : 3 ≤ Y := by omega
          exact odd_gt_one_not_dvd_pow2 hY3 hYodd (a' + 2) ⟨Y + 1, hY_prod.symm⟩
        · have hY1odd : (Y + 1) % 2 = 1 := by omega
          have hY1_ge3 : 3 ≤ Y + 1 := by omega
          rw [Nat.mul_comm] at hY_prod
          exact odd_gt_one_not_dvd_pow2 hY1_ge3 hY1odd (a' + 2) ⟨Y, hY_prod.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

/-- **Complete Coprime Positive `{2, 3}`-Integer Sum Classification:**
    For all `A1, B1, A2, B2, A3, B3 in Nat` with `min(A1, A2, A3) = 0` and
    `min(B1, B2, B3) = 0`, `2^A1 * 3^B1 + 2^A2 * 3^B2 = 2^A3 * 3^B3` holds iff
    `(2^A1 * 3^B1, 2^A2 * 3^B2, 2^A3 * 3^B3)` is one of the 7 ordered coprime triples:
    `(1, 1, 2), (1, 2, 3), (2, 1, 3), (1, 3, 4), (3, 1, 4), (1, 8, 9), (8, 1, 9)`. -/
theorem coprime_sunit23_nat_triples (A₁ B₁ A₂ B₂ A₃ B₃ : Nat)
    (hmin2 : A₁ = 0 ∨ A₂ = 0 ∨ A₃ = 0)
    (hmin3 : B₁ = 0 ∨ B₂ = 0 ∨ B₃ = 0)
    (hsum : 2 ^ A₁ * 3 ^ B₁ + 2 ^ A₂ * 3 ^ B₂ = 2 ^ A₃ * 3 ^ B₃) :
    let U := 2 ^ A₁ * 3 ^ B₁
    let V := 2 ^ A₂ * 3 ^ B₂
    let W := 2 ^ A₃ * 3 ^ B₃
    (U = 1 ∧ V = 1 ∧ W = 2) ∨
    (U = 1 ∧ V = 2 ∧ W = 3) ∨
    (U = 2 ∧ V = 1 ∧ W = 3) ∨
    (U = 1 ∧ V = 3 ∧ W = 4) ∨
    (U = 3 ∧ V = 1 ∧ W = 4) ∨
    (U = 1 ∧ V = 8 ∧ W = 9) ∨
    (U = 8 ∧ V = 1 ∧ W = 9) := by
  intro U V W
  have hpow3_odd : ∀ b : Nat, 3 ^ b % 2 = 1 := by
    intro b; induction b with
    | zero => rfl
    | succ b' ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hpow2_mod3 : ∀ a : Nat, 2 ^ a % 3 = 1 ∨ 2 ^ a % 3 = 2 := by
    intro a; induction a with
    | zero => exact Or.inl rfl
    | succ a' ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with h1 | h2
      · right; omega
      · left; omega
  have heven_pow : ∀ a b : Nat, 0 < a → (2 ^ a * 3 ^ b) % 2 = 0 := by
    intro a b ha
    cases a with
    | zero => omega
    | succ a' => rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]; omega
  have hdiv3_pow : ∀ a b : Nat, 0 < b → (2 ^ a * 3 ^ b) % 3 = 0 := by
    intro a b hb
    cases b with
    | zero => omega
    | succ b' =>
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
  -- At least two of (A1, A2, A3) vanish by 2-adic parity
  have htwoA : (A₁ = 0 ∧ A₂ = 0) ∨ (A₁ = 0 ∧ A₃ = 0) ∨ (A₂ = 0 ∧ A₃ = 0) := by
    by_cases hA1 : A₁ = 0
    · by_cases hA2 : A₂ = 0
      · exact Or.inl ⟨hA1, hA2⟩
      · by_cases hA3 : A₃ = 0
        · exact Or.inr (Or.inl ⟨hA1, hA3⟩)
        · exfalso
          have hm1 : U % 2 = 1 := by dsimp [U]; rw [hA1]; simp [hpow3_odd]
          have hm2 : V % 2 = 0 := heven_pow A₂ B₂ (by omega)
          have hm3 : W % 2 = 0 := heven_pow A₃ B₃ (by omega)
          have : (U + V) % 2 = W % 2 := by dsimp [U, V, W]; rw [hsum]
          omega
    · by_cases hA2 : A₂ = 0
      · by_cases hA3 : A₃ = 0
        · exact Or.inr (Or.inr ⟨hA2, hA3⟩)
        · exfalso
          have hm1 : U % 2 = 0 := heven_pow A₁ B₁ (by omega)
          have hm2 : V % 2 = 1 := by dsimp [V]; rw [hA2]; simp [hpow3_odd]
          have hm3 : W % 2 = 0 := heven_pow A₃ B₃ (by omega)
          have : (U + V) % 2 = W % 2 := by dsimp [U, V, W]; rw [hsum]
          omega
      · rcases hmin2 with rfl | rfl | hA3
        · exact False.elim (hA1 rfl)
        · exact False.elim (hA2 rfl)
        · exfalso
          have hm1 : U % 2 = 0 := heven_pow A₁ B₁ (by omega)
          have hm2 : V % 2 = 0 := heven_pow A₂ B₂ (by omega)
          have hm3 : W % 2 = 1 := by dsimp [W]; rw [hA3]; simp [hpow3_odd]
          have : (U + V) % 2 = W % 2 := by dsimp [U, V, W]; rw [hsum]
          omega
  -- Symmetrically at least two of (B1, B2, B3) vanish mod 3
  have htwoB : (B₁ = 0 ∧ B₂ = 0) ∨ (B₁ = 0 ∧ B₃ = 0) ∨ (B₂ = 0 ∧ B₃ = 0) := by
    by_cases hB1 : B₁ = 0
    · by_cases hB2 : B₂ = 0
      · exact Or.inl ⟨hB1, hB2⟩
      · by_cases hB3 : B₃ = 0
        · exact Or.inr (Or.inl ⟨hB1, hB3⟩)
        · exfalso
          have hm1 : U % 3 = 1 ∨ U % 3 = 2 := by dsimp [U]; rw [hB1, Nat.pow_zero, Nat.mul_one]; exact hpow2_mod3 A₁
          have hm2 : V % 3 = 0 := hdiv3_pow A₂ B₂ (by omega)
          have hm3 : W % 3 = 0 := hdiv3_pow A₃ B₃ (by omega)
          have : (U + V) % 3 = W % 3 := by dsimp [U, V, W]; rw [hsum]
          rcases hm1 with h | h <;> omega
    · by_cases hB2 : B₂ = 0
      · by_cases hB3 : B₃ = 0
        · exact Or.inr (Or.inr ⟨hB2, hB3⟩)
        · exfalso
          have hm1 : U % 3 = 0 := hdiv3_pow A₁ B₁ (by omega)
          have hm2 : V % 3 = 1 ∨ V % 3 = 2 := by dsimp [V]; rw [hB2, Nat.pow_zero, Nat.mul_one]; exact hpow2_mod3 A₂
          have hm3 : W % 3 = 0 := hdiv3_pow A₃ B₃ (by omega)
          have : (U + V) % 3 = W % 3 := by dsimp [U, V, W]; rw [hsum]
          rcases hm2 with h | h <;> omega
      · rcases hmin3 with rfl | rfl | hB3
        · exact False.elim (hB1 rfl)
        · exact False.elim (hB2 rfl)
        · exfalso
          have hm1 : U % 3 = 0 := hdiv3_pow A₁ B₁ (by omega)
          have hm2 : V % 3 = 0 := hdiv3_pow A₂ B₂ (by omega)
          have hm3 : W % 3 = 1 ∨ W % 3 = 2 := by dsimp [W]; rw [hB3, Nat.pow_zero, Nat.mul_one]; exact hpow2_mod3 A₃
          have : (U + V) % 3 = W % 3 := by dsimp [U, V, W]; rw [hsum]
          rcases hm3 with h | h <;> omega
  have hU_pos : 1 ≤ U := Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
  have hV_pos : 1 ≤ V := Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
  rcases htwoA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases htwoB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- U = 1, V = 1, W = 2^A3 * 3^B3 -> W = 2
    have hU : U = 1 := rfl
    have hV : V = 1 := rfl
    have hW : W = 2 := by change U + V = W at hsum; omega
    exact Or.inl ⟨hU, hV, hW⟩
  · -- U = 1, V = 3^B2, W = 2^A3 -> 3^B2 + 1 = 2^A3
    have hU : U = 1 := rfl
    have hV : V = 3 ^ B₂ := by simp [V]
    have hW : W = 2 ^ A₃ := by simp [W]
    have hlbg : 3 ^ B₂ + 1 = 2 ^ A₃ := by change U + V = W at hsum; omega
    rcases (levi_ben_gerson_three_add_one A₃ B₂).mp hlbg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hU, by simp [hV], by simp [hW]⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hU, by simp [hV], by simp [hW]⟩)))
  · -- U = 3^B1, V = 1, W = 2^A3 -> 3^B1 + 1 = 2^A3
    have hU : U = 3 ^ B₁ := by simp [U]
    have hV : V = 1 := rfl
    have hW : W = 2 ^ A₃ := by simp [W]
    have hlbg : 3 ^ B₁ + 1 = 2 ^ A₃ := by change U + V = W at hsum; omega
    rcases (levi_ben_gerson_three_add_one A₃ B₁).mp hlbg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by simp [hU], hV, by simp [hW]⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hU], hV, by simp [hW]⟩))))
  · -- U = 1, V = 2^A2, W = 3^B3 -> 2^A2 + 1 = 3^B3
    have hU : U = 1 := rfl
    have hV : V = 2 ^ A₂ := by simp [V]
    have hW : W = 3 ^ B₃ := by simp [W]
    have hlbg : 2 ^ A₂ + 1 = 3 ^ B₃ := by change U + V = W at hsum; omega
    rcases (levi_ben_gerson_two_add_one A₂ B₃).mp hlbg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hU, by simp [hV], by simp [hW]⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hU, by simp [hV], by simp [hW]⟩)))))
  · -- U = 1, V = 2^A2 * 3^B2, W = 1 -> 1 + V = 1 impossible
    have hU : U = 1 := rfl
    have hW : W = 1 := rfl
    change U + V = W at hsum; omega
  · -- U = 3^B1, V = 2^A2, W = 1 -> U + V = 1 impossible
    have hW : W = 1 := rfl
    change U + V = W at hsum; omega
  · -- U = 2^A1, V = 1, W = 3^B3 -> 2^A1 + 1 = 3^B3
    have hU : U = 2 ^ A₁ := by simp [U]
    have hV : V = 1 := rfl
    have hW : W = 3 ^ B₃ := by simp [W]
    have hlbg : 2 ^ A₁ + 1 = 3 ^ B₃ := by change U + V = W at hsum; omega
    rcases (levi_ben_gerson_two_add_one A₁ B₃).mp hlbg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by simp [hU], hV, by simp [hW]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [hU], hV, by simp [hW]⟩)))))
  · -- U = 2^A1, V = 3^B2, W = 1 -> impossible
    have hW : W = 1 := rfl
    change U + V = W at hsum; omega
  · -- U = 2^A1 * 3^B1, V = 1, W = 1 -> impossible
    have hV : V = 1 := rfl
    have hW : W = 1 := rfl
    change U + V = W at hsum; omega

def primes23 : Fin 2 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3

theorem primes23_pos : ∀ j : Fin 2, 0 < primes23 j
  | ⟨0, _⟩ => by change 0 < 2; omega
  | ⟨1, _⟩ => by change 0 < 3; omega

def mkSUnit23 (neg : Bool) (a b : Int) : SUnitCoord 2 :=
  ⟨neg, fun j => if j.val = 0 then a else b⟩

def evalSUnit23 (u : SUnitCoord 2) : Rat :=
  evalSUnit primes23 u

theorem evalSUnit23_eq (u : SUnitCoord 2) :
    evalSUnit23 u = signToRat u.neg * zpowRat 2 (u.val 0) * zpowRat 3 (u.val 1) := by
  change signToRat u.neg * (zpowRat 2 (u.val 0) * (zpowRat 3 (u.val 1) * 1)) = _
  grind

theorem evalSUnit23_mk (neg : Bool) (a b : Int) :
    evalSUnit23 (mkSUnit23 neg a b) = signToRat neg * zpowRat 2 a * zpowRat 3 b := by
  rw [evalSUnit23_eq]
  rfl

theorem ratPow2_eq_nat : ∀ k : Nat, ratPow 2 k = ((2 ^ k : Nat) : Rat)
  | 0 => rfl
  | k + 1 => by simp only [ratPow, ratPow2_eq_nat k, Nat.pow_succ, nat_mul_rat_cast]; grind

theorem ratPow3_eq_nat : ∀ k : Nat, ratPow 3 k = ((3 ^ k : Nat) : Rat)
  | 0 => rfl
  | k + 1 => by simp only [ratPow, ratPow3_eq_nat k, Nat.pow_succ, nat_mul_rat_cast]; grind

/-- Unique prime-exponent representation for `{2, 3}`: `2^A * 3^B = 2^C * 3^D` in `Nat`
    implies `A = C` and `B = D`. -/
theorem pow2_mul_pow3_inj :
    ∀ A B C D : Nat, 2 ^ A * 3 ^ B = 2 ^ C * 3 ^ D → A = C ∧ B = D
  | 0, 0, 0, 0, _ => ⟨rfl, rfl⟩
  | A + 1, B, C + 1, D, h => by
    rw [Nat.pow_succ 2 A, Nat.pow_succ 2 C] at h
    have h2 : 2 * (2 ^ A * 3 ^ B) = 2 * (2 ^ C * 3 ^ D) := by
      calc 2 * (2 ^ A * 3 ^ B)
        _ = (2 * 2 ^ A) * 3 ^ B := (Nat.mul_assoc 2 _ _).symm
        _ = (2 ^ A * 2) * 3 ^ B := by rw [Nat.mul_comm 2 (2 ^ A)]
        _ = (2 ^ C * 2) * 3 ^ D := h
        _ = (2 * 2 ^ C) * 3 ^ D := by rw [Nat.mul_comm (2 ^ C) 2]
        _ = 2 * (2 ^ C * 3 ^ D) := Nat.mul_assoc 2 _ _
    have h' : 2 ^ A * 3 ^ B = 2 ^ C * 3 ^ D := by omega
    rcases pow2_mul_pow3_inj A B C D h' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | 0, B + 1, 0, D + 1, h => by
    simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
    have h' : 1 * 3 ^ B = 1 * 3 ^ D := by omega
    rcases pow2_mul_pow3_inj 0 B 0 D h' with ⟨_, rfl⟩
    exact ⟨rfl, rfl⟩
  | 0, 0, 0, D + 1, h => by
    have : 1 ≤ 3 ^ D := Nat.one_le_pow D 3 (by decide)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h; omega
  | 0, B + 1, 0, 0, h => by
    have : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by decide)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h; omega
  | A + 1, B, 0, D, h => by
    exfalso
    have hodd : ∀ k : Nat, 3 ^ k % 2 = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hlhs : (2 ^ (A + 1) * 3 ^ B) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]; omega
    have hrhs : (2 ^ 0 * 3 ^ D) % 2 = 1 := by simp [hodd]
    omega
  | 0, B, C + 1, D, h => by
    exfalso
    have hodd : ∀ k : Nat, 3 ^ k % 2 = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have hrhs : (2 ^ (C + 1) * 3 ^ D) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]; omega
    have hlhs : (2 ^ 0 * 3 ^ B) % 2 = 1 := by simp [hodd]
    omega

theorem evalSUnit23_inj {u₁ u₂ : SUnitCoord 2} (heq : evalSUnit23 u₁ = evalSUnit23 u₂) :
    u₁ = u₂ := by
  rw [evalSUnit23_eq, evalSUnit23_eq] at heq
  have hpos2 : ∀ e : Int, 0 < zpowRat 2 e := by
    intro e; unfold zpowRat; split
    · exact ratPow_pos (by grind) _
    · exact rat_div_pos (by grind) (ratPow_pos (by grind) _)
  have hpos3 : ∀ e : Int, 0 < zpowRat 3 e := by
    intro e; unfold zpowRat; split
    · exact ratPow_pos (by grind) _
    · exact rat_div_pos (by grind) (ratPow_pos (by grind) _)
  have hp1 : 0 < zpowRat 2 (u₁.val 0) * zpowRat 3 (u₁.val 1) :=
    Rat.mul_pos (hpos2 _) (hpos3 _)
  have hp2 : 0 < zpowRat 2 (u₂.val 0) * zpowRat 3 (u₂.val 1) :=
    Rat.mul_pos (hpos2 _) (hpos3 _)
  have hneg_eq : u₁.neg = u₂.neg := by
    cases h1 : u₁.neg <;> cases h2 : u₂.neg
    · rfl
    · rw [h1, h2] at heq; dsimp [signToRat] at heq; grind
    · rw [h1, h2] at heq; dsimp [signToRat] at heq; grind
    · rfl
  have hmag : zpowRat 2 (u₁.val 0) * zpowRat 3 (u₁.val 1) =
      zpowRat 2 (u₂.val 0) * zpowRat 3 (u₂.val 1) := by
    rw [hneg_eq] at heq
    have hs := signToRat_ne_zero u₂.neg
    grind
  let m₂ : Int := min 0 (min (u₁.val 0) (u₂.val 0))
  let m₃ : Int := min 0 (min (u₁.val 1) (u₂.val 1))
  let A₁ : Nat := (u₁.val 0 - m₂).toNat
  let A₂ : Nat := (u₂.val 0 - m₂).toNat
  let B₁ : Nat := (u₁.val 1 - m₃).toNat
  let B₂ : Nat := (u₂.val 1 - m₃).toNat
  have hscale2 : ∀ e : Int, m₂ ≤ e →
      zpowRat 2 e * zpowRat 2 (-m₂) = ratPow 2 (e - m₂).toNat := by
    intro e _
    rw [← zpowRat_add (by grind)]
    have : e + (-m₂) = ((e - m₂).toNat : Int) := by omega
    rw [this, zpowRat_ofNat]
  have hscale3 : ∀ e : Int, m₃ ≤ e →
      zpowRat 3 e * zpowRat 3 (-m₃) = ratPow 3 (e - m₃).toNat := by
    intro e _
    rw [← zpowRat_add (by grind)]
    have : e + (-m₃) = ((e - m₃).toNat : Int) := by omega
    rw [this, zpowRat_ofNat]
  have hmul : (zpowRat 2 (u₁.val 0) * zpowRat 2 (-m₂)) * (zpowRat 3 (u₁.val 1) * zpowRat 3 (-m₃)) =
      (zpowRat 2 (u₂.val 0) * zpowRat 2 (-m₂)) * (zpowRat 3 (u₂.val 1) * zpowRat 3 (-m₃)) := by
    grind
  rw [hscale2 _ (by omega), hscale2 _ (by omega), hscale3 _ (by omega), hscale3 _ (by omega)] at hmul
  change ratPow 2 A₁ * ratPow 3 B₁ = ratPow 2 A₂ * ratPow 3 B₂ at hmul
  rw [ratPow2_eq_nat A₁, ratPow3_eq_nat B₁, ratPow2_eq_nat A₂, ratPow3_eq_nat B₂,
      ← nat_mul_rat_cast, ← nat_mul_rat_cast] at hmul
  have hnat_eq : 2 ^ A₁ * 3 ^ B₁ = 2 ^ A₂ * 3 ^ B₂ := by exact_mod_cast hmul
  rcases pow2_mul_pow3_inj A₁ B₁ A₂ B₂ hnat_eq with ⟨hA, hB⟩
  have hv0 : u₁.val 0 = u₂.val 0 := by omega
  have hv1 : u₁.val 1 = u₂.val 1 := by omega
  cases u₁; cases u₂
  simp only [SUnitCoord.mk.injEq] at hneg_eq hv0 hv1 ⊢
  refine ⟨hneg_eq, ?_⟩
  funext j
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact hv0
  | 1, _ => exact hv1
  | jv + 2, hj => omega

/-- The 7 positive `{2, 3}`-unit solutions `(x, y)` to `x + y = 1`. -/
def positiveSUnit23Solutions : List (Rat × Rat) :=
  [(1 / 2, 1 / 2),
   (1 / 3, 2 / 3), (2 / 3, 1 / 3),
   (1 / 4, 3 / 4), (3 / 4, 1 / 4),
   (1 / 9, 8 / 9), (8 / 9, 1 / 9)]

/-- The 21 signed `{2, 3}`-unit solutions `(x, y) in (+- 2^Z * 3^Z)^2` to `x + y = 1`. -/
def signedSUnit23Solutions : List (Rat × Rat) :=
  [(1 / 2, 1 / 2), (2, -1), (-1, 2),
   (1 / 3, 2 / 3), (2 / 3, 1 / 3), (3, -2), (-2, 3), (-1 / 2, 3 / 2), (3 / 2, -1 / 2),
   (1 / 4, 3 / 4), (3 / 4, 1 / 4), (4, -3), (-3, 4), (-1 / 3, 4 / 3), (4 / 3, -1 / 3),
   (1 / 9, 8 / 9), (8 / 9, 1 / 9), (9, -8), (-8, 9), (-1 / 8, 9 / 8), (9 / 8, -1 / 8)]

theorem rat_clearing_sunit23_pos (a₁ b₁ a₂ b₂ : Int)
    (heq : zpowRat 2 a₁ * zpowRat 3 b₁ + zpowRat 2 a₂ * zpowRat 3 b₂ = 1) :
    (zpowRat 2 a₁ * zpowRat 3 b₁, zpowRat 2 a₂ * zpowRat 3 b₂) ∈ positiveSUnit23Solutions ∧
    a₁.natAbs ≤ 3 ∧ b₁.natAbs ≤ 2 ∧ a₂.natAbs ≤ 3 ∧ b₂.natAbs ≤ 2 := by
  let m₂ : Int := min 0 (min a₁ a₂)
  let m₃ : Int := min 0 (min b₁ b₂)
  let A₁ : Nat := (a₁ - m₂).toNat
  let B₁ : Nat := (b₁ - m₃).toNat
  let A₂ : Nat := (a₂ - m₂).toNat
  let B₂ : Nat := (b₂ - m₃).toNat
  let A₃ : Nat := (-m₂).toNat
  let B₃ : Nat := (-m₃).toNat
  have hscale2 : ∀ e : Int, m₂ ≤ e →
      zpowRat 2 e * zpowRat 2 (-m₂) = ratPow 2 (e - m₂).toNat := by
    intro e _
    rw [← zpowRat_add (by grind)]
    have : e + (-m₂) = ((e - m₂).toNat : Int) := by omega
    rw [this, zpowRat_ofNat]
  have hscale3 : ∀ e : Int, m₃ ≤ e →
      zpowRat 3 e * zpowRat 3 (-m₃) = ratPow 3 (e - m₃).toNat := by
    intro e _
    rw [← zpowRat_add (by grind)]
    have : e + (-m₃) = ((e - m₃).toNat : Int) := by omega
    rw [this, zpowRat_ofNat]
  have hmul : (zpowRat 2 a₁ * zpowRat 2 (-m₂)) * (zpowRat 3 b₁ * zpowRat 3 (-m₃)) +
      (zpowRat 2 a₂ * zpowRat 2 (-m₂)) * (zpowRat 3 b₂ * zpowRat 3 (-m₃)) =
      (zpowRat 2 0 * zpowRat 2 (-m₂)) * (zpowRat 3 0 * zpowRat 3 (-m₃)) := by
    rw [zpowRat_zero, zpowRat_zero]
    calc (zpowRat 2 a₁ * zpowRat 2 (-m₂)) * (zpowRat 3 b₁ * zpowRat 3 (-m₃)) +
         (zpowRat 2 a₂ * zpowRat 2 (-m₂)) * (zpowRat 3 b₂ * zpowRat 3 (-m₃))
      _ = (zpowRat 2 a₁ * zpowRat 3 b₁ + zpowRat 2 a₂ * zpowRat 3 b₂) *
          (zpowRat 2 (-m₂) * zpowRat 3 (-m₃)) := by grind
      _ = (1 * zpowRat 2 (-m₂)) * (1 * zpowRat 3 (-m₃)) := by rw [heq]; grind
  rw [hscale2 a₁ (by omega), hscale2 a₂ (by omega), hscale2 0 (by omega),
      hscale3 b₁ (by omega), hscale3 b₂ (by omega), hscale3 0 (by omega)] at hmul
  have h02 : (0 - m₂).toNat = A₃ := by omega
  have h03 : (0 - m₃).toNat = B₃ := by omega
  rw [h02, h03] at hmul
  change ratPow 2 A₁ * ratPow 3 B₁ + ratPow 2 A₂ * ratPow 3 B₂ = ratPow 2 A₃ * ratPow 3 B₃ at hmul
  rw [ratPow2_eq_nat A₁, ratPow3_eq_nat B₁, ratPow2_eq_nat A₂, ratPow3_eq_nat B₂,
      ratPow2_eq_nat A₃, ratPow3_eq_nat B₃, ← nat_mul_rat_cast, ← nat_mul_rat_cast,
      ← nat_mul_rat_cast, ← nat_add_rat_cast] at hmul
  have hnat : 2 ^ A₁ * 3 ^ B₁ + 2 ^ A₂ * 3 ^ B₂ = 2 ^ A₃ * 3 ^ B₃ := by exact_mod_cast hmul
  have hmin2 : A₁ = 0 ∨ A₂ = 0 ∨ A₃ = 0 := by omega
  have hmin3 : B₁ = 0 ∨ B₂ = 0 ∨ B₃ = 0 := by omega
  have hquot : ∀ (e : Int), m₂ ≤ e → ∀ (f : Int), m₃ ≤ f →
      zpowRat 2 e * zpowRat 3 f =
        (((2 ^ (e - m₂).toNat * 3 ^ (f - m₃).toNat : Nat) : Rat)) /
        (((2 ^ A₃ * 3 ^ B₃ : Nat) : Rat)) := by
    intro e _ f _
    have hd2 := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) (-m₂)
    have hd3 := zpowRat_ne_zero (by grind : (3 : Rat) ≠ 0) (-m₃)
    have hnum : (zpowRat 2 e * zpowRat 3 f) * (zpowRat 2 (-m₂) * zpowRat 3 (-m₃)) =
        ((2 ^ (e - m₂).toNat * 3 ^ (f - m₃).toNat : Nat) : Rat) := by
      calc (zpowRat 2 e * zpowRat 3 f) * (zpowRat 2 (-m₂) * zpowRat 3 (-m₃))
        _ = (zpowRat 2 e * zpowRat 2 (-m₂)) * (zpowRat 3 f * zpowRat 3 (-m₃)) := by grind
        _ = ratPow 2 (e - m₂).toNat * ratPow 3 (f - m₃).toNat := by
          rw [hscale2 e (by omega), hscale3 f (by omega)]
        _ = ((2 ^ (e - m₂).toNat * 3 ^ (f - m₃).toNat : Nat) : Rat) := by
          rw [ratPow2_eq_nat, ratPow3_eq_nat, ← nat_mul_rat_cast]
    have hden : zpowRat 2 (-m₂) * zpowRat 3 (-m₃) = ((2 ^ A₃ * 3 ^ B₃ : Nat) : Rat) := by
      have hm2' : zpowRat 2 (-m₂) = ratPow 2 A₃ := by
        have : -m₂ = (A₃ : Int) := by omega
        rw [this, zpowRat_ofNat]
      have hm3' : zpowRat 3 (-m₃) = ratPow 3 B₃ := by
        have : -m₃ = (B₃ : Int) := by omega
        rw [this, zpowRat_ofNat]
      rw [hm2', hm3', ratPow2_eq_nat, ratPow3_eq_nat, ← nat_mul_rat_cast]
    rw [hden] at hnum
    have hden_ne : ((2 ^ A₃ * 3 ^ B₃ : Nat) : Rat) ≠ 0 := by rw [← hden]; grind
    grind
  have hx := hquot a₁ (by omega) b₁ (by omega)
  have hy := hquot a₂ (by omega) b₂ (by omega)
  change zpowRat 2 a₁ * zpowRat 3 b₁ = ((2 ^ A₁ * 3 ^ B₁ : Nat) : Rat) / ((2 ^ A₃ * 3 ^ B₃ : Nat) : Rat) at hx
  change zpowRat 2 a₂ * zpowRat 3 b₂ = ((2 ^ A₂ * 3 ^ B₂ : Nat) : Rat) / ((2 ^ A₃ * 3 ^ B₃ : Nat) : Rat) at hy
  rcases coprime_sunit23_nat_triples A₁ B₁ A₂ B₂ A₃ B₃ hmin2 hmin3 hnat with
    ⟨hU, hV, hW⟩ | ⟨hU, hV, hW⟩ | ⟨hU, hV, hW⟩ | ⟨hU, hV, hW⟩ |
    ⟨hU, hV, hW⟩ | ⟨hU, hV, hW⟩ | ⟨hU, hV, hW⟩
  · rcases pow2_mul_pow3_inj A₁ B₁ 0 0 hU with ⟨hA1, hB1⟩
    rcases pow2_mul_pow3_inj A₂ B₂ 0 0 hV with ⟨hA2, hB2⟩
    rcases pow2_mul_pow3_inj A₃ B₃ 1 0 hW with ⟨hA3, hB3⟩
    rw [hx, hy, hU, hV, hW]
    refine ⟨by simp only [positiveSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
      by omega, by omega, by omega, by omega⟩
  · rcases pow2_mul_pow3_inj A₁ B₁ 0 0 hU with ⟨hA1, hB1⟩
    rcases pow2_mul_pow3_inj A₂ B₂ 1 0 hV with ⟨hA2, hB2⟩
    rcases pow2_mul_pow3_inj A₃ B₃ 0 1 hW with ⟨hA3, hB3⟩
    rw [hx, hy, hU, hV, hW]
    refine ⟨by simp only [positiveSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
      by omega, by omega, by omega, by omega⟩
  · rcases pow2_mul_pow3_inj A₁ B₁ 1 0 hU with ⟨hA1, hB1⟩
    rcases pow2_mul_pow3_inj A₂ B₂ 0 0 hV with ⟨hA2, hB2⟩
    rcases pow2_mul_pow3_inj A₃ B₃ 0 1 hW with ⟨hA3, hB3⟩
    rw [hx, hy, hU, hV, hW]
    refine ⟨by simp only [positiveSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
      by omega, by omega, by omega, by omega⟩
  · rcases pow2_mul_pow3_inj A₁ B₁ 0 0 hU with ⟨hA1, hB1⟩
    rcases pow2_mul_pow3_inj A₂ B₂ 0 1 hV with ⟨hA2, hB2⟩
    rcases pow2_mul_pow3_inj A₃ B₃ 2 0 hW with ⟨hA3, hB3⟩
    rw [hx, hy, hU, hV, hW]
    refine ⟨by simp only [positiveSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
      by omega, by omega, by omega, by omega⟩
  · rcases pow2_mul_pow3_inj A₁ B₁ 0 1 hU with ⟨hA1, hB1⟩
    rcases pow2_mul_pow3_inj A₂ B₂ 0 0 hV with ⟨hA2, hB2⟩
    rcases pow2_mul_pow3_inj A₃ B₃ 2 0 hW with ⟨hA3, hB3⟩
    rw [hx, hy, hU, hV, hW]
    refine ⟨by simp only [positiveSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
      by omega, by omega, by omega, by omega⟩
  · rcases pow2_mul_pow3_inj A₁ B₁ 0 0 hU with ⟨hA1, hB1⟩
    rcases pow2_mul_pow3_inj A₂ B₂ 3 0 hV with ⟨hA2, hB2⟩
    rcases pow2_mul_pow3_inj A₃ B₃ 0 2 hW with ⟨hA3, hB3⟩
    rw [hx, hy, hU, hV, hW]
    refine ⟨by simp only [positiveSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
      by omega, by omega, by omega, by omega⟩
  · rcases pow2_mul_pow3_inj A₁ B₁ 3 0 hU with ⟨hA1, hB1⟩
    rcases pow2_mul_pow3_inj A₂ B₂ 0 0 hV with ⟨hA2, hB2⟩
    rcases pow2_mul_pow3_inj A₃ B₃ 0 2 hW with ⟨hA3, hB3⟩
    rw [hx, hy, hU, hV, hW]
    refine ⟨by simp only [positiveSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
      by omega, by omega, by omega, by omega⟩

/-- **Unbounded Signed `{2, 3}`-Unit `x + y = 1` Complete Classification Theorem:**
    Across ALL signed `{2, 3}`-units `u, v in +- 2^Z * 3^Z` (`Z^4` exponents + 4 sign pairs),
    `evalSUnit23 u + evalSUnit23 v = 1` holds if and only if `(evalSUnit23 u, evalSUnit23 v)`
    is one of the 21 rational pairs in `signedSUnit23Solutions`, and every solution obeys
    the unconditional exponent height bound `boxValHeight u <= 3` and `boxValHeight v <= 3`. -/
theorem sunit23_signed_unit_equation_complete (u v : SUnitCoord 2) :
    (evalSUnit23 u + evalSUnit23 v = 1 ↔
      (evalSUnit23 u, evalSUnit23 v) ∈ signedSUnit23Solutions) ∧
    (evalSUnit23 u + evalSUnit23 v = 1 → boxValHeight u ≤ 3 ∧ boxValHeight v ≤ 3) := by
  have hpos2 : ∀ e : Int, 0 < zpowRat 2 e := by
    intro e; unfold zpowRat; split
    · exact ratPow_pos (by grind) _
    · exact rat_div_pos (by grind) (ratPow_pos (by grind) _)
  have hpos3 : ∀ e : Int, 0 < zpowRat 3 e := by
    intro e; unfold zpowRat; split
    · exact ratPow_pos (by grind) _
    · exact rat_div_pos (by grind) (ratPow_pos (by grind) _)
  have hbox_le : ∀ w : SUnitCoord 2, (w.val 0).natAbs ≤ 3 → (w.val 1).natAbs ≤ 3 →
      boxValHeight w ≤ 3 := by
    intro w h0 h1
    unfold boxValHeight linfNorm
    rw [finMaxNat_le_iff]
    intro j; rcases j with ⟨jv, hj⟩
    match jv, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | jv + 2, hj => omega
  have hmain : evalSUnit23 u + evalSUnit23 v = 1 →
      (evalSUnit23 u, evalSUnit23 v) ∈ signedSUnit23Solutions ∧
      boxValHeight u ≤ 3 ∧ boxValHeight v ≤ 3 := by
    intro hsum
    rw [evalSUnit23_eq u, evalSUnit23_eq v] at hsum ⊢
    let X := zpowRat 2 (u.val 0) * zpowRat 3 (u.val 1)
    let Y := zpowRat 2 (v.val 0) * zpowRat 3 (v.val 1)
    have hX : 0 < X := Rat.mul_pos (hpos2 _) (hpos3 _)
    have hY : 0 < Y := Rat.mul_pos (hpos2 _) (hpos3 _)
    cases hu : u.neg <;> cases hv : v.neg
    · have hsum' : X + Y = 1 := by
        dsimp only [X, Y]
        rw [hu, hv] at hsum; dsimp [signToRat] at hsum; grind
      rcases rat_clearing_sunit23_pos (u.val 0) (u.val 1) (v.val 0) (v.val 1) hsum' with
        ⟨hmem, ha1, hb1, ha2, hb2⟩
      change (signToRat false * zpowRat 2 (u.val 0) * zpowRat 3 (u.val 1),
              signToRat false * zpowRat 2 (v.val 0) * zpowRat 3 (v.val 1)) ∈ signedSUnit23Solutions ∧ _
      have hlhs_eq : (signToRat false * zpowRat 2 (u.val 0) * zpowRat 3 (u.val 1),
                      signToRat false * zpowRat 2 (v.val 0) * zpowRat 3 (v.val 1)) = (X, Y) := by
        ext <;> (dsimp [signToRat, X, Y]; grind)
      rw [hlhs_eq]
      refine ⟨?_, hbox_le u ha1 (by omega), hbox_le v ha2 (by omega)⟩
      simp only [positiveSUnit23Solutions, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h <;>
        (rw [h]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind)
    · have hdiv : zpowRat 2 (-u.val 0) * zpowRat 3 (-u.val 1) +
          zpowRat 2 (v.val 0 - u.val 0) * zpowRat 3 (v.val 1 - u.val 1) = 1 := by
        have hsub2 : v.val 0 - u.val 0 = v.val 0 + (-u.val 0) := by omega
        have hsub3 : v.val 1 - u.val 1 = v.val 1 + (-u.val 1) := by omega
        rw [hsub2, hsub3, zpowRat_add (by grind), zpowRat_add (by grind),
            zpowRat_neg (by grind), zpowRat_neg (by grind)]
        rw [hu, hv] at hsum; dsimp [signToRat] at hsum
        grind
      rcases rat_clearing_sunit23_pos (-u.val 0) (-u.val 1) (v.val 0 - u.val 0) (v.val 1 - u.val 1) hdiv with
        ⟨hmem, _, _, _, _⟩
      have hinvX : zpowRat 2 (-u.val 0) * zpowRat 3 (-u.val 1) = 1 / X := by
        dsimp only [X]
        rw [zpowRat_neg (by grind), zpowRat_neg (by grind)]
        have h2ne := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) (u.val 0)
        have h3ne := zpowRat_ne_zero (by grind : (3 : Rat) ≠ 0) (u.val 1)
        grind
      have hquotY : zpowRat 2 (v.val 0 - u.val 0) * zpowRat 3 (v.val 1 - u.val 1) = Y / X := by
        dsimp only [X, Y]
        have hsub2 : v.val 0 - u.val 0 = v.val 0 + (-u.val 0) := by omega
        have hsub3 : v.val 1 - u.val 1 = v.val 1 + (-u.val 1) := by omega
        rw [hsub2, hsub3, zpowRat_add (by grind), zpowRat_add (by grind),
            zpowRat_neg (by grind), zpowRat_neg (by grind)]
        have h2ne := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) (u.val 0)
        have h3ne := zpowRat_ne_zero (by grind : (3 : Rat) ≠ 0) (u.val 1)
        grind
      rw [hinvX, hquotY] at hmem
      simp only [positiveSUnit23Solutions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      have hbound_of_eq : ∀ (x₀ y₀ : Rat) (neg_u : Bool) (au bu : Int) (neg_v : Bool) (av bv : Int),
          evalSUnit23 (mkSUnit23 neg_u au bu) = x₀ →
          evalSUnit23 (mkSUnit23 neg_v av bv) = y₀ →
          au.natAbs ≤ 3 → bu.natAbs ≤ 3 → av.natAbs ≤ 3 → bv.natAbs ≤ 3 →
          evalSUnit23 u = x₀ → evalSUnit23 v = y₀ →
          boxValHeight u ≤ 3 ∧ boxValHeight v ≤ 3 := by
        intro x₀ y₀ nu au bu nv av bv hwu hwv hau hbu hav hbv hequ heqv
        have hu_eq := evalSUnit23_inj (hequ.trans hwu.symm)
        have hv_eq := evalSUnit23_inj (heqv.trans hwv.symm)
        rw [hu_eq, hv_eq]
        exact ⟨hbox_le _ hau hbu, hbox_le _ hav hbv⟩
      have heu : evalSUnit23 u = X := by rw [evalSUnit23_eq, hu]; dsimp [signToRat, X]; grind
      have hev : evalSUnit23 v = -Y := by rw [evalSUnit23_eq, hv]; dsimp [signToRat, Y]; grind
      have hpair : (signToRat false * zpowRat 2 (u.val 0) * zpowRat 3 (u.val 1),
                    signToRat true * zpowRat 2 (v.val 0) * zpowRat 3 (v.val 1)) = (X, -Y) := by
        ext <;> (dsimp [signToRat, X, Y]; grind)
      rw [hpair]
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hXv : X = 2 := by grind
        have hYv : Y = 1 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq 2 (-1) false 1 0 true 0 0
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
      · have hXv : X = 3 := by grind
        have hYv : Y = 2 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq 3 (-2) false 0 1 true 1 0
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
      · have hXv : X = 3 / 2 := by grind
        have hYv : Y = 1 / 2 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (3 / 2) (-1 / 2) false (-1) 1 true (-1) 0
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv]; grind)⟩
      · have hXv : X = 4 := by grind
        have hYv : Y = 3 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq 4 (-3) false 2 0 true 0 1
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
      · have hXv : X = 4 / 3 := by grind
        have hYv : Y = 1 / 3 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (4 / 3) (-1 / 3) false 2 (-1) true 0 (-1)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv]; grind)⟩
      · have hXv : X = 9 := by grind
        have hYv : Y = 8 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq 9 (-8) false 0 2 true 3 0
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
      · have hXv : X = 9 / 8 := by grind
        have hYv : Y = 1 / 8 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (9 / 8) (-1 / 8) false (-3) 2 true (-3) 0
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv]; grind)⟩
    · have hdiv : zpowRat 2 (u.val 0 - v.val 0) * zpowRat 3 (u.val 1 - v.val 1) +
          zpowRat 2 (-v.val 0) * zpowRat 3 (-v.val 1) = 1 := by
        have hsub2 : u.val 0 - v.val 0 = u.val 0 + (-v.val 0) := by omega
        have hsub3 : u.val 1 - v.val 1 = u.val 1 + (-v.val 1) := by omega
        rw [hsub2, hsub3, zpowRat_add (by grind), zpowRat_add (by grind),
            zpowRat_neg (by grind), zpowRat_neg (by grind)]
        rw [hu, hv] at hsum; dsimp [signToRat] at hsum
        grind
      rcases rat_clearing_sunit23_pos (u.val 0 - v.val 0) (u.val 1 - v.val 1) (-v.val 0) (-v.val 1) hdiv with
        ⟨hmem, _, _, _, _⟩
      have hinvY : zpowRat 2 (-v.val 0) * zpowRat 3 (-v.val 1) = 1 / Y := by
        dsimp only [Y]
        rw [zpowRat_neg (by grind), zpowRat_neg (by grind)]
        have h2ne := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) (v.val 0)
        have h3ne := zpowRat_ne_zero (by grind : (3 : Rat) ≠ 0) (v.val 1)
        grind
      have hquotX : zpowRat 2 (u.val 0 - v.val 0) * zpowRat 3 (u.val 1 - v.val 1) = X / Y := by
        dsimp only [X, Y]
        have hsub2 : u.val 0 - v.val 0 = u.val 0 + (-v.val 0) := by omega
        have hsub3 : u.val 1 - v.val 1 = u.val 1 + (-v.val 1) := by omega
        rw [hsub2, hsub3, zpowRat_add (by grind), zpowRat_add (by grind),
            zpowRat_neg (by grind), zpowRat_neg (by grind)]
        have h2ne := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) (v.val 0)
        have h3ne := zpowRat_ne_zero (by grind : (3 : Rat) ≠ 0) (v.val 1)
        grind
      rw [hquotX, hinvY] at hmem
      simp only [positiveSUnit23Solutions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      have hbound_of_eq : ∀ (x₀ y₀ : Rat) (neg_u : Bool) (au bu : Int) (neg_v : Bool) (av bv : Int),
          evalSUnit23 (mkSUnit23 neg_u au bu) = x₀ →
          evalSUnit23 (mkSUnit23 neg_v av bv) = y₀ →
          au.natAbs ≤ 3 → bu.natAbs ≤ 3 → av.natAbs ≤ 3 → bv.natAbs ≤ 3 →
          evalSUnit23 u = x₀ → evalSUnit23 v = y₀ →
          boxValHeight u ≤ 3 ∧ boxValHeight v ≤ 3 := by
        intro x₀ y₀ nu au bu nv av bv hwu hwv hau hbu hav hbv hequ heqv
        have hu_eq := evalSUnit23_inj (hequ.trans hwu.symm)
        have hv_eq := evalSUnit23_inj (heqv.trans hwv.symm)
        rw [hu_eq, hv_eq]
        exact ⟨hbox_le _ hau hbu, hbox_le _ hav hbv⟩
      have heu : evalSUnit23 u = -X := by rw [evalSUnit23_eq, hu]; dsimp [signToRat, X]; grind
      have hev : evalSUnit23 v = Y := by rw [evalSUnit23_eq, hv]; dsimp [signToRat, Y]; grind
      have hpair : (signToRat true * zpowRat 2 (u.val 0) * zpowRat 3 (u.val 1),
                    signToRat false * zpowRat 2 (v.val 0) * zpowRat 3 (v.val 1)) = (-X, Y) := by
        ext <;> (dsimp [signToRat, X, Y]; grind)
      rw [hpair]
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hYv : Y = 2 := by grind
        have hXv : X = 1 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (-1) 2 true 0 0 false 1 0
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
      · have hYv : Y = 3 / 2 := by grind
        have hXv : X = 1 / 2 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (-1 / 2) (3 / 2) true (-1) 0 false (-1) 1
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]; grind) (by rw [hev, hYv])⟩
      · have hYv : Y = 3 := by grind
        have hXv : X = 2 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (-2) 3 true 1 0 false 0 1
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
      · have hYv : Y = 4 / 3 := by grind
        have hXv : X = 1 / 3 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (-1 / 3) (4 / 3) true 0 (-1) false 2 (-1)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]; grind) (by rw [hev, hYv])⟩
      · have hYv : Y = 4 := by grind
        have hXv : X = 3 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (-3) 4 true 0 1 false 2 0
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
      · have hYv : Y = 9 / 8 := by grind
        have hXv : X = 1 / 8 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (-1 / 8) (9 / 8) true (-3) 0 false (-3) 2
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]; grind) (by rw [hev, hYv])⟩
      · have hYv : Y = 9 := by grind
        have hXv : X = 8 := by grind
        refine ⟨by rw [hXv, hYv]; simp only [signedSUnit23Solutions, List.mem_cons, Prod.mk.injEq]; grind,
          hbound_of_eq (-8) 9 true 3 0 false 0 2
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind)
            (by omega) (by omega) (by omega) (by omega) (by rw [heu, hXv]) (by rw [hev, hYv])⟩
    · rw [hu, hv] at hsum; dsimp [signToRat] at hsum
      have hneg_sum : (-1) * X + (-1) * Y = 1 := by dsimp [X, Y]; grind
      grind
  refine ⟨⟨fun h => (hmain h).1, ?_⟩, fun h => (hmain h).2⟩
  intro hmem
  simp only [signedSUnit23Solutions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (rw [h1, h2]; grind)

/-- Helper proving that an integer `m != 0` divisible by an odd prime `p >= 5` cannot equal
    any signed `{2, 3}`-unit `evalSUnit23 u`. -/
theorem not_evalSUnit23_of_coprime_factor (q : Rat)
    (hbad : ∀ a b : Nat, ∀ s : Bool, q ≠ signToRat s * ((2 ^ a * 3 ^ b : Nat) : Rat) ∧
      ∀ c d : Nat, q * ((2 ^ c * 3 ^ d : Nat) : Rat) ≠ signToRat s * ((2 ^ a * 3 ^ b : Nat) : Rat)) :
    ∀ u : SUnitCoord 2, evalSUnit23 u ≠ q := by
  intro u heq
  rw [evalSUnit23_eq] at heq
  let aPos : Nat := if 0 ≤ u.val 0 then (u.val 0).toNat else 0
  let aNeg : Nat := if 0 ≤ u.val 0 then 0 else (-u.val 0).toNat
  let bPos : Nat := if 0 ≤ u.val 1 then (u.val 1).toNat else 0
  let bNeg : Nat := if 0 ≤ u.val 1 then 0 else (-u.val 1).toNat
  have hz2 : zpowRat 2 (u.val 0) * ((2 ^ aNeg : Nat) : Rat) = ((2 ^ aPos : Nat) : Rat) := by
    dsimp only [aPos, aNeg]; unfold zpowRat
    by_cases h0 : 0 ≤ u.val 0
    · rw [ite_true_eq h0, ite_true_eq h0, ite_true_eq h0, Nat.pow_zero, ratPow2_eq_nat]; grind
    · rw [ite_false_eq h0, ite_false_eq h0, ite_false_eq h0, Nat.pow_zero, ratPow2_eq_nat]
      have hne : ((2 ^ (-u.val 0).toNat : Nat) : Rat) ≠ 0 := by
        rw [← ratPow2_eq_nat]; exact ratPow_ne_zero (by grind) _
      grind
  have hz3 : zpowRat 3 (u.val 1) * ((3 ^ bNeg : Nat) : Rat) = ((3 ^ bPos : Nat) : Rat) := by
    dsimp only [bPos, bNeg]; unfold zpowRat
    by_cases h1 : 0 ≤ u.val 1
    · rw [ite_true_eq h1, ite_true_eq h1, ite_true_eq h1, Nat.pow_zero, ratPow3_eq_nat]; grind
    · rw [ite_false_eq h1, ite_false_eq h1, ite_false_eq h1, Nat.pow_zero, ratPow3_eq_nat]
      have hne : ((3 ^ (-u.val 1).toNat : Nat) : Rat) ≠ 0 := by
        rw [← ratPow3_eq_nat]; exact ratPow_ne_zero (by grind) _
      grind
  have hclear : q * ((2 ^ aNeg * 3 ^ bNeg : Nat) : Rat) =
      signToRat u.neg * ((2 ^ aPos * 3 ^ bPos : Nat) : Rat) := by
    rw [nat_mul_rat_cast, nat_mul_rat_cast, ← heq]
    calc (signToRat u.neg * zpowRat 2 (u.val 0) * zpowRat 3 (u.val 1)) *
         (((2 ^ aNeg : Nat) : Rat) * ((3 ^ bNeg : Nat) : Rat))
      _ = signToRat u.neg * (zpowRat 2 (u.val 0) * ((2 ^ aNeg : Nat) : Rat)) *
          (zpowRat 3 (u.val 1) * ((3 ^ bNeg : Nat) : Rat)) := by grind
      _ = signToRat u.neg * ((2 ^ aPos : Nat) : Rat) * ((3 ^ bPos : Nat) : Rat) := by rw [hz2, hz3]
      _ = signToRat u.neg * (((2 ^ aPos : Nat) : Rat) * ((3 ^ bPos : Nat) : Rat)) := by grind
  exact (hbad aPos bPos u.neg).2 aNeg bNeg hclear

theorem small_prime_mul_mod_ne_zero :
    ∀ p ∈ ([5, 7, 11, 13, 23] : List Nat),
      ∀ r₁ ∈ List.range p, ∀ r₂ ∈ List.range p,
        r₁ ≠ 0 → r₂ ≠ 0 → (r₁ * r₂) % p ≠ 0 := by
  decide

theorem mem_range_of_lt {r p : Nat} (h : r < p) : r ∈ List.range p :=
  List.mem_range.mpr h

theorem not_evalSUnit23_of_prime_factor (p : Nat)
    (hp : p ∈ ([5, 7, 11, 13, 23] : List Nat))
    (num : Int) (den : Nat) (hden_pos : 0 < den)
    (hnum_mod : num.natAbs % p = 0) (hden_mod : den % p ≠ 0) :
    ∀ u : SUnitCoord 2, evalSUnit23 u ≠ (num : Rat) / (den : Rat) := by
  have hp_pos : 0 < p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  have hpow23_mod : ∀ a b : Nat, (2 ^ a * 3 ^ b) % p ≠ 0 := by
    intro a b
    have h2 : ∀ a' : Nat, 2 ^ a' % p ≠ 0 := by
      intro a'; induction a' with
      | zero =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod]
        have hlt1 : 2 ^ k % p < p := Nat.mod_lt _ hp_pos
        have hlt2 : 2 % p < p := Nat.mod_lt _ hp_pos
        have h2ne : 2 % p ≠ 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
        have := small_prime_mul_mod_ne_zero p hp (2 ^ k % p) (mem_range_of_lt hlt1)
          (2 % p) (mem_range_of_lt hlt2) ih h2ne
        simpa [Nat.mod_mod] using this
    induction b with
    | zero => simp [h2 a]
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod]
      have hlt1 : (2 ^ a * 3 ^ k) % p < p := Nat.mod_lt _ hp_pos
      have hlt2 : 3 % p < p := Nat.mod_lt _ hp_pos
      have h3ne : 3 % p ≠ 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
      have := small_prime_mul_mod_ne_zero p hp ((2 ^ a * 3 ^ k) % p) (mem_range_of_lt hlt1)
        (3 % p) (mem_range_of_lt hlt2) ih h3ne
      simpa [Nat.mod_mod] using this
  intro u heq
  apply not_evalSUnit23_of_coprime_factor ((num : Rat) / (den : Rat)) _ u heq
  intro a b s
  have hden_rat_ne : (den : Rat) ≠ 0 := by
    intro hz; have : den = 0 := by exact_mod_cast hz
    omega
  have hkill : ∀ c d : Nat,
      ((num : Rat) / (den : Rat)) * ((2 ^ c * 3 ^ d : Nat) : Rat) ≠
        signToRat s * ((2 ^ a * 3 ^ b : Nat) : Rat) := by
    intro c d hrat
    have hint_rat : (num : Rat) * ((2 ^ c * 3 ^ d : Nat) : Rat) =
        (den : Rat) * (signToRat s * ((2 ^ a * 3 ^ b : Nat) : Rat)) := by grind
    have habs_eq : num.natAbs * (2 ^ c * 3 ^ d) = den * (2 ^ a * 3 ^ b) := by
      cases s with
      | false =>
        have hsign : signToRat false = 1 := rfl
        rw [hsign] at hint_rat
        have hr : (den : Rat) * ((1 : Rat) * ((2 ^ a * 3 ^ b : Nat) : Rat)) =
            (((den : Int) : Rat) * ((2 ^ a * 3 ^ b : Nat) : Rat)) := by grind
        rw [hr] at hint_rat
        have hint : num * ((2 ^ c * 3 ^ d : Nat) : Int) =
            (den : Int) * ((2 ^ a * 3 ^ b : Nat) : Int) := by
          exact_mod_cast hint_rat
        have := congrArg Int.natAbs hint
        simpa [Int.natAbs_mul] using this
      | true =>
        have hsign : signToRat true = -1 := rfl
        rw [hsign] at hint_rat
        have hr : (den : Rat) * ((-1 : Rat) * ((2 ^ a * 3 ^ b : Nat) : Rat)) =
            -(((den : Int) : Rat) * ((2 ^ a * 3 ^ b : Nat) : Rat)) := by grind
        rw [hr] at hint_rat
        have hint : num * ((2 ^ c * 3 ^ d : Nat) : Int) =
            -((den : Int) * ((2 ^ a * 3 ^ b : Nat) : Int)) := by
          exact_mod_cast hint_rat
        have := congrArg Int.natAbs hint
        simpa [Int.natAbs_neg, Int.natAbs_mul] using this
    have hlhs : (num.natAbs * (2 ^ c * 3 ^ d)) % p = 0 := by
      rw [Nat.mul_mod, hnum_mod]; simp
    rw [habs_eq, Nat.mul_mod] at hlhs
    have hr1 : den % p ∈ List.range p := mem_range_of_lt (Nat.mod_lt _ hp_pos)
    have hr2 : (2 ^ a * 3 ^ b) % p ∈ List.range p := mem_range_of_lt (Nat.mod_lt _ hp_pos)
    exact small_prime_mul_mod_ne_zero p hp (den % p) hr1 ((2 ^ a * 3 ^ b) % p) hr2
      hden_mod (hpow23_mod a b) hlhs
  refine ⟨?_, hkill⟩
  intro h0
  have := hkill 0 0
  simp only [Nat.pow_zero, Nat.mul_one] at this
  exact this (by rw [h0]; grind)

/-! ### Concrete 2-Relation Unlikely Intersections on Non-Anomalous Curve `C_6` in `G_m^3` -/

/-- Non-anomalous algebraic curve `C_6 = {(x, 6 - x, x + 2) : x not in {0, 6, -2}}` in `G_m^3`. -/
def curveC6Pt (x : Rat) : Fin 3 → Rat :=
  pt3 x (6 - x) (x + 2)

/-- The 6 exact `x`-coordinates of `{2, 3}`-unit points on `C_6` in `G_m^3`. -/
def curveC6SUnit23Xs : List Rat :=
  [2, -3, 2 / 3, -18, -6, 4]

/-- Integer 2x2 Cramer elimination helper proved via exact embedding `Int -> Rat`. -/
theorem int_cramer_2x3_kill
    (b00 b01 b02 b10 b11 b12 u00 u10 u20 u01 u11 u21 : Int)
    (h0_2 : b00 * u00 + b01 * u10 + b02 * u20 = 0)
    (h0_3 : b00 * u01 + b01 * u11 + b02 * u21 = 0)
    (h1_2 : b10 * u00 + b11 * u10 + b12 * u20 = 0)
    (h1_3 : b10 * u01 + b11 * u11 + b12 * u21 = 0)
    (hdet : u00 * u11 - u10 * u01 ≠ 0) :
    (b12 * b00 - b02 * b10 = 0) ∧
    (b12 * b01 - b02 * b11 = 0) ∧
    (b02 = 0 → b00 = 0 ∧ b01 = 0) := by
  have hcast_add : ∀ x y : Int, ((x + y : Int) : Rat) = (x : Rat) + (y : Rat) := fun _ _ => by exact_mod_cast rfl
  have hcast_sub : ∀ x y : Int, ((x - y : Int) : Rat) = (x : Rat) - (y : Rat) := fun _ _ => by exact_mod_cast rfl
  have hcast_mul : ∀ x y : Int, ((x * y : Int) : Rat) = (x : Rat) * (y : Rat) := fun _ _ => by exact_mod_cast rfl
  have r02 : (b00 : Rat) * u00 + (b01 : Rat) * u10 + (b02 : Rat) * u20 = 0 := by
    have : ((b00 * u00 + b01 * u10 + b02 * u20 : Int) : Rat) = 0 := by rw [h0_2]; rfl
    rw [hcast_add, hcast_add, hcast_mul, hcast_mul, hcast_mul] at this; exact this
  have r03 : (b00 : Rat) * u01 + (b01 : Rat) * u11 + (b02 : Rat) * u21 = 0 := by
    have : ((b00 * u01 + b01 * u11 + b02 * u21 : Int) : Rat) = 0 := by rw [h0_3]; rfl
    rw [hcast_add, hcast_add, hcast_mul, hcast_mul, hcast_mul] at this; exact this
  have r12 : (b10 : Rat) * u00 + (b11 : Rat) * u10 + (b12 : Rat) * u20 = 0 := by
    have : ((b10 * u00 + b11 * u10 + b12 * u20 : Int) : Rat) = 0 := by rw [h1_2]; rfl
    rw [hcast_add, hcast_add, hcast_mul, hcast_mul, hcast_mul] at this; exact this
  have r13 : (b10 : Rat) * u01 + (b11 : Rat) * u11 + (b12 : Rat) * u21 = 0 := by
    have : ((b10 * u01 + b11 * u11 + b12 * u21 : Int) : Rat) = 0 := by rw [h1_3]; rfl
    rw [hcast_add, hcast_add, hcast_mul, hcast_mul, hcast_mul] at this; exact this
  have rdet : (u00 : Rat) * u11 - (u10 : Rat) * u01 ≠ 0 := by
    intro hz
    apply hdet
    have : ((u00 * u11 - u10 * u01 : Int) : Rat) = 0 := by
      rw [hcast_sub, hcast_mul, hcast_mul]; exact hz
    exact_mod_cast this
  have rw0 : ((b12 * b00 - b02 * b10 : Int) : Rat) = 0 := by
    rw [hcast_sub, hcast_mul, hcast_mul]; grind
  have rw1 : ((b12 * b01 - b02 * b11 : Int) : Rat) = 0 := by
    rw [hcast_sub, hcast_mul, hcast_mul]; grind
  refine ⟨by exact_mod_cast rw0, by exact_mod_cast rw1, ?_⟩
  intro hb02
  have rb02 : (b02 : Rat) = 0 := by rw [hb02]; rfl
  have rb00 : (b00 : Rat) = 0 := by grind
  have rb01 : (b01 : Rat) = 0 := by grind
  exact ⟨by exact_mod_cast rb00, by exact_mod_cast rb01⟩

/-- General rank-obstruction lemma: if two `{2, 3}`-valuation rows of `P in (SUnitCoord 2)^3`
    have a nonzero `2 x 2` minor, then `P` cannot satisfy any rank-2 `HNFBasisWitness 2 3`
    of multiplicative relations. -/
theorem no_rank2_relations_of_valuation_minor
    (u : Fin 3 → SUnitCoord 2)
    (hminor : (u 0).val 0 * (u 1).val 1 - (u 1).val 0 * (u 0).val 1 ≠ 0 ∨
              (u 0).val 0 * (u 2).val 1 - (u 2).val 0 * (u 0).val 1 ≠ 0 ∨
              (u 1).val 0 * (u 2).val 1 - (u 2).val 0 * (u 1).val 1 ≠ 0) :
    ¬ ∃ W : HNFBasisWitness 2 3,
        evalMonomial (fun i => evalSUnit23 (u i)) (W.basis 0) = 1 ∧
        evalMonomial (fun i => evalSUnit23 (u i)) (W.basis 1) = 1 := by
  rintro ⟨W, hrel0, hrel1⟩
  have horth_of_rel : ∀ a : ExpVec 3,
      evalMonomial (fun i => evalSUnit23 (u i)) a = 1 →
      (a 0 * (u 0).val 0 + a 1 * (u 1).val 0 + a 2 * (u 2).val 0 = 0) ∧
      (a 0 * (u 0).val 1 + a 1 * (u 1).val 1 + a 2 * (u 2).val 1 = 0) := by
    intro a ha
    unfold evalSUnit23 at ha
    rw [← evalSUnit_monomial primes23_pos u a] at ha
    have hone : evalSUnit23 (sunitOne 2) = 1 := by
      rw [evalSUnit23_eq]
      dsimp [sunitOne, zeroVec, signToRat, zpowRat, ratPow]; grind
    have hinj := evalSUnit23_inj (ha.trans hone.symm)
    have hv0 : (sunitMonomial u a).val 0 = 0 := by rw [hinj]; rfl
    have hv1 : (sunitMonomial u a).val 1 = 0 := by rw [hinj]; rfl
    rw [sunitMonomial_val] at hv0 hv1
    simp only [finSumInt] at hv0 hv1
    have hf1 : (Fin.succ (0 : Fin 2)) = (1 : Fin 3) := rfl
    have hf2 : (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) := rfl
    change a 0 * (u 0).val 0 + (a 1 * (u 1).val 0 + (a 2 * (u 2).val 0 + 0)) = 0 at hv0
    change a 0 * (u 0).val 1 + (a 1 * (u 1).val 1 + (a 2 * (u 2).val 1 + 0)) = 0 at hv1
    exact ⟨by omega, by omega⟩
  let b0 := W.basis 0
  let b1 := W.basis 1
  rcases horth_of_rel b0 hrel0 with ⟨h0_2, h0_3⟩
  rcases horth_of_rel b1 hrel1 with ⟨h1_2, h1_3⟩
  have hlin_kill : ∀ (c0 c1 : Int),
      (∀ j : Fin 3, c0 * b0 j + c1 * b1 j = 0) → c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 hall
    let c : Fin 2 → Int := fun r => if r.val = 0 then c0 else c1
    have hcomb : latticeComb W.basis c = zeroVec 3 := by
      funext j
      unfold latticeComb
      simp only [finSumInt, c]
      have hj := hall j
      change c0 * b0 j + (c1 * b1 j + 0) = 0
      omega
    have h0 := hnf_basis_linear_independent W c hcomb 0
    have h1 := hnf_basis_linear_independent W c hcomb 1
    exact ⟨h0, h1⟩
  have h0_ne : ¬ (b0 0 = 0 ∧ b0 1 = 0 ∧ b0 2 = 0) := by
    rintro ⟨z0, z1, z2⟩
    have hp := W.piv_pos 0
    change 0 < b0 (W.piv 0) at hp
    rcases hpiv : W.piv 0 with ⟨pv, hpv⟩
    rw [hpiv] at hp
    match pv, hpv with
    | 0, _ => change 0 < b0 0 at hp; omega
    | 1, _ => change 0 < b0 1 at hp; omega
    | 2, _ => change 0 < b0 2 at hp; omega
    | pv + 3, hpv => omega
  have hcancel_self : ∀ x y : Int, x * y + (-y) * x = 0 := by
    intro x y
    have hmul : ∀ p q : Int, ((p * q : Int) : Rat) = (p : Rat) * (q : Rat) := fun _ _ => by exact_mod_cast rfl
    have hadd : ∀ p q : Int, ((p + q : Int) : Rat) = (p : Rat) + (q : Rat) := fun _ _ => by exact_mod_cast rfl
    have hneg : ∀ p : Int, ((-p : Int) : Rat) = -(p : Rat) := fun _ => by exact_mod_cast rfl
    have hr : ((x * y + (-y) * x : Int) : Rat) = 0 := by rw [hadd, hmul, hmul, hneg]; grind
    exact_mod_cast hr
  have hsub_to_add : ∀ c0 x0 c1 x1 : Int, c0 * x0 - c1 * x1 = 0 → c0 * x0 + (-c1) * x1 = 0 := by
    intro c0 x0 c1 x1 h
    have hmul : ∀ p q : Int, ((p * q : Int) : Rat) = (p : Rat) * (q : Rat) := fun _ _ => by exact_mod_cast rfl
    have hadd : ∀ p q : Int, ((p + q : Int) : Rat) = (p : Rat) + (q : Rat) := fun _ _ => by exact_mod_cast rfl
    have hsub : ∀ p q : Int, ((p - q : Int) : Rat) = (p : Rat) - (q : Rat) := fun _ _ => by exact_mod_cast rfl
    have hneg : ∀ p : Int, ((-p : Int) : Rat) = -(p : Rat) := fun _ => by exact_mod_cast rfl
    have hr0 : ((c0 * x0 - c1 * x1 : Int) : Rat) = 0 := by rw [h]; rfl
    rw [hsub, hmul, hmul] at hr0
    have hr1 : ((c0 * x0 + (-c1) * x1 : Int) : Rat) = 0 := by rw [hadd, hmul, hmul, hneg]; grind
    exact_mod_cast hr1
  rcases hminor with hm01 | hm02 | hm12
  · rcases int_cramer_2x3_kill (b0 0) (b0 1) (b0 2) (b1 0) (b1 1) (b1 2)
      ((u 0).val 0) ((u 1).val 0) ((u 2).val 0) ((u 0).val 1) ((u 1).val 1) ((u 2).val 1)
      h0_2 h0_3 h1_2 h1_3 hm01 with ⟨hw0, hw1, hrest⟩
    have hall : ∀ j : Fin 3, b1 2 * b0 j + (-(b0 2)) * b1 j = 0 := by
      intro j; rcases j with ⟨jv, hj⟩
      match jv, hj with
      | 0, _ => exact hsub_to_add _ _ _ _ hw0
      | 1, _ => exact hsub_to_add _ _ _ _ hw1
      | 2, _ => exact hcancel_self (b1 2) (b0 2)
      | jv + 3, hj => omega
    rcases hlin_kill (b1 2) (-(b0 2)) hall with ⟨_, hnb02⟩
    have hb02 : b0 2 = 0 := by omega
    rcases hrest hb02 with ⟨hb00, hb01⟩
    exact h0_ne ⟨hb00, hb01, hb02⟩
  · rcases int_cramer_2x3_kill (b0 0) (b0 2) (b0 1) (b1 0) (b1 2) (b1 1)
      ((u 0).val 0) ((u 2).val 0) ((u 1).val 0) ((u 0).val 1) ((u 2).val 1) ((u 1).val 1)
      (by omega) (by omega) (by omega) (by omega) hm02 with ⟨hw0, hw2, hrest⟩
    have hall : ∀ j : Fin 3, b1 1 * b0 j + (-(b0 1)) * b1 j = 0 := by
      intro j; rcases j with ⟨jv, hj⟩
      match jv, hj with
      | 0, _ => exact hsub_to_add _ _ _ _ hw0
      | 1, _ => exact hcancel_self (b1 1) (b0 1)
      | 2, _ => exact hsub_to_add _ _ _ _ hw2
      | jv + 3, hj => omega
    rcases hlin_kill (b1 1) (-(b0 1)) hall with ⟨_, hnb01⟩
    have hb01 : b0 1 = 0 := by omega
    rcases hrest hb01 with ⟨hb00, hb02⟩
    exact h0_ne ⟨hb00, hb01, hb02⟩
  · rcases int_cramer_2x3_kill (b0 1) (b0 2) (b0 0) (b1 1) (b1 2) (b1 0)
      ((u 1).val 0) ((u 2).val 0) ((u 0).val 0) ((u 1).val 1) ((u 2).val 1) ((u 0).val 1)
      (by omega) (by omega) (by omega) (by omega) hm12 with ⟨hw1, hw2, hrest⟩
    have hall : ∀ j : Fin 3, b1 0 * b0 j + (-(b0 0)) * b1 j = 0 := by
      intro j; rcases j with ⟨jv, hj⟩
      match jv, hj with
      | 0, _ => exact hcancel_self (b1 0) (b0 0)
      | 1, _ => exact hsub_to_add _ _ _ _ hw1
      | 2, _ => exact hsub_to_add _ _ _ _ hw2
      | jv + 3, hj => omega
    rcases hlin_kill (b1 0) (-(b0 0)) hall with ⟨_, hnb00⟩
    have hb00 : b0 0 = 0 := by omega
    rcases hrest hb00 with ⟨hb01, hb02⟩
    exact h0_ne ⟨hb00, hb01, hb02⟩

/-- **Complete `{2, 3}`-Unit and 2-Relation Unlikely-Intersection Certificate on `C_6` in `G_m^3`:**
    1. Across all `Z^6` exponent tuples (`u : Fin 3 -> SUnitCoord 2`), `(evalSUnit23 (u 0),
       evalSUnit23 (u 1), evalSUnit23 (u 2))` lies on `C_6 = {(x, 6 - x, x + 2)}` iff
       `x in [2, -3, 2/3, -18, -6, 4]`.
    2. Of these 6 points, `x = 2` (`P = (2, 4, 4)`) and `x = -3` (`P = (-3, 9, -1)`) each
       carry an explicit rank-2 `HNFBasisWitness 2 3` of multiplicative relations, while the
       other 4 points (`x in {2/3, -18, -6, 4}`) provably carry NO rank-2 relation lattice! -/
theorem curveC6_sunit23_unlikely_intersections_complete :
    (∀ u : Fin 3 → SUnitCoord 2,
      evalSUnit23 (u 1) = 6 - evalSUnit23 (u 0) →
      evalSUnit23 (u 2) = evalSUnit23 (u 0) + 2 →
      evalSUnit23 (u 0) ∈ curveC6SUnit23Xs) ∧
    (∃ W : HNFBasisWitness 2 3,
      evalMonomial (curveC6Pt 2) (W.basis 0) = 1 ∧
      evalMonomial (curveC6Pt 2) (W.basis 1) = 1) ∧
    (∃ W : HNFBasisWitness 2 3,
      evalMonomial (curveC6Pt (-3)) (W.basis 0) = 1 ∧
      evalMonomial (curveC6Pt (-3)) (W.basis 1) = 1) ∧
    (∀ x ∈ ([2 / 3, -18, -6, 4] : List Rat),
      ¬ ∃ W : HNFBasisWitness 2 3,
          evalMonomial (curveC6Pt x) (W.basis 0) = 1 ∧
          evalMonomial (curveC6Pt x) (W.basis 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hy hz
    let u' : SUnitCoord 2 := mkSUnit23 (u 1).neg ((u 1).val 0 - 3) ((u 1).val 1)
    let v' : SUnitCoord 2 := mkSUnit23 (u 2).neg ((u 2).val 0 - 3) ((u 2).val 1)
    have hshift : ∀ w : SUnitCoord 2,
        evalSUnit23 (mkSUnit23 w.neg (w.val 0 - 3) (w.val 1)) = evalSUnit23 w / 8 := by
      intro w
      rw [evalSUnit23_eq, evalSUnit23_eq]
      dsimp only [mkSUnit23]
      have hsub : w.val 0 - 3 = w.val 0 + (-3) := by omega
      have h2m3 : zpowRat 2 (-3) = 1 / 8 := by unfold zpowRat; dsimp [ratPow]; grind
      have hv0 : (if (0 : Fin 2).val = 0 then w.val 0 - 3 else w.val 1) = w.val 0 - 3 := rfl
      have hv1 : (if (1 : Fin 2).val = 0 then w.val 0 - 3 else w.val 1) = w.val 1 := rfl
      rw [hv0, hv1, hsub, zpowRat_add (by grind), h2m3]
      grind
    have hsum1 : evalSUnit23 u' + evalSUnit23 v' = 1 := by
      dsimp only [u', v']
      rw [hshift, hshift, hy, hz]
      grind
    have hmem := (sunit23_signed_unit_equation_complete u' v').1.mp hsum1
    dsimp only [u', v'] at hmem
    rw [hshift, hshift, hy, hz] at hmem
    let x := evalSUnit23 (u 0)
    change ((6 - x) / 8, (x + 2) / 8) ∈ signedSUnit23Solutions at hmem
    change x ∈ curveC6SUnit23Xs
    have hx_ne0 : x ≠ 0 := by
      dsimp only [x]
      rw [evalSUnit23_eq]
      have hs := signToRat_ne_zero (u 0).neg
      have h2 := zpowRat_ne_zero (by grind : (2 : Rat) ≠ 0) ((u 0).val 0)
      have h3 := zpowRat_ne_zero (by grind : (3 : Rat) ≠ 0) ((u 0).val 1)
      grind
    simp only [signedSUnit23Solutions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · have hx : x = 2 := by grind
      rw [hx]; simp only [curveC6SUnit23Xs, List.mem_cons]; grind
    · have hx : x = (-10 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 5 (by decide) (-10) 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (14 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 7 (by decide) 14 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (10 : Int) / (3 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 5 (by decide) 10 3 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = 2 / 3 := by grind
      rw [hx]; simp only [curveC6SUnit23Xs, List.mem_cons]; grind
    · have hx : x = -18 := by grind
      rw [hx]; simp only [curveC6SUnit23Xs, List.mem_cons]; grind
    · have hx : x = (22 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 11 (by decide) 22 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (10 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 5 (by decide) 10 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = -6 := by grind
      rw [hx]; simp only [curveC6SUnit23Xs, List.mem_cons]; grind
    · have hx : x = 4 := by grind
      rw [hx]; simp only [curveC6SUnit23Xs, List.mem_cons]; grind
    · have hx : x = 0 := by grind
      exact False.elim (hx_ne0 hx)
    · have hx : x = (-26 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 13 (by decide) (-26) 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (30 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 5 (by decide) 30 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (26 : Int) / (3 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 13 (by decide) 26 3 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (-14 : Int) / (3 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 7 (by decide) (-14) 3 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (46 : Int) / (9 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 23 (by decide) 46 9 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (-10 : Int) / (9 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 5 (by decide) (-10) 9 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (-66 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 11 (by decide) (-66) 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (70 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 5 (by decide) 70 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = (7 : Int) / (1 : Nat) := by grind
      exact False.elim (not_evalSUnit23_of_prime_factor 7 (by decide) 7 1 (by omega) (by decide) (by decide) (u 0) hx)
    · have hx : x = -3 := by grind
      rw [hx]; simp only [curveC6SUnit23Xs, List.mem_cons]; grind
  · let B : Fin 2 → ExpVec 3
      | ⟨0, _⟩ => vec3 2 0 (-1)
      | ⟨1, _⟩ => vec3 0 1 (-1)
    let piv : Fin 2 → Fin 3
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
    refine ⟨{
      basis := B
      piv := piv
      piv_inj := by
        intro i j hij; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
        match iv, hi, jv, hj with
        | 0, _, 0, _ | 1, _, 1, _ => rfl
        | 0, _, 1, _ | 1, _, 0, _ => have hv := congrArg Fin.val hij; simp [piv] at hv
        | iv + 2, hi, _, _ => omega
        | _, _, jv + 2, hj => omega
      piv_pos := by
        intro i; rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ | 1, _ => simp [B, piv, vec3]
        | iv + 2, hi => omega
      echelon_zero := by
        intro i j hlt; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
        dsimp at hlt
        match iv, hi, jv, hj with
        | 1, _, 0, _ => rfl
        | 0, _, _, _ | 1, _, 1, _ => omega
        | iv + 2, hi, _, _ => omega
        | _, _, jv + 2, hj => omega
      reduced_above := by
        intro r i hlt; rcases r with ⟨rv, hr⟩; rcases i with ⟨iv, hi⟩
        dsimp at hlt
        match rv, hr, iv, hi with
        | 0, _, 1, _ => simp [B, piv, vec3]
        | _, _, 0, _ | 1, _, 1, _ => omega
        | rv + 2, hr, _, _ => omega
        | _, _, iv + 2, hi => omega
    }, ?_, ?_⟩
    · unfold curveC6Pt; rw [evalMonomial_vec3]; unfold zpowRat; dsimp [ratPow]; grind
    · unfold curveC6Pt; rw [evalMonomial_vec3]; unfold zpowRat; dsimp [ratPow]; grind
  · let B : Fin 2 → ExpVec 3
      | ⟨0, _⟩ => vec3 2 (-1) 0
      | ⟨1, _⟩ => vec3 0 0 2
    let piv : Fin 2 → Fin 3
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 2
    refine ⟨{
      basis := B
      piv := piv
      piv_inj := by
        intro i j hij; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
        match iv, hi, jv, hj with
        | 0, _, 0, _ | 1, _, 1, _ => rfl
        | 0, _, 1, _ | 1, _, 0, _ => have hv := congrArg Fin.val hij; simp [piv] at hv
        | iv + 2, hi, _, _ => omega
        | _, _, jv + 2, hj => omega
      piv_pos := by
        intro i; rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ | 1, _ => simp [B, piv, vec3]
        | iv + 2, hi => omega
      echelon_zero := by
        intro i j hlt; rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
        dsimp at hlt
        match iv, hi, jv, hj with
        | 1, _, 0, _ => rfl
        | 0, _, _, _ | 1, _, 1, _ => omega
        | iv + 2, hi, _, _ => omega
        | _, _, jv + 2, hj => omega
      reduced_above := by
        intro r i hlt; rcases r with ⟨rv, hr⟩; rcases i with ⟨iv, hi⟩
        dsimp at hlt
        match rv, hr, iv, hi with
        | 0, _, 1, _ => simp [B, piv, vec3]
        | _, _, 0, _ | 1, _, 1, _ => omega
        | rv + 2, hr, _, _ => omega
        | _, _, iv + 2, hi => omega
    }, ?_, ?_⟩
    · unfold curveC6Pt; rw [evalMonomial_vec3]; unfold zpowRat; dsimp [ratPow]; grind
    · unfold curveC6Pt; rw [evalMonomial_vec3]; unfold zpowRat; dsimp [ratPow]; grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · let u : Fin 3 → SUnitCoord 2
        | ⟨0, _⟩ => mkSUnit23 false 1 (-1)
        | ⟨1, _⟩ => mkSUnit23 false 4 (-1)
        | ⟨2, _⟩ => mkSUnit23 false 3 (-1)
      have heq : curveC6Pt (2 / 3) = (fun i => evalSUnit23 (u i)) := by
        funext i; rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ | 1, _ | 2, _ =>
          dsimp [curveC6Pt, pt3, u]; rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind
        | iv + 3, hi => omega
      rw [heq]
      exact no_rank2_relations_of_valuation_minor u (by decide)
    · let u : Fin 3 → SUnitCoord 2
        | ⟨0, _⟩ => mkSUnit23 true 1 2
        | ⟨1, _⟩ => mkSUnit23 false 3 1
        | ⟨2, _⟩ => mkSUnit23 true 4 0
      have heq : curveC6Pt (-18) = (fun i => evalSUnit23 (u i)) := by
        funext i; rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ | 1, _ | 2, _ =>
          dsimp [curveC6Pt, pt3, u]; rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind
        | iv + 3, hi => omega
      rw [heq]
      exact no_rank2_relations_of_valuation_minor u (by decide)
    · let u : Fin 3 → SUnitCoord 2
        | ⟨0, _⟩ => mkSUnit23 true 1 1
        | ⟨1, _⟩ => mkSUnit23 false 2 1
        | ⟨2, _⟩ => mkSUnit23 true 2 0
      have heq : curveC6Pt (-6) = (fun i => evalSUnit23 (u i)) := by
        funext i; rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ | 1, _ | 2, _ =>
          dsimp [curveC6Pt, pt3, u]; rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind
        | iv + 3, hi => omega
      rw [heq]
      exact no_rank2_relations_of_valuation_minor u (by decide)
    · let u : Fin 3 → SUnitCoord 2
        | ⟨0, _⟩ => mkSUnit23 false 2 0
        | ⟨1, _⟩ => mkSUnit23 false 1 0
        | ⟨2, _⟩ => mkSUnit23 false 1 1
      have heq : curveC6Pt 4 = (fun i => evalSUnit23 (u i)) := by
        funext i; rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ | 1, _ | 2, _ =>
          dsimp [curveC6Pt, pt3, u]; rw [evalSUnit23_mk]; unfold zpowRat; dsimp [signToRat, ratPow]; grind
        | iv + 3, hi => omega
      rw [heq]
      exact no_rank2_relations_of_valuation_minor u (by decide)

/-! ## Section 5: Pillar III - Exact Reduction of Skolem Vanishing to 1D Unlikely Intersections -/

/-- Exponential-polynomial / Binet representation `u_k = sum_{j=0}^{m-1} c_j * alpha_j^k`
    of a linear recurrence with nonzero coefficients and nonzero roots in `Q^*`. -/
structure ExpPolyRecurrence (m : Nat) where
  coeff : Fin m → Rat
  root : Fin m → Rat
  coeff_ne_zero : ∀ j, coeff j ≠ 0
  root_ne_zero : ∀ j, root j ≠ 0

namespace ExpPolyRecurrence

/-- 1D multiplicative subgroup orbit point `P_k = (alpha_0^k, ..., alpha_{m-1}^k) in G_m^m(Q)`. -/
def orbitPoint {m : Nat} (R : ExpPolyRecurrence m) (k : Nat) : Fin m → Rat :=
  fun j => ratPow (R.root j) k

def eval {m : Nat} (R : ExpPolyRecurrence m) (k : Nat) : Rat :=
  finSumRat (fun j => R.coeff j * ratPow (R.root j) k)

def inHyperplane {m : Nat} (R : ExpPolyRecurrence m) (P : Fin m → Rat) : Prop :=
  (∀ j, P j ≠ 0) ∧ finSumRat (fun j => R.coeff j * P j) = 0

/-- **Exact Skolem-to-Torus-Hyperplane Bridge:**
    A recurrence index `k` is a Skolem zero (`R.eval k = 0`) if and only if the 1D
    multiplicative orbit point `P_k = (alpha_0^k, ..., alpha_{m-1}^k)` lies in the
    projective hyperplane `H_c : sum_j c_j * X_j = 0` inside `G_m^m(Q)`. -/
theorem skolem_zero_iff_torus_hyperplane {m : Nat} (R : ExpPolyRecurrence m) (k : Nat) :
    R.eval k = 0 ↔ R.inHyperplane (R.orbitPoint k) := by
  unfold eval inHyperplane orbitPoint
  constructor
  · intro hz
    exact ⟨fun j => ratPow_ne_zero (R.root_ne_zero j) k, hz⟩
  · exact And.right

/-- Skolem non-degeneracy: no distinct root ratio `alpha_i / alpha_j` is a root of unity. -/
def isNonDegenerate {m : Nat} (R : ExpPolyRecurrence m) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ r : Nat, 0 < r → ratPow (R.root i / R.root j) r ≠ 1

/-- Diagonal torsion-coset fibre condition on `G_m^m`: there exist `i != j`, period `r >= 1`,
    and `r`-th root of unity `zeta` (`zeta^r = 1`) such that the arithmetic progression
    `k = q * r + 1` traps `P_k` inside the proper diagonal torsion coset `X_i = zeta * X_j`. -/
def hasDiagonalTorsionCosetFibre {m : Nat} (R : ExpPolyRecurrence m) : Prop :=
  ∃ i j : Fin m, i ≠ j ∧ ∃ r : Nat, 0 < r ∧ ∃ ζ : Rat,
    ratPow ζ r = 1 ∧ ∀ q : Nat, R.orbitPoint (q * r + 1) i = ζ * R.orbitPoint (q * r + 1) j

/-- **Exact Equivalence of Skolem Non-Degeneracy and Absence of Diagonal Torsion Cosets (`V^oa`):**
    `R` is Skolem non-degenerate if and only if no residue-class progression of its 1D orbit
    is trapped in a diagonal torsion coset `X_i = zeta * X_j` (`zeta^r = 1`). -/
theorem nondegenerate_iff_no_diagonal_torsion_coset {m : Nat} (R : ExpPolyRecurrence m) :
    R.isNonDegenerate ↔ ¬ R.hasDiagonalTorsionCosetFibre := by
  unfold isNonDegenerate hasDiagonalTorsionCosetFibre orbitPoint
  have hquot_pow : ∀ (a b : Rat), b ≠ 0 → ∀ n : Nat,
      ratPow (a / b) n = ratPow a n / ratPow b n := by
    intro a b hb n
    induction n with
    | zero => simp only [ratPow]; grind
    | succ k ih =>
      simp only [ratPow, ih]
      have hbk := ratPow_ne_zero hb k
      grind
  constructor
  · intro hnd ⟨i, j, hij, r, hr, ζ, hζr, hprog⟩
    have h0 := hprog 0
    simp only [Nat.zero_mul, ratPow] at h0
    have hrj := R.root_ne_zero j
    have hζ_eq : ζ = R.root i / R.root j := by grind
    rw [hζ_eq] at hζr
    exact hnd i j hij r hr hζr
  · intro hno i j hij r hr hpow1
    apply hno
    refine ⟨i, j, hij, r, hr, R.root i / R.root j, hpow1, ?_⟩
    intro q
    have hrj := R.root_ne_zero j
    have hpj := ratPow_ne_zero hrj (q * r + 1)
    rw [hquot_pow _ _ hrj r] at hpow1
    have hpr_eq : ratPow (R.root i) r = ratPow (R.root j) r := by
      have hpjr := ratPow_ne_zero hrj r
      grind
    rw [Nat.mul_comm q r, ratPow_add, ratPow_add, ratPow_mul_exp, ratPow_mul_exp, hpr_eq]
    simp only [ratPow]
    grind

end ExpPolyRecurrence

/-- **3-Term Skolem Normalisation onto the `S`-Unit Line `x + y = 1` in `G_m^2`:**
    For any 3-term exponential polynomial `R : ExpPolyRecurrence 3`, `R.eval k = 0` holds
    if and only if the normalised ratio point
    `( -(c_1 / c_0) * (alpha_1 / alpha_0)^k, -(c_2 / c_0) * (alpha_2 / alpha_0)^k )`
    lies on the open-anomalous `S`-unit line `x + y = 1` in `G_m^2`. -/
theorem skolem_three_term_iff_sunit_line (R : ExpPolyRecurrence 3) (k : Nat) :
    R.eval k = 0 ↔
      (-(R.coeff 1 / R.coeff 0) * ratPow (R.root 1 / R.root 0) k) +
      (-(R.coeff 2 / R.coeff 0) * ratPow (R.root 2 / R.root 0) k) = 1 := by
  have hquot_pow : ∀ (a b : Rat), b ≠ 0 → ∀ n : Nat,
      ratPow (a / b) n = ratPow a n / ratPow b n := by
    intro a b hb n
    induction n with
    | zero => simp only [ratPow]; grind
    | succ k' ih =>
      simp only [ratPow, ih]
      have hbk := ratPow_ne_zero hb k'
      grind
  unfold ExpPolyRecurrence.eval
  simp only [finSumRat]
  have hc0 := R.coeff_ne_zero 0
  have hr0 := R.root_ne_zero 0
  have hp0 := ratPow_ne_zero hr0 k
  rw [hquot_pow _ _ hr0 k, hquot_pow _ _ hr0 k]
  change R.coeff 0 * ratPow (R.root 0) k +
    (R.coeff 1 * ratPow (R.root 1) k + (R.coeff 2 * ratPow (R.root 2) k + 0)) = 0 ↔ _
  grind

/-- **Degenerate Skolem Counterexample (`alpha_0 / alpha_1 = -1` Torsion Coset):**
    When `alpha_0 = 2, alpha_1 = -2` (`alpha_0 / alpha_1 = -1`, a 2nd root of unity),
    `u_k = 2^k - (-2)^k` vanishes at every even `k = 2 * q`, while `v_k = 2^k + (-2)^k`
    vanishes at every odd `k = 2 * q + 1`, destroying every finite Skolem ceiling `K_0`. -/
def degenerateEvenRec : ExpPolyRecurrence 2 where
  coeff := fun j => if j.val = 0 then 1 else -1
  root := fun j => if j.val = 0 then 2 else -2
  coeff_ne_zero := by intro j; rcases j with ⟨jv, hj⟩; match jv, hj with | 0, _ | 1, _ => dsimp; grind | jv + 2, hj => omega
  root_ne_zero := by intro j; rcases j with ⟨jv, hj⟩; match jv, hj with | 0, _ | 1, _ => dsimp; grind | jv + 2, hj => omega

def degenerateOddRec : ExpPolyRecurrence 2 where
  coeff := fun _ => 1
  root := fun j => if j.val = 0 then 2 else -2
  coeff_ne_zero := by intro _; dsimp; grind
  root_ne_zero := by intro j; rcases j with ⟨jv, hj⟩; match jv, hj with | 0, _ | 1, _ => dsimp; grind | jv + 2, hj => omega

theorem skolem_degenerate_torsion_coset_infinite_zeros :
    ¬ degenerateEvenRec.isNonDegenerate ∧
    (∀ q : Nat, degenerateEvenRec.eval (2 * q) = 0) ∧
    (∀ q : Nat, degenerateOddRec.eval (2 * q + 1) = 0) ∧
    (∀ K₀ : Nat, ∃ k : Nat, K₀ < k ∧ degenerateEvenRec.eval k = 0) ∧
    (∀ K₀ : Nat, ∃ k : Nat, K₀ < k ∧ degenerateOddRec.eval k = 0) := by
  have hneg2_even : ∀ q : Nat, ratPow (-2) (2 * q) = ratPow 2 (2 * q) := by
    intro q; induction q with
    | zero => rfl
    | succ q' ih =>
      have : 2 * (q' + 1) = 2 * q' + 2 := by omega
      rw [this, ratPow_add, ratPow_add, ih]
      have hsq : ratPow (-2) 2 = ratPow 2 2 := by dsimp [ratPow]; grind
      rw [hsq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnd
    have := hnd 0 1 (by decide) 2 (by omega)
    exact this (by dsimp [degenerateEvenRec, ratPow]; grind)
  · intro q
    unfold ExpPolyRecurrence.eval degenerateEvenRec
    simp only [finSumRat]
    change 1 * ratPow 2 (2 * q) + ((-1) * ratPow (-2) (2 * q) + 0) = 0
    rw [hneg2_even q]; grind
  · intro q
    unfold ExpPolyRecurrence.eval degenerateOddRec
    simp only [finSumRat]
    change 1 * ratPow 2 (2 * q + 1) + (1 * ratPow (-2) (2 * q + 1) + 0) = 0
    have h2 : 2 * q + 1 = 1 + 2 * q := by omega
    rw [h2, ratPow_add, ratPow_add, hneg2_even q]
    simp only [ratPow]
    grind
  · intro K₀
    refine ⟨2 * (K₀ + 1), by omega, ?_⟩
    unfold ExpPolyRecurrence.eval degenerateEvenRec
    simp only [finSumRat]
    change 1 * ratPow 2 (2 * (K₀ + 1)) + ((-1) * ratPow (-2) (2 * (K₀ + 1)) + 0) = 0
    rw [hneg2_even (K₀ + 1)]; grind
  · intro K₀
    refine ⟨2 * (K₀ + 1) + 1, by omega, ?_⟩
    unfold ExpPolyRecurrence.eval degenerateOddRec
    simp only [finSumRat]
    change 1 * ratPow 2 (2 * (K₀ + 1) + 1) + (1 * ratPow (-2) (2 * (K₀ + 1) + 1) + 0) = 0
    have h2 : 2 * (K₀ + 1) + 1 = 1 + 2 * (K₀ + 1) := by omega
    rw [h2, ratPow_add, ratPow_add, hneg2_even (K₀ + 1)]
    simp only [ratPow]; grind

/-- **Non-Degenerate 2-Term Skolem Uniqueness Theorem:**
    Every non-degenerate 2-term recurrence `c_0 * alpha_0^k + c_1 * alpha_1^k` has AT MOST
    ONE zero across all `k in Nat`. -/
theorem skolem_nondegenerate_two_term_unique_zero (R : ExpPolyRecurrence 2)
    (hnd : R.isNonDegenerate) {k₁ k₂ : Nat}
    (hz₁ : R.eval k₁ = 0) (hz₂ : R.eval k₂ = 0) :
    k₁ = k₂ := by
  have hquot_pow : ∀ (a b : Rat), b ≠ 0 → ∀ n : Nat,
      ratPow (a / b) n = ratPow a n / ratPow b n := by
    intro a b hb n
    induction n with
    | zero => simp only [ratPow]; grind
    | succ k' ih => simp only [ratPow, ih]; have := ratPow_ne_zero hb k'; grind
  unfold ExpPolyRecurrence.eval at hz₁ hz₂
  simp only [finSumRat] at hz₁ hz₂
  change R.coeff 0 * ratPow (R.root 0) k₁ + (R.coeff 1 * ratPow (R.root 1) k₁ + 0) = 0 at hz₁
  change R.coeff 0 * ratPow (R.root 0) k₂ + (R.coeff 1 * ratPow (R.root 1) k₂ + 0) = 0 at hz₂
  have hc0 := R.coeff_ne_zero 0
  have hc1 := R.coeff_ne_zero 1
  have hr0 := R.root_ne_zero 0
  have hr1 := R.root_ne_zero 1
  by_cases heq : k₁ = k₂
  · exact heq
  · exfalso
    by_cases hlt : k₁ < k₂
    · let d := k₂ - k₁
      have hd : 0 < d := by omega
      have hk2 : k₂ = k₁ + d := by omega
      rw [hk2, ratPow_add, ratPow_add] at hz₂
      have hp0 := ratPow_ne_zero hr0 k₁
      have hp1 := ratPow_ne_zero hr1 k₁
      have hp1d := ratPow_ne_zero hr1 d
      have hrat1 : ratPow (R.root 0 / R.root 1) d = 1 := by
        rw [hquot_pow _ _ hr1 d]
        grind
      exact hnd 0 1 (by decide) d hd hrat1
    · let d := k₁ - k₂
      have hd : 0 < d := by omega
      have hk1 : k₁ = k₂ + d := by omega
      rw [hk1, ratPow_add, ratPow_add] at hz₁
      have hp0 := ratPow_ne_zero hr0 k₂
      have hp1 := ratPow_ne_zero hr1 k₂
      have hp1d := ratPow_ne_zero hr1 d
      have hrat1 : ratPow (R.root 0 / R.root 1) d = 1 := by
        rw [hquot_pow _ _ hr1 d]
        grind
      exact hnd 0 1 (by decide) d hd hrat1

/-- **Sharp `p`-adic Valuation Skolem Ceiling on 2-Term `S`-Unit Recurrences:**
    If `c_0 * alpha_0^k + c_1 * alpha_1^k = 0` over `S`-units with distinct valuation
    rates `v_p(alpha_0) != v_p(alpha_1)` at some place `p in S`, then every zero obeys
    `k <= |v_p(c_1) - v_p(c_0)| / |v_p(alpha_0) - v_p(alpha_1)|`. -/
theorem skolem_two_term_padic_valuation_ceiling
    {r : Nat} (c₀ c₁ α₀ α₁ : SUnitCoord r) (p : Fin r)
    (hsep : α₀.val p ≠ α₁.val p) {k : Nat}
    (hval_eq : c₀.val p + (k : Int) * α₀.val p = c₁.val p + (k : Int) * α₁.val p) :
    k ≤ (c₁.val p - c₀.val p).natAbs / (α₀.val p - α₁.val p).natAbs := by
  have hmul : (k : Int) * (α₀.val p - α₁.val p) = c₁.val p - c₀.val p := by grind
  have habs := congrArg Int.natAbs hmul
  rw [Int.natAbs_mul] at habs
  have hknat : (k : Int).natAbs = k := rfl
  rw [hknat] at habs
  have hpos : 0 < (α₀.val p - α₁.val p).natAbs := by omega
  have hdiv : (k * (α₀.val p - α₁.val p).natAbs) / (α₀.val p - α₁.val p).natAbs = k :=
    Nat.mul_div_cancel k hpos
  rw [← habs, hdiv]
  omega

/-- **Kernel-Certified Non-Degenerate Order-3 Integer Companion Recurrence:**
    `u_0 = -1, u_1 = 0, u_2 = 0`, `u_{k+3} = 6 * u_{k+2} - 11 * u_{k+1} + 6 * u_k`,
    with characteristic roots `(1, 2, 3)` and closed form `u_k = -3 + 3 * 2^k - 3^k`.
    Reducing via `skolem_three_term_iff_sunit_line` to `sunit23_signed_unit_equation_complete`
    proves unconditionally across ALL `k in Nat` that `u_k = 0 <-> k = 1 or k = 2`
    (sharp finite Skolem ceiling `K_0 = 2`). -/
def order3Companion : Nat → Int
  | 0 => -1
  | 1 => 0
  | 2 => 0
  | k + 3 => 6 * order3Companion (k + 2) - 11 * order3Companion (k + 1) + 6 * order3Companion k

def order3ExpPoly : ExpPolyRecurrence 3 where
  coeff
    | ⟨0, _⟩ => -3
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => -1
  root
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
  coeff_ne_zero := by
    intro j; rcases j with ⟨jv, hj⟩
    match jv, hj with | 0, _ | 1, _ | 2, _ => dsimp; grind | jv + 3, hj => omega
  root_ne_zero := by
    intro j; rcases j with ⟨jv, hj⟩
    match jv, hj with | 0, _ | 1, _ | 2, _ => dsimp; grind | jv + 3, hj => omega

theorem order3Companion_closed_form :
    ∀ k : Nat, order3Companion k = -3 + 3 * ((2 ^ k : Nat) : Int) - ((3 ^ k : Nat) : Int)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by
    have ih0 := order3Companion_closed_form k
    have ih1 := order3Companion_closed_form (k + 1)
    have ih2 := order3Companion_closed_form (k + 2)
    simp only [order3Companion, ih0, ih1, ih2, Nat.pow_succ]
    omega

theorem order3Companion_eq_expPoly (k : Nat) :
    ((order3Companion k : Int) : Rat) = order3ExpPoly.eval k := by
  rw [order3Companion_closed_form]
  unfold ExpPolyRecurrence.eval order3ExpPoly
  simp only [finSumRat, ratPow_one]
  change ((-3 + 3 * ((2 ^ k : Nat) : Int) - ((3 ^ k : Nat) : Int) : Int) : Rat) =
    (-3 : Rat) * 1 + ((3 : Rat) * ratPow 2 k + ((-1 : Rat) * ratPow 3 k + 0))
  rw [ratPow2_eq_nat k, ratPow3_eq_nat k]
  have hcast : ∀ a b : Int, ((a + b : Int) : Rat) = (a : Rat) + (b : Rat) := fun _ _ => by exact_mod_cast rfl
  have hsub : ∀ a b : Int, ((a - b : Int) : Rat) = (a : Rat) - (b : Rat) := fun _ _ => by exact_mod_cast rfl
  have hmul : ∀ a b : Int, ((a * b : Int) : Rat) = (a : Rat) * (b : Rat) := fun _ _ => by exact_mod_cast rfl
  rw [hsub, hcast, hmul]
  have h2 : (((2 ^ k : Nat) : Int) : Rat) = ((2 ^ k : Nat) : Rat) := rfl
  have h3 : (((3 ^ k : Nat) : Int) : Rat) = ((3 ^ k : Nat) : Rat) := rfl
  rw [h2, h3]
  grind

theorem skolem_order3_sunit23_complete_certification :
    order3ExpPoly.isNonDegenerate ∧
    (∀ k : Nat, order3Companion k = 0 ↔ k = 1 ∨ k = 2) ∧
    (∀ k : Nat, 2 < k → order3Companion k ≠ 0) := by
  have hgt1_pow : ∀ (q : Rat), 1 < q → ∀ r : Nat, 0 < r → (1 : Rat) < ratPow q r :=
    fun _ hq r hr => ratPow_gt_one hq r hr
  have hlt1_pow : ∀ (q : Rat), 0 < q → q < 1 → ∀ r : Nat, 0 < r → ratPow q r < 1 :=
    fun _ hq0 hq1 r hr => ratPow_lt_one hq0 hq1 r hr
  have hnd : order3ExpPoly.isNonDegenerate := by
    intro i j hij r hr
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, hi, jv, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact False.elim (hij rfl)
    | 0, hi, 1, hj =>
      have : order3ExpPoly.root ⟨0, hi⟩ / order3ExpPoly.root ⟨1, hj⟩ = 1 / 2 := rfl
      rw [this]; have := hlt1_pow (1 / 2) (by grind) (by grind) r hr; grind
    | 0, hi, 2, hj =>
      have : order3ExpPoly.root ⟨0, hi⟩ / order3ExpPoly.root ⟨2, hj⟩ = 1 / 3 := rfl
      rw [this]; have := hlt1_pow (1 / 3) (by grind) (by grind) r hr; grind
    | 1, hi, 0, hj =>
      have : order3ExpPoly.root ⟨1, hi⟩ / order3ExpPoly.root ⟨0, hj⟩ = 2 := by
        dsimp [order3ExpPoly]; grind
      rw [this]; have := hgt1_pow 2 (by grind) r hr; grind
    | 1, hi, 2, hj =>
      have : order3ExpPoly.root ⟨1, hi⟩ / order3ExpPoly.root ⟨2, hj⟩ = 2 / 3 := rfl
      rw [this]; have := hlt1_pow (2 / 3) (by grind) (by grind) r hr; grind
    | 2, hi, 0, hj =>
      have : order3ExpPoly.root ⟨2, hi⟩ / order3ExpPoly.root ⟨0, hj⟩ = 3 := by
        dsimp [order3ExpPoly]; grind
      rw [this]; have := hgt1_pow 3 (by grind) r hr; grind
    | 2, hi, 1, hj =>
      have : order3ExpPoly.root ⟨2, hi⟩ / order3ExpPoly.root ⟨1, hj⟩ = 3 / 2 := rfl
      rw [this]; have := hgt1_pow (3 / 2) (by grind) r hr; grind
    | iv + 3, hi, _, _ => omega
    | _, _, jv + 3, hj => omega
  have hiff : ∀ k : Nat, order3Companion k = 0 ↔ k = 1 ∨ k = 2 := by
    intro k
    constructor
    · intro hz
      have hrat0 : order3ExpPoly.eval k = 0 := by
        rw [← order3Companion_eq_expPoly k, hz]; rfl
      have hline := (skolem_three_term_iff_sunit_line order3ExpPoly k).mp hrat0
      let u : SUnitCoord 2 := mkSUnit23 false (k : Int) 0
      let v : SUnitCoord 2 := mkSUnit23 true 0 ((k : Int) - 1)
      have hu_eq : evalSUnit23 u =
          -(order3ExpPoly.coeff 1 / order3ExpPoly.coeff 0) *
            ratPow (order3ExpPoly.root 1 / order3ExpPoly.root 0) k := by
        rw [evalSUnit23_mk, zpowRat_ofNat, zpowRat_zero]
        have hr : order3ExpPoly.root 1 / order3ExpPoly.root 0 = 2 := by dsimp [order3ExpPoly]; grind
        have hc : -(order3ExpPoly.coeff 1 / order3ExpPoly.coeff 0) = 1 := by dsimp [order3ExpPoly]; grind
        rw [hr, hc]; dsimp [signToRat]; grind
      have hv_eq : evalSUnit23 v =
          -(order3ExpPoly.coeff 2 / order3ExpPoly.coeff 0) *
            ratPow (order3ExpPoly.root 2 / order3ExpPoly.root 0) k := by
        rw [evalSUnit23_mk, zpowRat_zero]
        have hsub : (k : Int) - 1 = (k : Int) + (-1) := by omega
        rw [hsub, zpowRat_add (by grind), zpowRat_ofNat, zpowRat_neg_one_exp]
        have hr : order3ExpPoly.root 2 / order3ExpPoly.root 0 = 3 := by dsimp [order3ExpPoly]; grind
        have hc : -(order3ExpPoly.coeff 2 / order3ExpPoly.coeff 0) = -(1 / 3) := by dsimp [order3ExpPoly]; grind
        rw [hr, hc]; dsimp [signToRat]; grind
      have huv1 : evalSUnit23 u + evalSUnit23 v = 1 := by rw [hu_eq, hv_eq]; exact hline
      have hbox := ((sunit23_signed_unit_equation_complete u v).2 huv1).1
      have hk_le3 : k ≤ 3 := by
        have h0 : (u.val 0).natAbs ≤ boxValHeight u := finMaxNat_ge (fun j => (u.val j).natAbs) 0
        have hu0 : (u.val 0).natAbs = k := rfl
        omega
      match k with
      | 0 => simp [order3Companion] at hz
      | 1 => exact Or.inl rfl
      | 2 => exact Or.inr rfl
      | 3 =>
        have : order3Companion 3 = -6 := rfl
        omega
      | k' + 4 => omega
    · rintro (rfl | rfl) <;> rfl
  refine ⟨hnd, hiff, ?_⟩
  intro k hk hz
  rcases (hiff k).mp hz with rfl | rfl <;> omega

/-! ## Section 6: Pillar IV - Exact Bare-Operator Equivalence to `P1 + P2 + P4` Coercivity-Defect Trapping and Boundary Sharpness -/

/-- Shared quantitative triple `(omega, gamma, epsilon)` of the `P1 + P2 + P4` master engine. -/
structure P124Triple where
  ω : Rat
  γ : Rat
  ε : Rat

def P124Triple.margin (t : P124Triple) : Rat :=
  t.ω * t.γ - t.ε

def P124Triple.valid (t : P124Triple) : Prop :=
  0 < t.ω ∧ 0 < t.γ ∧ 0 ≤ t.ε ∧ t.ε < t.ω * t.γ

theorem P124Triple.margin_pos {t : P124Triple} (hv : t.valid) : 0 < t.margin := by
  unfold margin valid at *
  grind

/-- Full linear + quadratic `P1 + P2 + P4` coercivity-defect trapping system
    (`M * H <= B_lin + kappa_2 * H^2`). -/
structure P124CoercivitySystem where
  triple : P124Triple
  B_lin : Rat
  κ₂ : Rat

/-- Effective Zilber-Pink height-codimension gate on `V^oa <= G_m^n`:
    - `codimExcess = codim T - dim V >= 1` (overdetermination slack driving `P1` short relations)
    - `lehmerFloor > 0` (`P2` archimedean / Dobrowolski-Lehmer height lower-bound coefficient)
    - `perExcessGain > 0` (effective slope per unit codimension excess)
    - `anomalousLeak >= 0` (residual coordinate coupling on `V^oa`)
    - `finitePlaceBudget >= 0` (`P4` finite-place `S` and defining-equation height offset)
    - `degreeCoupling >= 0` (quadratic auxiliary-polynomial degree coupling cost). -/
structure ZilberPinkHeightGate where
  codimExcess : Int
  lehmerFloor : Rat
  perExcessGain : Rat
  anomalousLeak : Rat
  finitePlaceBudget : Rat
  degreeCoupling : Rat

def ZilberPinkHeightGate.effectiveGain (G : ZilberPinkHeightGate) : Rat :=
  (G.codimExcess : Rat) * G.perExcessGain

def ZilberPinkHeightGate.defectMargin (G : ZilberPinkHeightGate) : Rat :=
  G.lehmerFloor * G.effectiveGain - G.anomalousLeak

def zpGateToP124 (G : ZilberPinkHeightGate) : P124CoercivitySystem where
  triple := {
    ω := G.lehmerFloor
    γ := G.effectiveGain
    ε := G.anomalousLeak
  }
  B_lin := G.finitePlaceBudget
  κ₂ := G.degreeCoupling

def p124ToUnitZPGate (S : P124CoercivitySystem) : ZilberPinkHeightGate where
  codimExcess := 1
  lehmerFloor := S.triple.ω
  perExcessGain := S.triple.γ
  anomalousLeak := S.triple.ε
  finitePlaceBudget := S.B_lin
  degreeCoupling := S.κ₂

/-- **Exact Bidirectional Bare-Operator Isomorphism (Unit Codimension Excess `Delta = 1`):**
    `zpGateToP124` and `p124ToUnitZPGate` are mutually inverse bijections preserving the
    defect margin `M = omega * gamma - epsilon`, linear place budget `B_lin`, and quadratic
    degree coupling `kappa_2`, with monotonic margin boost for higher codimension excess `Delta >= 1`. -/
theorem zp_p124_bidirectional_morphism :
    (∀ S : P124CoercivitySystem, zpGateToP124 (p124ToUnitZPGate S) = S) ∧
    (∀ G : ZilberPinkHeightGate, G.codimExcess = 1 → p124ToUnitZPGate (zpGateToP124 G) = G) ∧
    (∀ G : ZilberPinkHeightGate, (zpGateToP124 G).triple.margin = G.defectMargin) ∧
    (∀ G : ZilberPinkHeightGate, 1 ≤ G.codimExcess → 0 < G.lehmerFloor → 0 < G.perExcessGain →
      G.lehmerFloor * G.perExcessGain - G.anomalousLeak ≤ G.defectMargin) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    cases S with | mk t B k2 =>
    cases t
    simp [zpGateToP124, p124ToUnitZPGate, ZilberPinkHeightGate.effectiveGain]
  · intro G h1
    cases G
    simp only at h1
    subst h1
    simp [zpGateToP124, p124ToUnitZPGate, ZilberPinkHeightGate.effectiveGain]
  · intro G; rfl
  · intro G hex hω hγ0
    unfold ZilberPinkHeightGate.defectMargin ZilberPinkHeightGate.effectiveGain
    have hex_rat : (1 : Rat) ≤ (G.codimExcess : Rat) := by exact_mod_cast hex
    have h1 : 1 * G.perExcessGain ≤ (G.codimExcess : Rat) * G.perExcessGain :=
      Rat.mul_le_mul_of_nonneg_right hex_rat (Rat.le_of_lt hγ0)
    have h2 : G.lehmerFloor * (1 * G.perExcessGain) ≤
        G.lehmerFloor * ((G.codimExcess : Rat) * G.perExcessGain) :=
      Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hω)
    grind

/-- **Linear Effective Zilber-Pink `<->` `P124` Height-Trapping Equivalence (`kappa_2 = 0`):**
    For `B_lin > 0`, a finite height ceiling `H_max >= 0` bounding all `H >= 0` satisfying
    the `P2 + P4` balance `omega * gamma * H <= B_lin + epsilon * H` exists if and only if
    `G.defectMargin > 0`, in which case `H <= B_lin / G.defectMargin` is sharp. -/
theorem zp_p124_linear_height_trapping_iff (G : ZilberPinkHeightGate)
    (hB : 0 < G.finitePlaceBudget) :
    (∃ H_max : Rat, 0 ≤ H_max ∧
      ∀ H : Rat, 0 ≤ H →
        G.lehmerFloor * G.effectiveGain * H ≤ G.finitePlaceBudget + G.anomalousLeak * H →
        H ≤ H_max) ↔
      0 < (zpGateToP124 G).triple.margin := by
  have hmeq : (zpGateToP124 G).triple.margin =
      G.lehmerFloor * G.effectiveGain - G.anomalousLeak := rfl
  rw [hmeq]
  let M := G.lehmerFloor * G.effectiveGain - G.anomalousLeak
  change (∃ H_max : Rat, 0 ≤ H_max ∧ ∀ H : Rat, 0 ≤ H →
    G.lehmerFloor * G.effectiveGain * H ≤ G.finitePlaceBudget + G.anomalousLeak * H → H ≤ H_max) ↔ 0 < M
  constructor
  · rintro ⟨H_max, _, htrap⟩
    by_cases hM : 0 < M
    · exact hM
    · exfalso
      have hM_le : M ≤ 0 := by grind
      let H_test : Rat := H_max + 1
      have hHt_nonneg : 0 ≤ H_test := by grind
      have hMH : M * H_test ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_right hM_le hHt_nonneg
        grind
      have hbal : G.lehmerFloor * G.effectiveGain * H_test ≤
          G.finitePlaceBudget + G.anomalousLeak * H_test := by
        have : G.lehmerFloor * G.effectiveGain * H_test - G.anomalousLeak * H_test = M * H_test := by
          dsimp only [M]; grind
        grind
      have hle := htrap H_test hHt_nonneg hbal
      dsimp only [H_test] at hle
      grind
  · intro hM
    refine ⟨G.finitePlaceBudget / M, Rat.le_of_lt (rat_div_pos hB hM), ?_⟩
    intro H _ hbal
    rw [rat_le_div_iff_mul_le hM]
    have : H * M = G.lehmerFloor * G.effectiveGain * H - G.anomalousLeak * H := by
      dsimp only [M]; grind
    grind

theorem zp_quadratic_completion_identity (M B_lin κ₂ r : Rat) :
    4 * κ₂ * (M * r - B_lin - κ₂ * r * r) =
      (M * M - 4 * κ₂ * B_lin) - (2 * κ₂ * r - M) * (2 * κ₂ * r - M) := by
  grind

/-- **Quadratic Effective Zilber-Pink `<->` `P124` Coercivity-Defect Trapping Dichotomy:**
    For `M = G.defectMargin > 0` and `kappa_2 = G.degreeCoupling > 0`, a finite height
    barrier `r_trap >= 0` satisfying `B_lin + kappa_2 * r_trap^2 <= M * r_trap` exists
    if and only if `4 * kappa_2 * B_lin <= M^2`; and under `8 * kappa_2 * B_lin <= M^2`,
    `r_trap = 2 * B_lin / M` contracts `[0, r_trap]` into `[0, (3/2) * B_lin / M]` with
    quadratic Lipschitz slope `<= (1/2) * M`. -/
theorem zp_p124_quadratic_trapping_and_contraction (G : ZilberPinkHeightGate)
    (hM : 0 < G.defectMargin) (hκ : 0 < G.degreeCoupling) :
    let S := zpGateToP124 G
    let M := S.triple.margin
    ((∃ r_trap : Rat, 0 ≤ r_trap ∧ S.B_lin + S.κ₂ * r_trap * r_trap ≤ M * r_trap) ↔
      4 * S.κ₂ * S.B_lin ≤ M * M) ∧
    (0 ≤ S.B_lin → 8 * S.κ₂ * S.B_lin ≤ M * M →
      let r_trap := 2 * S.B_lin / M
      (∀ H : Rat, 0 ≤ H → H ≤ r_trap → S.B_lin + S.κ₂ * (H * H) ≤ M * r_trap) ∧
      (∀ H₁ H₂ : Rat, H₁ ≤ r_trap → H₂ ≤ r_trap → S.κ₂ * (H₁ + H₂) ≤ (1 / 2) * M)) := by
  intro S M
  have hM_pos : 0 < M := hM
  have hκ_pos : 0 < S.κ₂ := hκ
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨r, _, hr⟩
      have hdiff : 0 ≤ M * r - S.B_lin - S.κ₂ * r * r := by grind
      have h4 : 0 ≤ 4 * S.κ₂ * (M * r - S.B_lin - S.κ₂ * r * r) :=
        Rat.mul_nonneg (by grind) hdiff
      have hid := zp_quadratic_completion_identity M S.B_lin S.κ₂ r
      have hsq := rat_sq_nonneg (2 * S.κ₂ * r - M)
      grind
    · intro hdisc
      let r : Rat := M / (2 * S.κ₂)
      have h2κ : 0 < 2 * S.κ₂ := by grind
      refine ⟨r, Rat.le_of_lt (rat_div_pos hM_pos h2κ), ?_⟩
      have hz : 2 * S.κ₂ * r - M = 0 := by dsimp [r]; grind
      have hid := zp_quadratic_completion_identity M S.B_lin S.κ₂ r
      rw [hz] at hid
      have h4pos : 0 < 4 * S.κ₂ := by grind
      have hprod : 0 ≤ 4 * S.κ₂ * (M * r - S.B_lin - S.κ₂ * r * r) := by grind
      have hnn := rat_nonneg_of_pos_mul_nonneg h4pos hprod
      grind
  · intro hB0 h8 r_trap
    have hr_nonneg : 0 ≤ r_trap := by
      dsimp [r_trap]
      by_cases hBz : S.B_lin = 0
      · rw [hBz]; grind
      · exact Rat.le_of_lt (rat_div_pos (by grind) hM_pos)
    have hMr : M * r_trap = 2 * S.B_lin := by dsimp [r_trap]; grind
    constructor
    · intro H hH0 hHle
      have hsq1 : H * H ≤ H * r_trap := Rat.mul_le_mul_of_nonneg_left hHle hH0
      have hsq2 : H * r_trap ≤ r_trap * r_trap := Rat.mul_le_mul_of_nonneg_right hHle hr_nonneg
      have hsq : H * H ≤ r_trap * r_trap := by grind
      have hκsq : S.κ₂ * (H * H) ≤ S.κ₂ * (r_trap * r_trap) :=
        Rat.mul_le_mul_of_nonneg_left hsq (Rat.le_of_lt hκ_pos)
      have hMM : 0 < M * M := Rat.mul_pos hM_pos hM_pos
      have hrr_MM : (S.κ₂ * (r_trap * r_trap)) * (M * M) = 4 * S.κ₂ * S.B_lin * S.B_lin := by
        calc (S.κ₂ * (r_trap * r_trap)) * (M * M)
          _ = S.κ₂ * ((M * r_trap) * (M * r_trap)) := by grind
          _ = S.κ₂ * ((2 * S.B_lin) * (2 * S.B_lin)) := by rw [hMr]
          _ = 4 * S.κ₂ * S.B_lin * S.B_lin := by grind
      have hhalf_MM : ((1 / 2) * S.B_lin) * (M * M) ≥ 4 * S.κ₂ * S.B_lin * S.B_lin := by
        have := Rat.mul_le_mul_of_nonneg_right h8 hB0
        grind
      have hκ_le_half : S.κ₂ * (r_trap * r_trap) ≤ (1 / 2) * S.B_lin := by
        by_cases hc : S.κ₂ * (r_trap * r_trap) ≤ (1 / 2) * S.B_lin
        · exact hc
        · have hgt : (1 / 2) * S.B_lin < S.κ₂ * (r_trap * r_trap) := by grind
          have hm := Rat.mul_lt_mul_of_pos_right hgt hMM
          grind
      rw [hMr]
      grind
    · intro H₁ H₂ h1 h2
      have hsum : H₁ + H₂ ≤ 2 * r_trap := by grind
      have hκsum : S.κ₂ * (H₁ + H₂) ≤ S.κ₂ * (2 * r_trap) :=
        Rat.mul_le_mul_of_nonneg_left hsum (Rat.le_of_lt hκ_pos)
      have hmulM : (S.κ₂ * (2 * r_trap)) * M = 4 * S.κ₂ * S.B_lin := by
        calc (S.κ₂ * (2 * r_trap)) * M
          _ = 2 * S.κ₂ * (M * r_trap) := by grind
          _ = 2 * S.κ₂ * (2 * S.B_lin) := by rw [hMr]
          _ = 4 * S.κ₂ * S.B_lin := by grind
      have h4_le : 4 * S.κ₂ * S.B_lin ≤ ((1 / 2) * M) * M := by grind
      by_cases hc : S.κ₂ * (H₁ + H₂) ≤ (1 / 2) * M
      · exact hc
      · have hgt : (1 / 2) * M < S.κ₂ * (H₁ + H₂) := by grind
        have hgt2 : (1 / 2) * M < S.κ₂ * (2 * r_trap) := by grind
        have hm := Rat.mul_lt_mul_of_pos_right hgt2 hM_pos
        grind

/-- Constructive finite list of all signed `S`-unit coordinates of box height `<= H_nat`,
    of exact Northcott cardinality `2 * (2 * H_nat + 1)^r`. -/
def northcottSUnitBox (r H_nat : Nat) : List (SUnitCoord r) :=
  (intBoxVecs r H_nat).map (SUnitCoord.mk false) ++
  (intBoxVecs r H_nat).map (SUnitCoord.mk true)

theorem northcott_sunit_finiteness (r H_nat : Nat) :
    (northcottSUnitBox r H_nat).length = 2 * ((2 * H_nat + 1) ^ r) ∧
    (northcottSUnitBox r H_nat).Nodup ∧
    (∀ u : SUnitCoord r, boxValHeight u ≤ H_nat ↔ u ∈ northcottSUnitBox r H_nat) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [northcottSUnitBox, List.length_append, List.length_map, length_intBoxVecs]
    omega
  · unfold northcottSUnitBox
    apply nodup_append_disjoint
    · exact nodup_map_inj (fun _ _ h => (SUnitCoord.mk.inj h).2) (nodup_intBoxVecs r H_nat)
    · exact nodup_map_inj (fun _ _ h => (SUnitCoord.mk.inj h).2) (nodup_intBoxVecs r H_nat)
    · intro u hu1 hu2
      rcases List.mem_map.mp hu1 with ⟨v1, _, rfl⟩
      rcases List.mem_map.mp hu2 with ⟨v2, _, heq⟩
      cases heq
  · intro u
    unfold northcottSUnitBox boxValHeight
    simp only [List.mem_append, List.mem_map, ← mem_intBoxVecs_iff]
    cases u with | mk b v =>
    cases b <;> simp

/-- **Master Three-Way Boundary Sharpness Theorem:**
    Dropping ANY ONE of `{anomalous-locus exclusion V^oa, height positivity / Lehmer floor,
    Skolem root-ratio non-degeneracy}` while keeping the other hypotheses intact destroys
    finiteness / height trapping. -/
theorem zp_three_way_boundary_sharpness :
    (∀ H_max : Nat, ∃ k : Nat, 0 < k ∧
      anomalousCurveGm3 (anomalousCurvePt k) ∧
      evalMonomial (anomalousCurvePt k) (vec3 1 1 0) = 1 ∧
      evalMonomial (anomalousCurvePt k) (vec3 ((k + 1 : Nat) : Int) 0 (-(k : Int))) = 1 ∧
      H_max < k + 1) ∧
    ((∀ G : ZilberPinkHeightGate, G.lehmerFloor = 0 → 0 ≤ G.anomalousLeak →
        0 < G.finitePlaceBudget →
        ¬ ∃ H_max : Rat, 0 ≤ H_max ∧ ∀ H : Rat, 0 ≤ H →
            G.lehmerFloor * G.effectiveGain * H ≤ G.finitePlaceBudget + G.anomalousLeak * H →
            H ≤ H_max) ∧
     (∀ D_max : Nat, ∃ k : Nat, 2 ≤ k ∧
        let x := (1 : Rat) / ratPow 2 k
        let y := 1 - x
        x ≠ 0 ∧ y ≠ 0 ∧ x + y = 1 ∧
        (∀ r : Nat, 0 < r → ratPow (x / y) r ≠ 1) ∧
        (D_max : Rat) < ratPow 2 k)) ∧
    (∀ K₀ : Nat, ∃ k : Nat, K₀ < k ∧
      degenerateEvenRec.eval k = 0 ∧
      boxValHeight (mkSUnit23 false (k : Int) 0) = k) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro H_max
    let k := H_max + 1
    have hk : 0 < k := by omega
    have hpt := (anomalous_curve_gm3_voa_necessity.2.2.1 k hk)
    exact ⟨k, hk, hpt.1, hpt.2.1, hpt.2.2, by omega⟩
  · intro G h0 _ hB hex
    have hm := (zp_p124_linear_height_trapping_iff G hB).mp hex
    have hmeq : (zpGateToP124 G).triple.margin =
        G.lehmerFloor * G.effectiveGain - G.anomalousLeak := rfl
    rw [hmeq, h0] at hm
    grind
  · intro D_max
    let k := D_max + 3
    have hk2 : 2 ≤ k := by omega
    have hpow_ge : ∀ n : Nat, ((n + 1 : Nat) : Rat) ≤ ratPow 2 n := by
      intro n; induction n with
      | zero => simp [ratPow]
      | succ n' ih =>
        simp only [ratPow]
        have h1 : (1 : Rat) ≤ ((n' + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 1 ≤ n' + 1)
        have h2 : ((n' + 1 + 1 : Nat) : Rat) = ((n' + 1 : Nat) : Rat) + 1 := by
          rw [nat_add_rat_cast]; rfl
        rw [h2]; grind
    have h2k_ge4 : (4 : Rat) ≤ ratPow 2 k := by
      have hge := hpow_ge k
      have hk3 : 3 ≤ k := by dsimp [k]; omega
      have hk_rat : (4 : Rat) ≤ ((k + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 4 ≤ k + 1)
      grind
    let x : Rat := 1 / ratPow 2 k
    let y : Rat := 1 - x
    have hx_pos : 0 < x := rat_div_pos (by grind) (by grind)
    have hx_le : x ≤ 1 / 4 := by
      dsimp only [x]
      rw [rat_div_le_iff_le_mul (by grind)]
      grind
    have hy_ge : 3 / 4 ≤ y := by dsimp only [y]; grind
    have hrat_lt1 : x / y < 1 := by
      by_cases hc : x / y < 1
      · exact hc
      · have hge1 : 1 ≤ x / y := by grind
        have hm := Rat.mul_le_mul_of_nonneg_right hge1 (by grind : 0 ≤ y)
        have h1 : (x / y) * y = x := by grind
        grind
    have hrat_pos : 0 < x / y := rat_div_pos hx_pos (by grind)
    have hlt_pow : ∀ r : Nat, 0 < r → ratPow (x / y) r < 1 :=
      ratPow_lt_one hrat_pos hrat_lt1
    have hD_lt : (D_max : Rat) < ratPow 2 k := by
      have hge := hpow_ge k
      have hk_gt : D_max < k + 1 := by dsimp [k]; omega
      have hlt_nat : (D_max : Rat) < ((k + 1 : Nat) : Rat) := by
        exact_mod_cast hk_gt
      grind
    refine ⟨k, hk2, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, hD_lt⟩
    · change x ≠ 0; grind
    · change y ≠ 0; grind
    · grind
    · intro r hr
      have := hlt_pow r hr
      change ratPow (x / y) r ≠ 1
      grind
  · intro K₀
    let k := 2 * (K₀ + 1)
    have hz := skolem_degenerate_torsion_coset_infinite_zeros.2.1 (K₀ + 1)
    have hbh : boxValHeight (mkSUnit23 false (k : Int) 0) = k := by
      unfold boxValHeight mkSUnit23 linfNorm
      simp only [finMaxNat]
      change max (k : Int).natAbs (max (0 : Int).natAbs 0) = k
      omega
    exact ⟨k, by omega, hz, hbh⟩

end ZilberPinkUnlikelyIntersectionBridge
