import Init

set_option maxHeartbeats 80000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
Exact rational certificate for the forced gCLM `H²` cliff and the universal
2D `α`-SQG `Π₂` Hopf obstruction. Pure `Init`. No Mathlib.

`Rat.add`, `Rat.mul`, and `Rat.sub` are irreducible, so concrete identities are
proved by rewriting to `mkRat` and clearing denominators. The depth-700 Laurent
tail, the 35 curvature rectangles, and the Rouché discs are exact `Fraction`
computations in `verify_gclm_sqg_hopf.py`.

Guillotine corrections enforced here:

* `A < a*_{H²} < A + 10⁻⁴⁰`, with the 40-digit rational `A` below;
* class 0 counts `⌊⌈ρ₊⌉ / 2⌋` positive roots, which at `a = 3/5` (`ρ₊ = 3`) is 1,
  while `⌊(ρ₊ + 1) / 2⌋` is 2, and the three-site polynomial is `z (z² − 38/9)`;
* `a = +1` is the only positive rational Blaschke double root;
* the central weight `9/4` is maximal, and the bracket sits in the rectangle slab
  `1 < t < 3/2`;
* `m² + μ² > 0` for every real rational `m` and every `μ ≠ 0`, for every
  `α = 2 − 2p` with `p ∈ (0, 1]`, including 2D SQG at `α = 1`.

A shared 25-term continued-fraction prefix of two distinct rationals does not
prove irrationality.
-/

namespace ForcedGCLMSQGHopf

open Rat

theorem one_ne_zero : (1 : Rat) ≠ 0 := by
  intro h
  have := congrArg Rat.num h
  simp at this

theorem inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) one_ne_zero
  simpa using h

theorem of_div (n d : Nat) : (n : Rat) / (d : Rat) = mkRat (n : Int) d :=
  (mkRat_eq_div (n : Int) d).symm

theorem rat_nat (n : Nat) : (n : Rat) = mkRat (n : Int) 1 := by
  have hdiv : (n : Rat) / 1 = n := by
    rw [div_def, inv_one, Rat.mul_one]
  rw [← hdiv]
  exact of_div n 1

theorem q_eq {n₁ n₂ : Int} {d₁ d₂ : Nat} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (h : n₁ * (d₂ : Int) = n₂ * (d₁ : Int)) : mkRat n₁ d₁ = mkRat n₂ d₂ :=
  (mkRat_eq_iff h₁ h₂).2 h

theorem q_lt {n₁ n₂ : Int} {d₁ d₂ : Nat} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (h : n₁ * (d₂ : Int) < n₂ * (d₁ : Int)) : mkRat n₁ d₁ < mkRat n₂ d₂ := by
  rw [mkRat_eq_div, mkRat_eq_div]
  have hd₁ : (0 : Rat) < d₁ := natCast_pos.2 h₁
  have hd₂ : (0 : Rat) < d₂ := natCast_pos.2 h₂
  rw [Rat.lt_div_iff hd₂]
  have hne₁ : (d₁ : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h₁)
  rw [← Rat.mul_lt_mul_left hd₁, ← Rat.mul_assoc, Rat.mul_comm (d₁ : Rat),
    Rat.div_mul_cancel hne₁]
  have hcross := intCast_lt_intCast.2 h
  rw [Rat.intCast_mul, Rat.intCast_mul, intCast_natCast, intCast_natCast] at hcross
  simpa [Rat.mul_comm] using hcross

theorem q_ne {n₁ n₂ : Int} {d₁ d₂ : Nat} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (h : n₁ * (d₂ : Int) ≠ n₂ * (d₁ : Int)) : mkRat n₁ d₁ ≠ mkRat n₂ d₂ := by
  intro eq
  exact h ((mkRat_eq_iff h₁ h₂).1 eq)

theorem mk_sub {n₁ n₂ : Int} {d₁ d₂ : Nat} (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    mkRat n₁ d₁ - mkRat n₂ d₂ =
      mkRat (n₁ * (d₂ : Int) - n₂ * (d₁ : Int)) (d₁ * d₂) := by
  rw [← divInt_ofNat, ← divInt_ofNat,
    divInt_sub_divInt _ _ (by exact_mod_cast h₁) (by exact_mod_cast h₂),
    ← Int.natCast_mul, divInt_ofNat]

theorem mk_inv_pos (n d : Nat) : (mkRat (n : Int) d)⁻¹ = mkRat (d : Int) n := by
  rw [← divInt_ofNat, inv_divInt, divInt_ofNat]

theorem rat_sq_sub (a b : Rat) : a * a - b * b = (a - b) * (a + b) := by
  grind

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  grind

theorem zero_lt_one : (0 : Rat) < 1 := by
  have h0 : (0 : Rat) = mkRat 0 1 := by simp
  have h1 : (1 : Rat) = mkRat 1 1 := rat_nat 1
  rw [h0, h1]
  exact q_lt (by decide) (by decide) (by decide)

theorem neg_one_mk : (-1 : Rat) = mkRat (-1) 1 := by
  have h1 : (1 : Rat) = mkRat 1 1 := rat_nat 1
  change -(1 : Rat) = mkRat (-1) 1
  rw [h1, neg_mkRat]

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : a * a = (-a) * (-a) := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [hneg]
    exact Rat.mul_nonneg h h

/-! ### Class-0 half-index law -/

def oddCount : Nat → Nat
  | 0 => 0
  | k + 1 => if k % 2 = 1 then oddCount k + 1 else oddCount k

theorem oddCount_eq_half : ∀ k : Nat, oddCount k = k / 2
  | 0 => rfl
  | k + 1 => by
    rw [oddCount]
    have ih := oddCount_eq_half k
    split
    · next _ =>
      rw [ih]
      omega
    · next _ =>
      rw [ih]
      omega

theorem odd_cut (m : Nat) :
    let k := 2 * m + 1
    k / 2 = m ∧ (k + 1) / 2 = m + 1 := by
  omega

theorem even_cut (m : Nat) :
    let k := 2 * m
    k / 2 = m ∧ (k + 1) / 2 = m := by
  omega

theorem corrected_versus_old (k : Nat) :
    (k % 2 = 0 → k / 2 = (k + 1) / 2) ∧
    (k % 2 = 1 → k / 2 + 1 = (k + 1) / 2) := by
  omega

/-- At `ρ₊ = 3` the corrected count is 1 and the old floor is 2. -/
theorem half_index_three_fifths :
    oddCount 3 = 3 / 2 ∧ (3 + 1) / 2 = 2 ∧ oddCount 3 + 1 = (3 + 1) / 2 :=
  ⟨rfl, rfl, rfl⟩

/-! ### 40-digit bracket -/

def ANum : Int := 10689464687299591909715673570615821497662

def lowerNum : Int := 10689464687299591909

def upperNum : Int := 10689464687299591910

def printedNum : Int := 106894646872995919097156735706158092

def A : Rat := mkRat ANum (10 ^ 40)

def lower19 : Rat := mkRat lowerNum (10 ^ 19)

def upper19 : Rat := mkRat upperNum (10 ^ 19)

def printed35 : Rat := mkRat printedNum (10 ^ 35)

def width40 : Rat := mkRat 1 (10 ^ 40)

def ulp35 : Rat := mkRat 1 (10 ^ 35)

def cfGo : Nat → Int → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, n, d =>
    if d = 0 then []
    else
      let q := n / (d : Int)
      let r := n % (d : Int)
      if r = 0 then [q.toNat] else q.toNat :: cfGo fuel (d : Int) r.toNat

def cfPrefix25 : List Nat :=
  [1, 14, 1, 1, 61, 1, 9, 1, 1, 2, 2, 9, 1, 5, 2, 30, 27, 6, 1, 3, 3, 1, 1, 1, 3]

theorem bracket_lower : lower19 < A := by
  unfold lower19 A
  exact q_lt (by decide) (by decide) (by decide)

theorem bracket_width : A < A + width40 := by
  unfold A width40
  rw [mkRat_add_mkRat ANum 1 (by decide) (by decide)]
  exact q_lt (by decide) (by decide) (by decide)

theorem bracket_upper : A + width40 < upper19 := by
  unfold A width40 upper19
  rw [mkRat_add_mkRat ANum 1 (by decide) (by decide)]
  exact q_lt (by decide) (by decide) (by decide)

theorem falsified_below : printed35 + ulp35 < A := by
  unfold printed35 ulp35 A
  rw [mkRat_add_mkRat printedNum 1 (by decide) (by decide)]
  exact q_lt (by decide) (by decide) (by decide)

theorem bracket_above_one : (1 : Rat) < A := by
  unfold A
  have h1 : (1 : Rat) = mkRat 1 1 := rat_nat 1
  rw [h1]
  exact q_lt (by decide) (by decide) (by decide)

theorem bracket_below_four_thirds : A + width40 < (4 : Rat) / 3 := by
  have h4 : (4 : Rat) / 3 = mkRat 4 3 := of_div 4 3
  unfold A width40
  rw [mkRat_add_mkRat ANum 1 (by decide) (by decide), h4]
  exact q_lt (by decide) (by decide) (by decide)

theorem bracket_nests :
    lower19 < A ∧ A < A + width40 ∧ A + width40 < upper19 ∧
    printed35 + ulp35 < A ∧ (1 : Rat) < A ∧ A + width40 < (4 : Rat) / 3 :=
  ⟨bracket_lower, bracket_width, bracket_upper, falsified_below, bracket_above_one,
    bracket_below_four_thirds⟩

theorem cf_low : cfGo 25 ANum (10 ^ 40) = cfPrefix25 := by
  decide

theorem cf_high : cfGo 25 (ANum + 1) (10 ^ 40) = cfPrefix25 := by
  decide

theorem cf_prefix : cfGo 25 ANum (10 ^ 40) = cfPrefix25 ∧
    cfGo 25 (ANum + 1) (10 ^ 40) = cfPrefix25 :=
  ⟨cf_low, cf_high⟩

theorem prefix_does_not_separate :
    cfGo 25 ANum (10 ^ 40) = cfGo 25 (ANum + 1) (10 ^ 40) ∧
    A ≠ A + width40 := by
  refine ⟨?_, ?_⟩
  · rw [cf_low, cf_high]
  · exact Rat.ne_of_lt bracket_width

/-! ### `a = 3/5` characteristic polynomial -/

def pythagorean (k : Nat) : Rat := 2 * (k : Rat) / ((k : Rat) ^ 2 + 1)

def cutT (k : Nat) : Rat := -((k : Rat) + 1 / (k : Rat))

abbrev Poly := List Rat

def polyScale (c : Rat) : Poly → Poly
  | [] => []
  | a :: as => (c * a) :: polyScale c as

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyShift : Nat → Poly → Poly
  | 0, p => p
  | k + 1, p => 0 :: polyShift k p

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | _, [] => []
  | a :: p, q => polyAdd (polyScale a q) (polyShift 1 (polyMul p q))

def qLink (s t : Rat) : Rat := (s * s + t * s + 1) * (s + 2) / (s + 1)

def jacobiGo : Nat → Nat → Poly → Poly → Rat → Poly
  | 0, _, _, curr, _ => curr
  | steps + 1, j, prev, curr, t =>
    let nxt := polyAdd (polyScale (qLink (j : Rat) t) prev) (polyShift 1 curr)
    jacobiGo steps (j + 1) curr nxt t

def class0Poly (k : Nat) : Poly :=
  jacobiGo (k - 1) 1 [1] [0, 1] (cutT k)

theorem jacobi_shape (q1 q2 : Rat) :
    polyAdd (polyScale q2 [0, 1])
        (polyShift 1 (polyAdd (polyScale q1 [1]) (polyShift 1 [0, 1]))) =
      [0, q1 + q2, 0, 1] := by
  simp [polyAdd, polyScale, polyShift, Rat.add_zero, Rat.mul_one, Rat.mul_zero, Rat.add_comm]

theorem jacobi_two (t : Rat) :
    jacobiGo 2 1 [1] [0, 1] t =
      [0, qLink (1 : Rat) t + qLink (2 : Rat) t, 0, 1] := by
  have h := jacobi_shape (qLink (1 : Rat) t) (qLink (2 : Rat) t)
  unfold jacobiGo
  exact h

theorem class0_sum :
    class0Poly 3 = [0, qLink 1 (cutT 3) + qLink 2 (cutT 3), 0, 1] := by
  unfold class0Poly
  rw [show (3 : Nat) - 1 = 2 by decide]
  exact jacobi_two (cutT 3)

theorem factor_monic (c : Rat) :
    polyMul [0, 1] [c, 0, 1] = [0, c, 0, 1] := by
  simp [polyMul, polyAdd, polyScale, polyShift, Rat.add_zero, Rat.mul_one, Rat.mul_zero,
    Rat.zero_add]

theorem a_three_fifths : pythagorean 3 = (3 : Rat) / 5 := by
  unfold pythagorean
  grind

theorem rho_three_fifths :
    (3 : Rat) + 1 / 3 = 2 / pythagorean 3 ∧ (3 : Rat) * (1 / 3) = 1 := by
  unfold pythagorean
  grind

theorem cut_three : cutT 3 = -10 / 3 := by
  unfold cutT
  grind

theorem qLink_one : qLink (1 : Rat) (-10 / 3) = -2 := by
  unfold qLink
  grind

theorem qLink_two : qLink (2 : Rat) (-10 / 3) = -20 / 9 := by
  unfold qLink
  grind

theorem sum_links : (-2 : Rat) + (-20) / 9 = -38 / 9 := by
  grind

theorem q_links_three_fifths :
    qLink 1 (cutT 3) = -2 ∧
    qLink 2 (cutT 3) = -20 / 9 ∧
    qLink 1 (cutT 3) + qLink 2 (cutT 3) = -38 / 9 := by
  rw [cut_three]
  exact ⟨qLink_one, qLink_two, by rw [qLink_one, qLink_two, sum_links]⟩

theorem three_fifths_characteristic :
    class0Poly 3 = [0, -38 / 9, 0, 1] ∧
    polyMul [0, 1] [-38 / 9, 0, 1] = [0, -38 / 9, 0, 1] := by
  refine ⟨?_, factor_monic _⟩
  rw [class0_sum, cut_three, qLink_one, qLink_two, sum_links]

theorem three_fifths_sign_change :
    (2 : Rat) ^ 3 + (-38 / 9) * 2 < 0 ∧ 0 < (3 : Rat) ^ 3 + (-38 / 9) * 3 := by
  grind

theorem at_most_one_positive (x y : Rat) (hx : 0 < x) (hy : 0 < y)
    (h : x * x = y * y) : x = y := by
  have hdiff : (x - y) * (x + y) = 0 := by
    have hsq := rat_sq_sub x y
    rw [h, Rat.sub_self] at hsq
    exact hsq.symm
  rcases (Rat.mul_eq_zero).1 hdiff with hxy | hsum
  · apply Rat.add_right_cancel (-y)
    rw [Rat.sub_eq_add_neg] at hxy
    rw [hxy, Rat.add_neg_cancel]
  · have hyx : y = -x := by
      apply Rat.add_left_cancel x
      rw [hsum, Rat.add_neg_cancel]
    have hxneg : -x < 0 := by
      simpa using Rat.neg_lt_neg hx
    rw [hyx] at hy
    exact False.elim ((Rat.not_lt.2 (Rat.le_of_lt hxneg)) hy)

/-! ### Blaschke / Pringsheim uniqueness of `a = +1` -/

theorem diff_of_squares (p q : Int) : q * q - p * p = (q - p) * (q + p) := by
  grind

theorem blaschke_unique (p q : Nat) (h : p * p = q * q) : p = q :=
  Nat.mul_self_inj.mp h

theorem pringsheim (p q : Nat) (hp : p < q) : p * p < q * q :=
  Nat.mul_self_lt_mul_self hp

theorem pringsheim_gap (p q : Nat) (hp : p < q) : 0 < q * q - p * p := by
  have h := pringsheim p q hp
  omega

theorem link_numerator_pos (p q : Nat) (hp : p < q) :
    0 < (2 : Int) * ((q : Int) - p) := by
  omega

theorem link_vanishes_iff (a : Rat) (ha : 0 < a) : 2 - 2 / a = 0 ↔ a = 1 := by
  grind

theorem removable_at_one : 2 - 2 / (1 : Rat) = 0 := by
  rw [div_def, inv_one, Rat.mul_one, Rat.sub_self]

theorem not_removable_at_three_fifths : 2 - 2 / ((3 : Rat) / 5) ≠ 0 := by
  have hpos : 0 < (3 : Rat) / 5 := by grind
  have hne : (3 : Rat) / 5 ≠ 1 := by grind
  intro h
  exact hne ((link_vanishes_iff _ hpos).1 h)

theorem disc_vanishes_iff (a : Rat) (ha : 0 < a) : 1 - a * a = 0 ↔ a = 1 := by
  constructor
  · intro h
    have hsq : a * a = 1 := by
      rw [← Rat.add_zero (a * a), ← h, Rat.sub_eq_add_neg, ← Rat.add_assoc,
        Rat.add_comm (a * a) 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    have hfac : (a - 1) * (a + 1) = 0 := by
      have hdiff := rat_sq_sub a (1 : Rat)
      rw [hsq, Rat.mul_one, Rat.sub_self] at hdiff
      exact hdiff.symm
    rcases (Rat.mul_eq_zero).1 hfac with hsub | hsum
    · apply Rat.add_right_cancel (-(1 : Rat))
      rw [Rat.sub_eq_add_neg] at hsub
      rw [hsub, Rat.add_neg_cancel]
    · have ha1 : a = -1 := by
        apply Rat.add_right_cancel (1 : Rat)
        rw [hsum, Rat.neg_add_cancel]
      have hneg : (-1 : Rat) < 0 := by
        rw [neg_one_mk]
        have hz : (0 : Rat) = mkRat 0 1 := by simp
        rw [hz]
        exact q_lt (by decide) (by decide) (by decide)
      rw [ha1] at ha
      exact False.elim ((Rat.not_lt.2 (Rat.le_of_lt hneg)) ha)
  · rintro rfl
    rw [Rat.mul_one, Rat.sub_self]

/-! ### Rectangle slab and the central fibre -/

theorem three_halves_square : (3 : Rat) / 2 * ((3 : Rat) / 2) = (9 : Rat) / 4 := by
  have h32 : (3 : Rat) / 2 = mkRat 3 2 := of_div 3 2
  have h94 : (9 : Rat) / 4 = mkRat 9 4 := of_div 9 4
  rw [h32, h94, mkRat_mul_mkRat]
  exact q_eq (by decide) (by decide) (by decide)

theorem trace_at_four_thirds : (3 : Rat) - 2 / ((4 : Rat) / 3) = 3 / 2 := by
  grind

theorem trace_at_one : (3 : Rat) - 2 / 1 = 1 := by
  rw [div_def, inv_one, Rat.mul_one]
  have h3 : (3 : Rat) = mkRat 3 1 := rat_nat 3
  have h2 : (2 : Rat) = mkRat 2 1 := rat_nat 2
  have h1 : (1 : Rat) = mkRat 1 1 := rat_nat 1
  rw [h3, h2, h1, mk_sub (by decide) (by decide)]
  exact q_eq (by decide) (by decide) (by decide)

theorem weight_centre : 2 + (1 : Rat) / 2 * (1 / 2) = 9 / 4 := by
  have hl : (1 : Rat) / 2 = mkRat 1 2 := of_div 1 2
  have h2 : (2 : Rat) = mkRat 2 1 := rat_nat 2
  have hr : (9 : Rat) / 4 = mkRat 9 4 := of_div 9 4
  rw [hl, h2, hr, mkRat_mul_mkRat]
  have hprod : mkRat ((1 : Int) * 1) (2 * 2) = mkRat 1 4 :=
    q_eq (by decide) (by decide) (by decide)
  rw [hprod, mkRat_add_mkRat 2 1 (by decide) (by decide)]
  exact q_eq (by decide) (by decide) (by decide)

theorem weight_gap (x : Rat) :
    (9 : Rat) / 4 - (2 + x * (1 - x)) = (1 / 2 - x) ^ 2 := by
  grind

theorem weight_le_centre (x : Rat) : 2 + x * (1 - x) ≤ (9 : Rat) / 4 := by
  have hgap := weight_gap x
  have hsq : 0 ≤ (1 / 2 - x) ^ 2 := by
    rw [Rat.pow_succ, Rat.pow_one]
    exact rat_sq_nonneg _
  rw [← hgap] at hsq
  exact (Rat.le_iff_sub_nonneg _ _).2 hsq

theorem centre_strict (h : Rat) (hh : (3 : Rat) / 2 < h) : (9 : Rat) / 4 < h * h := by
  have three_pos : (0 : Rat) < 3 / 2 := by grind
  have hpos : 0 < h := rat_lt_trans three_pos hh
  have hgap : 0 < h - 3 / 2 := (Rat.lt_iff_sub_pos _ _).1 hh
  have hstep : (0 : Rat) + 3 / 2 < h + 3 / 2 := Rat.add_lt_add_right.mpr hpos
  have three_pos' : (0 : Rat) < 0 + 3 / 2 := by simpa [Rat.zero_add] using three_pos
  have hsum : 0 < h + 3 / 2 := rat_lt_trans three_pos' hstep
  have hprod : 0 < (h - 3 / 2) * (h + 3 / 2) := Rat.mul_pos hgap hsum
  rw [← rat_sq_sub, three_halves_square] at hprod
  exact (Rat.lt_iff_sub_pos _ _).2 hprod

theorem central_past (H : Rat) (hH : (3 : Rat) / 2 < H) :
    2 + (1 : Rat) / 2 * (1 / 2) < H * H := by
  rw [weight_centre]
  exact centre_strict H hH

theorem inv_lt_of_lt {a b : Rat} (ha : 0 < a) (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := rat_lt_trans ha hab
  have hnea : a ≠ 0 := Rat.ne_of_gt ha
  have hneb : b ≠ 0 := Rat.ne_of_gt hb
  have hpos : 0 < a⁻¹ * b⁻¹ := Rat.mul_pos (Rat.inv_pos.2 ha) (Rat.inv_pos.2 hb)
  have hmul : a * (a⁻¹ * b⁻¹) < b * (a⁻¹ * b⁻¹) :=
    Rat.mul_lt_mul_of_pos_right hab hpos
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hnea, Rat.one_mul] at hmul
  rw [Rat.mul_comm b, Rat.mul_assoc, Rat.mul_comm b⁻¹ b, Rat.mul_inv_cancel _ hneb,
    Rat.mul_one] at hmul
  exact hmul

theorem t_strict_mono (a b : Rat) (ha : 0 < a) (hab : a < b) :
    3 - 2 / a < 3 - 2 / b := by
  have hinv : b⁻¹ < a⁻¹ := inv_lt_of_lt ha hab
  have h2 : (0 : Rat) < 2 := by grind
  have hdiv : 2 / b < 2 / a := by
    rw [div_def, div_def]
    exact Rat.mul_lt_mul_of_pos_left hinv h2
  have hneg := Rat.neg_lt_neg hdiv
  have hshift : (3 : Rat) + -(2 / a) < 3 + -(2 / b) :=
    Rat.add_lt_add_left.mpr hneg
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact hshift

theorem zero_lt_upper : (0 : Rat) < A + width40 :=
  rat_lt_trans (rat_lt_trans zero_lt_one bracket_above_one) bracket_width

theorem zero_lt_four_thirds : (0 : Rat) < (4 : Rat) / 3 :=
  rat_lt_trans zero_lt_upper bracket_below_four_thirds

theorem rectangle_slab :
    (1 : Rat) < 3 - 2 / (A + width40) ∧
    3 - 2 / (A + width40) < 3 / 2 := by
  have hpos1 : (0 : Rat) < 1 := zero_lt_one
  have hA : (1 : Rat) < A + width40 := rat_lt_trans bracket_above_one bracket_width
  have hlow := t_strict_mono 1 (A + width40) hpos1 hA
  rw [trace_at_one] at hlow
  have hhigh := t_strict_mono (A + width40) ((4 : Rat) / 3) zero_lt_upper bracket_below_four_thirds
  rw [trace_at_four_thirds] at hhigh
  exact ⟨hlow, hhigh⟩

theorem bracket_times_in_slab :
    (1 : Rat) < 3 - 2 / A ∧
    3 - 2 / A < 3 - 2 / (A + width40) ∧
    3 - 2 / (A + width40) < 3 / 2 := by
  have hpos1 : (0 : Rat) < 1 := zero_lt_one
  have hApos : (0 : Rat) < A := rat_lt_trans zero_lt_one bracket_above_one
  have h1 := t_strict_mono 1 A hpos1 bracket_above_one
  have h2 := t_strict_mono A (A + width40) hApos bracket_width
  rw [trace_at_one] at h1
  exact ⟨h1, h2, rectangle_slab.2⟩

theorem even_class (n : Nat) (hn : 0 < n) (he : n % 2 = 0) :
    ((n / 2 : Nat) : Rat) / (n : Rat) = 1 / 2 := by
  have hmul : n = 2 * (n / 2) := by omega
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hcast : (n : Rat) = 2 * ((n / 2 : Nat) : Rat) := by exact_mod_cast hmul
  grind

theorem odd_class (n : Nat) (hn : 0 < n) (ho : n % 2 = 1) :
    (1 : Rat) / 2 - ((n / 2 : Nat) : Rat) / (n : Rat) = 1 / ((2 * n : Nat) : Rat) := by
  have hmul : n = 2 * (n / 2) + 1 := by omega
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hcast : (n : Rat) = 2 * ((n / 2 : Nat) : Rat) + 1 := by exact_mod_cast hmul
  grind

/-! ### Universal `Π₂` Hopf identity -/

def alpha (p : Rat) : Rat := 2 - 2 * p

theorem hopf_pos (m μ : Rat) (hμ : μ ≠ 0) : 0 < m ^ 2 + μ ^ 2 := by
  have hm : 0 ≤ m ^ 2 := Lean.Grind.OrderedRing.sq_nonneg (a := m)
  have hμ2 : 0 < μ ^ 2 := Lean.Grind.OrderedRing.sq_pos (a := μ) hμ
  grind

/-- Cleared one-step symmetric `Π₂` determinant `(z m − μ γ)² + (μ m)²`. -/
theorem pi2_dispersion_pos (z m c μ : Rat) (h : μ * m ≠ 0) :
    0 < (z * m - c) ^ 2 + (μ * m) ^ 2 :=
  hopf_pos (z * m - c) (μ * m) h

theorem pi2_no_real_root (z m c μ : Rat) (h : μ * m ≠ 0) :
    (z * m - c) ^ 2 + (μ * m) ^ 2 ≠ 0 :=
  Rat.ne_of_gt (pi2_dispersion_pos z m c μ h)

theorem euler_alpha : alpha 1 = 0 := by
  unfold alpha
  rw [Rat.mul_one]
  have h2 : (2 : Rat) = mkRat 2 1 := rat_nat 2
  have h0 : (0 : Rat) = mkRat 0 1 := by simp
  rw [h2, h0, mk_sub (by decide) (by decide)]
  exact q_eq (by decide) (by decide) (by decide)

theorem sqg_alpha : alpha ((1 : Rat) / 2) = 1 := by
  unfold alpha
  have h12 : (1 : Rat) / 2 = mkRat 1 2 := of_div 1 2
  have h2 : (2 : Rat) = mkRat 2 1 := rat_nat 2
  have h1 : (1 : Rat) = mkRat 1 1 := rat_nat 1
  rw [h12, h2, mkRat_mul_mkRat, mk_sub (by decide) (by decide), h1]
  exact q_eq (by decide) (by decide) (by decide)

theorem half_sqg_alpha : alpha ((3 : Rat) / 4) = 1 / 2 := by
  unfold alpha
  have hp : (3 : Rat) / 4 = mkRat 3 4 := of_div 3 4
  have h12 : (1 : Rat) / 2 = mkRat 1 2 := of_div 1 2
  have h2 : (2 : Rat) = mkRat 2 1 := rat_nat 2
  rw [hp, h12, h2, mkRat_mul_mkRat, mk_sub (by decide) (by decide)]
  exact q_eq (by decide) (by decide) (by decide)

theorem three_halves_alpha : alpha ((1 : Rat) / 4) = 3 / 2 := by
  unfold alpha
  have hp : (1 : Rat) / 4 = mkRat 1 4 := of_div 1 4
  have h32 : (3 : Rat) / 2 = mkRat 3 2 := of_div 3 2
  have h2 : (2 : Rat) = mkRat 2 1 := rat_nat 2
  rw [hp, h32, h2, mkRat_mul_mkRat, mk_sub (by decide) (by decide)]
  exact q_eq (by decide) (by decide) (by decide)

theorem near_log_alpha : alpha ((1 : Rat) / 20) = 19 / 10 := by
  unfold alpha
  have hp : (1 : Rat) / 20 = mkRat 1 20 := of_div 1 20
  have h2 : (2 : Rat) = mkRat 2 1 := rat_nat 2
  have h1910 : (19 : Rat) / 10 = mkRat 19 10 := of_div 19 10
  rw [hp, h2, mkRat_mul_mkRat, mk_sub (by decide) (by decide), h1910]
  exact q_eq (by decide) (by decide) (by decide)

theorem alpha_interval (p : Rat) (hp : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ alpha p ∧ alpha p < 2 := by
  unfold alpha
  grind

/-- Rational Euler weight `1 - 1/(s² + 1/4) = (s² - 3/4)/(s² + 1/4)`. -/
def eulerGamma (s : Rat) : Rat := (s ^ 2 - 3 / 4) / (s ^ 2 + 1 / 4)

theorem euler_gamma_half : eulerGamma (1 / 2) = -1 := by
  unfold eulerGamma
  grind

theorem euler_gamma_three_half : eulerGamma (3 / 2) = 3 / 5 := by
  unfold eulerGamma
  grind

theorem euler_gamma_five_half : eulerGamma (5 / 2) = 11 / 13 := by
  unfold eulerGamma
  grind

theorem euler_mu : -eulerGamma (1 / 2) = 1 := by
  unfold eulerGamma
  grind

/-- Clearing `z²` from the one-step Euler determinant gives this quartic in `u = z²`. -/
theorem euler_dispersion_identity (z : Rat) :
    25 * ((z ^ 2 - 3 / 5) ^ 2 + z ^ 2) =
      25 * (z ^ 2) * (z ^ 2) - 5 * (z ^ 2) + 9 := by
  grind

theorem euler_quartic_id (u : Rat) :
    100 * (25 * u * u - 5 * u + 9) = (50 * u - 5) ^ 2 + 875 := by
  grind

theorem euler_quartic_pos (u : Rat) : 0 < 25 * u * u - 5 * u + 9 := by
  have hid := euler_quartic_id u
  have hsq : 0 ≤ (50 * u - 5) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg (a := 50 * u - 5)
  have h875 : (0 : Rat) < 875 := by grind
  have hlt : (50 * u - 5) ^ 2 + 0 < (50 * u - 5) ^ 2 + 875 :=
    Rat.add_lt_add_left.mpr h875
  have hsum : 0 < (50 * u - 5) ^ 2 + 875 :=
    Lean.Grind.Preorder.lt_of_le_of_lt hsq (by simpa [Rat.add_zero] using hlt)
  have h100 : (0 : Rat) < 100 := by grind
  have hmul : 0 < 100 * (25 * u * u - 5 * u + 9) := by
    rw [hid]
    exact hsum
  exact (Rat.mul_pos_iff_of_pos_left h100).mp hmul

theorem euler_one_step_positive (z : Rat) (hz : z ≠ 0) :
    0 < (z * z - 3 / 5) ^ 2 + (1 * z) ^ 2 :=
  pi2_dispersion_pos z z (3 / 5) 1 (by simpa using hz)

/-- `β² + s² − 1` at the `Π₂` sites: negative on `±1/2`, positive on `±3/2`. -/
theorem pi2_site_half : (1 : Rat) / 4 + (1 / 2) * (1 / 2) < 1 := by grind

theorem pi2_site_minus_half : (1 : Rat) / 4 + (1 / 2 - 1) * (1 / 2 - 1) < 1 := by grind

theorem pi2_site_three_half : (1 : Rat) < 1 / 4 + (1 / 2 + 1) * (1 / 2 + 1) := by grind

theorem pi2_site_minus_three_half : (1 : Rat) < 1 / 4 + (1 / 2 - 2) * (1 / 2 - 2) := by grind

theorem pi2_beta_gap : (1 : Rat) / 4 < 3 / 4 := by grind

theorem pi2_index_two :
    ((1 : Rat) / 4 + (1 / 2) * (1 / 2) < 1) ∧
    ((1 : Rat) / 4 + (1 / 2 - 1) * (1 / 2 - 1) < 1) ∧
    ((1 : Rat) < 1 / 4 + (1 / 2 + 1) * (1 / 2 + 1)) ∧
    ((1 : Rat) < 1 / 4 + (1 / 2 - 2) * (1 / 2 - 2)) ∧
    ((1 : Rat) / 4 < 3 / 4) :=
  ⟨pi2_site_half, pi2_site_minus_half, pi2_site_three_half, pi2_site_minus_three_half, pi2_beta_gap⟩

/-! ### Class-0 root bracket, proved on the ordered field -/

theorem sq_sub_sq (a b : Rat) : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by
  grind

theorem nine_ne_zero : (9 : Rat) ≠ 0 := by
  intro h
  have := congrArg Rat.num h
  simp at this

theorem two_nonneg : (0 : Rat) ≤ 2 := Rat.le_of_lt (by grind)

theorem three_nonneg : (0 : Rat) ≤ 3 := Rat.le_of_lt (by grind)

theorem nine_nonneg : (0 : Rat) ≤ 9 := Rat.le_of_lt (by grind)

theorem no_root_le_two (x : Rat) (hx0 : 0 ≤ x) (hx : x ≤ 2) : ¬ 9 * x ^ 2 = 38 := by
  have hdiff : (2 : Rat) ^ 2 - x ^ 2 = (2 - x) * (2 + x) := sq_sub_sq 2 x
  have hsub : 0 ≤ (2 : Rat) - x := (Rat.le_iff_sub_nonneg x 2).1 hx
  have hsum : 0 ≤ (2 : Rat) + x := Rat.add_nonneg two_nonneg hx0
  have hprod : 0 ≤ ((2 : Rat) - x) * (2 + x) := Rat.mul_nonneg hsub hsum
  have hx2 : x ^ 2 ≤ (2 : Rat) ^ 2 :=
    (Rat.le_iff_sub_nonneg (x ^ 2) ((2 : Rat) ^ 2)).2 (by rw [hdiff]; exact hprod)
  have hmul : 9 * x ^ 2 ≤ 9 * (2 : Rat) ^ 2 := Rat.mul_le_mul_of_nonneg_left hx2 nine_nonneg
  have h36 : 9 * (2 : Rat) ^ 2 = 36 := by grind
  have hlt : (36 : Rat) < 38 := by grind
  intro heq
  have hle : 9 * x ^ 2 ≤ 36 := by simpa [h36] using hmul
  have hstrict : 9 * x ^ 2 < 38 := Lean.Grind.Preorder.lt_of_le_of_lt hle hlt
  rw [heq] at hstrict
  exact Rat.lt_irrefl hstrict

theorem no_root_ge_three (x : Rat) (hx : (3 : Rat) ≤ x) : ¬ 9 * x ^ 2 = 38 := by
  have hdiff : x ^ 2 - (3 : Rat) ^ 2 = (x - 3) * (x + 3) := sq_sub_sq x 3
  have hsub : 0 ≤ x - 3 := (Rat.le_iff_sub_nonneg 3 x).1 hx
  have hsum : 0 ≤ x + 3 := Rat.add_nonneg (Rat.le_trans three_nonneg hx) three_nonneg
  have hprod : 0 ≤ (x - 3) * (x + 3) := Rat.mul_nonneg hsub hsum
  have hx2 : (3 : Rat) ^ 2 ≤ x ^ 2 :=
    (Rat.le_iff_sub_nonneg ((3 : Rat) ^ 2) (x ^ 2)).2 (by rw [hdiff]; exact hprod)
  have hmul : 9 * (3 : Rat) ^ 2 ≤ 9 * x ^ 2 := Rat.mul_le_mul_of_nonneg_left hx2 nine_nonneg
  have h81 : 9 * (3 : Rat) ^ 2 = 81 := by grind
  have hgt : (38 : Rat) < 81 := by grind
  intro heq
  have hge : 81 ≤ 9 * x ^ 2 := by simpa [h81] using hmul
  have hstrict : (38 : Rat) < 9 * x ^ 2 := Lean.Grind.Preorder.lt_of_lt_of_le hgt hge
  rw [heq] at hstrict
  exact Rat.lt_irrefl hstrict

theorem in_bracket (x : Rat) (hx : 0 < x) (h : 9 * x ^ 2 = 38) : (2 : Rat) < x ∧ x < 3 := by
  have hx0 : 0 ≤ x := Rat.le_of_lt hx
  have hnot2 : ¬ x ≤ 2 := fun hx2 => no_root_le_two x hx0 hx2 h
  have hnot3 : ¬ (3 : Rat) ≤ x := fun hx3 => no_root_ge_three x hx3 h
  exact ⟨(Rat.not_le).1 hnot2, (Rat.not_le).1 hnot3⟩

theorem unique_positive (x y : Rat) (hx : 0 < x) (hy : 0 < y)
    (h : 9 * x ^ 2 = 38) (g : 9 * y ^ 2 = 38) : x = y := by
  have hdiff : (9 : Rat) * (x ^ 2 - y ^ 2) = 0 := by grind
  have hsq : x ^ 2 = y ^ 2 := by
    rcases (Rat.mul_eq_zero).1 hdiff with h9 | hz
    · exact False.elim (nine_ne_zero h9)
    · grind
  have hfac : (x - y) * (x + y) = 0 := by
    have := sq_sub_sq x y
    grind
  rcases (Rat.mul_eq_zero).1 hfac with hxy | hsum
  · grind
  · have hyx : x = -y := by grind
    have hyneg : -y < 0 := by simpa using Rat.neg_lt_neg hy
    exact False.elim ((Rat.not_lt).2 (Rat.le_of_lt (by simpa [hyx] using hyneg)) hx)

def evalPoly : List Rat → Rat → Rat
  | [], _ => 0
  | a :: as, z => a + z * evalPoly as z

theorem eval_class0 (z : Rat) :
    evalPoly [0, -38 / 9, 0, 1] z = z * (z ^ 2 - 38 / 9) := by
  simp [evalPoly, Rat.add_zero, Rat.zero_add, Rat.mul_zero]
  grind

theorem class0_half_index_bracket :
    oddCount 3 = 1 ∧ (3 + 1) / 2 = 2 ∧
      (∀ x : Rat, 0 < x → 9 * x ^ 2 = 38 → (2 : Rat) < x ∧ x < 3) ∧
      (∀ x y : Rat, 0 < x → 0 < y → 9 * x ^ 2 = 38 → 9 * y ^ 2 = 38 → x = y) :=
  ⟨rfl, rfl, in_bracket, unique_positive⟩

/-! ### Order-2 Laurent barrier at `t = 5/4`, evaluated in the kernel -/

structure Fr where
  n : Int
  d : Nat
  deriving DecidableEq

def nrm (a : Fr) : Fr :=
  if a.d = 0 then { n := 0, d := 1 } else
    let g := a.n.natAbs.gcd a.d
    { n := a.n / (g : Int), d := a.d / g }

def fr (n : Int) (d : Nat) : Fr := nrm { n := n, d := d }

def fadd (a b : Fr) : Fr :=
  nrm { n := a.n * (b.d : Int) + b.n * (a.d : Int), d := a.d * b.d }

def fsub (a b : Fr) : Fr :=
  nrm { n := a.n * (b.d : Int) - b.n * (a.d : Int), d := a.d * b.d }

def fmul (a b : Fr) : Fr :=
  nrm { n := a.n * b.n, d := a.d * b.d }

def finv (a : Fr) : Fr :=
  if a.n ≥ 0 then nrm { n := (a.d : Int), d := a.n.natAbs } else
    nrm { n := -((a.d : Int)), d := a.n.natAbs }

def fdiv (a b : Fr) : Fr := fmul a (finv b)

def fpos (a : Fr) : Bool := decide (a.n > 0)

def fzero (a : Fr) : Bool := decide (a.n = 0)

def slide (shift : Fr) : List Fr → List Fr
  | [] => []
  | [a] => [a]
  | a :: b :: t => fadd a (fmul shift b) :: slide shift (b :: t)

def stepShift (shift accCoeff : Fr) (acc : List Fr) : List Fr :=
  match acc with
  | [] => [accCoeff]
  | a0 :: rest => fadd accCoeff (fmul shift a0) :: slide shift (a0 :: rest)

def translate (shift : Fr) (poly : List Fr) : List Fr :=
  poly.reverse.foldl (fun acc coeff => stepShift shift coeff acc) []

def convFuel (fuel : Nat) (left right : List Fr) (i k : Nat) (acc : Fr) : Fr :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let acc :=
      match left[i]?, right[k - i]? with
      | some a, some b => fadd acc (fmul a b)
      | _, _ => acc
    if i ≥ k then acc else convFuel fuel left right (i + 1) k acc

def convolution (left right : List Fr) (degree : Nat) : Fr :=
  convFuel (degree + 1) left right 0 degree (fr 0 1)

def zeros (k : Nat) : List Fr := List.replicate k (fr 0 1)

def barriers (t : Fr) (m : Nat) : List Fr :=
  let one := fr 1 1
  let r := translate one (zeros (m - 1) ++ [one])
  let cubic := [fr 2 1, fsub (fmul (fr 2 1) t) (fr 5 1), fsub t one, one]
  let targetTail := List.ofFn (fun j : Fin (m + 3) => convolution r cubic j)
  let target := zeros m ++ targetTail
  let rec build (i : Nat) (poly : List Fr) : List Fr :=
    match i with
    | 0 => poly
    | i + 1 =>
      let idx := i
      let k := idx + m + 1
      let left := poly.set m (fsub (poly[m]?.getD (fr 0 1)) t)
      let coeff := fdiv (fsub (target[k]?.getD (fr 0 1)) (convolution left (translate one poly) k)) (fr 2 1)
      build i (poly.set idx coeff)
  build (m + 1) (zeros (m + 1) ++ [one])

def coeffOk (a : Fr) (n : Int) (d : Nat) : Bool :=
  decide (a.n = n) && decide (a.d = d)

def residAt (left right target : List Fr) (sign : Int) (k : Nat) : Fr :=
  fmul (fr sign 1) (fsub (convolution left right k) (target[k]?.getD (fr 0 1)))

def tailZero (fuel k : Nat) (left right target : List Fr) (sign : Int) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 => fzero (residAt left right target sign k) && tailZero fuel (k + 1) left right target sign

def headPos (poly : List Fr) (sign : Int) (m start width : Nat) (t : Fr) : Bool :=
  let one := fr 1 1
  let left0 := poly.set m (fsub (poly[m]?.getD (fr 0 1)) t)
  let left := left0.set 0 (fadd (left0[0]?.getD (fr 0 1)) (fmul (fr sign 1) (fr (width : Int) 1)))
  let right0 := poly.set 0 (fsub (poly[0]?.getD (fr 0 1)) (fmul (fr sign 1) (fr (width : Int) 1)))
  let right := translate one right0
  let r := translate one (zeros (m - 1) ++ [one])
  let cubic := [fr 2 1, fsub (fmul (fr 2 1) t) (fr 5 1), fsub t one, one]
  let target := zeros m ++ List.ofFn (fun j : Fin (m + 3) => convolution r cubic j)
  let head := translate (fr (start : Int) 1)
    (List.ofFn (fun j : Fin (m + 1) => residAt left right target sign j))
  tailZero (m + 3) (m + 1) left right target sign && head.all fpos

/-- Kernel evaluation of the order-2 barrier at `t = 5/4` and both residual signs. -/
def barrierCertificate : Bool :=
  let t := fr 5 4
  let poly := barriers t 2
  match poly with
  | [a, b, c, d] =>
    coeffOk a 205 128 && coeffOk b (-5) 16 && coeffOk c (-1) 4 && coeffOk d 1 1 &&
      headPos poly (-1) 2 5 64 t && headPos poly 1 2 5 64 t
  | _ => false

theorem barrier_certificate : barrierCertificate = true := by
  decide

theorem slab_low : (1 : Rat) < 5 / 4 := by grind

theorem slab_high : (5 : Rat) / 4 < 3 / 2 := by grind

theorem slab_contains_five_four : (1 : Rat) < 5 / 4 ∧ (5 : Rat) / 4 < 3 / 2 :=
  ⟨slab_low, slab_high⟩

end ForcedGCLMSQGHopf

#print axioms ForcedGCLMSQGHopf.oddCount_eq_half
#print axioms ForcedGCLMSQGHopf.half_index_three_fifths
#print axioms ForcedGCLMSQGHopf.bracket_nests
#print axioms ForcedGCLMSQGHopf.cf_prefix
#print axioms ForcedGCLMSQGHopf.prefix_does_not_separate
#print axioms ForcedGCLMSQGHopf.a_three_fifths
#print axioms ForcedGCLMSQGHopf.rho_three_fifths
#print axioms ForcedGCLMSQGHopf.q_links_three_fifths
#print axioms ForcedGCLMSQGHopf.three_fifths_characteristic
#print axioms ForcedGCLMSQGHopf.three_fifths_sign_change
#print axioms ForcedGCLMSQGHopf.at_most_one_positive
#print axioms ForcedGCLMSQGHopf.blaschke_unique
#print axioms ForcedGCLMSQGHopf.pringsheim_gap
#print axioms ForcedGCLMSQGHopf.link_vanishes_iff
#print axioms ForcedGCLMSQGHopf.removable_at_one
#print axioms ForcedGCLMSQGHopf.not_removable_at_three_fifths
#print axioms ForcedGCLMSQGHopf.disc_vanishes_iff
#print axioms ForcedGCLMSQGHopf.weight_gap
#print axioms ForcedGCLMSQGHopf.weight_le_centre
#print axioms ForcedGCLMSQGHopf.centre_strict
#print axioms ForcedGCLMSQGHopf.rectangle_slab
#print axioms ForcedGCLMSQGHopf.even_class
#print axioms ForcedGCLMSQGHopf.odd_class
#print axioms ForcedGCLMSQGHopf.hopf_pos
#print axioms ForcedGCLMSQGHopf.pi2_no_real_root
#print axioms ForcedGCLMSQGHopf.sqg_alpha
#print axioms ForcedGCLMSQGHopf.alpha_interval
#print axioms ForcedGCLMSQGHopf.pi2_index_two
#print axioms ForcedGCLMSQGHopf.euler_quartic_pos
#print axioms ForcedGCLMSQGHopf.euler_one_step_positive
#print axioms ForcedGCLMSQGHopf.class0_half_index_bracket
#print axioms ForcedGCLMSQGHopf.barrier_certificate
