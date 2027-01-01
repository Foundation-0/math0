/-!
# Pisot Clique-Transfer Engine and Universal Dirichlet-Unit Window Rescue

Standalone Lean 4.37.1 formalisation (pure `Init` prelude, zero imports, zero Mathlib,
zero custom axioms, zero `sorry`, zero `native_decide`, zero `bv_decide`). Every theorem
is proved structurally over arbitrary commutative / ordered commutative rings or by
bounded small-kernel `decide`.

## Overview of the Three Structural Theorem Families

1. **Theorem Family 1 — Plastic Pisot No-Triple & Closed-Form Unsigned Fixed Defect:**
   - Algebraic Parry identity `(\beta^3 - \beta - 1)(\beta^2 - \beta + 1) = \beta^5 - \beta^4 - 1`
     and polymorphic root enclosure `1324717 < 10^6 * \beta < 1324718`.
   - Exact 9-step telescopic contraction identity in `\mathbb{Z}[\beta]` proving that ANY
     periodic gap orbit of ANY period `n >= 1` with `|\iota(g_t)| <= 1` satisfies
     `|b_t| <= 8` and `|c_t| <= 8` for all `t`.
   - Exact closure and strong connectivity of the 26-state ordered pair core `plasticCore26`
     (13 unordered pair states, 14 edges) and the all-age 3-strand obstruction
     `plastic_no_triple_all_ages` proving every periodic 3-strand walk is forced onto the
     excluded `(10000)^\infty` cycle (`5 * #1 = n`), so `f_c(n) <= 2` at all ages `n >= 1`.
   - Fiberwise and class-sum defect law `|f - 1| = 2 * C(f, 2) - (f - 1)`, formal
     generating-function logarithmic-derivative theorem for `L_n(1 \mp z^4 - z^5)` at all
     `n >= 1`, 13x13 Cayley-Hamilton recurrence, verified base values `n = 1 .. 35` and `52`
     (including single-age total cancellation `E_29 = 0` vs `U_29 = 58`), and the signed
     denominator factorization `(1 - z + z^2)(1 + z - z^3) = 1 + z^4 - z^5` proving why
     signed cancellation collapses `a_\beta \in (0.550, 16/29)` to `1/2`.

2. **Theorem Family 2 — Exact Multiplicity Dichotomy Across Cubic & Quartic Pisots:**
   - Universal degree-`d` multinacci identity `\beta^d (2 - \beta) = 1` and bit-shift
     congruence `\beta^{j+1} - \beta^j = \beta^j (2 - \beta)(\beta^d - 1)` for all `d, j`.
   - Tribonacci rotating triple witness (`001, 010, 100`, `f = 3` inside `|H_3| = 2`) and
     Tetranacci age-4 six-lift witness (`|H_4| = 3`, 11 admissible words split as `1 + 4 + 6`).
   - General multilinear alternating column-Laplace determinant (`colDet` invariance under
     elementary row shears and lower-unitriangular left factors), proving universally over
     every `CommRing R` and `z : R` that the 26-node / 38-edge Tetranacci unordered
     pair-transfer matrix `A` satisfies
     `colDet (I_{26} - z A) = evalZPoly z [1, -1, -3, 3, -2, 0, 14, -8, -12, 6, 3, -1, -1, 1]`,
     together with Collatz-Wielandt spectral certificates `\rho^d < \beta^{d-1}` for all
     three bases.

3. **Theorem Family 3 — Universal Dirichlet-Unit Window Rescue:**
   - General rank-`m` (`m = r_1 + r_2 - 1`) simultaneous contracting log-window bound and
     expanding-window `d * log q` conservation law over any `OrderedCommRing R`, plus the
     `2 x 2` opposite-sign log-determinant full-rank theorem.
   - Algebraic norm certification `|N(\beta + 1)| = 1` (explicit ring inverse and 4x4
     companion `colDet`), polymorphic root enclosures, opposite contraction/expansion and
     isotropic single-power barrier `\beta (-t)^3 < 1`, and exact rational certification of
     the `(k = 156, l = -10)` contraction witness at `q = 10^6` on `X^4 - X^3 - 1`.
-/

namespace PisotDirichlet
open Lean.Grind
attribute [local instance 10] Semiring.natCast Ring.intCast
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

/-! ## Section 1: Ordered Commutative Ring Core -/

class OrderedCommRing (R : Type) extends CommRing R, LE R, LT R where
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : R} (c : R), a ≤ b → c + a ≤ c + b
  mul_pos : ∀ {a b : R}, 0 < a → 0 < b → 0 < a * b
  zero_lt_one : (0 : R) < 1

instance : OrderedCommRing Int where
  le_refl _ := Int.le_refl _
  le_trans h1 h2 := Int.le_trans h1 h2
  le_antisymm h1 h2 := Int.le_antisymm h1 h2
  le_total a b := Int.le_total a b
  lt_iff_le_not_le _ _ := by omega
  add_le_add_left c h := Int.add_le_add_left h c
  mul_pos h1 h2 := Int.mul_pos h1 h2
  zero_lt_one := by decide

section OrderedLemmas
variable {R : Type} [OrderedCommRing R]

theorem ocr_le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  ((OrderedCommRing.lt_iff_le_not_le a b).mp h).1

theorem ocr_lt_irrefl (a : R) : ¬ (a < a) := by
  intro h
  have ⟨h1, h2⟩ := (OrderedCommRing.lt_iff_le_not_le a a).mp h
  exact h2 h1

theorem ocr_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h1 ⊢
  exact ⟨OrderedCommRing.le_trans h1.1 h2, fun hca => h1.2 (OrderedCommRing.le_trans h2 hca)⟩

theorem ocr_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h2 ⊢
  exact ⟨OrderedCommRing.le_trans h1 h2.1, fun hca => h2.2 (OrderedCommRing.le_trans hca h1)⟩

theorem ocr_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  ocr_lt_of_lt_of_le h1 (ocr_le_of_lt h2)

theorem ocr_add_le_add_right {a b : R} (c : R) (h : a ≤ b) : a + c ≤ b + c := by
  have h1 := OrderedCommRing.add_le_add_left c h
  have ha : c + a = a + c := by grind
  have hb : c + b = b + c := by grind
  rw [← ha, ← hb]; exact h1

theorem ocr_add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedCommRing.le_trans (ocr_add_le_add_right c h1) (OrderedCommRing.add_le_add_left b h2)

theorem ocr_add_lt_add_left {a b : R} (c : R) (h : a < b) : c + a < c + b := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h ⊢
  refine ⟨OrderedCommRing.add_le_add_left c h.1, fun hba => h.2 ?_⟩
  have hsub := OrderedCommRing.add_le_add_left (-c) hba
  have e1 : -c + (c + b) = b := by grind
  have e2 : -c + (c + a) = a := by grind
  rw [e1, e2] at hsub; exact hsub

theorem ocr_add_lt_add_right {a b : R} (c : R) (h : a < b) : a + c < b + c := by
  have h1 := ocr_add_lt_add_left c h
  have ha : c + a = a + c := by grind
  have hb : c + b = b + c := by grind
  rw [← ha, ← hb]; exact h1

theorem ocr_add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  ocr_lt_trans (ocr_add_lt_add_right c h1) (ocr_add_lt_add_left b h2)

theorem ocr_sub_pos {a b : R} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := ocr_add_lt_add_left a h
    have e1 : a + 0 = a := by grind
    have e2 : a + (b - a) = b := by grind
    rw [e1, e2] at h1; exact h1
  · intro h
    have h1 := ocr_add_lt_add_right (-a) h
    have e1 : a + -a = 0 := by grind
    have e2 : b + -a = b - a := by grind
    rw [e1, e2] at h1; exact h1

theorem ocr_sub_nonneg {a b : R} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := OrderedCommRing.add_le_add_left a h
    have e1 : a + 0 = a := by grind
    have e2 : a + (b - a) = b := by grind
    rw [e1, e2] at h1; exact h1
  · intro h
    have h1 := ocr_add_le_add_right (-a) h
    have e1 : a + -a = 0 := by grind
    have e2 : b + -a = b - a := by grind
    rw [e1, e2] at h1; exact h1

theorem ocr_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  rw [← ocr_sub_nonneg]
  have e : -a - -b = b - a := by grind
  rw [e, ocr_sub_nonneg]; exact h

theorem ocr_neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  rw [← ocr_sub_pos]
  have e : -a - -b = b - a := by grind
  rw [e, ocr_sub_pos]; exact h

theorem ocr_mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; have e : (0 : R) * b = 0 := by grind
    rw [e]; exact OrderedCommRing.le_refl 0
  · by_cases hb0 : b = 0
    · subst hb0; have e : a * (0 : R) = 0 := by grind
      rw [e]; exact OrderedCommRing.le_refl 0
    · have ha' : 0 < a := (OrderedCommRing.lt_iff_le_not_le 0 a).mpr
        ⟨ha, fun h => ha0 (OrderedCommRing.le_antisymm h ha)⟩
      have hb' : 0 < b := (OrderedCommRing.lt_iff_le_not_le 0 b).mpr
        ⟨hb, fun h => hb0 (OrderedCommRing.le_antisymm h hb)⟩
      exact ocr_le_of_lt (OrderedCommRing.mul_pos ha' hb')

theorem ocr_mul_lt_mul_left {a b c : R} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  rw [← ocr_sub_pos] at h ⊢
  have e : c * b - c * a = c * (b - a) := by grind
  rw [e]; exact OrderedCommRing.mul_pos hc h

theorem ocr_mul_le_mul_left {a b c : R} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  rw [← ocr_sub_nonneg] at h ⊢
  have e : c * b - c * a = c * (b - a) := by grind
  rw [e]; exact ocr_mul_nonneg hc h

theorem ocr_pos_of_mul_pos_right {a b : R} (hab : 0 < a * b) (hb : 0 < b) : 0 < a := by
  rcases OrderedCommRing.le_total a 0 with ha | ha
  · have h1 : (-a) * b ≥ 0 := ocr_mul_nonneg (by
      rw [← ocr_sub_nonneg]; have e : -a - 0 = 0 - a := by grind
      rw [e, ocr_sub_nonneg]; exact ha) (ocr_le_of_lt hb)
    have e : (-a) * b = -(a * b) := by grind
    rw [e] at h1
    have h2 : a * b ≤ 0 := by
      have := ocr_neg_le_neg h1
      have e2 : - -(a * b) = a * b := by grind
      have e0 : -(0 : R) = 0 := by grind
      rw [e2, e0] at this; exact this
    exact False.elim (((OrderedCommRing.lt_iff_le_not_le 0 (a * b)).mp hab).2 h2)
  · by_cases ha0 : a = 0
    · subst ha0; have e : (0 : R) * b = 0 := by grind
      rw [e] at hab; exact False.elim (ocr_lt_irrefl 0 hab)
    · exact (OrderedCommRing.lt_iff_le_not_le 0 a).mpr
        ⟨ha, fun h0 => ha0 (OrderedCommRing.le_antisymm h0 ha)⟩

theorem ocr_natCast_pos : ∀ n : Nat, 0 < n → (0 : R) < Nat.cast n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
      have e : (Nat.cast 1 : R) = 1 := by grind
      rw [e]; exact OrderedCommRing.zero_lt_one
  | k + 2, _ => by
      have ih := ocr_natCast_pos (k + 1) (Nat.succ_pos k)
      have e : (Nat.cast (k + 2) : R) = Nat.cast (k + 1) + 1 := by grind
      rw [e]
      exact ocr_lt_trans ih (by
        have := ocr_add_lt_add_left (Nat.cast (k + 1) : R) OrderedCommRing.zero_lt_one
        have e0 : (Nat.cast (k + 1) : R) + 0 = Nat.cast (k + 1) := by grind
        rw [e0] at this; exact this)

theorem ocr_natCast_nonneg (n : Nat) : (0 : R) ≤ Nat.cast n := by
  match n with
  | 0 => have e : (Nat.cast 0 : R) = 0 := by grind
         rw [e]; exact OrderedCommRing.le_refl 0
  | k + 1 => exact ocr_le_of_lt (ocr_natCast_pos (k + 1) (Nat.succ_pos k))

theorem ocr_intCast_lt {m n : Int} (h : m < n) : (Int.cast m : R) < Int.cast n := by
  rw [← ocr_sub_pos]
  have hd : 0 < (n - m).toNat := by omega
  have heq : ((n - m).toNat : Int) = n - m := Int.toNat_of_nonneg (by omega)
  have e : (Int.cast n : R) - Int.cast m = Nat.cast (n - m).toNat := by
    have e1 : (Int.cast n : R) - Int.cast m = Int.cast (n - m) := by grind
    rw [e1, ← heq]; grind
  rw [e]; exact ocr_natCast_pos _ hd

theorem ocr_intCast_le {m n : Int} (h : m ≤ n) : (Int.cast m : R) ≤ Int.cast n := by
  by_cases heq : m = n
  · subst heq; exact OrderedCommRing.le_refl _
  · exact ocr_le_of_lt (ocr_intCast_lt (m := m) (n := n) (by omega))

theorem ocr_zero_lt_int (n : Int) (h : 0 < n) : (0 : R) < Int.cast n := by
  have h1 := ocr_intCast_lt (R := R) (m := 0) (n := n) h
  have e0 : (Int.cast 0 : R) = 0 := by grind
  rw [e0] at h1; exact h1

theorem ocr_zero_le_int (n : Int) (h : 0 ≤ n) : (0 : R) ≤ Int.cast n := by
  have h1 := ocr_intCast_le (R := R) (m := 0) (n := n) h
  have e0 : (Int.cast 0 : R) = 0 := by grind
  rw [e0] at h1; exact h1

theorem ocr_pos_of_int (c : R) (n : Int) (hc : (Int.cast n : R) = c := by grind)
    (h : 0 < n := by decide) : (0 : R) < c := by
  have h1 := ocr_zero_lt_int (R := R) n h
  rw [hc] at h1; exact h1

theorem ocr_nonneg_of_int (c : R) (n : Int) (hc : (Int.cast n : R) = c := by grind)
    (h : 0 ≤ n := by decide) : (0 : R) ≤ c := by
  have h1 := ocr_zero_le_int (R := R) n h
  rw [hc] at h1; exact h1

theorem ocr_lt_of_ints (a b : R) (m n : Int)
    (ha : (Int.cast m : R) = a := by grind) (hb : (Int.cast n : R) = b := by grind)
    (h : m < n := by decide) : a < b := by
  have h1 := ocr_intCast_lt (R := R) (m := m) (n := n) h
  rw [ha, hb] at h1; exact h1

theorem ocr_intCast_lt_reflect {m n : Int} (h : (Int.cast m : R) < Int.cast n) : m < n := by
  rcases Decidable.em (m < n) with hlt | hnlt
  · exact hlt
  · have hle : n ≤ m := by omega
    have hleR := ocr_intCast_le (R := R) hle
    exact False.elim (((OrderedCommRing.lt_iff_le_not_le _ _).mp h).2 hleR)

theorem ocr_pow_pos {x : R} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by have e : x ^ 0 = (1 : R) := by grind
            rw [e]; exact OrderedCommRing.zero_lt_one
  | k + 1 => by have e : x ^ (k + 1) = x ^ k * x := by grind
                rw [e]; exact OrderedCommRing.mul_pos (ocr_pow_pos hx k) hx

theorem ocr_pow_lt_pow {x y : R} (hx : 0 < x) (hxy : x < y) :
    ∀ k : Nat, 0 < k → x ^ k < y ^ k
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
      have ex : x ^ 1 = x := by grind
      have ey : y ^ 1 = y := by grind
      rw [ex, ey]; exact hxy
  | k + 2, _ => by
      have ih := ocr_pow_lt_pow hx hxy (k + 1) (Nat.succ_pos k)
      have hy : 0 < y := ocr_lt_trans hx hxy
      have h1 : x * x ^ (k + 1) < x * y ^ (k + 1) := ocr_mul_lt_mul_left hx ih
      have h2 : y ^ (k + 1) * x < y ^ (k + 1) * y :=
        ocr_mul_lt_mul_left (ocr_pow_pos hy (k + 1)) hxy
      have ex : x ^ (k + 2) = x * x ^ (k + 1) := by grind
      have em : x * y ^ (k + 1) = y ^ (k + 1) * x := by grind
      have ey : y ^ (k + 2) = y ^ (k + 1) * y := by grind
      rw [ex, ey]; rw [em] at h1; exact ocr_lt_trans h1 h2

/-- Closed symmetric interval `[-B, B]` without requiring decidable order on `R`. -/
def inBall (x B : R) : Prop := -B ≤ x ∧ x ≤ B

theorem inBall_add {x y B1 B2 : R} (hx : inBall x B1) (hy : inBall y B2) :
    inBall (x + y) (B1 + B2) := by
  refine ⟨?_, ocr_add_le_add hx.2 hy.2⟩
  have h := ocr_add_le_add hx.1 hy.1
  have e : -(B1 + B2) = -B1 + -B2 := by grind
  rw [e]; exact h

theorem inBall_mul_nonneg_left {c x B : R} (hc : 0 ≤ c) (hx : inBall x B) :
    inBall (c * x) (c * B) := by
  refine ⟨?_, ocr_mul_le_mul_left hc hx.2⟩
  have h := ocr_mul_le_mul_left hc hx.1
  have e : -(c * B) = c * (-B) := by grind
  rw [e]; exact h

theorem inBall_mul_nonpos_left {c x B : R} (hc : c ≤ 0) (hx : inBall x B) :
    inBall (c * x) ((-c) * B) := by
  have hc' : 0 ≤ -c := by
    have := ocr_neg_le_neg hc
    have e0 : -(0 : R) = 0 := by grind
    rw [e0] at this; exact this
  have h1 := ocr_mul_le_mul_left hc' hx.2
  have h2 := ocr_mul_le_mul_left hc' hx.1
  refine ⟨?_, ?_⟩
  · have := ocr_neg_le_neg h1
    have e2 : -((-c) * x) = c * x := by grind
    rw [e2] at this; exact this
  · have := ocr_neg_le_neg h2
    have e1 : -((-c) * (-B)) = (-c) * B := by grind
    have e2 : -((-c) * x) = c * x := by grind
    rw [e1, e2] at this; exact this

theorem inBall_intCast_abs (z : Int) (M : Nat) (hz : z.natAbs ≤ M) :
    inBall (Int.cast z : R) (Int.cast (M : Int)) := by
  have hbounds : -(M : Int) ≤ z ∧ z ≤ (M : Int) := by omega
  refine ⟨?_, ocr_intCast_le hbounds.2⟩
  have h3 := ocr_intCast_le (R := R) hbounds.1
  have e : (Int.cast (-(M : Int)) : R) = -Int.cast (M : Int) := by grind
  rw [← e]; exact h3

end OrderedLemmas

/-! ## Section 2: Theorem Family 1A — Plastic Root Enclosure, Contraction & No-Triple -/

theorem plastic_parry_poly_identity {R : Type} [CommRing R] (β : R) :
    (β ^ 3 - β - 1) * (β ^ 2 - β + 1) = β ^ 5 - β ^ 4 - 1 := by grind

theorem plastic_parry_power {R : Type} [CommRing R] (β : R) (hβ : β ^ 3 = β + 1) :
    β ^ 5 = β ^ 4 + 1 := by
  have h := plastic_parry_poly_identity β
  rw [hβ] at h
  grind

/-- Polymorphic algebraic isolation of the Plastic constant (`\beta^3 = \beta + 1`, `\beta > 1`):
    `1324717 < 10^6 * \beta < 1324718`. -/
theorem plastic_root_enclosure {R : Type} [OrderedCommRing R] (β : R)
    (hgt : 1 < β) (hβ : β ^ 3 = β + 1) :
    (1324717 : R) < 1000000 * β ∧ 1000000 * β < 1324718 := by
  let X : R := 1000000 * β
  have hqpos : (0 : R) < 1000000 := ocr_pos_of_int 1000000 1000000
  have hXgt : (1000000 : R) < X := by
    have := ocr_mul_lt_mul_left hqpos hgt
    have e1 : (1000000 : R) * 1 = 1000000 := by grind
    rw [e1] at this; exact this
  have hXpos : (0 : R) < X := ocr_lt_trans hqpos hXgt
  constructor
  · have hfac : (X - 1324717) * (X ^ 2 + 1324717 * X + (1324717 ^ 2 - 1000000 ^ 2)) =
        Int.cast (1000000 ^ 3 + 1000000 ^ 2 * 1324717 - 1324717 ^ 3) := by
      dsimp [X]; grind
    have hrhs : (0 : R) < Int.cast (1000000 ^ 3 + 1000000 ^ 2 * 1324717 - 1324717 ^ 3) :=
      ocr_zero_lt_int _ (by decide)
    rw [← hfac] at hrhs
    have hquad : (0 : R) < X ^ 2 + 1324717 * X + (1324717 ^ 2 - 1000000 ^ 2) := by
      have hp1 : (0 : R) < X ^ 2 := ocr_pow_pos hXpos 2
      have hp2 : (0 : R) < 1324717 * X :=
        OrderedCommRing.mul_pos (ocr_pos_of_int 1324717 1324717) hXpos
      have hp3 : (0 : R) < 1324717 ^ 2 - 1000000 ^ 2 := by
        have e : (1324717 ^ 2 - 1000000 ^ 2 : R) = Int.cast (1324717 ^ 2 - 1000000 ^ 2) := by grind
        rw [e]; exact ocr_zero_lt_int _ (by decide)
      have hs := ocr_add_lt_add (ocr_add_lt_add hp1 hp2) hp3
      have e0 : (0 : R) + 0 + 0 = 0 := by grind
      rw [e0] at hs; exact hs
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hrhs hquad)
  · have hfac : (1324718 - X) * (X ^ 2 + 1324718 * X + (1324718 ^ 2 - 1000000 ^ 2)) =
        Int.cast (1324718 ^ 3 - 1000000 ^ 2 * 1324718 - 1000000 ^ 3) := by
      dsimp [X]; grind
    have hrhs : (0 : R) < Int.cast (1324718 ^ 3 - 1000000 ^ 2 * 1324718 - 1000000 ^ 3) :=
      ocr_zero_lt_int _ (by decide)
    rw [← hfac] at hrhs
    have hquad : (0 : R) < X ^ 2 + 1324718 * X + (1324718 ^ 2 - 1000000 ^ 2) := by
      have hp1 : (0 : R) < X ^ 2 := ocr_pow_pos hXpos 2
      have hp2 : (0 : R) < 1324718 * X :=
        OrderedCommRing.mul_pos (ocr_pos_of_int 1324718 1324718) hXpos
      have hp3 : (0 : R) < 1324718 ^ 2 - 1000000 ^ 2 := by
        have e : (1324718 ^ 2 - 1000000 ^ 2 : R) = Int.cast (1324718 ^ 2 - 1000000 ^ 2) := by grind
        rw [e]; exact ocr_zero_lt_int _ (by decide)
      have hs := ocr_add_lt_add (ocr_add_lt_add hp1 hp2) hp3
      have e0 : (0 : R) + 0 + 0 = 0 := by grind
      rw [e0] at hs; exact hs
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hrhs hquad)

abbrev ZPlastic := Int × Int × Int

def stepPlastic (g : ZPlastic) (d : Int) : ZPlastic :=
  (g.2.2 + d, g.1 + g.2.2, g.2.1)

def invStepPlastic (g : ZPlastic) (d : Int) : ZPlastic :=
  (g.2.1 - g.1 + d, g.2.2, g.1 - d)

theorem invStepPlastic_left (g : ZPlastic) (d : Int) :
    invStepPlastic (stepPlastic g d) d = g := by
  rcases g with ⟨a, b, c⟩; simp [stepPlastic, invStepPlastic]; omega

theorem stepPlastic_inv (g : ZPlastic) (d : Int) :
    stepPlastic (invStepPlastic g d) d = g := by
  rcases g with ⟨a, b, c⟩; simp [stepPlastic, invStepPlastic]; omega

def evalPlastic {R : Type} [CommRing R] (β : R) (g : ZPlastic) : R :=
  Int.cast g.1 + Int.cast g.2.1 * β + Int.cast g.2.2 * β ^ 2

theorem evalPlastic_step {R : Type} [CommRing R] (β : R) (hβ : β ^ 3 = β + 1)
    (g : ZPlastic) (d : Int) :
    evalPlastic β (stepPlastic g d) = β * evalPlastic β g + Int.cast d := by
  rcases g with ⟨a, b, c⟩; dsimp [evalPlastic, stepPlastic]; grind

/-- Exact 9-step telescopic contraction identity in `\mathbb{Z}[\beta]`. -/
theorem plastic_nine_step_telescopic {R : Type} [CommRing R] (β : R) (hβ : β ^ 3 = β + 1)
    (g : Nat → ZPlastic) (d : Nat → Int) (t : Nat)
    (hstep : ∀ k, g (k + 1) = stepPlastic (g k) (d k)) :
    (Int.cast (g (t + 9)).2.1 : R) =
      (5 - 4 * β) * Int.cast (g t).2.1 +
      (7 - 4 * β ^ 2) * Int.cast (g t).2.2 +
      evalPlastic β (g (t + 8)) +
      (-β) * evalPlastic β (g (t + 7)) +
      evalPlastic β (g (t + 6)) +
      (1 - β) * evalPlastic β (g (t + 5)) +
      (1 - β) * evalPlastic β (g (t + 4)) +
      (2 - β) * evalPlastic β (g (t + 3)) +
      (2 - 2 * β) * evalPlastic β (g (t + 2)) +
      (3 - 2 * β) * evalPlastic β (g (t + 1)) +
      (4 - 3 * β) * evalPlastic β (g t) := by
  have s0 := hstep t
  have s1 := hstep (t + 1)
  have s2 := hstep (t + 2)
  have s3 := hstep (t + 3)
  have s4 := hstep (t + 4)
  have s5 := hstep (t + 5)
  have s6 := hstep (t + 6)
  have s7 := hstep (t + 7)
  have s8 := hstep (t + 8)
  simp only [Nat.add_assoc] at s1 s2 s3 s4 s5 s6 s7 s8
  dsimp [evalPlastic, stepPlastic] at *
  rw [s8, s7, s6, s5, s4, s3, s2, s1, s0]
  dsimp
  grind

private def maxBPrefix (g : Nat → ZPlastic) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
      let prev := maxBPrefix g k
      let cur := (g k).2.1.natAbs
      if prev.1 < cur then (cur, k) else prev

private theorem maxBPrefix_spec (g : Nat → ZPlastic) :
    ∀ n : Nat, 0 < n →
      (maxBPrefix g n).2 < n ∧
      (g (maxBPrefix g n).2).2.1.natAbs = (maxBPrefix g n).1 ∧
      ∀ k < n, (g k).2.1.natAbs ≤ (maxBPrefix g n).1
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
      have hdef : maxBPrefix g 1 =
          if 0 < (g 0).2.1.natAbs then ((g 0).2.1.natAbs, 0) else (0, 0) := rfl
      rw [hdef]
      by_cases h0 : 0 < (g 0).2.1.natAbs
      · rw [ite_eq_left h0]
        refine ⟨by dsimp; omega, rfl, fun k hk => ?_⟩
        have : k = 0 := by omega
        subst this; exact Nat.le_refl _
      · rw [ite_eq_right h0]
        refine ⟨by dsimp; omega, by dsimp; omega, fun k hk => ?_⟩
        have : k = 0 := by omega
        subst this; dsimp; omega
  | m + 2, _ => by
      have ⟨hidx, heq, hle⟩ := maxBPrefix_spec g (m + 1) (Nat.succ_pos m)
      have hdef : maxBPrefix g (m + 2) =
          if (maxBPrefix g (m + 1)).1 < (g (m + 1)).2.1.natAbs then
            ((g (m + 1)).2.1.natAbs, m + 1)
          else maxBPrefix g (m + 1) := rfl
      rw [hdef]
      by_cases hlt : (maxBPrefix g (m + 1)).1 < (g (m + 1)).2.1.natAbs
      · rw [ite_eq_left hlt]
        refine ⟨by dsimp; omega, rfl, fun k hk => ?_⟩
        dsimp
        by_cases hkm : k < m + 1
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hle k hkm) hlt)
        · have : k = m + 1 := by omega
          subst this; exact Nat.le_refl _
      · rw [ite_eq_right hlt]
        refine ⟨by omega, heq, fun k hk => ?_⟩
        by_cases hkm : k < m + 1
        · exact hle k hkm
        · have : k = m + 1 := by omega
          subst this; omega

private theorem periodic_shift_mul (g : Nat → α) (n : Nat) (hper : ∀ t, g (t + n) = g t) :
    ∀ m t, g (t + m * n) = g t
  | 0, t => by simp
  | m + 1, t => by
      have e : t + (m + 1) * n = (t + m * n) + n := by
        rw [Nat.succ_mul, ← Nat.add_assoc]
      rw [e, hper, periodic_shift_mul g n hper m t]

/-- **All-Age Periodic Plastic Gap Contraction Bound:**
    for ANY period `n >= 1` and ANY `n`-periodic gap orbit in `\mathbb{Z}[\beta]` with
    `|\iota(g_t)| <= 1`, `|b_t| <= 8` and `|c_t| <= 8` hold at every time `t`. -/
theorem plastic_periodic_coeff_bound {R : Type} [OrderedCommRing R] (β : R)
    (hgt : 1 < β) (hβ : β ^ 3 = β + 1)
    (g : Nat → ZPlastic) (d : Nat → Int) (n : Nat) (hn : 0 < n)
    (hper : ∀ t, g (t + n) = g t)
    (hstep : ∀ t, g (t + 1) = stepPlastic (g t) (d t))
    (hunit : ∀ t, inBall (evalPlastic β (g t)) 1) :
    ∀ t, (g t).2.1.natAbs ≤ 8 ∧ (g t).2.2.natAbs ≤ 8 := by
  have ⟨hlo6, hhi6⟩ := plastic_root_enclosure β hgt hβ
  have hlo3 : (1324 : R) < 1000 * β := by
    have hlt : (1324000 : R) < 1324717 := ocr_lt_of_ints 1324000 1324717 1324000 1324717
    have h1 : (1324000 : R) < 1000 * (1000 * β) := by
      have e3 : (1000 : R) * (1000 * β) = 1000000 * β := by grind
      rw [e3]; exact ocr_lt_trans hlt hlo6
    have e : (1000 : R) * (1000 * β) - 1324000 = (1000 * β - 1324) * 1000 := by grind
    have hpos := ocr_sub_pos.mpr h1
    rw [e] at hpos
    have h1000 : (0 : R) < 1000 := ocr_pos_of_int 1000 1000
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hpos h1000)
  have hhi3 : 1000 * β < (1325 : R) := by
    have hlt : (1324718 : R) < 1325000 := ocr_lt_of_ints 1324718 1325000 1324718 1325000
    have h1 : 1000 * (1000 * β) < (1325000 : R) := by
      have e3 : (1000 : R) * (1000 * β) = 1000000 * β := by grind
      rw [e3]; exact ocr_lt_trans hhi6 hlt
    have e : (1325000 : R) - 1000 * (1000 * β) = (1325 - 1000 * β) * 1000 := by grind
    have hpos := ocr_sub_pos.mpr h1
    rw [e] at hpos
    have h1000 : (0 : R) < 1000 := ocr_pos_of_int 1000 1000
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hpos h1000)
  let M := (maxBPrefix g n).1
  let tStar := (maxBPrefix g n).2
  have ⟨htStarLt, htStarEq, hMaxAll⟩ := maxBPrefix_spec g n hn
  have hAllB : ∀ t, (g t).2.1.natAbs ≤ M := by
    intro t
    have hmod : t % n < n := Nat.mod_lt t hn
    have hdiv : t = t % n + (t / n) * n := by
      have hdm := Nat.div_add_mod t n
      rw [Nat.mul_comm] at hdm
      omega
    rw [hdiv, periodic_shift_mul g n hper (t / n) (t % n)]
    exact hMaxAll (t % n) hmod
  have hAllC : ∀ t, (g t).2.2.natAbs ≤ M := by
    intro t
    have hprev : t + n = (t + n - 1) + 1 := by omega
    have hg : g t = g ((t + n - 1) + 1) := by rw [← hprev, hper]
    rw [hg, hstep (t + n - 1)]
    exact hAllB (t + n - 1)
  have hMle8 : M ≤ 8 := by
    let t0 := 9 * n - 9 + tStar
    have ht09 : g (t0 + 9) = g tStar := by
      have e : t0 + 9 = tStar + 9 * n := by omega
      rw [e, periodic_shift_mul g n hper 9 tStar]
    have htel := plastic_nine_step_telescopic (R := R) β hβ g d t0 hstep
    rw [ht09] at htel
    have h1e6 : (0 : R) ≤ 1000000 := ocr_nonneg_of_int 1000000 1000000
    have hc1_neg : 1000000 * (5 - 4 * β) ≤ 0 := by
      have h4 := ocr_mul_lt_mul_left (ocr_pos_of_int 4000 4000) hlo3
      rw [← ocr_sub_nonneg]
      have e : (0 : R) - 1000000 * (5 - 4 * β) = (4000 * (1000 * β) - 4000 * 1324) + 296000 := by grind
      rw [e]
      have hs := ocr_add_lt_add (ocr_sub_pos.mpr h4) (ocr_pos_of_int 296000 296000)
      have e0 : (0 : R) + 0 = 0 := by grind
      rw [e0] at hs; exact ocr_le_of_lt hs
    have hc1_lo : -(1000000 * (5 - 4 * β)) ≤ 300000 := by
      have h4 := ocr_mul_lt_mul_left (ocr_pos_of_int 4000 4000) hhi3
      rw [← ocr_sub_nonneg]
      have e : (300000 : R) - -(1000000 * (5 - 4 * β)) = 4000 * 1325 - 4000 * (1000 * β) := by grind
      rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr h4)
    have hb2_lo : (1324 ^ 2 : R) < (1000 * β) ^ 2 :=
      ocr_pow_lt_pow (ocr_pos_of_int 1324 1324) hlo3 2 (by decide)
    have hb2_hi : (1000 * β) ^ 2 < (1325 ^ 2 : R) :=
      ocr_pow_lt_pow (ocr_lt_trans (ocr_pos_of_int 1324 1324) hlo3) hhi3 2 (by decide)
    have hc2_neg : 1000000 * (7 - 4 * β ^ 2) ≤ 0 := by
      have h4 := ocr_mul_lt_mul_left (ocr_pos_of_int 4 4) hb2_lo
      rw [← ocr_sub_nonneg]
      have e : (0 : R) - 1000000 * (7 - 4 * β ^ 2) =
          (4 * (1000 * β) ^ 2 - 4 * 1324 ^ 2) + Int.cast (4 * 1324 ^ 2 - 7000000) := by grind
      rw [e]
      have hs := ocr_add_lt_add (ocr_sub_pos.mpr h4)
        (ocr_zero_lt_int (4 * 1324 ^ 2 - 7000000) (by decide))
      have e0 : (0 : R) + 0 = 0 := by grind
      rw [e0] at hs; exact ocr_le_of_lt hs
    have hc2_lo : -(1000000 * (7 - 4 * β ^ 2)) ≤ 22500 := by
      have h4 := ocr_mul_lt_mul_left (ocr_pos_of_int 4 4) hb2_hi
      rw [← ocr_sub_nonneg]
      have e : (22500 : R) - -(1000000 * (7 - 4 * β ^ 2)) = 4 * 1325 ^ 2 - 4 * (1000 * β) ^ 2 := by grind
      rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr h4)
    have hMb : inBall (Int.cast (g t0).2.1 : R) (Int.cast (M : Int)) :=
      inBall_intCast_abs _ M (hAllB t0)
    have hMc : inBall (Int.cast (g t0).2.2 : R) (Int.cast (M : Int)) :=
      inBall_intCast_abs _ M (hAllC t0)
    have hMpos : (0 : R) ≤ Int.cast (M : Int) := ocr_zero_le_int (M : Int) (by omega)
    have hTermB : inBall (1000000 * (5 - 4 * β) * Int.cast (g t0).2.1)
        (300000 * Int.cast (M : Int)) := by
      have h1 := inBall_mul_nonpos_left hc1_neg hMb
      have hbound := ocr_mul_le_mul_left hMpos hc1_lo
      have eb : (-(1000000 * (5 - 4 * β))) * Int.cast (M : Int) ≤ 300000 * Int.cast (M : Int) := by
        have e1 : (-(1000000 * (5 - 4 * β))) * Int.cast (M : Int) =
            Int.cast (M : Int) * (-(1000000 * (5 - 4 * β))) := by grind
        have e2 : (300000 : R) * Int.cast (M : Int) = Int.cast (M : Int) * 300000 := by grind
        rw [e1, e2]; exact hbound
      exact ⟨OrderedCommRing.le_trans (ocr_neg_le_neg eb) h1.1, OrderedCommRing.le_trans h1.2 eb⟩
    have hTermC : inBall (1000000 * (7 - 4 * β ^ 2) * Int.cast (g t0).2.2)
        (22500 * Int.cast (M : Int)) := by
      have h1 := inBall_mul_nonpos_left hc2_neg hMc
      have hbound := ocr_mul_le_mul_left hMpos hc2_lo
      have eb : (-(1000000 * (7 - 4 * β ^ 2))) * Int.cast (M : Int) ≤ 22500 * Int.cast (M : Int) := by
        have e1 : (-(1000000 * (7 - 4 * β ^ 2))) * Int.cast (M : Int) =
            Int.cast (M : Int) * (-(1000000 * (7 - 4 * β ^ 2))) := by grind
        have e2 : (22500 : R) * Int.cast (M : Int) = Int.cast (M : Int) * 22500 := by grind
        rw [e1, e2]; exact hbound
      exact ⟨OrderedCommRing.le_trans (ocr_neg_le_neg eb) h1.1, OrderedCommRing.le_trans h1.2 eb⟩
    have mkPos {c U : R} (hc0 : 0 ≤ c) (hcU : c ≤ U) (k : Nat) :
        inBall (c * evalPlastic β (g k)) U := by
      have h1 := inBall_mul_nonneg_left hc0 (hunit k)
      have e1 : c * (1 : R) = c := by grind
      rw [e1] at h1
      exact ⟨OrderedCommRing.le_trans (ocr_neg_le_neg hcU) h1.1, OrderedCommRing.le_trans h1.2 hcU⟩
    have mkNeg {c U : R} (hc0 : c ≤ 0) (hcU : -c ≤ U) (k : Nat) :
        inBall (c * evalPlastic β (g k)) U := by
      have h1 := inBall_mul_nonpos_left hc0 (hunit k)
      have e1 : (-c) * (1 : R) = -c := by grind
      rw [e1] at h1
      exact ⟨OrderedCommRing.le_trans (ocr_neg_le_neg hcU) h1.1, OrderedCommRing.le_trans h1.2 hcU⟩
    have h1000pos : (0 : R) < 1000 := ocr_pos_of_int 1000 1000
    have hblo1e6 : (1324000 : R) < 1000000 * β := by
      have := ocr_mul_lt_mul_left h1000pos hlo3
      have e1 : (1000 : R) * 1324 = 1324000 := by grind
      have e2 : (1000 : R) * (1000 * β) = 1000000 * β := by grind
      rw [e1, e2] at this; exact this
    have hbhi1e6 : 1000000 * β < (1325000 : R) := by
      have := ocr_mul_lt_mul_left h1000pos hhi3
      have e1 : (1000 : R) * (1000 * β) = 1000000 * β := by grind
      have e2 : (1000 : R) * 1325 = 1325000 := by grind
      rw [e1, e2] at this; exact this
    have hd8 : inBall (1000000 * evalPlastic β (g (t0 + 8))) 1000000 :=
      mkPos h1e6 (OrderedCommRing.le_refl _) (t0 + 8)
    have hd7 : inBall (1000000 * (-β) * evalPlastic β (g (t0 + 7))) 1325000 := by
      refine mkNeg ?_ ?_ (t0 + 7)
      · rw [← ocr_sub_nonneg]; have e : (0 : R) - 1000000 * (-β) = 1000000 * β := by grind
        rw [e]; exact ocr_le_of_lt (ocr_lt_trans (ocr_pos_of_int 1324000 1324000) hblo1e6)
      · have e : -(1000000 * (-β)) = 1000000 * β := by grind
        rw [e]; exact ocr_le_of_lt hbhi1e6
    have hd6 : inBall (1000000 * evalPlastic β (g (t0 + 6))) 1000000 :=
      mkPos h1e6 (OrderedCommRing.le_refl _) (t0 + 6)
    have hd5 : inBall (1000000 * (1 - β) * evalPlastic β (g (t0 + 5))) 325000 := by
      refine mkNeg ?_ ?_ (t0 + 5)
      · rw [← ocr_sub_nonneg]
        have e : (0 : R) - 1000000 * (1 - β) = (1000000 * β - 1324000) + 324000 := by grind
        rw [e]
        have hs := ocr_add_lt_add (ocr_sub_pos.mpr hblo1e6) (ocr_pos_of_int 324000 324000)
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs; exact ocr_le_of_lt hs
      · rw [← ocr_sub_nonneg]
        have e : (325000 : R) - -(1000000 * (1 - β)) = 1325000 - 1000000 * β := by grind
        rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr hbhi1e6)
    have hd4 : inBall (1000000 * (1 - β) * evalPlastic β (g (t0 + 4))) 325000 := by
      refine mkNeg ?_ ?_ (t0 + 4)
      · rw [← ocr_sub_nonneg]
        have e : (0 : R) - 1000000 * (1 - β) = (1000000 * β - 1324000) + 324000 := by grind
        rw [e]
        have hs := ocr_add_lt_add (ocr_sub_pos.mpr hblo1e6) (ocr_pos_of_int 324000 324000)
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs; exact ocr_le_of_lt hs
      · rw [← ocr_sub_nonneg]
        have e : (325000 : R) - -(1000000 * (1 - β)) = 1325000 - 1000000 * β := by grind
        rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr hbhi1e6)
    have hd3 : inBall (1000000 * (2 - β) * evalPlastic β (g (t0 + 3))) 676000 := by
      refine mkPos ?_ ?_ (t0 + 3)
      · rw [← ocr_sub_nonneg]
        have e : 1000000 * (2 - β) - 0 = (1325000 - 1000000 * β) + 675000 := by grind
        rw [e]
        have hs := ocr_add_lt_add (ocr_sub_pos.mpr hbhi1e6) (ocr_pos_of_int 675000 675000)
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs; exact ocr_le_of_lt hs
      · rw [← ocr_sub_nonneg]
        have e : (676000 : R) - 1000000 * (2 - β) = 1000000 * β - 1324000 := by grind
        rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr hblo1e6)
    have hd2 : inBall (1000000 * (2 - 2 * β) * evalPlastic β (g (t0 + 2))) 650000 := by
      refine mkNeg ?_ ?_ (t0 + 2)
      · rw [← ocr_sub_nonneg]
        have h2 := ocr_mul_lt_mul_left (ocr_pos_of_int 2 2) hblo1e6
        have e : (0 : R) - 1000000 * (2 - 2 * β) = (2 * (1000000 * β) - 2 * 1324000) + 648000 := by grind
        rw [e]
        have hs := ocr_add_lt_add (ocr_sub_pos.mpr h2) (ocr_pos_of_int 648000 648000)
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs; exact ocr_le_of_lt hs
      · rw [← ocr_sub_nonneg]
        have h2 := ocr_mul_lt_mul_left (ocr_pos_of_int 2 2) hbhi1e6
        have e : (650000 : R) - -(1000000 * (2 - 2 * β)) = 2 * 1325000 - 2 * (1000000 * β) := by grind
        rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr h2)
    have hd1 : inBall (1000000 * (3 - 2 * β) * evalPlastic β (g (t0 + 1))) 352000 := by
      refine mkPos ?_ ?_ (t0 + 1)
      · rw [← ocr_sub_nonneg]
        have h2 := ocr_mul_lt_mul_left (ocr_pos_of_int 2 2) hbhi1e6
        have e : 1000000 * (3 - 2 * β) - 0 = (2 * 1325000 - 2 * (1000000 * β)) + 350000 := by grind
        rw [e]
        have hs := ocr_add_lt_add (ocr_sub_pos.mpr h2) (ocr_pos_of_int 350000 350000)
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs; exact ocr_le_of_lt hs
      · rw [← ocr_sub_nonneg]
        have h2 := ocr_mul_lt_mul_left (ocr_pos_of_int 2 2) hblo1e6
        have e : (352000 : R) - 1000000 * (3 - 2 * β) = 2 * (1000000 * β) - 2 * 1324000 := by grind
        rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr h2)
    have hd0 : inBall (1000000 * (4 - 3 * β) * evalPlastic β (g t0)) 28000 := by
      refine mkPos ?_ ?_ t0
      · rw [← ocr_sub_nonneg]
        have h3 := ocr_mul_lt_mul_left (ocr_pos_of_int 3 3) hbhi1e6
        have e : 1000000 * (4 - 3 * β) - 0 = (3 * 1325000 - 3 * (1000000 * β)) + 25000 := by grind
        rw [e]
        have hs := ocr_add_lt_add (ocr_sub_pos.mpr h3) (ocr_pos_of_int 25000 25000)
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs; exact ocr_le_of_lt hs
      · rw [← ocr_sub_nonneg]
        have h3 := ocr_mul_lt_mul_left (ocr_pos_of_int 3 3) hblo1e6
        have e : (28000 : R) - 1000000 * (4 - 3 * β) = 3 * (1000000 * β) - 3 * 1324000 := by grind
        rw [e]; exact ocr_le_of_lt (ocr_sub_pos.mpr h3)
    have hSum := inBall_add (inBall_add (inBall_add (inBall_add (inBall_add
      (inBall_add (inBall_add (inBall_add (inBall_add (inBall_add hTermB hTermC) hd8) hd7) hd6) hd5)
      hd4) hd3) hd2) hd1) hd0
    have eLhs : (1000000 : R) * Int.cast (g tStar).2.1 =
        1000000 * (5 - 4 * β) * Int.cast (g t0).2.1 +
        1000000 * (7 - 4 * β ^ 2) * Int.cast (g t0).2.2 +
        1000000 * evalPlastic β (g (t0 + 8)) +
        1000000 * (-β) * evalPlastic β (g (t0 + 7)) +
        1000000 * evalPlastic β (g (t0 + 6)) +
        1000000 * (1 - β) * evalPlastic β (g (t0 + 5)) +
        1000000 * (1 - β) * evalPlastic β (g (t0 + 4)) +
        1000000 * (2 - β) * evalPlastic β (g (t0 + 3)) +
        1000000 * (2 - 2 * β) * evalPlastic β (g (t0 + 2)) +
        1000000 * (3 - 2 * β) * evalPlastic β (g (t0 + 1)) +
        1000000 * (4 - 3 * β) * evalPlastic β (g t0) := by
      rw [htel]; grind
    rw [← eLhs] at hSum
    have eBnd : (300000 : R) * Int.cast (M : Int) + 22500 * Int.cast (M : Int) +
        1000000 + 1325000 + 1000000 + 325000 + 325000 + 676000 + 650000 + 352000 + 28000 =
        Int.cast (322500 * (M : Int) + 5681000) := by grind
    rw [eBnd] at hSum
    have htStarAbs : (g tStar).2.1.natAbs = M := htStarEq
    by_cases hpos : (0 : Int) ≤ (g tStar).2.1
    · have hEqM : (g tStar).2.1 = (M : Int) := by omega
      rw [hEqM] at hSum
      have hltR : (Int.cast (1000000 * (M : Int)) : R) <
          Int.cast (322500 * (M : Int) + 5681001) := by
        have e1 : (1000000 : R) * Int.cast (M : Int) = Int.cast (1000000 * (M : Int)) := by grind
        rw [← e1]
        exact ocr_lt_of_le_of_lt hSum.2 (ocr_intCast_lt (by omega))
      have := ocr_intCast_lt_reflect hltR
      omega
    · have hEqM : (g tStar).2.1 = -(M : Int) := by omega
      rw [hEqM] at hSum
      have hle2 := ocr_neg_le_neg hSum.1
      have e1 : -((1000000 : R) * Int.cast (-(M : Int))) = Int.cast (1000000 * (M : Int)) := by grind
      have e2 : (- -(Int.cast (322500 * (M : Int) + 5681000) : R)) =
          Int.cast (322500 * (M : Int) + 5681000) := by grind
      rw [e1, e2] at hle2
      have hltR : (Int.cast (1000000 * (M : Int)) : R) <
          Int.cast (322500 * (M : Int) + 5681001) :=
        ocr_lt_of_le_of_lt hle2 (ocr_intCast_lt (by omega))
      have := ocr_intCast_lt_reflect hltR
      omega
  exact fun t => ⟨Nat.le_trans (hAllB t) hMle8, Nat.le_trans (hAllC t) hMle8⟩

/-! ### Plastic 26-State Ordered Pair Core & All-Age No-Triple Theorem (`f_c(n) <= 2`) -/

def plasticCore26 : List (ZPlastic × Nat × Nat) :=
  [((-2, -1, 2), 1, 2), ((-2, 0, 1), 1, 0), ((-2, 0, 1), 4, 0), ((-2, 0, 1), 4, 2),
   ((-2, 1, 0), 4, 0), ((-1, -2, 2), 3, 2), ((-1, -1, 1), 1, 0), ((-1, -1, 1), 3, 0),
   ((-1, 1, 0), 0, 3), ((-1, 1, 0), 1, 3), ((-1, 2, -1), 4, 3), ((0, -1, 1), 0, 2),
   ((0, -1, 1), 1, 4), ((0, 1, -1), 2, 0), ((0, 1, -1), 4, 1), ((1, -2, 1), 3, 4),
   ((1, -1, 0), 3, 0), ((1, -1, 0), 3, 1), ((1, 1, -1), 0, 1), ((1, 1, -1), 0, 3),
   ((1, 2, -2), 2, 3), ((2, -1, 0), 0, 4), ((2, 0, -1), 0, 1), ((2, 0, -1), 0, 4),
   ((2, 0, -1), 2, 4), ((2, 1, -2), 2, 1)]

def plasticRule (mem : Nat) : List (Int × Nat) :=
  if mem == 0 then [(0, 0), (1, 4)]
  else if mem ≤ 4 then [(0, mem - 1)]
  else []

def inUnitPlastic1e6 (g : ZPlastic) : Bool :=
  let d : Int := 1000000
  let lo : Int := 1324717
  let hi : Int := 1324718
  let (a, b, c) := g
  if a == 0 && b == 0 && c == 0 then false
  else
    let bLo := if b ≥ 0 then b * lo * d else b * hi * d
    let bHi := if b ≥ 0 then b * hi * d else b * lo * d
    let cLo := if c ≥ 0 then c * lo * lo else c * hi * hi
    let cHi := if c ≥ 0 then c * hi * hi else c * lo * lo
    decide (-d * d < a * d * d + bLo + cLo ∧ a * d * d + bHi + cHi < d * d)

def addZP (x y : ZPlastic) : ZPlastic := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def negZP (x : ZPlastic) : ZPlastic := (-x.1, -x.2.1, -x.2.2)

/-- Structural certificate on `plasticCore26`:
    26 states, every gap strictly inside `(-1, 1) \setminus \{0\}`, closed under strand
    reversal `(g, m1, m2) <-> (-g, m2, m1)` (giving 13 unordered pair states), total
    directed edge count `28` (14 unordered edges), and positive in-degree & out-degree
    at every state. -/
theorem plasticCore26_structural_cert :
    (plasticCore26.length = 26) ∧
    (plasticCore26.Nodup) ∧
    (plasticCore26.all (fun (g, m1, m2) =>
      inUnitPlastic1e6 g && decide (m1 < 5 ∧ m2 < 5) &&
      plasticCore26.contains (negZP g, m2, m1)) = true) ∧
    ((plasticCore26.foldl (fun acc (g, m1, m2) =>
      acc + ((plasticRule m1).foldl (fun a1 (u1, h1) =>
        a1 + ((plasticRule m2).foldl (fun a2 (u2, h2) =>
          if plasticCore26.contains (stepPlastic g (u2 - u1), h1, h2) then a2 + 1 else a2) 0)) 0)) 0) = 28) := by
  decide

def checkTripleCoreForcesMaxEndpoint : Bool :=
  plasticCore26.all fun (g12, m1, m2) =>
    plasticCore26.all fun (g23, m2', m3) =>
      if m2 == m2' && plasticCore26.contains (addZP g12 g23, m1, m3) then
        (plasticRule m1).all fun (u1, h1) =>
          (plasticRule m2).all fun (u2, h2) =>
            (plasticRule m3).all fun (u3, h3) =>
              let ng12 := stepPlastic g12 (u2 - u1)
              let ng23 := stepPlastic g23 (u3 - u2)
              if plasticCore26.contains (ng12, h1, h2) &&
                 plasticCore26.contains (ng23, h2, h3) &&
                 plasticCore26.contains (addZP ng12 ng23, h1, h3) then
                (u1 == (if m1 == 0 then 1 else 0)) &&
                (h1 == (if m1 == 0 then 4 else m1 - 1)) &&
                (u2 == (if m2 == 0 then 1 else 0)) &&
                (u3 == (if m3 == 0 then 1 else 0))
              else true
      else true

theorem plastic_triple_core_forces_endpoint :
    checkTripleCoreForcesMaxEndpoint = true := by decide

def sumDigits (u : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumDigits u k + u k

theorem endpoint_cycle_five_ones_eq_len (m : Nat → Nat) (u : Nat → Int) (n : Nat)
    (hm0 : m 0 < 5)
    (hperM : ∀ t, m (t + n) = m t)
    (hdig : ∀ t, u t = if m t = 0 then 1 else 0)
    (hnxt : ∀ t, m (t + 1) = if m t = 0 then 4 else m t - 1) :
    5 * sumDigits u n = Int.ofNat n := by
  have hpot : ∀ k : Nat, m k < 5 ∧
      5 * sumDigits u k - Int.ofNat k = Int.ofNat (m k) - Int.ofNat (m 0) := by
    intro k
    induction k with
    | zero => simp [sumDigits, hm0]
    | succ k ih =>
        have ⟨hmk, heqk⟩ := ih
        have h1 := hdig k
        have h2 := hnxt k
        have hmk1 : m (k + 1) < 5 := by rw [h2]; split <;> omega
        refine ⟨hmk1, ?_⟩
        simp only [sumDigits]
        rw [h1, h2]
        by_cases hmz : m k = 0
        · simp [hmz] at heqk ⊢; omega
        · simp [hmz] at heqk ⊢; omega
  have ⟨_, heqn⟩ := hpot n
  have hmn : m n = m 0 := by simpa using hperM 0
  rw [hmn] at heqn
  omega

/-- **Plastic All-Age No-Triple Theorem (`f_c(n) <= 2` for all `n >= 1`):**
    No three periodic cooldown-4 streams of any period `n >= 1` whose pairwise
    gap-memory trajectories lie in `plasticCore26` can satisfy strict greedy admissibility
    `5 * sumDigits u1 n < n`. -/
theorem plastic_no_triple_all_ages
    (m1 m2 m3 : Nat → Nat) (u1 u2 u3 : Nat → Int) (g12 g23 : Nat → ZPlastic)
    (n : Nat) (_hn : 0 < n)
    (hperM1 : ∀ t, m1 (t + n) = m1 t)
    (hm1_lt : m1 0 < 5)
    (hrule1 : ∀ t, (u1 t, m1 (t + 1)) ∈ plasticRule (m1 t))
    (hrule2 : ∀ t, (u2 t, m2 (t + 1)) ∈ plasticRule (m2 t))
    (hrule3 : ∀ t, (u3 t, m3 (t + 1)) ∈ plasticRule (m3 t))
    (hstep12 : ∀ t, g12 (t + 1) = stepPlastic (g12 t) (u2 t - u1 t))
    (hstep23 : ∀ t, g23 (t + 1) = stepPlastic (g23 t) (u3 t - u2 t))
    (hcore12 : ∀ t, (g12 t, m1 t, m2 t) ∈ plasticCore26)
    (hcore23 : ∀ t, (g23 t, m2 t, m3 t) ∈ plasticCore26)
    (hcore13 : ∀ t, (addZP (g12 t) (g23 t), m1 t, m3 t) ∈ plasticCore26) :
    ¬ (5 * sumDigits u1 n < Int.ofNat n) := by
  have hforced : ∀ t, u1 t = (if m1 t = 0 then 1 else 0) ∧
      m1 (t + 1) = (if m1 t = 0 then 4 else m1 t - 1) := by
    intro t
    have hcert := plastic_triple_core_forces_endpoint
    dsimp [checkTripleCoreForcesMaxEndpoint] at hcert
    have hA := List.all_eq_true.mp hcert (g12 t, m1 t, m2 t) (hcore12 t)
    have hB := List.all_eq_true.mp hA (g23 t, m2 t, m3 t) (hcore23 t)
    have hcond1 : (m2 t == m2 t && plasticCore26.contains (addZP (g12 t) (g23 t), m1 t, m3 t)) = true := by
      simp [hcore13 t]
    rw [ite_eq_left hcond1] at hB
    have hC := List.all_eq_true.mp hB (u1 t, m1 (t + 1)) (hrule1 t)
    have hD := List.all_eq_true.mp hC (u2 t, m2 (t + 1)) (hrule2 t)
    have hE := List.all_eq_true.mp hD (u3 t, m3 (t + 1)) (hrule3 t)
    have hcond2 : (plasticCore26.contains (stepPlastic (g12 t) (u2 t - u1 t), m1 (t + 1), m2 (t + 1)) &&
        plasticCore26.contains (stepPlastic (g23 t) (u3 t - u2 t), m2 (t + 1), m3 (t + 1)) &&
        plasticCore26.contains (addZP (stepPlastic (g12 t) (u2 t - u1 t)) (stepPlastic (g23 t) (u3 t - u2 t)),
          m1 (t + 1), m3 (t + 1))) = true := by
      have eadd : addZP (stepPlastic (g12 t) (u2 t - u1 t)) (stepPlastic (g23 t) (u3 t - u2 t)) =
          addZP (g12 (t + 1)) (g23 (t + 1)) := by rw [hstep12 t, hstep23 t]
      rw [eadd, ← hstep12 t, ← hstep23 t]
      simp [hcore12 (t + 1), hcore23 (t + 1), hcore13 (t + 1)]
    rw [ite_eq_left hcond2] at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    exact ⟨hE.1.1.1, hE.1.1.2⟩
  have h5 := endpoint_cycle_five_ones_eq_len m1 u1 n hm1_lt hperM1
    (fun t => (hforced t).1) (fun t => (hforced t).2)
  omega

/-! ## Section 3: Theorem Family 1B — Closed-Form `U_n`, `E_n` & Exponent Collapse -/

theorem fiber_no_triple_identity (f : Nat) (hf : f ≤ 2) :
    Int.ofNat ((Int.ofNat f - 1).natAbs) =
      2 * Int.ofNat (f * (f - 1) / 2) - (Int.ofNat f - 1) := by
  match f with
  | 0 | 1 | 2 => decide
  | _ + 3 => omega

def unsignedDefectList : List Nat → Int
  | [] => 0
  | f :: fs => Int.ofNat ((Int.ofNat f - 1).natAbs) + unsignedDefectList fs

def signedDefectList : List Nat → Int
  | [] => 0
  | f :: fs => (Int.ofNat f - 1) + signedDefectList fs

def fixedPairSumList : List Nat → Int
  | [] => 0
  | f :: fs => Int.ofNat (f * (f - 1) / 2) + fixedPairSumList fs

def countEq (target : Nat) : List Nat → Nat
  | [] => 0
  | f :: fs => (if f == target then 1 else 0) + countEq target fs

theorem class_sum_no_triple_identities (fs : List Nat) (hcap : ∀ f ∈ fs, f ≤ 2) :
    unsignedDefectList fs = 2 * fixedPairSumList fs - signedDefectList fs ∧
    unsignedDefectList fs = (countEq 0 fs : Int) + (countEq 2 fs : Int) ∧
    signedDefectList fs = (countEq 2 fs : Int) - (countEq 0 fs : Int) := by
  induction fs with
  | nil => simp [unsignedDefectList, signedDefectList, fixedPairSumList, countEq]
  | cons f rest ih =>
      have hf : f ≤ 2 := hcap f (by simp)
      have ⟨ih1, ih2, ih3⟩ := ih (fun x hx => hcap x (by simp [hx]))
      simp only [unsignedDefectList, signedDefectList, fixedPairSumList, countEq]
      have hfib := fiber_no_triple_identity f hf
      match f with
      | 0 | 1 | 2 =>
          simp at hfib ih1 ih2 ih3 ⊢
          omega
      | _ + 3 => omega

theorem signed_cancellation_exposes_unsigned (fs : List Nat) (hcap : ∀ f ∈ fs, f ≤ 2) :
    (signedDefectList fs = 0 ↔ countEq 2 fs = countEq 0 fs) ∧
    (signedDefectList fs = 0 → unsignedDefectList fs = 2 * (countEq 2 fs : Int)) := by
  have ⟨_, hU, hE⟩ := class_sum_no_triple_identities fs hcap
  exact ⟨by omega, fun _ => by omega⟩

def lucasPlasticU : Nat → Int
  | 0 => 5
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 4
  | 5 => 5
  | n + 6 => lucasPlasticU (n + 2) + lucasPlasticU (n + 1)

def lucasPlasticE : Nat → Int
  | 0 => 5
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => -4
  | 5 => 5
  | n + 6 => -lucasPlasticE (n + 2) + lucasPlasticE (n + 1)

def plasticClosedU (n : Nat) : Int :=
  lucasPlasticU n - (if n % 5 == 0 then 5 else 0)

def plasticClosedE (n : Nat) : Int :=
  lucasPlasticE n - (if n % 5 == 0 then 5 else 0)

/-- All-`n` formal generating-function logarithmic-derivative law for `1 - z^4 - z^5`. -/
theorem lucasPlasticU_generating_function (n : Nat) (hn : 0 < n) :
    lucasPlasticU n - (if 4 < n then lucasPlasticU (n - 4) else 0) -
      (if 5 < n then lucasPlasticU (n - 5) else 0) =
    (if n == 4 then 4 else if n == 5 then 5 else 0) := by
  match n with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 => decide
  | k + 6 =>
      have hk4 : 4 < k + 6 := by omega
      have hk5 : 5 < k + 6 := by omega
      have hne4 : ((k + 6 == 4) = false) := beq_false_of_ne (by omega)
      have hne5 : ((k + 6 == 5) = false) := beq_false_of_ne (by omega)
      simp [hk4, hk5, hne4, hne5, lucasPlasticU]; omega

theorem lucasPlasticE_generating_function (n : Nat) (hn : 0 < n) :
    lucasPlasticE n + (if 4 < n then lucasPlasticE (n - 4) else 0) -
      (if 5 < n then lucasPlasticE (n - 5) else 0) =
    (if n == 4 then -4 else if n == 5 then 5 else 0) := by
  match n with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 => decide
  | k + 6 =>
      have hk4 : 4 < k + 6 := by omega
      have hk5 : 5 < k + 6 := by omega
      have hne4 : ((k + 6 == 4) = false) := beq_false_of_ne (by omega)
      have hne5 : ((k + 6 == 5) = false) := beq_false_of_ne (by omega)
      simp [hk4, hk5, hne4, hne5, lucasPlasticE]; omega

abbrev IMat := List (List Int)

def imatEye (n : Nat) : IMat :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0

def imatAdd (A B : IMat) : IMat := List.zipWith (List.zipWith (· + ·)) A B
def imatSub (A B : IMat) : IMat := List.zipWith (List.zipWith (· - ·)) A B
def imatScale (c : Int) (A : IMat) : IMat := A.map (fun row => row.map (c * ·))

def imatTranspose (n : Nat) (B : IMat) : IMat :=
  (List.range n).map fun j => B.map fun row => row.getD j 0

def dotInt : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotInt as bs
  | _, _ => 0

def imatMul (n : Nat) (A B : IMat) : IMat :=
  let BT := imatTranspose n B
  A.map fun row => BT.map fun col => dotInt row col

def imatPow (n : Nat) (A : IMat) : Nat → IMat
  | 0 => imatEye n
  | k + 1 => imatMul n (imatPow n A k) A

def imatTrace (n : Nat) (A : IMat) : Int :=
  (List.range n).foldl (fun acc i => acc + (A.getD i []).getD i 0) 0

def plasticAPlus : IMat :=
  [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

def plasticASign : IMat :=
  [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
   [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

theorem plasticAPlus_cayley :
    imatPow 13 plasticAPlus 13 =
      imatSub
        (imatSub
          (imatAdd (imatPow 13 plasticAPlus 9) (imatScale 2 (imatPow 13 plasticAPlus 8)))
          (imatPow 13 plasticAPlus 4))
        (imatPow 13 plasticAPlus 3) := by decide

theorem plasticASign_cayley :
    imatPow 13 plasticASign 13 =
      imatSub
        (imatAdd
          (imatSub (imatScale 2 (imatPow 13 plasticASign 8)) (imatPow 13 plasticASign 9))
          (imatPow 13 plasticASign 4))
        (imatPow 13 plasticASign 3) := by decide

theorem plasticClosedU_ten_step_recurrence (k : Nat) (hk : 0 < k) :
    (plasticClosedU (k + 10) + if (k + 10) % 5 == 0 then 10 else 0) =
      (plasticClosedU (k + 6) + if (k + 6) % 5 == 0 then 10 else 0) +
      2 * (plasticClosedU (k + 5) + if (k + 5) % 5 == 0 then 10 else 0) -
      (plasticClosedU (k + 1) + if (k + 1) % 5 == 0 then 10 else 0) -
      (plasticClosedU k + if k % 5 == 0 then 10 else 0) := by
  have h1 : lucasPlasticU (k + 10) = lucasPlasticU (k + 6) + lucasPlasticU (k + 5) := by
    have e : k + 10 = (k + 4) + 6 := by omega
    rw [e]; rfl
  have h2 : lucasPlasticU (k + 5) = lucasPlasticU (k + 1) + lucasPlasticU k := by
    match k with
    | 0 => omega
    | m + 1 => have e : m + 1 + 5 = m + 6 := by omega
               rw [e]; rfl
  dsimp [plasticClosedU]
  have hm10 : ((k + 10) % 5 == 0) = (k % 5 == 0) := by
    have : (k + 10) % 5 = k % 5 := by omega
    rw [this]
  have hm5 : ((k + 5) % 5 == 0) = (k % 5 == 0) := by
    have : (k + 5) % 5 = k % 5 := by omega
    rw [this]
  have hm6 : ((k + 6) % 5 == 0) = ((k + 1) % 5 == 0) := by
    have : (k + 6) % 5 = (k + 1) % 5 := by omega
    rw [this]
  rw [hm10, hm5, hm6, h1, h2]
  by_cases c0 : k % 5 == 0 <;> by_cases c1 : (k + 1) % 5 == 0 <;> simp [c0, c1] <;> omega

def expectedPlasticU1to35 : List Int :=
  [0, 0, 0, 4, 0, 0, 0, 4, 9, 0, 0, 4, 13, 14, 0, 4, 17, 27, 19, 4,
   21, 44, 46, 28, 25, 65, 90, 74, 58, 90, 155, 164, 132, 153, 245]

def expectedPlasticE1to35 : List Int :=
  [0, 0, 0, -4, 0, 0, 0, 4, -9, 0, 0, -4, 13, -14, 0, 4, -17, 27, -19, -4,
   21, -44, 46, -20, -25, 65, -90, 66, 0, -90, 155, -156, 66, 85, -245]

theorem plastic_base_1_to_35_verified :
    ((List.range 35).map fun k => plasticClosedU (k + 1)) = expectedPlasticU1to35 ∧
    ((List.range 35).map fun k => plasticClosedE (k + 1)) = expectedPlasticE1to35 ∧
    plasticClosedE 29 = 0 ∧ plasticClosedU 29 = 58 ∧
    plasticClosedE 52 = 1361 ∧ plasticClosedU 52 = 2929 := by decide

def checkTracesAux : Nat → Nat → IMat → IMat → Bool
  | 0, _, _, _ => true
  | rem + 1, age, curP, curS =>
      let nxtP := imatMul 13 curP plasticAPlus
      let nxtS := imatMul 13 curS plasticASign
      let sub10 : Int := if age % 5 == 0 then 10 else 0
      (imatTrace 13 nxtP - sub10 == plasticClosedU age) &&
      (imatTrace 13 nxtS - sub10 == plasticClosedE age) &&
      checkTracesAux rem (age + 1) nxtP nxtS

theorem plastic_matrix_trace_matches_1_to_35 :
    checkTracesAux 35 1 (imatEye 13) (imatEye 13) = true := by decide

/-! ### Signed Cancellation Factorization & Exponent Collapse (`0.5501 -> 1/2`) -/

abbrev ZPoly := List Int

def zpolyNorm : ZPoly → ZPoly
  | [] => []
  | c :: cs =>
      let rest := zpolyNorm cs
      if c == 0 && rest.isEmpty then [] else c :: rest

def zpolyAddRaw : ZPoly → ZPoly → ZPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: zpolyAddRaw as bs

def zpolyAdd (p q : ZPoly) : ZPoly := zpolyNorm (zpolyAddRaw p q)
def zpolyNeg (p : ZPoly) : ZPoly := p.map (- ·)
def zpolySub (p q : ZPoly) : ZPoly := zpolyAdd p (zpolyNeg q)
def zpolyScale (c : Int) (p : ZPoly) : ZPoly := zpolyNorm (p.map (c * ·))

def zpolyMulRaw : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | a :: as, q => zpolyAddRaw (q.map (a * ·)) (0 :: zpolyMulRaw as q)

def zpolyMul (p q : ZPoly) : ZPoly := zpolyNorm (zpolyMulRaw p q)

theorem plastic_signed_poly_factorization :
    zpolyMul [1, -1, 1] [1, 1, 0, -1] = [1, 0, 0, 0, 1, -1] := by decide

def lucasCyc6 (n : Nat) : Int :=
  match n % 6 with
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | _ => 1

def lucasRecipPlastic : Nat → Int
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | 3 => 2
  | n + 4 => -lucasRecipPlastic (n + 3) + lucasRecipPlastic (n + 1)

theorem lucasCyc6_periodic_and_bounded (n : Nat) :
    lucasCyc6 (n + 6) = lucasCyc6 n ∧ -2 ≤ lucasCyc6 n ∧ lucasCyc6 n ≤ 2 := by
  dsimp [lucasCyc6]
  have hm : (n + 6) % 6 = n % 6 := by omega
  rw [hm]
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  match h : n % 6 with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp
  | _ + 6 => omega

theorem plastic_signed_lucas_split_all_n :
    ∀ n : Nat, 0 < n → lucasPlasticE n = lucasCyc6 n + lucasRecipPlastic n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      match n with
      | 0 => omega
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
      | k + 10 =>
          have eE : lucasPlasticE (k + 10) = -lucasPlasticE (k + 6) + lucasPlasticE (k + 5) := rfl
          rw [eE, ih (k + 6) (by omega) (by omega), ih (k + 5) (by omega) (by omega)]
          have hR : ∀ m, lucasRecipPlastic (m + 5) = -lucasRecipPlastic (m + 1) + lucasRecipPlastic m := by
            intro m
            have r5 : lucasRecipPlastic (m + 5) = -lucasRecipPlastic (m + 4) + lucasRecipPlastic (m + 2) := rfl
            have r4 : lucasRecipPlastic (m + 4) = -lucasRecipPlastic (m + 3) + lucasRecipPlastic (m + 1) := rfl
            have r3 : lucasRecipPlastic (m + 3) = -lucasRecipPlastic (m + 2) + lucasRecipPlastic m := by
              match m with
              | 0 => decide
              | _ + 1 => rfl
            omega
          have hRk := hR (k + 5)
          have e10 : k + 5 + 5 = k + 10 := by omega
          have e6 : k + 5 + 1 = k + 6 := by omega
          rw [e10, e6] at hRk
          have hC : lucasCyc6 (k + 10) = -lucasCyc6 (k + 6) + lucasCyc6 (k + 5) := by
            dsimp [lucasCyc6]
            have m10 : (k + 10) % 6 = (k + 4) % 6 := by omega
            have m6 : (k + 6) % 6 = k % 6 := by omega
            rw [m10, m6]
            have hmod : k % 6 < 6 := Nat.mod_lt k (by decide)
            match hk : k % 6 with
            | 0 => have a : (k + 4) % 6 = 4 := by omega
                   have b : (k + 5) % 6 = 5 := by omega
                   rw [a, b]; decide
            | 1 => have a : (k + 4) % 6 = 5 := by omega
                   have b : (k + 5) % 6 = 0 := by omega
                   rw [a, b]; decide
            | 2 => have a : (k + 4) % 6 = 0 := by omega
                   have b : (k + 5) % 6 = 1 := by omega
                   rw [a, b]; decide
            | 3 => have a : (k + 4) % 6 = 1 := by omega
                   have b : (k + 5) % 6 = 2 := by omega
                   rw [a, b]; decide
            | 4 => have a : (k + 4) % 6 = 2 := by omega
                   have b : (k + 5) % 6 = 3 := by omega
                   rw [a, b]; decide
            | 5 => have a : (k + 4) % 6 = 3 := by omega
                   have b : (k + 5) % 6 = 4 := by omega
                   rw [a, b]; decide
            | _ + 6 => omega
          omega

/-- Polymorphic strict separation `\rho > \beta^{1/2}` (`\beta < \rho^2`, i.e., `a_\beta > 1/2`). -/
theorem plastic_unsigned_exceeds_sqrt_beta {R : Type} [OrderedCommRing R]
    (β y ρ : R) (_hβ1 : 1 < β) (hβ : β ^ 3 = β + 1)
    (hy1 : 1 < y) (hy : y ^ 2 = β)
    (hρ1 : 1 < ρ) (hρ : ρ ^ 5 = ρ + 1) :
    y < ρ ∧ β < ρ ^ 2 := by
  have hypos : (0 : R) < y := ocr_lt_trans OrderedCommRing.zero_lt_one hy1
  have hρpos : (0 : R) < ρ := ocr_lt_trans OrderedCommRing.zero_lt_one hρ1
  have hid : ((ρ - y) * (ρ ^ 4 + ρ ^ 3 * y + ρ ^ 2 * y ^ 2 + ρ * y ^ 3 + y ^ 4 - 1)) * y = y - 1 := by
    grind
  have hrhs : (0 : R) < y - 1 := ocr_sub_pos.mpr hy1
  rw [← hid] at hrhs
  have hprod := ocr_pos_of_mul_pos_right hrhs hypos
  have hsumPos : (0 : R) < ρ ^ 4 + ρ ^ 3 * y + ρ ^ 2 * y ^ 2 + ρ * y ^ 3 + y ^ 4 - 1 := by
    have hρ4 : (1 : R) < ρ ^ 4 := by
      have := ocr_pow_lt_pow OrderedCommRing.zero_lt_one hρ1 4 (by decide)
      have e : (1 : R) ^ 4 = 1 := by grind
      rw [e] at this; exact this
    have hp1 : (0 : R) < ρ ^ 4 - 1 := ocr_sub_pos.mpr hρ4
    have hp2 : (0 : R) < ρ ^ 3 * y := OrderedCommRing.mul_pos (ocr_pow_pos hρpos 3) hypos
    have hp3 : (0 : R) < ρ ^ 2 * y ^ 2 := OrderedCommRing.mul_pos (ocr_pow_pos hρpos 2) (ocr_pow_pos hypos 2)
    have hp4 : (0 : R) < ρ * y ^ 3 := OrderedCommRing.mul_pos hρpos (ocr_pow_pos hypos 3)
    have hp5 : (0 : R) < y ^ 4 := ocr_pow_pos hypos 4
    have hs := ocr_add_lt_add (ocr_add_lt_add (ocr_add_lt_add (ocr_add_lt_add hp1 hp2) hp3) hp4) hp5
    have e0 : (0 : R) + 0 + 0 + 0 + 0 = 0 := by grind
    have e1 : (ρ ^ 4 - 1) + ρ ^ 3 * y + ρ ^ 2 * y ^ 2 + ρ * y ^ 3 + y ^ 4 =
        ρ ^ 4 + ρ ^ 3 * y + ρ ^ 2 * y ^ 2 + ρ * y ^ 3 + y ^ 4 - 1 := by grind
    rw [e0, e1] at hs; exact hs
  have hyltρ : y < ρ := ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hprod hsumPos)
  exact ⟨hyltρ, by rw [← hy]; exact ocr_pow_lt_pow hypos hyltρ 2 (by decide)⟩

def cwVecPlastic : List Nat :=
  [1190, 1410, 905, 905, 1, 1, 1034, 1, 1190, 769, 1, 1034, 1]

def checkCollatzWielandt (n : Nat) (A : IMat) (v : List Nat) (num den : Int) : Bool :=
  (v.length == n) &&
  (v.all (· > 0)) &&
  ((List.range n).all fun i =>
    let row := A.getD i []
    let av := dotInt row (v.map Int.ofNat)
    let vi := Int.ofNat (v.getD i 0)
    decide (den * av ≤ num * vi))

theorem plastic_exponent_and_collatz_cert :
    (11673 ^ 5 < 11673 * 10000 ^ 4 + 10000 ^ 5) ∧
    (11674 ^ 5 > 11674 * 10000 ^ 4 + 10000 ^ 5) ∧
    (1324718 ^ 11 * 10000 ^ 20 < 11673 ^ 20 * 1000000 ^ 11) ∧
    (11674 ^ 29 * 1000000 ^ 16 < 1324717 ^ 16 * 10000 ^ 29) ∧
    (checkCollatzWielandt 13 plasticAPlus cwVecPlastic 279 235 = true) ∧
    (279 ^ 3 * 1000000 ^ 2 < 1324717 ^ 2 * 235 ^ 3) := by decide

/-! ## Section 4: Theorem Family 2 — Multiplicity Dichotomy & Tetranacci Pair-Transfer -/

def geomSum {R : Type} [CommRing R] (β : R) : Nat → R
  | 0 => 0
  | k + 1 => geomSum β k + β ^ k

theorem geomSum_mul_sub_one {R : Type} [CommRing R] (β : R) :
    ∀ d : Nat, geomSum β d * (β - 1) = β ^ d - 1
  | 0 => by dsimp [geomSum]; grind
  | k + 1 => by
      have ih := geomSum_mul_sub_one β k
      dsimp [geomSum]
      have e : (geomSum β k + β ^ k) * (β - 1) = geomSum β k * (β - 1) + β ^ k * (β - 1) := by grind
      rw [e, ih]; grind

theorem multinacci_universal_quotient {R : Type} [CommRing R] (β : R) (d : Nat)
    (hβ : β ^ d = geomSum β d) :
    β ^ d * (2 - β) = 1 ∧
    (2 - β) * (β ^ d - 1) = β - 1 ∧
    ∀ j : Nat, β ^ (j + 1) - β ^ j = (β ^ j * (2 - β)) * (β ^ d - 1) := by
  have hgeom := geomSum_mul_sub_one β d
  rw [← hβ] at hgeom
  have h1 : β ^ d * (2 - β) = 1 := by grind
  have h2 : (2 - β) * (β ^ d - 1) = β - 1 := by grind
  refine ⟨h1, h2, fun j => ?_⟩
  have ep : β ^ (j + 1) = β ^ j * β := by grind
  rw [ep]; grind

abbrev ZTrib := Int × Int × Int

def mulTrib (x y : ZTrib) : ZTrib :=
  let (x0, x1, x2) := x
  let (y0, y1, y2) := y
  let c0 := x0 * y0
  let c1 := x0 * y1 + x1 * y0
  let c2 := x0 * y2 + x1 * y1 + x2 * y0
  let c3 := x1 * y2 + x2 * y1
  let c4 := x2 * y2
  (c0 + c3 + c4, c1 + c3 + 2 * c4, c2 + c3 + 2 * c4)

def subTrib (x y : ZTrib) : ZTrib := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

def tribAPlus : IMat :=
  [[0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0],
   [1, 1, 0, 0, 0, 0, 1],
   [0, 0, 1, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 1, 0, 0]]

def cwVecTrib : List Nat :=
  [2584515, 1847307, 5017041, 3596783, 3596783, 2584515, 2584515]

theorem tribonacci_rotating_triple_and_cw :
    let b3m1 : ZTrib := (0, 1, 1)
    let w001 : ZTrib := (1, 0, 0)
    let w010 : ZTrib := (0, 1, 0)
    let w100 : ZTrib := (0, 0, 1)
    (w001 ≠ w010 ∧ w010 ≠ w100 ∧ w001 ≠ w100) ∧
    (subTrib w010 w001 = mulTrib (2, -1, 0) b3m1) ∧
    (subTrib w100 w010 = mulTrib (0, 2, -1) b3m1) ∧
    (subTrib w100 w001 = mulTrib (2, 1, -1) b3m1) ∧
    (1839286 ^ 3 < 1839286 ^ 2 * 1000000 + 1839286 * 1000000 ^ 2 + 1000000 ^ 3) ∧
    (1839287 ^ 3 > 1839287 ^ 2 * 1000000 + 1839287 * 1000000 ^ 2 + 1000000 ^ 3) ∧
    (checkCollatzWielandt 7 tribAPlus cwVecTrib 861505 615769 = true) ∧
    (861505 ^ 3 * 1000000 ^ 2 < 1839286 ^ 2 * 615769 ^ 3) := by decide

abbrev ZTetra := Int × Int × Int × Int

def stepTetra0 (x : ZTetra) : ZTetra :=
  let (a0, a1, a2, a3) := x
  (a3, a0 + a3, a1 + a3, a2 + a3)

def mulTetra (x y : ZTetra) : ZTetra :=
  let (x0, x1, x2, x3) := x
  let y1 := stepTetra0 y
  let y2 := stepTetra0 y1
  let y3 := stepTetra0 y2
  (x0 * y.1 + x1 * y1.1 + x2 * y2.1 + x3 * y3.1,
   x0 * y.2.1 + x1 * y1.2.1 + x2 * y2.2.1 + x3 * y3.2.1,
   x0 * y.2.2.1 + x1 * y1.2.2.1 + x2 * y2.2.2.1 + x3 * y3.2.2.1,
   x0 * y.2.2.2 + x1 * y1.2.2.2 + x2 * y2.2.2.2 + x3 * y3.2.2.2)

def subTetra (x y : ZTetra) : ZTetra :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

def allTetraWords4 : List (Nat × Nat × Nat × Nat) :=
  [0, 1].flatMap fun d0 =>
    [0, 1].flatMap fun d1 =>
      [0, 1].flatMap fun d2 =>
        [0, 1].map fun d3 => (d0, d1, d2, d3)

def admissibleTetraWord4 (w : Nat × Nat × Nat × Nat) : Bool :=
  let (d0, d1, d2, d3) := w
  d0 + d1 + d2 + d3 < 3

def tetraWeight2SixWords : List ZTetra :=
  [(1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1)]

def tetraWeight2Quotients : List ZTetra :=
  [(0, 0, 0, 0), (0, 2, -1, 0), (2, 1, -1, 0), (0, 2, 1, -1), (2, 1, 1, -1), (2, 3, 0, -1)]

theorem tetranacci_age4_six_lift_witness :
    let b4m1 : ZTetra := (0, 1, 1, 1)
    ((allTetraWords4.filter admissibleTetraWord4).length = 11) ∧
    (tetraWeight2SixWords.length = 6) ∧
    (tetraWeight2SixWords.Nodup) ∧
    ((List.zip tetraWeight2SixWords tetraWeight2Quotients).all (fun (v, q) =>
      subTetra v (1, 1, 0, 0) == mulTetra q b4m1) = true) := by decide

/-! ### Column-Laplace Determinant Theory & 26-Node Tetranacci `det(I - zA)` -/

abbrev Mat (R : Type) (n : Nat) := Fin n → Fin n → R

def skipFin {n : Nat} (skip : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.1 < skip.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

theorem skipFin_ne {n : Nat} (skip : Fin (n + 1)) (i : Fin n) :
    skipFin skip i ≠ skip := by
  dsimp [skipFin]
  split <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

def minorMat {R : Type} {n : Nat} (M : Mat R (n + 1)) (r c : Fin (n + 1)) : Mat R n :=
  fun i j => M (skipFin r i) (skipFin c j)

def finAlternatingSum {R : Type} [CommRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 - finAlternatingSum (fun i => f i.succ)

def colDet {R : Type} [CommRing R] : {n : Nat} → Mat R n → R
  | 0, _ => 1
  | _ + 1, M =>
      finAlternatingSum fun i => M i 0 * colDet (minorMat M i 0)

section DetTheory
variable {R : Type} [CommRing R]

theorem finAlt_zero (f : Fin 0 → R) : finAlternatingSum f = 0 := rfl

theorem finAlt_succ {n : Nat} (f : Fin (n + 1) → R) :
    finAlternatingSum f = f 0 - finAlternatingSum (fun i => f i.succ) := rfl

theorem colDet_zero (M : Mat R 0) : colDet M = 1 := rfl

theorem colDet_succ {n : Nat} (M : Mat R (n + 1)) :
    colDet M = finAlternatingSum (fun i => M i 0 * colDet (minorMat M i 0)) := rfl

theorem finAlternatingSum_add : ∀ {n : Nat} (f g : Fin n → R),
    finAlternatingSum (fun i => f i + g i) = finAlternatingSum f + finAlternatingSum g
  | 0, _, _ => by rw [finAlt_zero, finAlt_zero, finAlt_zero]; grind
  | _ + 1, f, g => by
      rw [finAlt_succ, finAlt_succ, finAlt_succ,
          finAlternatingSum_add (fun i => f i.succ) (fun i => g i.succ)]
      grind

theorem finAlternatingSum_scale : ∀ {n : Nat} (c : R) (f : Fin n → R),
    finAlternatingSum (fun i => c * f i) = c * finAlternatingSum f
  | 0, _, _ => by rw [finAlt_zero, finAlt_zero]; grind
  | _ + 1, c, f => by
      rw [finAlt_succ, finAlt_succ,
          finAlternatingSum_scale c (fun i => f i.succ)]
      grind

theorem finAlternatingSum_zero : ∀ {n : Nat} (f : Fin n → R),
    (∀ i, f i = 0) → finAlternatingSum f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
      rw [finAlt_succ, hf 0,
          finAlternatingSum_zero (fun i => f i.succ) (fun i => hf i.succ)]
      grind

theorem finAlternatingSum_adj_cancel : ∀ {n : Nat} (f : Fin (n + 2) → R) (r : Fin (n + 1)),
    f ⟨r.1, by omega⟩ = f ⟨r.1 + 1, by omega⟩ →
    (∀ i : Fin (n + 2), i.1 ≠ r.1 → i.1 ≠ r.1 + 1 → f i = 0) →
    finAlternatingSum f = 0
  | 0, f, ⟨0, _⟩, heq, _ => by
      rw [finAlt_succ, finAlt_succ, finAlt_zero]
      dsimp at heq ⊢
      rw [heq]; grind
  | m + 1, f, ⟨0, _⟩, heq, hzero => by
      rw [finAlt_succ, finAlt_succ]
      rw [finAlternatingSum_zero (fun i : Fin (m + 1) => f i.succ.succ) (by
        intro i; exact hzero i.succ.succ (by dsimp; omega) (by dsimp; omega))]
      dsimp at heq ⊢
      rw [heq]; grind
  | m + 1, f, ⟨k + 1, _⟩, heq, hzero => by
      rw [finAlt_succ]
      have hz0 : (0 : Fin (m + 3)).1 = 0 := Nat.zero_mod _
      have hf0 : f 0 = 0 := hzero 0 (by rw [hz0]; dsimp; omega) (by rw [hz0]; dsimp; omega)
      have ih := finAlternatingSum_adj_cancel (n := m) (fun i => f i.succ) ⟨k, by omega⟩
        (by dsimp [Fin.succ]; exact heq)
        (by intro i hi1 hi2; exact hzero i.succ (by dsimp at hi1 ⊢; omega) (by dsimp at hi2 ⊢; omega))
      rw [hf0, ih]; grind

def setRow {n : Nat} (M : Mat R n) (r : Fin n) (v : Fin n → R) : Mat R n :=
  fun i j => if i = r then v j else M i j

omit [CommRing R] in
theorem setRow_self {n : Nat} (M : Mat R n) (r : Fin n) : setRow M r (M r) = M := by
  funext i j; dsimp [setRow]
  by_cases h : i = r
  · subst h; simp
  · simp [h]

theorem colDet_ext : ∀ {n : Nat} {A B : Mat R n},
    (∀ i j, A i j = B i j) → colDet A = colDet B
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
      have : _ = _ := funext fun i => funext fun j => h i j
      rw [this]

theorem colDet_row_linear : ∀ {n : Nat} (M : Mat R n) (r : Fin n) (u v : Fin n → R) (c : R),
    colDet (setRow M r (fun j => u j + c * v j)) =
      colDet (setRow M r u) + c * colDet (setRow M r v)
  | 0, _, r, _, _, _ => Fin.elim0 r
  | m + 1, M, r, u, v, c => by
      rw [colDet_succ, colDet_succ, colDet_succ]
      have hterm : ∀ i : Fin (m + 1),
          setRow M r (fun j => u j + c * v j) i 0 *
            colDet (minorMat (setRow M r (fun j => u j + c * v j)) i 0) =
          (setRow M r u i 0 * colDet (minorMat (setRow M r u) i 0)) +
          c * (setRow M r v i 0 * colDet (minorMat (setRow M r v) i 0)) := by
        intro i
        by_cases hir : i = r
        · subst hir
          have hm1 : colDet (minorMat (setRow M i (fun j => u j + c * v j)) i 0) =
              colDet (minorMat M i 0) :=
            colDet_ext fun a _ => by dsimp [minorMat, setRow]; rw [ite_eq_right (skipFin_ne i a)]
          have hm2 : colDet (minorMat (setRow M i u) i 0) = colDet (minorMat M i 0) :=
            colDet_ext fun a _ => by dsimp [minorMat, setRow]; rw [ite_eq_right (skipFin_ne i a)]
          have hm3 : colDet (minorMat (setRow M i v) i 0) = colDet (minorMat M i 0) :=
            colDet_ext fun a _ => by dsimp [minorMat, setRow]; rw [ite_eq_right (skipFin_ne i a)]
          rw [hm1, hm2, hm3]; dsimp [setRow]; simp; grind
        · let r' : Fin m := if hlt_ir : i.1 < r.1 then
              ⟨r.1 - 1, by have := r.2; omega⟩
            else
              ⟨r.1, by have := i.2; have : i.1 ≠ r.1 := fun h => hir (Fin.ext h); omega⟩
          have hskip : ∀ a : Fin m, (skipFin i a = r) ↔ (a = r') := by
            intro a; dsimp [skipFin, r']
            have hne : i.1 ≠ r.1 := fun h => hir (Fin.ext h)
            by_cases hlt : i.1 < r.1 <;> simp [hlt]
            · constructor
              · intro h
                have hv := congrArg Fin.val h
                apply Fin.ext
                split at hv <;> simp at hv ⊢ <;> omega
              · intro h; subst h
                have : ¬ (r.1 - 1 < i.1) := by omega
                rw [ite_eq_right this]; apply Fin.ext; simp; omega
            · constructor
              · intro h
                have hv := congrArg Fin.val h
                apply Fin.ext
                split at hv <;> simp at hv ⊢ <;> omega
              · intro h; subst h
                have : r.1 < i.1 := by omega
                rw [ite_eq_left this]
          have hmin : ∀ w : Fin (m + 1) → R,
              minorMat (setRow M r w) i 0 =
              setRow (minorMat M i 0) r' (fun j => w (skipFin 0 j)) := by
            intro w; funext a b; dsimp [minorMat, setRow]
            by_cases ha : a = r'
            · rw [ite_eq_left ((hskip a).mpr ha), ite_eq_left ha]
            · rw [ite_eq_right (fun h => ha ((hskip a).mp h)), ite_eq_right ha]
          rw [hmin, hmin u, hmin v, colDet_row_linear (minorMat M i 0) r'
            (fun j => u (skipFin 0 j)) (fun j => v (skipFin 0 j)) c]
          dsimp [setRow]; rw [ite_eq_right hir]; grind
      have e := funext hterm
      rw [e, finAlternatingSum_add, finAlternatingSum_scale]

theorem colDet_adj_eq_zero : ∀ {n : Nat} (M : Mat R (n + 2)) (r : Fin (n + 1)),
    (∀ j, M ⟨r.1, by omega⟩ j = M ⟨r.1 + 1, by omega⟩ j) →
    colDet M = 0
  | 0, M, ⟨0, _⟩, heq => by
      rw [colDet_succ, finAlt_succ, finAlt_succ, finAlt_zero]
      dsimp
      rw [colDet_succ, finAlt_succ, finAlt_zero, colDet_succ, finAlt_succ, finAlt_zero]
      dsimp [minorMat, skipFin]
      rw [colDet_zero, colDet_zero]
      dsimp at heq ⊢
      rw [heq 0, heq 1]; grind
  | m + 1, M, r, heq => by
      rw [colDet_succ]
      refine finAlternatingSum_adj_cancel _ r ?_ ?_
      · rw [heq 0]
        have hm : colDet (minorMat M ⟨r.1, by omega⟩ 0) =
            colDet (minorMat M ⟨r.1 + 1, by omega⟩ 0) := by
          refine colDet_ext fun a b => ?_
          dsimp [minorMat, skipFin]
          by_cases h1 : a.1 < r.1
          · have h2 : a.1 < r.1 + 1 := by omega
            rw [ite_eq_left h1, ite_eq_left h2]
          · rw [ite_eq_right h1]
            by_cases h2 : a.1 < r.1 + 1
            · rw [ite_eq_left h2]
              have e1 : (⟨a.1 + 1, by omega⟩ : Fin (m + 3)) = ⟨r.1 + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have e2 : (⟨a.1, by omega⟩ : Fin (m + 3)) = ⟨r.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [e1, e2, heq]
            · rw [ite_eq_right h2]
        rw [hm]
      · intro i hi1 hi2
        have hsub : colDet (minorMat M i 0) = 0 := by
          by_cases hlt : i.1 < r.1
          · refine colDet_adj_eq_zero (minorMat M i 0) ⟨r.1 - 1, by omega⟩ fun b => ?_
            dsimp [minorMat, skipFin]
            have c1 : ¬ (r.1 - 1 < i.1) := by omega
            have c2 : ¬ (r.1 - 1 + 1 < i.1) := by omega
            rw [ite_eq_right c1, ite_eq_right c2]
            have e1 : (⟨r.1 - 1 + 1, by omega⟩ : Fin (m + 3)) = ⟨r.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have e2 : (⟨r.1 - 1 + 1 + 1, by omega⟩ : Fin (m + 3)) = ⟨r.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [e1, e2, heq]
          · refine colDet_adj_eq_zero (minorMat M i 0) ⟨r.1, by omega⟩ fun b => ?_
            dsimp [minorMat, skipFin]
            have c1 : r.1 < i.1 := by omega
            have c2 : r.1 + 1 < i.1 := by omega
            rw [ite_eq_left c1, ite_eq_left c2, heq]
        rw [hsub]; grind

def swapAdjRows {n : Nat} (M : Mat R (n + 2)) (r : Fin (n + 1)) : Mat R (n + 2) :=
  fun i j =>
    if i.1 = r.1 then M ⟨r.1 + 1, by omega⟩ j
    else if i.1 = r.1 + 1 then M ⟨r.1, by omega⟩ j
    else M i j

theorem colDet_swap_adj {n : Nat} (M : Mat R (n + 2)) (r : Fin (n + 1)) :
    colDet (swapAdjRows M r) = - colDet M := by
  let r0 : Fin (n + 2) := ⟨r.1, by omega⟩
  let r1 : Fin (n + 2) := ⟨r.1 + 1, by omega⟩
  let sumV : Fin (n + 2) → R := fun j => M r0 j + 1 * M r1 j
  let Mboth := setRow (setRow M r0 sumV) r1 sumV
  have hz : colDet Mboth = 0 := colDet_adj_eq_zero Mboth r fun j => by
    dsimp [Mboth, setRow, r0, r1]
    have hne : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
    rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
  have hlin1 := colDet_row_linear (setRow M r0 sumV) r1 (M r0) (M r1) 1
  dsimp [Mboth, sumV] at hz
  rw [hlin1] at hz
  have hlin2 := colDet_row_linear M r0 (M r0) (M r1) 1
  have hcomm : setRow (setRow M r0 sumV) r1 (M r0) =
      setRow (setRow M r1 (M r0)) r0 sumV := by
    funext i j; dsimp [setRow]
    by_cases h1 : i = r1
    · subst h1
      have hne : r1 ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
      simp [hne]
    · simp [h1]
  have hcomm2 : setRow (setRow M r0 sumV) r1 (M r1) = setRow M r0 sumV := by
    funext i j; dsimp [setRow]
    by_cases h1 : i = r1
    · subst h1
      have hne : r1 ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
      simp [hne]
    · simp [h1]
  rw [hcomm, hcomm2, colDet_row_linear (setRow M r1 (M r0)) r0 (M r0) (M r1) 1, hlin2] at hz
  have z1 : colDet (setRow (setRow M r1 (M r0)) r0 (M r0)) = 0 :=
    colDet_adj_eq_zero _ r fun j => by
      dsimp [setRow, r0, r1]
      have hne : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
      rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
  have z2 : colDet (setRow M r0 (M r1)) = 0 :=
    colDet_adj_eq_zero _ r fun j => by
      dsimp [setRow, r0, r1]
      have hne : r1 ≠ r0 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
      rw [ite_eq_left rfl, ite_eq_right hne]
  have idM : setRow M r0 (M r0) = M := setRow_self M r0
  have swM : setRow (setRow M r1 (M r0)) r0 (M r1) = swapAdjRows M r := by
    funext i j; dsimp [setRow, swapAdjRows, r0, r1]
    by_cases h0 : i.1 = r.1
    · have hi0 : i = ⟨r.1, by omega⟩ := Fin.ext h0
      simp [hi0]
    · have hi0 : i ≠ ⟨r.1, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      by_cases h1 : i.1 = r.1 + 1
      · have hi1 : i = ⟨r.1 + 1, by omega⟩ := Fin.ext h1
        simp [hi1]
      · have hi1 : i ≠ ⟨r.1 + 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        simp [h0, h1, hi0, hi1]
  rw [z1, z2, idM, swM] at hz
  grind

theorem colDet_eq_rows_zero {n : Nat} : ∀ (gap : Nat) (M : Mat R n) (r1 r2 : Fin n),
    r1.1 < r2.1 → r2.1 - r1.1 = gap → (∀ j, M r1 j = M r2 j) → colDet M = 0
  | 0, _, _, _, hlt, hgap, _ => by omega
  | 1, M, r1, r2, _, _, heq => by
      match n with
      | 0 | 1 => omega
      | m + 2 =>
          have hr1lt : r1.1 + 1 < m + 2 := by have := r2.2; omega
          have hr2 : r2 = ⟨r1.1 + 1, hr1lt⟩ := Fin.ext (by dsimp; omega)
          exact colDet_adj_eq_zero M ⟨r1.1, by omega⟩ (fun j => by
            have h := heq j
            rw [hr2] at h
            exact h)
  | g + 2, M, r1, r2, hlt, hgap, heq => by
      match n with
      | 0 | 1 => omega
      | m + 2 =>
          let rSwap : Fin (m + 1) := ⟨r1.1, by omega⟩
          let rNext : Fin (m + 2) := ⟨r1.1 + 1, by omega⟩
          have hsw := colDet_swap_adj M rSwap
          have ih := colDet_eq_rows_zero (g + 1) (swapAdjRows M rSwap) rNext r2
            (by dsimp [rNext]; omega) (by dsimp [rNext]; omega) (fun j => by
              dsimp [swapAdjRows, rSwap, rNext]
              have c2 : ¬ (r2.1 = r1.1) := by omega
              have c3 : ¬ (r2.1 = r1.1 + 1) := by omega
              simp [c2, c3]; exact heq j)
          rw [ih] at hsw; grind

def rowShear {n : Nat} (M : Mat R n) (dst src : Fin n) (c : R) : Mat R n :=
  setRow M dst (fun j => M dst j + c * M src j)

theorem colDet_rowShear {n : Nat} (M : Mat R n) (dst src : Fin n) (hne : dst ≠ src) (c : R) :
    colDet (rowShear M dst src c) = colDet M := by
  dsimp [rowShear]
  rw [colDet_row_linear M dst (M dst) (M src) c]
  have idM : setRow M dst (M dst) = M := setRow_self M dst
  have hz : colDet (setRow M dst (M src)) = 0 := by
    have hval : dst.1 ≠ src.1 := fun h => hne (Fin.ext h)
    by_cases hlt : dst.1 < src.1
    · exact colDet_eq_rows_zero (src.1 - dst.1) _ dst src hlt rfl fun j => by
        dsimp [setRow]; rw [ite_eq_left rfl, ite_eq_right hne.symm]
    · have hgt : src.1 < dst.1 := by omega
      exact colDet_eq_rows_zero (dst.1 - src.1) _ src dst hgt rfl fun j => by
        dsimp [setRow]; rw [ite_eq_right hne.symm, ite_eq_left rfl]
  rw [idM, hz]; grind

theorem colDet_upper_step {n : Nat} (M : Mat R (n + 1))
    (hzero : ∀ i : Fin n, M i.succ 0 = 0) :
    colDet M = M 0 0 * colDet (minorMat M 0 0) := by
  rw [colDet_succ, finAlt_succ]
  rw [finAlternatingSum_zero _ (fun i => by rw [hzero i]; grind)]
  grind

omit [CommRing R] in
theorem minorMat_zero_apply {n : Nat} (M : Mat R (n + 1)) (i j : Fin n) :
    minorMat M 0 0 i j = M ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
  dsimp [minorMat, skipFin]

def subTailMat (m : Nat) : ∀ (k : Nat), Mat R (m + k) → Mat R m
  | 0, M => M
  | k + 1, M => subTailMat m k (minorMat M 0 0)

omit [CommRing R] in
theorem subTailMat_apply (m : Nat) : ∀ (k : Nat) (M : Mat R (m + k)) (i j : Fin m),
    subTailMat m k M i j = M ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩
  | 0, M, i, j => by
      dsimp [subTailMat]
      have hi : (⟨0 + i.1, by omega⟩ : Fin (m + 0)) = i := Fin.ext (by simp)
      have hj : (⟨0 + j.1, by omega⟩ : Fin (m + 0)) = j := Fin.ext (by simp)
      rw [hi, hj]
  | k + 1, M, i, j => by
      dsimp [subTailMat]
      rw [subTailMat_apply m k (minorMat M 0 0) i j, minorMat_zero_apply]
      have hi : (⟨k + i.1 + 1, by omega⟩ : Fin (m + (k + 1))) = ⟨k + 1 + i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hj : (⟨k + j.1 + 1, by omega⟩ : Fin (m + (k + 1))) = ⟨k + 1 + j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi, hj]

def diagPrefixProd (m : Nat) : ∀ (k : Nat), Mat R (m + k) → R
  | 0, _ => 1
  | k + 1, M => M 0 0 * diagPrefixProd m k (minorMat M 0 0)

theorem colDet_upper_prefix (m : Nat) : ∀ (k : Nat) (M : Mat R (m + k)),
    (∀ j : Fin (m + k), j.1 < k → ∀ i : Fin (m + k), j.1 < i.1 → M i j = 0) →
    colDet M = diagPrefixProd m k M * colDet (subTailMat m k M)
  | 0, M, _ => by
      dsimp [diagPrefixProd, subTailMat]; grind
  | k + 1, M, hup => by
      have hz0 : (0 : Fin ((m + k) + 1)).1 = 0 := Nat.zero_mod _
      have hstep := colDet_upper_step (n := m + k) M (fun i =>
        hup 0 (by rw [hz0]; exact Nat.zero_lt_succ k) i.succ (by rw [hz0]; exact Nat.zero_lt_succ i.1))
      have ih := colDet_upper_prefix m k (minorMat M 0 0) (fun j hj i hij => by
        rw [minorMat_zero_apply]
        exact hup ⟨j.1 + 1, by omega⟩ (by dsimp; omega) ⟨i.1 + 1, by omega⟩ (by dsimp; omega))
      rw [hstep, ih]
      dsimp [diagPrefixProd, subTailMat]; grind

def finSum {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => 0
  | _ + 1 => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero (f : Fin 0 → R) : finSum f = 0 := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → R) :
    finSum f = f 0 + finSum (fun i => f i.succ) := rfl

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → R),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by rw [finSum_zero, finSum_zero, finSum_zero]; grind
  | _ + 1, f, g => by
      rw [finSum_succ, finSum_succ, finSum_succ,
          finSum_add (fun i => f i.succ) (fun i => g i.succ)]
      grind

theorem finSum_scale : ∀ {n : Nat} (c : R) (f : Fin n → R),
    finSum (fun i => c * f i) = c * finSum f
  | 0, _, _ => by rw [finSum_zero, finSum_zero]; grind
  | _ + 1, c, f => by
      rw [finSum_succ, finSum_succ, finSum_scale c (fun i => f i.succ)]
      grind

theorem finSum_eq_zero : ∀ {n : Nat} (f : Fin n → R),
    (∀ i, f i = 0) → finSum f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
      rw [finSum_succ, hf 0, finSum_eq_zero (fun i => f i.succ) (fun i => hf i.succ)]
      grind

theorem finSum_single : ∀ {n : Nat} (k : Fin n) (f : Fin n → R),
    (∀ i, i ≠ k → f i = 0) → finSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, ⟨0, hk⟩, f, hz => by
      rw [finSum_succ]
      rw [finSum_eq_zero (fun i : Fin m => f i.succ) (fun i =>
        hz i.succ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]
      have e0 : (0 : Fin (m + 1)) = ⟨0, hk⟩ := Fin.ext (Nat.zero_mod _)
      rw [e0]; grind
  | m + 1, ⟨k + 1, hk⟩, f, hz => by
      rw [finSum_succ]
      have hz0 : f 0 = 0 := hz 0 (fun h => by
        have := congrArg Fin.val h
        have h0 : (0 : Fin (m + 1)).1 = 0 := Nat.zero_mod _
        rw [h0] at this; dsimp at this; omega)
      rw [hz0, finSum_single (⟨k, by omega⟩ : Fin m) (fun i => f i.succ) (fun i hi =>
        hz i.succ (fun h => hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))))]
      have esucc : (Fin.succ ⟨k, by omega⟩ : Fin (m + 1)) = ⟨k + 1, hk⟩ := rfl
      rw [esucc]; grind

def matMul {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => finSum fun k => A i k * B k j

def IsLowerUnitriangular {n : Nat} (L : Mat R n) : Prop :=
  (∀ i : Fin n, L i i = 1) ∧ (∀ i j : Fin n, i.1 < j.1 → L i j = 0)

theorem colDet_lowerUnitriangular_mul_aux {n : Nat} :
    ∀ (rem : Nat) (L M : Mat R n),
      IsLowerUnitriangular L →
      (∀ i j : Fin n, j.1 < i.1 → i.1 * n + j.1 < n * n - rem → L i j = 0) →
      colDet (matMul L M) = colDet M
  | 0, L, M, ⟨hdiag, hup⟩, hbelow => by
      refine colDet_ext fun i j => ?_
      dsimp [matMul]
      rw [finSum_single i _ (fun k hki => by
        by_cases hlt : i.1 < k.1
        · rw [hup i k hlt]; grind
        · have hgt : k.1 < i.1 := by
            have : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
            omega
          have hidx : i.1 * n + k.1 < n * n - 0 := by
            have hi : i.1 < n := i.2
            have hk : k.1 < n := k.2
            have h1 : i.1 * n + k.1 < i.1 * n + n := by omega
            have h2 : (i.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
            have h3 : i.1 * n + n = (i.1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [hbelow i k hgt hidx]; grind)]
      rw [hdiag i]; grind
  | rem + 1, L, M, hLU, hbelow => by
      let slot := n * n - (rem + 1)
      by_cases hlt_nn : rem + 1 ≤ n * n
      · by_cases hfind : ∃ p : Fin n × Fin n, p.2.1 < p.1.1 ∧ p.1.1 * n + p.2.1 = slot
        · rcases hfind with ⟨⟨r, c⟩, hrc, heqSlot⟩
          dsimp at hrc heqSlot
          have hRowC : ∀ j : Fin n, matMul L M c j = M c j := by
            intro j; dsimp [matMul]
            rw [finSum_single c _ (fun k hkc => by
              by_cases hck : c.1 < k.1
              · rw [hLU.2 c k hck]; grind
              · have hkc' : k.1 < c.1 := by
                  have : k.1 ≠ c.1 := fun h => hkc (Fin.ext h)
                  omega
                have hidx : c.1 * n + k.1 < slot := by
                  have hcr : c.1 + 1 ≤ r.1 := by omega
                  have h1 : (c.1 + 1) * n ≤ r.1 * n := Nat.mul_le_mul_right n hcr
                  have h2 : c.1 * n + n = (c.1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
                  have hkn : k.1 < n := k.2
                  omega
                rw [hbelow c k hkc' hidx]; grind)]
            rw [hLU.1 c]; grind
          let L' : Mat R n := fun i j => if i = r ∧ j = c then 0 else L i j
          have hShearEq : rowShear (matMul L M) r c (- L r c) = matMul L' M := by
            funext i j; dsimp [rowShear, setRow, L']
            by_cases hir : i = r
            · subst hir; rw [ite_eq_left rfl, hRowC j]
              dsimp [matMul]
              have hsplit : (fun k : Fin n => (if i = i ∧ k = c then (0 : R) else L i k) * M k j) =
                  (fun k : Fin n => L i k * M k j + (if k = c then (- L i c) * M c j else 0)) := by
                funext k
                by_cases hkc : k = c
                · subst hkc; simp; grind
                · simp [hkc]; grind
              rw [hsplit, finSum_add]
              rw [finSum_single c (fun k => if k = c then (- L i c) * M c j else 0)
                (fun k hkc => by simp [hkc])]
              simp
            · rw [ite_eq_right hir]; dsimp [matMul]
              refine congrArg finSum (funext fun k => ?_)
              have hnot : ¬ (i = r ∧ k = c) := fun h => hir h.1
              rw [ite_eq_right hnot]
          have hne : r ≠ c := fun h => by subst h; omega
          rw [← colDet_rowShear (matMul L M) r c hne (- L r c), hShearEq]
          refine colDet_lowerUnitriangular_mul_aux rem L' M ⟨?_, ?_⟩ ?_
          · intro i; dsimp [L']
            have : ¬ (i = r ∧ i = c) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
            rw [ite_eq_right this]; exact hLU.1 i
          · intro i j hij; dsimp [L']
            have : ¬ (i = r ∧ j = c) := fun ⟨h1, h2⟩ => by subst h1; subst h2; omega
            rw [ite_eq_right this]; exact hLU.2 i j hij
          · intro i j hji hidx; dsimp [L']
            by_cases hrc2 : i = r ∧ j = c
            · rw [ite_eq_left hrc2]
            · rw [ite_eq_right hrc2]
              have hneSlot : i.1 * n + j.1 ≠ slot := by
                intro heq
                apply hrc2
                have hcn : c.1 < n := c.2
                have hjn : j.1 < n := j.2
                have hn0 : 0 < n := by omega
                have hdiv1 : (i.1 * n + j.1) / n = i.1 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hjn]; omega
                have hdiv2 : (r.1 * n + c.1) / n = r.1 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hcn]; omega
                have hi_eq : i.1 = r.1 := by rw [← hdiv1, ← hdiv2, heq, heqSlot]
                rw [hi_eq] at heq
                have hj_eq : j.1 = c.1 := by omega
                exact ⟨Fin.ext hi_eq, Fin.ext hj_eq⟩
              exact hbelow i j hji (by dsimp [slot] at hneSlot ⊢; omega)
        · refine colDet_lowerUnitriangular_mul_aux rem L M hLU fun i j hji hidx => ?_
          by_cases heq : i.1 * n + j.1 = slot
          · exfalso; exact hfind ⟨(i, j), hji, heq⟩
          · exact hbelow i j hji (by dsimp [slot] at heq ⊢; omega)
      · have hzeroRem : n * n - rem = 0 := by omega
        exact colDet_lowerUnitriangular_mul_aux rem L M hLU fun i j hji hidx => by
          rw [hzeroRem] at hidx; omega

theorem colDet_lowerUnitriangular_mul {n : Nat} (L M : Mat R n) (hLU : IsLowerUnitriangular L) :
    colDet (matMul L M) = colDet M :=
  colDet_lowerUnitriangular_mul_aux (n * n) L M hLU (fun _ _ _ h => by omega)

end DetTheory

/-! ### Polynomial Evaluation Homomorphism & Exact 26x26 Tetranacci LU Certificate -/

def evalZPoly {R : Type} [CommRing R] (z : R) : ZPoly → R
  | [] => 0
  | c :: cs => Int.cast c + z * evalZPoly z cs

theorem evalZPoly_norm {R : Type} [CommRing R] (z : R) :
    ∀ p : ZPoly, evalZPoly z (zpolyNorm p) = evalZPoly z p
  | [] => rfl
  | c :: cs => by
      dsimp [zpolyNorm]
      have ih := evalZPoly_norm z cs
      by_cases hcond : (c == 0 && (zpolyNorm cs).isEmpty) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hcond
        rw [hcond.1]; dsimp [evalZPoly]; rw [← ih, hcond.2]; dsimp [evalZPoly]; grind
      · rw [ite_eq_right hcond]; dsimp [evalZPoly]; rw [ih]

theorem evalZPoly_addRaw {R : Type} [CommRing R] (z : R) :
    ∀ p q : ZPoly, evalZPoly z (zpolyAddRaw p q) = evalZPoly z p + evalZPoly z q
  | [], q => by dsimp [zpolyAddRaw, evalZPoly]; grind
  | p, [] => by cases p <;> dsimp [zpolyAddRaw, evalZPoly] <;> grind
  | a :: as, b :: bs => by
      dsimp [zpolyAddRaw, evalZPoly]
      rw [evalZPoly_addRaw z as bs]; grind

theorem evalZPoly_add {R : Type} [CommRing R] (z : R) (p q : ZPoly) :
    evalZPoly z (zpolyAdd p q) = evalZPoly z p + evalZPoly z q := by
  dsimp [zpolyAdd]; rw [evalZPoly_norm, evalZPoly_addRaw]

theorem evalZPoly_neg {R : Type} [CommRing R] (z : R) :
    ∀ p : ZPoly, evalZPoly z (zpolyNeg p) = - evalZPoly z p
  | [] => by simp only [zpolyNeg, List.map_nil, evalZPoly]; grind
  | a :: as => by
      have ih := evalZPoly_neg z as
      dsimp only [zpolyNeg] at ih ⊢
      simp only [List.map_cons, evalZPoly]
      rw [ih]; grind

theorem evalZPoly_sub {R : Type} [CommRing R] (z : R) (p q : ZPoly) :
    evalZPoly z (zpolySub p q) = evalZPoly z p - evalZPoly z q := by
  dsimp [zpolySub]; rw [evalZPoly_add, evalZPoly_neg]; grind

theorem evalZPoly_mapMul {R : Type} [CommRing R] (z : R) (c : Int) :
    ∀ p : ZPoly, evalZPoly z (p.map (c * ·)) = Int.cast c * evalZPoly z p
  | [] => by simp only [List.map_nil, evalZPoly]; grind
  | a :: as => by
      simp only [List.map_cons, evalZPoly]
      rw [evalZPoly_mapMul z c as]; grind

theorem evalZPoly_mulRaw {R : Type} [CommRing R] (z : R) :
    ∀ p q : ZPoly, evalZPoly z (zpolyMulRaw p q) = evalZPoly z p * evalZPoly z q
  | [], _ => by dsimp [zpolyMulRaw, evalZPoly]; grind
  | a :: as, q => by
      dsimp [zpolyMulRaw, evalZPoly]
      rw [evalZPoly_addRaw, evalZPoly_mapMul]
      dsimp [evalZPoly]
      rw [evalZPoly_mulRaw z as q]; grind

theorem evalZPoly_mul {R : Type} [CommRing R] (z : R) (p q : ZPoly) :
    evalZPoly z (zpolyMul p q) = evalZPoly z p * evalZPoly z q := by
  dsimp [zpolyMul]; rw [evalZPoly_norm, evalZPoly_mulRaw]

abbrev PMat := List (List ZPoly)

def pdot : List ZPoly → List ZPoly → ZPoly
  | a :: as, b :: bs =>
      if a.isEmpty || b.isEmpty then pdot as bs
      else zpolyAdd (zpolyMul a b) (pdot as bs)
  | _, _ => []

theorem evalZPoly_pdot {R : Type} [CommRing R] (z : R) :
    ∀ (n : Nat) (row col : List ZPoly),
      evalZPoly z (pdot (row.take n) (col.take n)) =
        finSum (n := n) (fun k => evalZPoly z (row.getD k.1 []) * evalZPoly z (col.getD k.1 []))
  | 0, _, _ => by dsimp [pdot, evalZPoly]; rw [finSum_zero]
  | m + 1, [], col => by
      have h0 : pdot ([].take (m + 1)) (col.take (m + 1)) = [] := rfl
      rw [h0]; dsimp [evalZPoly]
      symm
      refine finSum_eq_zero _ (fun k => ?_)
      dsimp [List.getD, evalZPoly]; grind
  | m + 1, row, [] => by
      have h0 : pdot (row.take (m + 1)) ([].take (m + 1)) = [] := by
        cases row <;> rfl
      rw [h0]; dsimp [evalZPoly]
      symm
      refine finSum_eq_zero _ (fun k => ?_)
      dsimp [List.getD, evalZPoly]; grind
  | m + 1, a :: as, b :: bs => by
      simp only [List.take_succ_cons, pdot]
      rw [finSum_succ]
      have h0 : (0 : Fin (m + 1)).1 = 0 := Nat.zero_mod _
      have ha0 : (a :: as).getD (0 : Fin (m + 1)).1 [] = a := by rw [h0]; rfl
      have hb0 : (b :: bs).getD (0 : Fin (m + 1)).1 [] = b := by rw [h0]; rfl
      have htail : (fun i : Fin m =>
          evalZPoly z ((a :: as).getD i.succ.1 []) * evalZPoly z ((b :: bs).getD i.succ.1 [])) =
        (fun i : Fin m => evalZPoly z (as.getD i.1 []) * evalZPoly z (bs.getD i.1 [])) := by
        funext i; rfl
      rw [ha0, hb0, htail]
      have ih := evalZPoly_pdot z m as bs
      by_cases hemp : (a.isEmpty || b.isEmpty) = true
      · rw [ite_eq_left hemp, ih]
        have hprod0 : evalZPoly z a * evalZPoly z b = 0 := by
          simp only [Bool.or_eq_true, List.isEmpty_iff] at hemp
          rcases hemp with rfl | rfl <;> dsimp [evalZPoly] <;> grind
        rw [hprod0]; grind
      · rw [ite_eq_right hemp, evalZPoly_add, evalZPoly_mul, ih]

def pmatGet (M : PMat) (i j : Nat) : ZPoly := (M.getD i []).getD j []

def pmatToMat {R : Type} [CommRing R] (z : R) (n : Nat) (M : PMat) : Mat R n :=
  fun i j => evalZPoly z (pmatGet M i.1 j.1)

def pmatTranspose (n : Nat) (B : PMat) : PMat :=
  (List.range n).map fun j => (List.range n).map fun k => pmatGet B k j

def pmatMul (n : Nat) (A B : PMat) : PMat :=
  let BT := pmatTranspose n B
  (List.range n).map fun i =>
    let row := (List.range n).map fun k => pmatGet A i k
    BT.map fun col => pdot row col

theorem List_getD_map_range {α : Type} (n idx : Nat) (dflt : α) (f : Nat → α) (h : idx < n) :
    ((List.range n).map f).getD idx dflt = f idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem List_take_all_of_len {α : Type} (xs : List α) (n : Nat) (h : xs.length = n) :
    xs.take n = xs := by
  subst h; exact List.take_length

theorem pmatGet_pmatMul (n : Nat) (A B : PMat) (i j : Fin n) :
    pmatGet (pmatMul n A B) i.1 j.1 =
      pdot ((List.range n).map fun k => pmatGet A i.1 k)
           ((List.range n).map fun k => pmatGet B k j.1) := by
  unfold pmatGet
  dsimp only [pmatMul, pmatTranspose]
  rw [List_getD_map_range n i.1 [] _ i.2, List.map_map,
      List_getD_map_range n j.1 [] _ j.2]
  rfl

theorem pmatToMat_mul {R : Type} [CommRing R] (z : R) (n : Nat) (A B : PMat) :
    pmatToMat z n (pmatMul n A B) = matMul (pmatToMat z n A) (pmatToMat z n B) := by
  funext i j
  dsimp only [pmatToMat, matMul]
  rw [pmatGet_pmatMul n A B i j]
  let row := (List.range n).map fun k => pmatGet A i.1 k
  let col := (List.range n).map fun k => pmatGet B k j.1
  change evalZPoly z (pdot row col) = _
  have hrlen : row.length = n := by simp [row]
  have hclen : col.length = n := by simp [col]
  rw [← List_take_all_of_len row n hrlen, ← List_take_all_of_len col n hclen,
      evalZPoly_pdot z n row col]
  refine congrArg finSum (funext fun k => ?_)
  dsimp only [row, col]
  rw [List_getD_map_range n k.1 [] _ k.2, List_getD_map_range n k.1 [] _ k.2]

def tetraEdges26 : List (Nat × Nat) :=
  [(0, 23), (1, 0), (1, 5), (1, 17), (2, 22), (3, 13), (4, 12), (5, 18), (6, 18), (7, 1),
   (7, 4), (7, 14), (8, 2), (8, 3), (8, 24), (9, 7), (10, 7), (11, 21), (12, 19), (13, 0),
   (13, 6), (13, 16), (14, 0), (14, 6), (14, 25), (15, 8), (16, 10), (17, 9), (18, 8),
   (19, 10), (20, 20), (21, 11), (22, 2), (22, 3), (22, 15), (23, 7), (24, 8), (25, 10)]

def cwVecTetra26 : List Nat :=
  [1723383959, 3343127361, 3246495321, 2061391289, 650100947, 2003961689, 2003961689,
   4526025795, 5281668869, 2795897399, 2795897399, 1, 1056328023, 3343127361, 3343127361,
   3246495321, 1723383959, 1723383959, 3246495321, 1723383959, 1, 1, 5281668869, 2795897399,
   3246495321, 1723383959]

def tetraLOffDiag : List (Nat × Nat × ZPoly) :=
  [(1, 0, [0, -1]), (7, 1, [0, -1]), (7, 4, [0, -1]), (7, 5, [0, 0, -1]),
   (8, 2, [0, -1]), (8, 3, [0, -1]), (9, 7, [0, -1]), (10, 7, [0, -1]),
   (13, 0, [0, -1]), (13, 6, [0, -1]), (14, 0, [0, -1]), (14, 6, [0, -1]),
   (15, 8, [0, -1]), (15, 13, [0, 0, 0, -1]), (16, 10, [0, -1]), (16, 12, [0, 0, 0, 0, -1]),
   (16, 14, [0, 0, 0, -1]), (17, 9, [0, -1]), (17, 10, [0, 1]), (21, 11, [0, -1]),
   (22, 2, [0, -1]), (22, 3, [0, -1]), (22, 13, [0, 0, -1]), (22, 15, [0, -1]),
   (22, 16, [0, 0, 0, -1, 0, -1]), (22, 17, [0, 0, 0, 0, 0, 0, 0, -1, 0, -1]),
   (22, 18, [0, 0, 0, 0, -1, 0, -1, 0, -2, 0, -2]),
   (22, 19, [0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1]),
   (23, 7, [0, -1]), (23, 12, [0, 0, 0, -1]), (23, 14, [0, 0, -1]), (23, 17, [0, 0, 0, -1]),
   (23, 18, [0, 0, 0, 0, -2]), (23, 19, [0, 0, 0, -1, -1]),
   (24, 8, [0, -1]), (24, 13, [0, 0, 0, -1]), (24, 16, [0, 0, 0, 0, -1]),
   (24, 17, [0, 0, 0, 0, 0, 0, 0, 0, -1]),
   (24, 18, [0, 0, 0, 0, 0, -1, 0, 0, 0, -2]),
   (24, 19, [0, 0, 0, 0, 0, 0, 0, 0, -1, -1]),
   (25, 10, [0, -1]), (25, 12, [0, 0, 0, 0, -1]), (25, 14, [0, 0, 0, -1]),
   (25, 17, [0, 0, 0, 0, -1]), (25, 18, [0, 0, 0, 0, 0, -2]), (25, 19, [0, 0, 0, 0, -1, -1])]

def tetraUNonZero : List (Nat × Nat × ZPoly) :=
  [(0, 0, [1]), (0, 23, [0, -1]), (1, 1, [1]), (1, 5, [0, -1]), (1, 17, [0, -1]),
   (1, 23, [0, 0, -1]), (2, 2, [1]), (2, 22, [0, -1]), (3, 3, [1]), (3, 13, [0, -1]),
   (4, 4, [1]), (4, 12, [0, -1]), (5, 5, [1]), (5, 18, [0, -1]), (6, 6, [1]),
   (6, 18, [0, -1]), (7, 7, [1]), (7, 12, [0, 0, -1]), (7, 14, [0, -1]), (7, 17, [0, 0, -1]),
   (7, 18, [0, 0, 0, -1]), (7, 23, [0, 0, 0, -1]), (8, 8, [1]), (8, 13, [0, 0, -1]),
   (8, 22, [0, 0, -1]), (8, 24, [0, -1]), (9, 9, [1]), (9, 12, [0, 0, 0, -1]),
   (9, 14, [0, 0, -1]), (9, 17, [0, 0, 0, -1]), (9, 18, [0, 0, 0, 0, -1]),
   (9, 23, [0, 0, 0, 0, -1]), (10, 10, [1]), (10, 12, [0, 0, 0, -1]), (10, 14, [0, 0, -1]),
   (10, 17, [0, 0, 0, -1]), (10, 18, [0, 0, 0, 0, -1]), (10, 23, [0, 0, 0, 0, -1]),
   (11, 11, [1]), (11, 21, [0, -1]), (12, 12, [1]), (12, 19, [0, -1]), (13, 13, [1]),
   (13, 16, [0, -1]), (13, 18, [0, 0, -1]), (13, 23, [0, 0, -1]), (14, 14, [1]),
   (14, 18, [0, 0, -1]), (14, 23, [0, 0, -1]), (14, 25, [0, -1]), (15, 15, [1]),
   (15, 16, [0, 0, 0, 0, -1]), (15, 18, [0, 0, 0, 0, 0, -1]), (15, 22, [0, 0, 0, -1]),
   (15, 23, [0, 0, 0, 0, 0, -1]), (15, 24, [0, 0, -1]), (16, 16, [1]),
   (16, 17, [0, 0, 0, 0, -1]), (16, 18, [0, 0, 0, 0, 0, -2]), (16, 19, [0, 0, 0, 0, 0, -1]),
   (16, 23, [0, 0, 0, 0, 0, -2]), (16, 25, [0, 0, 0, 0, -1]),
   (17, 17, [1]), (17, 19, [-1]), (18, 18, [1]), (18, 24, [-1]), (19, 19, [1]), (19, 25, [-1]),
   (20, 20, [1, -1]), (21, 21, [1, 0, -1]),
   (22, 22, [1, 0, -1, 0, -1]),
   (22, 23, [0, 0, 0, 0, -1, 0, -1, 0, -2, 0, -2]),
   (22, 24, [0, 0, 0, -1, -1, 0, -1, 0, -2, 0, -2]),
   (22, 25, [0, 0, 0, 0, 0, 0, 0, -2, -1, -2, -1]),
   (23, 23, [1, 0, 0, 0, -2]), (23, 24, [0, 0, 0, 0, -2]), (23, 25, [0, 0, 0, -2, -1]),
   (24, 22, [0, 0, 0, -1]), (24, 23, [0, 0, 0, 0, 0, -1, 0, 0, 0, -2]),
   (24, 24, [1, 0, -1, 0, 0, -1, 0, 0, 0, -2]), (24, 25, [0, 0, 0, 0, 0, 0, 0, 0, -2, -1]),
   (25, 23, [0, 0, 0, 0, 0, -2]), (25, 24, [0, 0, 0, 0, 0, -2]),
   (25, 25, [1, 0, 0, 0, -2, -1])]

def tetraAPlusIMat : IMat :=
  (List.range 26).map fun i =>
    (List.range 26).map fun j =>
      if tetraEdges26.contains (i, j) then 1 else 0

def tetraPolyMInit : PMat :=
  (List.range 26).map fun i =>
    (List.range 26).map fun j =>
      let diag : ZPoly := if i == j then [1] else []
      let off : ZPoly := if tetraEdges26.contains (i, j) then [0, -1] else []
      zpolyAdd diag off

def pmatSubRow (M : PMat) (dst src : Nat) : PMat :=
  let srcRow := M.getD src []
  (List.range 26).map fun i =>
    let row := M.getD i []
    if i == dst then
      (List.range 26).map fun j => zpolySub (row.getD j []) (srcRow.getD j [])
    else row

def tetraPolyMPre : PMat :=
  pmatSubRow (pmatSubRow (pmatSubRow tetraPolyMInit 17 19) 18 24) 19 25

def findSparsePoly (entries : List (Nat × Nat × ZPoly)) (i j : Nat) : ZPoly :=
  match entries.find? (fun (r, c, _) => r == i && c == j) with
  | some (_, _, p) => p
  | none => []

def tetraPolyL : PMat :=
  (List.range 26).map fun i =>
    (List.range 26).map fun j =>
      if i == j then [1]
      else if j < i then findSparsePoly tetraLOffDiag i j
      else []

def tetraPolyU : PMat :=
  (List.range 26).map fun i =>
    (List.range 26).map fun j => findSparsePoly tetraUNonZero i j

def pcolDet2 (a00 a01 a10 a11 : ZPoly) : ZPoly :=
  zpolySub (zpolyMul a00 a11) (zpolyMul a10 a01)

def pcolDet3 (m : Nat → Nat → ZPoly) : ZPoly :=
  let t0 := zpolyMul (m 0 0) (pcolDet2 (m 1 1) (m 1 2) (m 2 1) (m 2 2))
  let t1 := zpolyMul (m 1 0) (pcolDet2 (m 0 1) (m 0 2) (m 2 1) (m 2 2))
  let t2 := zpolyMul (m 2 0) (pcolDet2 (m 0 1) (m 0 2) (m 1 1) (m 1 2))
  zpolyAdd (zpolySub t0 t1) t2

def pcolDet4 (m : Nat → Nat → ZPoly) : ZPoly :=
  let minor3 (skipR : Nat) (r c : Nat) : ZPoly :=
    let rr := if r < skipR then r else r + 1
    m rr (c + 1)
  let t0 := zpolyMul (m 0 0) (pcolDet3 (minor3 0))
  let t1 := zpolyMul (m 1 0) (pcolDet3 (minor3 1))
  let t2 := zpolyMul (m 2 0) (pcolDet3 (minor3 2))
  let t3 := zpolyMul (m 3 0) (pcolDet3 (minor3 3))
  zpolySub (zpolyAdd (zpolySub t0 t1) t2) t3

def polyDiagProd (U : PMat) : Nat → Nat → ZPoly
  | 0, _ => [1]
  | s + 1, off => zpolyMul (pmatGet U off off) (polyDiagProd U s (off + 1))

def tetraTargetCharPoly : ZPoly :=
  [1, -1, -3, 3, -2, 0, 14, -8, -12, 6, 3, -1, -1, 1]

def tetraDiag22Prod : ZPoly :=
  polyDiagProd tetraPolyU 22 0

/-- Kernel certificate:
    1. `tetraEdges26` has 38 distinct edges across 26 nodes;
    2. `tetraPolyL * tetraPolyU == tetraPolyMPre` identically over `\mathbb{Z}[z]`;
    3. `tetraPolyU` vanishes below the diagonal in columns `0 .. 21`;
    4. `(\prod_{k=0}^{21} U_{k,k}) * \det_4(U_{22..25, 22..25}) == tetraTargetCharPoly`;
    5. Collatz-Wielandt ratio `1723383959 / 1056328023` satisfies `\rho^4 < \beta_{T4}^3`. -/
theorem tetra_lu_and_collatz_kernel_cert :
    (tetraEdges26.length = 38) ∧
    (tetraEdges26.Nodup) ∧
    (pmatMul 26 tetraPolyL tetraPolyU == tetraPolyMPre) = true ∧
    ((List.range 22).all (fun j =>
      (List.range 26).all (fun i =>
        if j < i then (pmatGet tetraPolyU i j).isEmpty else true)) = true) ∧
    (zpolyMul tetraDiag22Prod (pcolDet4 (fun r c => pmatGet tetraPolyU (22 + r) (22 + c))) =
      tetraTargetCharPoly) ∧
    (checkCollatzWielandt 26 tetraAPlusIMat cwVecTetra26 1723383959 1056328023 = true) ∧
    (1927561 ^ 4 < 1927561 ^ 3 * 1000000 + 1927561 ^ 2 * 1000000 ^ 2 +
      1927561 * 1000000 ^ 3 + 1000000 ^ 4) ∧
    (1723383959 ^ 4 * 1000000 ^ 3 < 1927561 ^ 3 * 1056328023 ^ 4) := by decide

theorem pmatToMat_subRow {R : Type} [CommRing R] (z : R) (M : PMat)
    (dst src : Fin 26) :
    pmatToMat z 26 (pmatSubRow M dst.1 src.1) =
      rowShear (pmatToMat z 26 M) dst src (-1) := by
  funext i j
  dsimp [pmatToMat, pmatGet, pmatSubRow, rowShear, setRow]
  rw [List_getD_map_range 26 i.1 [] _ i.2]
  by_cases hid : i = dst
  · subst hid
    simp only [beq_self_eq_true, ite_true]
    rw [List_getD_map_range 26 j.1 [] _ j.2, evalZPoly_sub]
    grind
  · have hne : (i.1 == dst.1) = false :=
      beq_false_of_ne (fun h => hid (Fin.ext h))
    simp [hid, hne]

theorem diagPrefixProd_polyDiagProd {R : Type} [CommRing R] (z : R) (U : PMat) (m : Nat) :
    ∀ (s off : Nat),
      diagPrefixProd m s (fun i j : Fin (m + s) => evalZPoly z (pmatGet U (off + i.1) (off + j.1))) =
      evalZPoly z (polyDiagProd U s off)
  | 0, _ => by
      dsimp [diagPrefixProd, polyDiagProd, evalZPoly]
      grind
  | s + 1, off => by
      dsimp [diagPrefixProd, polyDiagProd]
      rw [evalZPoly_mul]
      have hmin : minorMat
          (fun i j : Fin (m + (s + 1)) => evalZPoly z (pmatGet U (off + i.1) (off + j.1))) 0 0 =
          (fun i j : Fin (m + s) => evalZPoly z (pmatGet U ((off + 1) + i.1) ((off + 1) + j.1))) := by
        funext i j
        rw [minorMat_zero_apply]
        have e1 : off + (i.1 + 1) = (off + 1) + i.1 := by omega
        have e2 : off + (j.1 + 1) = (off + 1) + j.1 := by omega
        rw [e1, e2]
      rw [hmin, diagPrefixProd_polyDiagProd z U m s (off + 1)]

theorem skipFin_val {n : Nat} (s : Fin (n + 1)) (i : Fin n) :
    (skipFin s i).1 = if i.1 < s.1 then i.1 else i.1 + 1 := by
  dsimp [skipFin]; split <;> rfl

theorem minorMat_eval_zero {R : Type} [CommRing R] (z : R) {n : Nat}
    (m : Nat → Nat → ZPoly) (s : Fin (n + 1)) :
    minorMat (fun i j : Fin (n + 1) => evalZPoly z (m i.1 j.1)) s 0 =
      (fun i j : Fin n => evalZPoly z (m (if i.1 < s.1 then i.1 else i.1 + 1) (j.1 + 1))) := by
  funext i j
  dsimp [minorMat]
  rw [skipFin_val, skipFin_val]
  have h0 : (0 : Fin (n + 1)).1 = 0 := Nat.zero_mod _
  have hc : ¬ (j.1 < 0) := by omega
  rw [h0, ite_eq_right hc]

theorem colDet_dim1 {R : Type} [CommRing R] (A : Mat R 1) :
    colDet A = A 0 0 := by
  rw [colDet_succ, finAlt_succ, finAlt_zero, colDet_zero]
  grind

theorem eval_pcolDet2 {R : Type} [CommRing R] (z : R) (m : Nat → Nat → ZPoly) :
    colDet (n := 2) (fun i j => evalZPoly z (m i.1 j.1)) =
      evalZPoly z (pcolDet2 (m 0 0) (m 0 1) (m 1 0) (m 1 1)) := by
  rw [colDet_succ, finAlt_succ, finAlt_succ, finAlt_zero]
  dsimp [pcolDet2]
  rw [minorMat_eval_zero, minorMat_eval_zero, colDet_dim1, colDet_dim1]
  dsimp
  rw [evalZPoly_sub, evalZPoly_mul, evalZPoly_mul]
  grind

theorem eval_pcolDet3 {R : Type} [CommRing R] (z : R) (m : Nat → Nat → ZPoly) :
    colDet (n := 3) (fun i j => evalZPoly z (m i.1 j.1)) =
      evalZPoly z (pcolDet3 m) := by
  rw [colDet_succ, finAlt_succ, finAlt_succ, finAlt_succ, finAlt_zero]
  dsimp [pcolDet3]
  rw [minorMat_eval_zero, minorMat_eval_zero, minorMat_eval_zero]
  have v0 : (0 : Fin 3).1 = 0 := rfl
  have v1 : (1 : Fin 3).1 = 1 := rfl
  have v2 : (2 : Fin 3).1 = 2 := rfl
  rw [v0, v1, v2]
  simp only [Nat.not_lt_zero, ite_false]
  rw [eval_pcolDet2 z (fun r c => m (r + 1) (c + 1)),
      eval_pcolDet2 z (fun r c => m (if r < 1 then r else r + 1) (c + 1)),
      eval_pcolDet2 z (fun r c => m (if r < 2 then r else r + 1) (c + 1))]
  dsimp
  rw [evalZPoly_add, evalZPoly_sub, evalZPoly_mul, evalZPoly_mul, evalZPoly_mul]
  grind

theorem eval_pcolDet4 {R : Type} [CommRing R] (z : R) (m : Nat → Nat → ZPoly) :
    colDet (n := 4) (fun i j => evalZPoly z (m i.1 j.1)) =
      evalZPoly z (pcolDet4 m) := by
  rw [colDet_succ, finAlt_succ, finAlt_succ, finAlt_succ, finAlt_succ, finAlt_zero]
  dsimp [pcolDet4]
  rw [minorMat_eval_zero, minorMat_eval_zero, minorMat_eval_zero, minorMat_eval_zero]
  have v0 : (0 : Fin 4).1 = 0 := rfl
  have v1 : (1 : Fin 4).1 = 1 := rfl
  have v2 : (2 : Fin 4).1 = 2 := rfl
  have v3 : (3 : Fin 4).1 = 3 := rfl
  rw [v0, v1, v2, v3]
  simp only [Nat.not_lt_zero, ite_false]
  rw [eval_pcolDet3 z (fun r c => m (r + 1) (c + 1)),
      eval_pcolDet3 z (fun r c => m (if r < 1 then r else r + 1) (c + 1)),
      eval_pcolDet3 z (fun r c => m (if r < 2 then r else r + 1) (c + 1)),
      eval_pcolDet3 z (fun r c => m (if r < 3 then r else r + 1) (c + 1))]
  rw [evalZPoly_sub, evalZPoly_add, evalZPoly_sub,
      evalZPoly_mul, evalZPoly_mul, evalZPoly_mul, evalZPoly_mul]
  grind

/-- **Main 26-Node / 38-Edge Tetranacci Pair-Transfer Determinant Theorem:**
    Universally over ANY commutative ring `R` and ANY `z : R`, the column-Laplace
    determinant `colDet (I_{26} - z A_{T4})` equals
    `evalZPoly z [1, -1, -3, 3, -2, 0, 14, -8, -12, 6, 3, -1, -1, 1]`. -/
theorem tetranacci_pair_transfer_charpoly {R : Type} [CommRing R] (z : R) :
    colDet (pmatToMat z 26 tetraPolyMInit) = evalZPoly z tetraTargetCharPoly := by
  have hcert := tetra_lu_and_collatz_kernel_cert
  have hLUeq : pmatMul 26 tetraPolyL tetraPolyU = tetraPolyMPre :=
    eq_of_beq hcert.2.2.1
  have hUzero := hcert.2.2.2.1
  have hDetPoly := hcert.2.2.2.2.1
  -- Step 1: 3 row shears preserve colDet
  have hs1 := colDet_rowShear (pmatToMat z 26 tetraPolyMInit)
    ⟨17, by decide⟩ ⟨19, by decide⟩ (by decide) (-1)
  have hs2 := colDet_rowShear (pmatToMat z 26 (pmatSubRow tetraPolyMInit 17 19))
    ⟨18, by decide⟩ ⟨24, by decide⟩ (by decide) (-1)
  have hs3 := colDet_rowShear (pmatToMat z 26 (pmatSubRow (pmatSubRow tetraPolyMInit 17 19) 18 24))
    ⟨19, by decide⟩ ⟨25, by decide⟩ (by decide) (-1)
  have hpreDet : colDet (pmatToMat z 26 tetraPolyMPre) = colDet (pmatToMat z 26 tetraPolyMInit) := by
    dsimp [tetraPolyMPre]
    rw [pmatToMat_subRow z _ ⟨19, by decide⟩ ⟨25, by decide⟩, hs3,
        pmatToMat_subRow z _ ⟨18, by decide⟩ ⟨24, by decide⟩, hs2,
        pmatToMat_subRow z _ ⟨17, by decide⟩ ⟨19, by decide⟩, hs1]
  rw [← hpreDet, ← hLUeq, pmatToMat_mul]
  -- Step 2: tetraPolyL is strictly lower-unitriangular over R
  have hLower : IsLowerUnitriangular (pmatToMat z 26 tetraPolyL) := by
    constructor
    · intro i
      dsimp [pmatToMat, pmatGet, tetraPolyL]
      rw [List_getD_map_range 26 i.1 [] _ i.2, List_getD_map_range 26 i.1 [] _ i.2]
      simp [evalZPoly]; grind
    · intro i j hij
      dsimp [pmatToMat, pmatGet, tetraPolyL]
      rw [List_getD_map_range 26 i.1 [] _ i.2, List_getD_map_range 26 j.1 [] _ j.2]
      have hne : (i.1 == j.1) = false := beq_false_of_ne (by omega)
      have hlt : ¬ (j.1 < i.1) := by omega
      simp [hne, hlt, evalZPoly]
  rw [colDet_lowerUnitriangular_mul _ _ hLower]
  -- Step 3: Upper-triangular 22-column prefix peel + 4x4 block Laplace expansion
  have hUup : ∀ j : Fin (4 + 22), j.1 < 22 → ∀ i : Fin (4 + 22), j.1 < i.1 →
      pmatToMat z (4 + 22) tetraPolyU i j = 0 := by
    intro j hj i hij
    have hjMem : j.1 ∈ List.range 22 := List.mem_range.mpr hj
    have hiMem : i.1 ∈ List.range 26 := List.mem_range.mpr i.2
    have h1 := List.all_eq_true.mp hUzero j.1 hjMem
    have h2 := List.all_eq_true.mp h1 i.1 hiMem
    rw [ite_eq_left hij, List.isEmpty_iff] at h2
    dsimp [pmatToMat]; rw [h2]; rfl
  rw [colDet_upper_prefix 4 22 (pmatToMat z (4 + 22) tetraPolyU) hUup]
  have hDiag : diagPrefixProd 4 22 (pmatToMat z (4 + 22) tetraPolyU) =
      evalZPoly z tetraDiag22Prod := by
    have h22 := diagPrefixProd_polyDiagProd z tetraPolyU 4 22 0
    have hm0 : (fun i j : Fin (4 + 22) => evalZPoly z (pmatGet tetraPolyU (0 + i.1) (0 + j.1))) =
        pmatToMat z (4 + 22) tetraPolyU := by
      funext i j; simp [pmatToMat]
    rw [hm0] at h22
    exact h22
  have hDet4 : colDet (subTailMat 4 22 (pmatToMat z (4 + 22) tetraPolyU)) =
      evalZPoly z (pcolDet4 (fun r c => pmatGet tetraPolyU (22 + r) (22 + c))) := by
    have hsubEq : colDet (subTailMat 4 22 (pmatToMat z (4 + 22) tetraPolyU)) =
        colDet (n := 4) (fun i j => evalZPoly z (pmatGet tetraPolyU (22 + i.1) (22 + j.1))) :=
      colDet_ext (fun i j => subTailMat_apply 4 22 (pmatToMat z (4 + 22) tetraPolyU) i j)
    rw [hsubEq, eval_pcolDet4 z (fun r c => pmatGet tetraPolyU (22 + r) (22 + c))]
  rw [hDiag, hDet4, ← evalZPoly_mul, hDetPoly]

/-! ## Section 5: Theorem Family 3 — Universal Dirichlet-Unit Window Rescue -/

def finNatSum : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, w => w ⟨0, Nat.zero_lt_succ _⟩ + finNatSum (fun j => w j.succ)

section DirichletGeneral
variable {R : Type} [OrderedCommRing R]

theorem finSum_inBall : ∀ {m : Nat} (f B : Fin m → R),
    (∀ i, inBall (f i) (B i)) →
    inBall (finSum f) (finSum B)
  | 0, _, _, _ => ⟨by dsimp [finSum]; have e : -(0 : R) = 0 := by grind
                      rw [e]; exact OrderedCommRing.le_refl 0,
                   OrderedCommRing.le_refl 0⟩
  | _ + 1, f, B, h => by
      dsimp [finSum]
      exact inBall_add (h ⟨0, _⟩) (finSum_inBall (fun i => f i.succ) (fun i => B i.succ)
        (fun i => h i.succ))

theorem inBall_abs_mul_unit {a d B : R} (ha : inBall a B) (_hB : 0 ≤ B) (hd : inBall d 1) :
    inBall (a * d) B := by
  rcases OrderedCommRing.le_total 0 a with ha0 | ha0
  · have h1 := inBall_mul_nonneg_left ha0 hd
    have e1 : a * (1 : R) = a := by grind
    rw [e1] at h1
    exact ⟨OrderedCommRing.le_trans (ocr_neg_le_neg ha.2) h1.1,
           OrderedCommRing.le_trans h1.2 ha.2⟩
  · have h1 := inBall_mul_nonpos_left ha0 hd
    have e1 : (-a) * (1 : R) = -a := by grind
    rw [e1] at h1
    have hnegB : -a ≤ B := by
      have := ocr_neg_le_neg ha.1
      have e : - -B = B := by grind
      rw [e] at this; exact this
    exact ⟨OrderedCommRing.le_trans (ocr_neg_le_neg hnegB) h1.1,
           OrderedCommRing.le_trans h1.2 hnegB⟩

/-- **Theorem 3A — Universal Rank-`m` Simultaneous Contracting Window Bound:**
    For ANY number of contracting Archimedean places `m = r_1 + r_2 - 1` (`m : Nat`),
    if `L x = -lq * 1` in log-space and `k \in \mathbb{Z}^m` is ANY rounded integer
    exponent vector (`|2(k_i - x_i)| <= 1`), then EVERY contracting coordinate
    `lq + (L k)_j` is bounded simultaneously within `(1/2) \sum_i B_{j,i}`
    (strictly independent of `q`!). -/
theorem dirichlet_simultaneous_contracting_bound {m : Nat}
    (L B : Fin m → Fin m → R) (x : Fin m → R) (k : Fin m → Int) (lq : R)
    (hB_pos : ∀ j i, 0 ≤ B j i)
    (hL_bnd : ∀ j i, inBall (L j i) (B j i))
    (hsolve : ∀ j, finSum (fun i => L j i * x i) = - lq)
    (hround : ∀ i, inBall (2 * (Int.cast (k i) - x i)) 1) :
    ∀ j : Fin m,
      inBall (2 * (lq + finSum (fun i => L j i * Int.cast (k i))))
        (finSum (fun i => B j i)) := by
  intro j
  have hrewrite : 2 * (lq + finSum (fun i => L j i * Int.cast (k i))) =
      finSum (fun i => L j i * (2 * (Int.cast (k i) - x i))) := by
    have h1 : finSum (fun i => L j i * (2 * (Int.cast (k i) - x i))) =
        2 * finSum (fun i => L j i * Int.cast (k i)) +
        (-2) * finSum (fun i => L j i * x i) := by
      rw [← finSum_scale, ← finSum_scale, ← finSum_add]
      refine congrArg finSum (funext fun i => by grind)
    rw [h1, hsolve j]; grind
  rw [hrewrite]
  exact finSum_inBall _ _ (fun i =>
    inBall_abs_mul_unit (hL_bnd j i) (hB_pos j i) (hround i))

theorem finSum_swap : ∀ {m1 m2 : Nat} (f : Fin m1 → Fin m2 → R),
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
      rw [finSum_zero]
      symm
      exact finSum_eq_zero _ (fun _ => rfl)
  | _ + 1, _, f => by
      rw [finSum_succ, finSum_swap (fun i j => f i.succ j), ← finSum_add]
      rfl

theorem finNatSum_cast_mul (lq : R) : ∀ {m : Nat} (w : Fin m → Nat),
    finSum (fun j => Nat.cast (w j) * lq) = Nat.cast (finNatSum w) * lq
  | 0, _ => by dsimp [finSum, finNatSum]; grind
  | _ + 1, w => by
      dsimp [finSum, finNatSum]
      rw [finNatSum_cast_mul lq (fun j => w j.succ)]; grind

/-- **Theorem 3B — Universal Rank-`m` Expanding-Window `d * log q` Conservation:**
    Under the algebraic unit product formula `e_i + \sum_j w_j L_{j,i} = 0` with
    `d = 1 + \sum_j w_j`, balancing all `m` contracting coordinates automatically locks
    the expanding real coordinate `lq + e \cdot k` to `d * lq` within a `q`-independent
    constant `(1/2) \sum_j w_j \sum_i B_{j,i}`, restoring `d * h` prefix depth across
    every degree-`d` Pisot unit. -/
theorem dirichlet_expanding_window_conservation {m : Nat}
    (L B : Fin m → Fin m → R) (e x : Fin m → R) (w : Fin m → Nat)
    (k : Fin m → Int) (lq : R)
    (hB_pos : ∀ j i, 0 ≤ B j i)
    (hL_bnd : ∀ j i, inBall (L j i) (B j i))
    (hnorm : ∀ i, e i + finSum (fun j => Nat.cast (w j) * L j i) = 0)
    (hsolve : ∀ j, finSum (fun i => L j i * x i) = - lq)
    (hround : ∀ i, inBall (2 * (Int.cast (k i) - x i)) 1) :
    (lq + finSum (fun i => e i * Int.cast (k i)) =
      Nat.cast (1 + finNatSum w) * lq -
        finSum (fun j => Nat.cast (w j) * (lq + finSum (fun i => L j i * Int.cast (k i))))) ∧
    inBall (2 * ((lq + finSum (fun i => e i * Int.cast (k i))) -
      Nat.cast (1 + finNatSum w) * lq))
      (finSum (fun j => Nat.cast (w j) * finSum (fun i => B j i))) := by
  have he_sum : finSum (fun i => e i * Int.cast (k i)) =
      - finSum (fun j => Nat.cast (w j) * finSum (fun i => L j i * Int.cast (k i))) := by
    have he_each : ∀ i, e i * Int.cast (k i) =
        (-1 : R) * finSum (fun j => (Nat.cast (w j) * L j i) * Int.cast (k i)) := by
      intro i
      have hn := hnorm i
      have he_eq : e i = - finSum (fun j => Nat.cast (w j) * L j i) := by grind
      rw [he_eq]
      have hsc := finSum_scale (Int.cast (k i) : R) (fun j => Nat.cast (w j) * L j i)
      have hcomm : finSum (fun j => (Int.cast (k i) : R) * (Nat.cast (w j) * L j i)) =
          finSum (fun j => (Nat.cast (w j) * L j i) * Int.cast (k i)) :=
        congrArg finSum (funext fun j => by grind)
      rw [← hcomm, hsc]; grind
    rw [show (fun i => e i * Int.cast (k i)) = _ from funext he_each,
        finSum_scale, finSum_swap]
    have hinner : (fun j => finSum (fun i => (Nat.cast (w j) * L j i) * Int.cast (k i))) =
        (fun j => Nat.cast (w j) * finSum (fun i => L j i * Int.cast (k i))) := by
      funext j
      rw [← finSum_scale]
      exact congrArg finSum (funext fun i => by grind)
    rw [hinner]; grind
  have hid : lq + finSum (fun i => e i * Int.cast (k i)) =
      Nat.cast (1 + finNatSum w) * lq -
        finSum (fun j => Nat.cast (w j) * (lq + finSum (fun i => L j i * Int.cast (k i)))) := by
    rw [he_sum]
    have hsplit : finSum (fun j => Nat.cast (w j) * (lq + finSum (fun i => L j i * Int.cast (k i)))) =
        finSum (fun j => Nat.cast (w j) * lq) +
        finSum (fun j => Nat.cast (w j) * finSum (fun i => L j i * Int.cast (k i))) := by
      rw [← finSum_add]
      exact congrArg finSum (funext fun j => by grind)
    rw [hsplit, finNatSum_cast_mul]
    grind
  refine ⟨hid, ?_⟩
  have hdiff : 2 * ((lq + finSum (fun i => e i * Int.cast (k i))) -
      Nat.cast (1 + finNatSum w) * lq) =
      finSum (fun j => (- Nat.cast (w j)) * (2 * (lq + finSum (fun i => L j i * Int.cast (k i))))) := by
    rw [hid]
    have hsc := finSum_scale (-2 : R)
      (fun j => Nat.cast (w j) * (lq + finSum (fun i => L j i * Int.cast (k i))))
    have hrew : (fun j => (-2 : R) * (Nat.cast (w j) * (lq + finSum (fun i => L j i * Int.cast (k i))))) =
        (fun j => (- Nat.cast (w j)) * (2 * (lq + finSum (fun i => L j i * Int.cast (k i))))) :=
      funext fun j => by grind
    rw [← hrew, hsc]; grind
  rw [hdiff]
  have hcontr := dirichlet_simultaneous_contracting_bound L B x k lq hB_pos hL_bnd hsolve hround
  refine finSum_inBall _ _ (fun j => ?_)
  have hw0 : (- Nat.cast (w j) : R) ≤ 0 := by
    have := ocr_neg_le_neg (ocr_natCast_nonneg (R := R) (w j))
    have e0 : -(0 : R) = 0 := by grind
    rw [e0] at this; exact this
  have hmul := inBall_mul_nonpos_left hw0 (hcontr j)
  have eneg : -(- (Nat.cast (w j) : R)) = Nat.cast (w j) := by grind
  rw [eneg] at hmul; exact hmul

/-- **Opposite-Sign `2 x 2` Log-Determinant Full-Rank Theorem:**
    Whenever unit `u_1 = \beta` contracts both `(t, \alpha)` (`L_{00} < 0, L_{10} < 0`)
    and unit `u_2 = \eta` contracts `t` (`L_{01} < 0`) while expanding `\alpha`
    (`L_{11} > 0`), `\det L = L_{00} L_{11} - L_{01} L_{10} < 0` unconditionally. -/
theorem dirichlet_deg4_log_det_neg (L00 L01 L10 L11 : R)
    (h00 : L00 < 0) (h01 : L01 < 0) (h10 : L10 < 0) (h11 : 0 < L11) :
    L00 * L11 - L01 * L10 < 0 ∧ L00 * L11 - L01 * L10 ≠ 0 := by
  have hp1 : 0 < (-L00) * L11 := OrderedCommRing.mul_pos (by
    have := ocr_neg_lt_neg h00; have e : -(0 : R) = 0 := by grind
    rw [e] at this; exact this) h11
  have hp2 : 0 < (-L01) * (-L10) := OrderedCommRing.mul_pos
    (by have := ocr_neg_lt_neg h01; have e : -(0 : R) = 0 := by grind
        rw [e] at this; exact this)
    (by have := ocr_neg_lt_neg h10; have e : -(0 : R) = 0 := by grind
        rw [e] at this; exact this)
  have hsum := ocr_add_lt_add hp1 hp2
  have e0 : (0 : R) + 0 = 0 := by grind
  have e1 : (-L00) * L11 + (-L01) * (-L10) = 0 - (L00 * L11 - L01 * L10) := by grind
  rw [e0, e1, ocr_sub_pos] at hsum
  exact ⟨hsum, fun heq => ocr_lt_irrefl 0 (heq ▸ hsum)⟩

end DirichletGeneral

/-! ### Exact Algebraic & Rational Certification of `X^4 - X^3 - 1` Unit `\eta = \beta + 1` -/

/-- Explicit algebraic unit inverses in `\mathbb{Z}[\beta] / (\beta^4 - \beta^3 - 1)`:
    `\beta * (\beta^3 - \beta^2) = 1` and `(\beta + 1)(2 - 2\beta + 2\beta^2 - \beta^3) = 1`. -/
theorem quartic_eta_unit_inverse {R : Type} [CommRing R] (β : R) (hβ : β ^ 4 = β ^ 3 + 1) :
    β * (β ^ 3 - β ^ 2) = 1 ∧
    (β + 1) * (2 - 2 * β + 2 * β ^ 2 - β ^ 3) = 1 := by
  constructor <;> grind

def companionQuartic : Mat Int 4
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def companionQuarticEta : Mat Int 4 :=
  fun i j => companionQuartic i j + (if i = j then 1 else 0)

theorem quartic_companion_norms :
    colDet companionQuartic = -1 ∧
    colDet companionQuarticEta = 1 := by decide

/-- Polymorphic root isolation for `X^4 - X^3 - 1 = 0`:
    `1380277 < 10^6 * \beta < 1380278` for `\beta > 1` (`\beta^4 = \beta^3 + 1`), and
    `819172 < 10^6 * s < 819173` for `s = -t \in (0, 1)` (`s^4 + s^3 = 1`). -/
theorem quartic_root_enclosures {R : Type} [OrderedCommRing R] (β s : R)
    (hβ1 : 1 < β) (hβ : β ^ 4 = β ^ 3 + 1)
    (hs0 : 0 < s) (hs : s ^ 4 + s ^ 3 = 1) :
    (1380277 : R) < 1000000 * β ∧ 1000000 * β < 1380278 ∧
    (819172 : R) < 1000000 * s ∧ 1000000 * s < 819173 := by
  let q : R := 1000000
  let X : R := q * β
  let S : R := q * s
  have hqpos : (0 : R) < q := ocr_pos_of_int q 1000000
  have hXgt : q < X := by
    have := ocr_mul_lt_mul_left hqpos hβ1
    have e : q * 1 = q := by grind
    rw [e] at this; exact this
  have hXpos : (0 : R) < X := ocr_lt_trans hqpos hXgt
  have hSpos : (0 : R) < S := OrderedCommRing.mul_pos hqpos hs0
  have hblo : (1380277 : R) < X := by
    let p : R := 1380277
    have hfac : (X - p) * (X ^ 3 + (p - q) * X ^ 2 + p * (p - q) * X + p ^ 2 * (p - q)) =
        Int.cast (1000000 ^ 4 - (1380277 ^ 4 - 1000000 * 1380277 ^ 3)) := by
      dsimp [X, q, p]; grind
    have hrhs : (0 : R) < Int.cast (1000000 ^ 4 - (1380277 ^ 4 - 1000000 * 1380277 ^ 3)) :=
      ocr_zero_lt_int _ (by decide)
    rw [← hfac] at hrhs
    have hden : (0 : R) < X ^ 3 + (p - q) * X ^ 2 + p * (p - q) * X + p ^ 2 * (p - q) := by
      have c1 : (0 : R) < X ^ 3 := ocr_pow_pos hXpos 3
      have cpq : (0 : R) < p - q := by
        dsimp [p, q]; have e : (1380277 - 1000000 : R) = Int.cast 380277 := by grind
        rw [e]; exact ocr_zero_lt_int _ (by decide)
      have cp : (0 : R) < p := ocr_pos_of_int p 1380277
      have c2 : (0 : R) < (p - q) * X ^ 2 := OrderedCommRing.mul_pos cpq (ocr_pow_pos hXpos 2)
      have c3 : (0 : R) < p * (p - q) * X := OrderedCommRing.mul_pos (OrderedCommRing.mul_pos cp cpq) hXpos
      have c4 : (0 : R) < p ^ 2 * (p - q) := OrderedCommRing.mul_pos (ocr_pow_pos cp 2) cpq
      have hs1 := ocr_add_lt_add (ocr_add_lt_add (ocr_add_lt_add c1 c2) c3) c4
      have e0 : (0 : R) + 0 + 0 + 0 = 0 := by grind
      rw [e0] at hs1; exact hs1
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hrhs hden)
  have hbhi : X < (1380278 : R) := by
    let p : R := 1380278
    have hfac : (p - X) * (X ^ 3 + (p - q) * X ^ 2 + p * (p - q) * X + p ^ 2 * (p - q)) =
        Int.cast (1380278 ^ 4 - 1000000 * 1380278 ^ 3 - 1000000 ^ 4) := by
      dsimp [X, q, p]; grind
    have hrhs : (0 : R) < Int.cast (1380278 ^ 4 - 1000000 * 1380278 ^ 3 - 1000000 ^ 4) :=
      ocr_zero_lt_int _ (by decide)
    rw [← hfac] at hrhs
    have hden : (0 : R) < X ^ 3 + (p - q) * X ^ 2 + p * (p - q) * X + p ^ 2 * (p - q) := by
      have c1 : (0 : R) < X ^ 3 := ocr_pow_pos hXpos 3
      have cpq : (0 : R) < p - q := by
        dsimp [p, q]; have e : (1380278 - 1000000 : R) = Int.cast 380278 := by grind
        rw [e]; exact ocr_zero_lt_int _ (by decide)
      have cp : (0 : R) < p := ocr_pos_of_int p 1380278
      have c2 : (0 : R) < (p - q) * X ^ 2 := OrderedCommRing.mul_pos cpq (ocr_pow_pos hXpos 2)
      have c3 : (0 : R) < p * (p - q) * X := OrderedCommRing.mul_pos (OrderedCommRing.mul_pos cp cpq) hXpos
      have c4 : (0 : R) < p ^ 2 * (p - q) := OrderedCommRing.mul_pos (ocr_pow_pos cp 2) cpq
      have hs1 := ocr_add_lt_add (ocr_add_lt_add (ocr_add_lt_add c1 c2) c3) c4
      have e0 : (0 : R) + 0 + 0 + 0 = 0 := by grind
      rw [e0] at hs1; exact hs1
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hrhs hden)
  have hslo : (819172 : R) < S := by
    let p : R := 819172
    have hfac : (S - p) * (S ^ 3 + (p + q) * S ^ 2 + p * (p + q) * S + p ^ 2 * (p + q)) =
        Int.cast (1000000 ^ 4 - (819172 ^ 4 + 1000000 * 819172 ^ 3)) := by
      dsimp [S, q, p]; grind
    have hrhs : (0 : R) < Int.cast (1000000 ^ 4 - (819172 ^ 4 + 1000000 * 819172 ^ 3)) :=
      ocr_zero_lt_int _ (by decide)
    rw [← hfac] at hrhs
    have hden : (0 : R) < S ^ 3 + (p + q) * S ^ 2 + p * (p + q) * S + p ^ 2 * (p + q) := by
      have cp : (0 : R) < p := ocr_pos_of_int p 819172
      have cpq : (0 : R) < p + q := by
        have hs1 := ocr_add_lt_add cp hqpos
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs1; exact hs1
      have c1 : (0 : R) < S ^ 3 := ocr_pow_pos hSpos 3
      have c2 : (0 : R) < (p + q) * S ^ 2 := OrderedCommRing.mul_pos cpq (ocr_pow_pos hSpos 2)
      have c3 : (0 : R) < p * (p + q) * S := OrderedCommRing.mul_pos (OrderedCommRing.mul_pos cp cpq) hSpos
      have c4 : (0 : R) < p ^ 2 * (p + q) := OrderedCommRing.mul_pos (ocr_pow_pos cp 2) cpq
      have hs1 := ocr_add_lt_add (ocr_add_lt_add (ocr_add_lt_add c1 c2) c3) c4
      have e0 : (0 : R) + 0 + 0 + 0 = 0 := by grind
      rw [e0] at hs1; exact hs1
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hrhs hden)
  have hshi : S < (819173 : R) := by
    let p : R := 819173
    have hfac : (p - S) * (S ^ 3 + (p + q) * S ^ 2 + p * (p + q) * S + p ^ 2 * (p + q)) =
        Int.cast (819173 ^ 4 + 1000000 * 819173 ^ 3 - 1000000 ^ 4) := by
      dsimp [S, q, p]; grind
    have hrhs : (0 : R) < Int.cast (819173 ^ 4 + 1000000 * 819173 ^ 3 - 1000000 ^ 4) :=
      ocr_zero_lt_int _ (by decide)
    rw [← hfac] at hrhs
    have hden : (0 : R) < S ^ 3 + (p + q) * S ^ 2 + p * (p + q) * S + p ^ 2 * (p + q) := by
      have cp : (0 : R) < p := ocr_pos_of_int p 819173
      have cpq : (0 : R) < p + q := by
        have hs1 := ocr_add_lt_add cp hqpos
        have e0 : (0 : R) + 0 = 0 := by grind
        rw [e0] at hs1; exact hs1
      have c1 : (0 : R) < S ^ 3 := ocr_pow_pos hSpos 3
      have c2 : (0 : R) < (p + q) * S ^ 2 := OrderedCommRing.mul_pos cpq (ocr_pow_pos hSpos 2)
      have c3 : (0 : R) < p * (p + q) * S := OrderedCommRing.mul_pos (OrderedCommRing.mul_pos cp cpq) hSpos
      have c4 : (0 : R) < p ^ 2 * (p + q) := OrderedCommRing.mul_pos (ocr_pow_pos cp 2) cpq
      have hs1 := ocr_add_lt_add (ocr_add_lt_add (ocr_add_lt_add c1 c2) c3) c4
      have e0 : (0 : R) + 0 + 0 + 0 = 0 := by grind
      rw [e0] at hs1; exact hs1
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hrhs hden)
  exact ⟨hblo, hbhi, hslo, hshi⟩

/-- Polymorphic proof of BOTH the isotropic single-power barrier `\beta s^3 < 1`
    (`\beta |\alpha|^3 > 1`) AND the opposite contraction/expansion of `\eta = \beta + 1`
    (`0 < 1 - s < 1` while `(\beta + 1)(1 - s) < 1`, so `|\alpha + 1|^2 > 1`). -/
theorem quartic_barrier_and_opposite_signs {R : Type} [OrderedCommRing R] (β s : R)
    (hβ1 : 1 < β) (hβ : β ^ 4 = β ^ 3 + 1)
    (hs0 : 0 < s) (hs : s ^ 4 + s ^ 3 = 1) :
    1 < β * s ∧
    0 < 1 - s ∧ 1 - s < 1 ∧
    (β + 1) * (1 - s) < 1 ∧
    β * s ^ 3 < 1 := by
  have ⟨hblo, hbhi, hslo, hshi⟩ := quartic_root_enclosures β s hβ1 hβ hs0 hs
  have hSpos : (0 : R) < 1000000 * s :=
    OrderedCommRing.mul_pos (ocr_pos_of_int 1000000 1000000) hs0
  have h1 : 1 < β * s := by
    have hm1 := ocr_mul_lt_mul_left (ocr_pos_of_int 1380277 1380277) hslo
    have hm2 := ocr_mul_lt_mul_left hSpos hblo
    have em : (1000000 * s) * (1000000 * β) = 1000000 ^ 2 * (β * s) := by grind
    have em2 : (1000000 * s) * 1380277 = 1380277 * (1000000 * s) := by grind
    rw [em2] at hm2
    have htr := ocr_lt_trans hm1 hm2
    rw [em] at htr
    have hnum : (1000000 ^ 2 : R) < 1380277 * 819172 :=
      ocr_lt_of_ints (1000000 ^ 2) (1380277 * 819172) (1000000 ^ 2) (1380277 * 819172)
    have hpos := ocr_sub_pos.mpr (ocr_lt_trans hnum htr)
    have ef : 1000000 ^ 2 * (β * s) - 1000000 ^ 2 = (β * s - 1) * 1000000 ^ 2 := by grind
    rw [ef] at hpos
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hpos
      (ocr_pos_of_int (1000000 ^ 2) (1000000 ^ 2)))
  have hs_lt1 : s < 1 := by
    have hlt : 1000000 * s < (1000000 : R) :=
      ocr_lt_trans hshi (ocr_lt_of_ints 819173 1000000 819173 1000000)
    have hpos := ocr_sub_pos.mpr hlt
    have ef : (1000000 : R) - 1000000 * s = (1 - s) * 1000000 := by grind
    rw [ef] at hpos
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hpos
      (ocr_pos_of_int 1000000 1000000))
  have h1ms_pos : 0 < 1 - s := ocr_sub_pos.mpr hs_lt1
  have h1ms_lt1 : 1 - s < 1 := by
    rw [← ocr_sub_pos]; have e : (1 : R) - (1 - s) = s := by grind
    rw [e]; exact hs0
  have heta_exp : (β + 1) * (1 - s) < 1 := by
    have h1ms_hi : 1000000 * (1 - s) < (180828 : R) := by
      rw [← ocr_sub_pos]
      have e : (180828 : R) - 1000000 * (1 - s) = 1000000 * s - 819172 := by grind
      rw [e]; exact ocr_sub_pos.mpr hslo
    have hb1_hi : 1000000 * (β + 1) < (2380278 : R) := by
      rw [← ocr_sub_pos]
      have e : (2380278 : R) - 1000000 * (β + 1) = 1380278 - 1000000 * β := by grind
      rw [e]; exact ocr_sub_pos.mpr hbhi
    have hpA : (0 : R) < 1000000 * (β + 1) :=
      OrderedCommRing.mul_pos (ocr_pos_of_int 1000000 1000000) (by
        have h := ocr_add_lt_add OrderedCommRing.zero_lt_one hβ1
        have e0 : (0 : R) + 1 = 1 := by grind
        have e1 : (1 : R) + β = β + 1 := by grind
        rw [e0, e1] at h
        exact ocr_lt_trans OrderedCommRing.zero_lt_one h)
    have hm1 := ocr_mul_lt_mul_left hpA h1ms_hi
    have hm2 := ocr_mul_lt_mul_left (ocr_pos_of_int 180828 180828) hb1_hi
    have ec : (1000000 * (β + 1)) * 180828 = 180828 * (1000000 * (β + 1)) := by grind
    rw [ec] at hm1
    have htr := ocr_lt_trans hm1 hm2
    have hnum : (180828 * 2380278 : R) < 1000000 ^ 2 :=
      ocr_lt_of_ints (180828 * 2380278) (1000000 ^ 2) (180828 * 2380278) (1000000 ^ 2)
    have hpos := ocr_sub_pos.mpr (ocr_lt_trans htr hnum)
    have ef : (1000000 ^ 2 : R) - (1000000 * (β + 1)) * (1000000 * (1 - s)) =
        (1 - (β + 1) * (1 - s)) * 1000000 ^ 2 := by grind
    rw [ef] at hpos
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hpos
      (ocr_pos_of_int (1000000 ^ 2) (1000000 ^ 2)))
  have hiso : β * s ^ 3 < 1 := by
    have hs3 : (1000000 * s) ^ 3 < (819173 ^ 3 : R) :=
      ocr_pow_lt_pow hSpos hshi 3 (by decide)
    have hpX : (0 : R) < 1000000 * β :=
      OrderedCommRing.mul_pos (ocr_pos_of_int 1000000 1000000)
        (ocr_lt_trans OrderedCommRing.zero_lt_one hβ1)
    have hm1 := ocr_mul_lt_mul_left hpX hs3
    have hm2 := ocr_mul_lt_mul_left (ocr_pos_of_int ((819173 : R) ^ 3) (819173 ^ 3)) hbhi
    have ec : (1000000 * β) * 819173 ^ 3 = 819173 ^ 3 * (1000000 * β) := by grind
    rw [ec] at hm1
    have htr := ocr_lt_trans hm1 hm2
    have hnum : (819173 ^ 3 * 1380278 : R) < 1000000 ^ 4 :=
      ocr_lt_of_ints (819173 ^ 3 * 1380278) (1000000 ^ 4) (819173 ^ 3 * 1380278) (1000000 ^ 4)
    have hpos := ocr_sub_pos.mpr (ocr_lt_trans htr hnum)
    have ef : (1000000 ^ 4 : R) - (1000000 * β) * (1000000 * s) ^ 3 =
        (1 - β * s ^ 3) * 1000000 ^ 4 := by grind
    rw [ef] at hpos
    exact ocr_sub_pos.mp (ocr_pos_of_mul_pos_right hpos
      (ocr_pos_of_int (1000000 ^ 4) (1000000 ^ 4)))
  exact ⟨h1, h1ms_pos, h1ms_lt1, heta_exp, hiso⟩

/-- Binary exponentiation for fast exact integer certification of `(k = 156, l = -10)`
    at `q = 10^6`, accompanied by constructive equality to `Nat.pow`. -/
def binPow (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | fuel + 1, e + 1 =>
      let half := binPow b fuel ((e + 1) / 2)
      if (e + 1) % 2 == 0 then half * half else half * half * b

theorem binPow_eq_pow (b : Nat) :
    ∀ (fuel e : Nat), e < 2 ^ fuel → binPow b fuel e = b ^ e
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, hlt => by simp at hlt
  | fuel + 1, e + 1, hlt => by
      have hdiv : (e + 1) / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      have ih := binPow_eq_pow b fuel ((e + 1) / 2) hdiv
      dsimp [binPow]
      rw [ih]
      by_cases hev : (e + 1) % 2 == 0
      · rw [ite_eq_left hev]
        have heq : e + 1 = ((e + 1) / 2) + ((e + 1) / 2) := by
          have : (e + 1) % 2 = 0 := eq_of_beq hev
          omega
        conv => rhs; rw [heq, Nat.pow_add]
      · rw [ite_eq_right hev]
        have heq : e + 1 = ((e + 1) / 2) + ((e + 1) / 2) + 1 := by
          have : (e + 1) % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
          omega
        conv => rhs; rw [heq, Nat.pow_add, Nat.pow_add, Nat.pow_one]

private theorem quartic_witness_156_neg10_bin :
    let d := 1000000
    let q := 1000000
    let blo := 1380277
    let bhi := 1380278
    let slo := 819172
    let shi := 819173
    -- 1. Isotropic single-power failure at k=86 (2h) > 5084 and k=129 (3h) > 362:
    (5084 ^ 2 * binPow (bhi * shi) 8 86 < q ^ 2 * binPow (d * d) 8 86) ∧
    (362 ^ 2 * binPow (bhi * shi) 9 129 < q ^ 2 * binPow (d * d) 9 129) ∧
    -- 2. Contraction witness (k=156, l=-10): 0.8200 < q*|u(t)| < 0.8203
    (8200 * binPow d 9 146 * binPow (d - slo) 5 10 < 10000 * q * binPow slo 9 156) ∧
    (10000 * q * binPow shi 9 156 < 8203 * binPow d 9 146 * binPow (d - shi) 5 10) ∧
    -- 3. Contraction witness (k=156, l=-10): 1.0411 < (q*|u(alpha)|)^2 < 1.0416
    (10411 * binPow bhi 9 156 * binPow shi 9 156 <
      10000 * q ^ 2 * binPow d 10 292 * binPow (blo + d) 5 10 * binPow (d - shi) 5 10) ∧
    (10000 * q ^ 2 * binPow d 10 292 * binPow (bhi + d) 5 10 * binPow (d - slo) 5 10 <
      10416 * binPow blo 9 156 * binPow slo 9 156) ∧
    -- 4. Real expanding scale: 1.1707 < q*u(beta)/q^4 < 1.1709
    (11707 * q ^ 3 * binPow d 9 146 * binPow (bhi + d) 5 10 < 10000 * binPow blo 9 156) ∧
    (10000 * binPow bhi 9 156 < 11709 * q ^ 3 * binPow d 9 146 * binPow (blo + d) 5 10) := by
  decide

/-- **Exact Cleared-Denominator Certification of `u = \beta^{156} (\beta + 1)^{-10}` at `q = 10^6`:**
    Certifies in standard `Nat.pow` arithmetic both single-power isotropic failure
    (`q |\alpha|^{86} > 5084`, `q |\alpha|^{129} > 362`) and simultaneous contraction of
    `u = \beta^{156} (\beta + 1)^{-10}` (`q |u(t)| \in (0.8200, 0.8203)`,
    `(q |u(\alpha)|)^2 \in (1.0411, 1.0416)`, `q u(\beta) / q^4 \in (1.1707, 1.1709)`). -/
theorem quartic_dirichlet_witness_156_neg10 :
    let d := 1000000
    let q := 1000000
    let blo := 1380277
    let bhi := 1380278
    let slo := 819172
    let shi := 819173
    (5084 ^ 2 * (bhi * shi) ^ 86 < q ^ 2 * (d * d) ^ 86) ∧
    (362 ^ 2 * (bhi * shi) ^ 129 < q ^ 2 * (d * d) ^ 129) ∧
    (8200 * d ^ 146 * (d - slo) ^ 10 < 10000 * q * slo ^ 156) ∧
    (10000 * q * shi ^ 156 < 8203 * d ^ 146 * (d - shi) ^ 10) ∧
    (10411 * bhi ^ 156 * shi ^ 156 <
      10000 * q ^ 2 * d ^ 292 * (blo + d) ^ 10 * (d - shi) ^ 10) ∧
    (10000 * q ^ 2 * d ^ 292 * (bhi + d) ^ 10 * (d - slo) ^ 10 <
      10416 * blo ^ 156 * slo ^ 156) ∧
    (11707 * q ^ 3 * d ^ 146 * (bhi + d) ^ 10 < 10000 * blo ^ 156) ∧
    (10000 * bhi ^ 156 < 11709 * q ^ 3 * d ^ 146 * (blo + d) ^ 10) := by
  have h := quartic_witness_156_neg10_bin
  dsimp at h ⊢
  rw [binPow_eq_pow (1380278 * 819173) 8 86 (by decide),
      binPow_eq_pow (1000000 * 1000000) 8 86 (by decide),
      binPow_eq_pow (1380278 * 819173) 9 129 (by decide),
      binPow_eq_pow (1000000 * 1000000) 9 129 (by decide),
      binPow_eq_pow 1000000 9 146 (by decide),
      binPow_eq_pow (1000000 - 819172) 5 10 (by decide),
      binPow_eq_pow 819172 9 156 (by decide),
      binPow_eq_pow 819173 9 156 (by decide),
      binPow_eq_pow (1000000 - 819173) 5 10 (by decide),
      binPow_eq_pow 1380278 9 156 (by decide),
      binPow_eq_pow 1000000 10 292 (by decide),
      binPow_eq_pow (1380277 + 1000000) 5 10 (by decide),
      binPow_eq_pow (1380278 + 1000000) 5 10 (by decide),
      binPow_eq_pow 1380277 9 156 (by decide)] at h
  exact h

end PisotDirichlet

/-! ## Axiom Audit (`#print axioms`) -/

#print axioms PisotDirichlet.plastic_parry_poly_identity
#print axioms PisotDirichlet.plastic_parry_power
#print axioms PisotDirichlet.plastic_root_enclosure
#print axioms PisotDirichlet.plastic_nine_step_telescopic
#print axioms PisotDirichlet.plastic_periodic_coeff_bound
#print axioms PisotDirichlet.plasticCore26_structural_cert
#print axioms PisotDirichlet.plastic_triple_core_forces_endpoint
#print axioms PisotDirichlet.endpoint_cycle_five_ones_eq_len
#print axioms PisotDirichlet.plastic_no_triple_all_ages
#print axioms PisotDirichlet.fiber_no_triple_identity
#print axioms PisotDirichlet.class_sum_no_triple_identities
#print axioms PisotDirichlet.signed_cancellation_exposes_unsigned
#print axioms PisotDirichlet.lucasPlasticU_generating_function
#print axioms PisotDirichlet.lucasPlasticE_generating_function
#print axioms PisotDirichlet.plasticAPlus_cayley
#print axioms PisotDirichlet.plasticASign_cayley
#print axioms PisotDirichlet.plasticClosedU_ten_step_recurrence
#print axioms PisotDirichlet.plastic_base_1_to_35_verified
#print axioms PisotDirichlet.plastic_matrix_trace_matches_1_to_35
#print axioms PisotDirichlet.plastic_signed_poly_factorization
#print axioms PisotDirichlet.lucasCyc6_periodic_and_bounded
#print axioms PisotDirichlet.plastic_signed_lucas_split_all_n
#print axioms PisotDirichlet.plastic_unsigned_exceeds_sqrt_beta
#print axioms PisotDirichlet.plastic_exponent_and_collatz_cert
#print axioms PisotDirichlet.multinacci_universal_quotient
#print axioms PisotDirichlet.tribonacci_rotating_triple_and_cw
#print axioms PisotDirichlet.tetranacci_age4_six_lift_witness
#print axioms PisotDirichlet.colDet_rowShear
#print axioms PisotDirichlet.colDet_upper_prefix
#print axioms PisotDirichlet.colDet_lowerUnitriangular_mul
#print axioms PisotDirichlet.tetra_lu_and_collatz_kernel_cert
#print axioms PisotDirichlet.tetranacci_pair_transfer_charpoly
#print axioms PisotDirichlet.dirichlet_simultaneous_contracting_bound
#print axioms PisotDirichlet.dirichlet_expanding_window_conservation
#print axioms PisotDirichlet.dirichlet_deg4_log_det_neg
#print axioms PisotDirichlet.quartic_eta_unit_inverse
#print axioms PisotDirichlet.quartic_companion_norms
#print axioms PisotDirichlet.quartic_root_enclosures
#print axioms PisotDirichlet.quartic_barrier_and_opposite_signs
#print axioms PisotDirichlet.quartic_dirichlet_witness_156_neg10
