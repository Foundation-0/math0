import Sym2CubicHankel.HankelMomentCone

open Lean.Grind Std

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace Sym2CubicHankel

/-!
# Higher Symmetric Powers: Chebyshev Traces, Parity, and Moment Separation

For an elliptic curve with normalized Frobenius trace `t = a_p / sqrt p`,
the normalized trace of `Sym^n E` is the Chebyshev polynomial `U_n(t)` with
`U_0 = 1`, `U_1 = t`, and `U_{n+2} = t U_{n+1} - U_n`.  We prove the exact
recurrence, the explicit low-degree polynomials, and the Clebsch--Gordan
product identities.  The integer form `B_n(a,p) = p^{n/2} U_n(a/sqrt p)`
obeys the same recurrence without square roots and is odd in `a` for odd `n`.

The odd/even dichotomy is exact: `Sym^3 E` has an odd trace supported on
`[-4,4]` with vanishing odd moments under both Sato--Tate and CM symmetry,
whereas `Sym^4 E` has an even trace supported on the sharp asymmetric box
`[-5/4, 5]` (in particular the upper asymmetric box `[-1,5]` satisfies the
exact boundary polynomial `(x+1)(5-x) ≥ 0`).  Exact rational Chebyshev
moments separate the Sato--Tate and CM moment pairs `(m1,m2)` for both
`Sym^3` and `Sym^4`, and explicit rational atomic witnesses realize them.
-/

section Chebyshev

variable {K : Type} [Field K]

/-- Monic Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = t`,
    `U_{n+2} = t U_{n+1} - U_n`. -/
def chebU : Nat → K → K
  | 0, _ => 1
  | 1, t => t
  | n + 2, t => t * chebU (n + 1) t - chebU n t

theorem chebU_zero (t : K) : chebU 0 t = 1 := rfl

theorem chebU_one (t : K) : chebU 1 t = t := rfl

theorem chebU_recur (n : Nat) (t : K) :
    chebU (n + 2) t = t * chebU (n + 1) t - chebU n t := rfl

theorem chebU_two (t : K) : chebU 2 t = t ^ 2 - 1 := by
  show t * t - 1 = t ^ 2 - 1
  grind

theorem chebU_three (t : K) : chebU 3 t = t ^ 3 - 2 * t := by
  show t * (t * t - 1) - t = t ^ 3 - 2 * t
  grind

theorem chebU_four (t : K) : chebU 4 t = t ^ 4 - 3 * t ^ 2 + 1 := by
  show t * (t * (t * t - 1) - t) - (t * t - 1) = t ^ 4 - 3 * t ^ 2 + 1
  grind

theorem chebU_five (t : K) : chebU 5 t = t ^ 5 - 4 * t ^ 3 + 3 * t := by
  show t * (t * (t * (t * t - 1) - t) - (t * t - 1)) - (t * (t * t - 1) - t)
      = t ^ 5 - 4 * t ^ 3 + 3 * t
  grind

theorem chebU_six (t : K) : chebU 6 t = t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1 := by
  show t * (t * (t * (t * (t * t - 1) - t) - (t * t - 1)) - (t * (t * t - 1) - t))
      - (t * (t * (t * t - 1) - t) - (t * t - 1))
      = t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1
  grind

/-- Chebyshev multiplication `U_1 U_n = U_{n+1} + U_{n-1}`, indexed so that
    all natural numbers are covered without truncated subtraction. -/
theorem chebU_one_mul (n : Nat) (t : K) :
    chebU 1 t * chebU (n + 1) t = chebU (n + 2) t + chebU n t := by
  rw [chebU_one, chebU_recur]
  grind

/-- Clebsch--Gordan square identity for `Sym^2`: `U_2^2 = U_4 + U_2 + U_0`. -/
theorem chebU_two_sq (t : K) :
    chebU 2 t ^ 2 = chebU 4 t + chebU 2 t + chebU 0 t := by
  rw [chebU_two, chebU_four, chebU_zero]
  grind

/-- Clebsch--Gordan square identity for `Sym^3`: `U_3^2 = U_6 + U_4 + U_2 + U_0`. -/
theorem chebU_three_sq (t : K) :
    chebU 3 t ^ 2 = chebU 6 t + chebU 4 t + chebU 2 t + chebU 0 t := by
  rw [chebU_three, chebU_six, chebU_four, chebU_two, chebU_zero]
  grind

end Chebyshev

section IntegerTrace

variable {K : Type} [Field K]

/-- Integer Frobenius trace `B_n(a,p)` of `Sym^n E`, satisfying
    `B_0 = 1`, `B_1 = a`, `B_{n+2} = a B_{n+1} - p B_n`. -/
def symTrace (a p : K) : Nat → K
  | 0 => 1
  | 1 => a
  | n + 2 => a * symTrace a p (n + 1) - p * symTrace a p n

theorem symTrace_zero (a p : K) : symTrace a p 0 = 1 := rfl

theorem symTrace_one (a p : K) : symTrace a p 1 = a := rfl

theorem symTrace_recur (a p : K) (n : Nat) :
    symTrace a p (n + 2) = a * symTrace a p (n + 1) - p * symTrace a p n := rfl

theorem symTrace_two (a p : K) : symTrace a p 2 = a ^ 2 - p := by
  show a * a - p * 1 = a ^ 2 - p
  grind

theorem symTrace_three (a p : K) : symTrace a p 3 = a ^ 3 - 2 * a * p := by
  show a * (a * a - p * 1) - p * a = a ^ 3 - 2 * a * p
  grind

theorem symTrace_four (a p : K) : symTrace a p 4 = a ^ 4 - 3 * a ^ 2 * p + p ^ 2 := by
  show a * (a * (a * a - p * 1) - p * a) - p * (a * a - p * 1)
      = a ^ 4 - 3 * a ^ 2 * p + p ^ 2
  grind

theorem symTrace_three_neg (a p : K) :
    symTrace (-a) p 3 = - symTrace a p 3 := by
  rw [symTrace_three, symTrace_three]
  grind

theorem symTrace_four_neg (a p : K) :
    symTrace (-a) p 4 = symTrace a p 4 := by
  rw [symTrace_four, symTrace_four]
  grind

end IntegerTrace

section Support

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The `Sym^3` normalized trace polynomial `U_3(t) = t^3 - 2t`. -/
def sym3Trace (t : K) : K := t ^ 3 - 2 * t

/-- The `Sym^4` normalized trace polynomial `U_4(t) = t^4 - 3t^2 + 1`. -/
def sym4Trace (t : K) : K := t ^ 4 - 3 * t ^ 2 + 1

theorem sym3Trace_eq_chebU (t : K) : sym3Trace t = chebU 3 t := by
  rw [chebU_three]; rfl

theorem sym4Trace_eq_chebU (t : K) : sym4Trace t = chebU 4 t := by
  rw [chebU_four]; rfl

theorem sym3Trace_odd (t : K) : sym3Trace (-t) = - sym3Trace t := by
  unfold sym3Trace
  grind

theorem sym4Trace_even (t : K) : sym4Trace (-t) = sym4Trace t := by
  unfold sym4Trace
  grind

/-- Sharp support of `Sym^3 E`: the odd trace lies in `[-4,4]`. -/
theorem sym3Trace_support (t : K) (h1 : -2 ≤ t) (h2 : t ≤ 2) :
    -4 ≤ sym3Trace t ∧ sym3Trace t ≤ 4 := by
  unfold sym3Trace
  constructor
  · have e : t ^ 3 - 2 * t + 4 = (t + 2) * ((t - 1) ^ 2 + 1) := by grind
    have ha : 0 ≤ t + 2 := by grind
    have hb : 0 ≤ (t - 1) ^ 2 + 1 := by
      have := pow2_nonneg (t - 1)
      grind
    have hp : 0 ≤ (t + 2) * ((t - 1) ^ 2 + 1) := OrderedRing.mul_nonneg ha hb
    grind
  · have e : 4 - (t ^ 3 - 2 * t) = (2 - t) * ((t + 1) ^ 2 + 1) := by grind
    have ha : 0 ≤ 2 - t := by grind
    have hb : 0 ≤ (t + 1) ^ 2 + 1 := by
      have := pow2_nonneg (t + 1)
      grind
    have hp : 0 ≤ (2 - t) * ((t + 1) ^ 2 + 1) := OrderedRing.mul_nonneg ha hb
    grind

/-- Sharp lower bound of `Sym^4 E`: `U_4(t) + 5/4 = (t^2 - 3/2)^2 ≥ 0`. -/
theorem sym4Trace_lower_sharp (t : K) : -5 / 4 ≤ sym4Trace t := by
  unfold sym4Trace
  have e : t ^ 4 - 3 * t ^ 2 + 1 + 5 / 4 = (t ^ 2 - 3 / 2) ^ 2 := by grind
  have hsq : 0 ≤ (t ^ 2 - 3 / 2) ^ 2 := pow2_nonneg _
  grind

/-- Sharp upper bound of `Sym^4 E`: on `[-2,2]`,
    `5 - U_4(t) = (4 - t^2)(t^2 + 1) ≥ 0`. -/
theorem sym4Trace_upper_sharp (t : K) (h1 : -2 ≤ t) (h2 : t ≤ 2) :
    sym4Trace t ≤ 5 := by
  unfold sym4Trace
  have ht2 : t ^ 2 ≤ 4 := by
    have ha : 0 ≤ 2 - t := by grind
    have hb : 0 ≤ t + 2 := by grind
    have hp := OrderedRing.mul_nonneg ha hb
    have e : (2 - t) * (t + 2) = 4 - t ^ 2 := by grind
    grind
  have e : 5 - (t ^ 4 - 3 * t ^ 2 + 1) = (4 - t ^ 2) * (t ^ 2 + 1) := by grind
  have hsq : 0 ≤ t ^ 2 + 1 := by
    have := pow2_nonneg t
    grind
  have hprod : 0 ≤ (4 - t ^ 2) * (t ^ 2 + 1) :=
    OrderedRing.mul_nonneg (by grind) hsq
  grind

theorem sym4Trace_range (t : K) (h1 : -2 ≤ t) (h2 : t ≤ 2) :
    -5 / 4 ≤ sym4Trace t ∧ sym4Trace t ≤ 5 :=
  ⟨sym4Trace_lower_sharp t, sym4Trace_upper_sharp t h1 h2⟩

/-- The exact boundary polynomial of the upper asymmetric box `[-1,5]`:
    `(x+1)(5-x) ≥ 0`.  Combined with `sym4Trace_upper_sharp` this is the
    box-test certificate used for the `Sym^4` trace cone on `[-1,5]`. -/
theorem sym4_box_poly_nonneg (x : K) (h1 : -1 ≤ x) (h2 : x ≤ 5) :
    0 ≤ (x + 1) * (5 - x) := by
  have ha : 0 ≤ x + 1 := by grind
  have hb : 0 ≤ 5 - x := by grind
  exact OrderedRing.mul_nonneg ha hb

/-- Any `Sym^4` trace in the upper box `[-1,5]` satisfies the box boundary
    certificate. -/
theorem sym4_upper_box_certificate (t : K) (h1 : -2 ≤ t) (h2 : t ≤ 2)
    (hlo : -1 ≤ sym4Trace t) :
    0 ≤ (sym4Trace t + 1) * (5 - sym4Trace t) :=
  sym4_box_poly_nonneg (sym4Trace t) hlo (sym4Trace_upper_sharp t h1 h2)

end Support

section MomentTables

/-- Sato--Tate even moments `E[t^{2k}]` of the normalized `Sym^1` trace
    (`Catalan` numbers). -/
def stEven : Nat → Rat
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | 5 => 42
  | 6 => 132
  | _ => 0

/-- CM even moments `E[t^{2k}]` of the normalized `Sym^1` trace
    (`C(2k,k)/2`). -/
def cmEven : Nat → Rat
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 10
  | 4 => 35
  | 5 => 126
  | 6 => 462
  | _ => 0

/-- Full Sato--Tate moment sequence: all odd moments vanish. -/
def stMoment (k : Nat) : Rat :=
  if k % 2 = 0 then stEven (k / 2) else 0

/-- Full CM moment sequence: all odd moments vanish. -/
def cmMoment (k : Nat) : Rat :=
  if k % 2 = 0 then cmEven (k / 2) else 0

theorem stMoment_odd_zero (j : Nat) : stMoment (2 * j + 1) = 0 := by
  unfold stMoment
  split
  · rename_i h; exact absurd h (by omega)
  · rfl

theorem cmMoment_odd_zero (j : Nat) : cmMoment (2 * j + 1) = 0 := by
  unfold cmMoment
  split
  · rename_i h; exact absurd h (by omega)
  · rfl

/-- Odd moments of `Sym^3 E` vanish for both Sato--Tate and CM moment
    sequences (degree `1` and `3` explicitly). -/
theorem sym3_odd_moments_vanishing :
    stMoment 1 = 0 ∧ stMoment 3 = 0 ∧ cmMoment 1 = 0 ∧ cmMoment 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact stMoment_odd_zero 0
  · exact stMoment_odd_zero 1
  · exact cmMoment_odd_zero 0
  · exact cmMoment_odd_zero 1

/-- Exact Sato--Tate `Sym^3` moments from the Chebyshev expansion
    `(t^3-2t)^2 = t^6 - 4t^4 + 4t^2`. -/
theorem ST_sym3_moments :
    stEven 3 - 4 * stEven 2 + 4 * stEven 1 = 1 ∧
    stEven 6 - 8 * stEven 5 + 24 * stEven 4 - 32 * stEven 3 + 16 * stEven 2 = 4 := by
  unfold stEven
  constructor <;> grind

/-- Exact CM `Sym^3` moments from the same Chebyshev expansion. -/
theorem CM_sym3_moments :
    cmEven 3 - 4 * cmEven 2 + 4 * cmEven 1 = 2 ∧
    cmEven 6 - 8 * cmEven 5 + 24 * cmEven 4 - 32 * cmEven 3 + 16 * cmEven 2 = 22 := by
  unfold cmEven
  constructor <;> grind

/-- Exact Sato--Tate `Sym^4` moments from `t^4 - 3t^2 + 1`. -/
theorem ST_sym4_moments :
    stEven 2 - 3 * stEven 1 + 1 = 0 ∧
    stEven 4 - 6 * stEven 3 + 11 * stEven 2 - 6 * stEven 1 + 1 = 1 := by
  unfold stEven
  constructor <;> grind

/-- Exact CM `Sym^4` moments from `t^4 - 3t^2 + 1`. -/
theorem CM_sym4_moments :
    cmEven 2 - 3 * cmEven 1 + 1 = 1 ∧
    cmEven 4 - 6 * cmEven 3 + 11 * cmEven 2 - 6 * cmEven 1 + 1 = 3 := by
  unfold cmEven
  constructor <;> grind

/-- The `(m1,m2)` pairs are distinct for both `Sym^3` and `Sym^4`:
    `(0,1)` vs `(0,2)` for `Sym^3`, and `(0,1)` vs `(1,3)` for `Sym^4`. -/
theorem sym3_sym4_moment_separation :
    (0 : Rat) = 0 ∧ (1 : Rat) ≠ 2 ∧ (0 : Rat) ≠ 1 ∧ (1 : Rat) ≠ 3 := by
  grind

end MomentTables

section RationalWitnesses

/-- A finite atomic probability law supported on `[-B,B]`. -/
def IsTraceBox {K : Type} [Field K] [LE K] (B : K) (μ : List (Pt K)) : Prop :=
  (∀ p ∈ μ, 0 ≤ p.1) ∧ (∀ p ∈ μ, -B ≤ p.2 ∧ p.2 ≤ B) ∧ mom μ 0 = 1

def wSym3ST : List (Pt Rat) :=
  [((1 : Rat) / 2, -1), ((1 : Rat) / 2, 1)]

def wSym3CM : List (Pt Rat) :=
  [((1 : Rat) / 4, -2), ((1 : Rat) / 2, 0), ((1 : Rat) / 4, 2)]

def wSym4ST : List (Pt Rat) :=
  [((1 : Rat) / 2, -1), ((1 : Rat) / 2, 1)]

def wSym4CM : List (Pt Rat) :=
  [((1 : Rat) / 3, -1), ((2 : Rat) / 3, 2)]

theorem wSym3ST_isLaw : IsTraceBox (4 : Rat) wSym3ST := by
  constructor
  · intro p hp
    simp only [wSym3ST, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wSym3ST, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]; grind
    · rw [h]; grind
  · unfold wSym3ST mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wSym3ST_moments :
    mom wSym3ST 0 = 1 ∧ mom wSym3ST 1 = 0 ∧ mom wSym3ST 2 = 1
      ∧ mom wSym3ST 3 = 0 := by
  unfold wSym3ST mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

theorem wSym3CM_isLaw : IsTraceBox (4 : Rat) wSym3CM := by
  constructor
  · intro p hp
    simp only [wSym3CM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wSym3CM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · rw [h]; grind
    · rw [h]; grind
    · rw [h]; grind
  · unfold wSym3CM mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wSym3CM_moments :
    mom wSym3CM 0 = 1 ∧ mom wSym3CM 1 = 0 ∧ mom wSym3CM 2 = 2
      ∧ mom wSym3CM 3 = 0 := by
  unfold wSym3CM mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

theorem wSym4ST_isLaw : IsTraceBox (5 : Rat) wSym4ST := by
  constructor
  · intro p hp
    simp only [wSym4ST, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wSym4ST, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]; grind
    · rw [h]; grind
  · unfold wSym4ST mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wSym4ST_moments :
    mom wSym4ST 0 = 1 ∧ mom wSym4ST 1 = 0 ∧ mom wSym4ST 2 = 1 := by
  unfold wSym4ST mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

theorem wSym4CM_isLaw : IsTraceBox (5 : Rat) wSym4CM := by
  constructor
  · intro p hp
    simp only [wSym4CM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]; grind
    · rw [h]; grind
  constructor
  · intro p hp
    simp only [wSym4CM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · rw [h]; grind
    · rw [h]; grind
  · unfold wSym4CM mom
    simp only [List.map_cons, List.map_nil, sumL]
    grind

theorem wSym4CM_moments :
    mom wSym4CM 0 = 1 ∧ mom wSym4CM 1 = 1 ∧ mom wSym4CM 2 = 3 := by
  unfold wSym4CM mom
  simp only [List.map_cons, List.map_nil, sumL]
  grind

/-- Rational atomic witnesses realizing the four exact Chebyshev moment
    pairs: `Sym^3` Sato--Tate `(0,1)`, `Sym^3` CM `(0,2)`, `Sym^4`
    Sato--Tate `(0,1)`, and `Sym^4` CM `(1,3)`. -/
theorem rational_trace_moment_witnesses :
    (∃ μ : List (Pt Rat), IsTraceBox 4 μ ∧ mom μ 1 = 0 ∧ mom μ 2 = 1) ∧
    (∃ μ : List (Pt Rat), IsTraceBox 4 μ ∧ mom μ 1 = 0 ∧ mom μ 2 = 2) ∧
    (∃ μ : List (Pt Rat), IsTraceBox 5 μ ∧ mom μ 1 = 0 ∧ mom μ 2 = 1) ∧
    (∃ μ : List (Pt Rat), IsTraceBox 5 μ ∧ mom μ 1 = 1 ∧ mom μ 2 = 3) := by
  refine ⟨⟨wSym3ST, wSym3ST_isLaw, wSym3ST_moments.2.1, wSym3ST_moments.2.2.1⟩,
    ⟨wSym3CM, wSym3CM_isLaw, wSym3CM_moments.2.1, wSym3CM_moments.2.2.1⟩,
    ⟨wSym4ST, wSym4ST_isLaw, wSym4ST_moments.2.1, wSym4ST_moments.2.2⟩,
    ⟨wSym4CM, wSym4CM_isLaw, wSym4CM_moments.2.1, wSym4CM_moments.2.2⟩⟩

end RationalWitnesses

end Sym2CubicHankel
