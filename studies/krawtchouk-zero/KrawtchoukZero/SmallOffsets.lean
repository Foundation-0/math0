import KrawtchoukZero.Offset

namespace KrawtchoukZero

theorem coeff_midpoint_eq_zero_iff (A B k : Nat) (hm : A+B = 2*k) :
    coeff A B k = 0 ↔ A % 2 = 1 := by
  let a := A/2
  let b := B/2
  by_cases hp : A % 2 = 1
  · have he := choose_mul_coeff_dual A B k 0 a 1 (by dsimp [a]; omega)
      (by decide) (by omega)
    have hz : reduced k 0 a 1 = 0 := by
      apply sumTo_zero_fun
      intro i _
      rw [choose_eq_zero_of_lt 0 _ (by omega)]
      simp
    rw [hz, Int.mul_zero] at he
    exact ⟨fun _ => hp, fun _ => (Int.mul_eq_zero.mp he).resolve_left
      (choose_ne_zero (A+B) A (by omega))⟩
  · have he := coeff_eq_zero_iff_offset A B k a b 0 0 0
      (by dsimp [a]; omega) (by dsimp [b]; omega) (by decide) (by decide)
      (by dsimp [a,b]; omega)
    have hz : offsetPoly (a : Int) (b : Int) 0 0 0 = 1 := by
      simp [offsetPoly, falling, sumTo, choose_zero_right, Int.pow_zero]
    rw [hz] at he
    exact ⟨fun h => False.elim (by have := he.mp h; contradiction), fun h => False.elim (hp h)⟩

theorem coeff_ne_zero_offset_one (A B k : Nat) (hm : A+B = 2*k+1) :
    coeff A B k ≠ 0 := by
  let a := A/2
  let b := B/2
  intro hz
  by_cases hp : A % 2 = 0
  · have he := (coeff_eq_zero_iff_offset A B k a b 0 0 1
        (by dsimp [a]; omega) (by dsimp [b]; omega) (by decide) (by decide)
        (by dsimp [a,b]; omega)).mp hz
    simp [offsetPoly, falling, sumTo, choose_zero_right, Int.pow_zero] at he
  · have he := (coeff_eq_zero_iff_offset A B k a b 0 1 0
        (by dsimp [a]; omega) (by dsimp [b]; omega) (by decide) (by decide)
        (by dsimp [a,b]; omega)).mp hz
    simp [offsetPoly, falling, sumTo, choose, Int.pow_zero] at he

theorem coeff_offset_two_eq_zero_iff (A B k : Nat) (hm : A+B = 2*k+2) :
    coeff A B k = 0 ↔ A = B ∧ A % 2 = 0 := by
  let a := A/2
  let b := B/2
  by_cases hp : A % 2 = 0
  · have he := coeff_eq_zero_iff_offset A B k a b 1 0 0
      (by dsimp [a]; omega) (by dsimp [b]; omega) (by decide) (by decide)
      (by dsimp [a,b]; omega)
    rw [he]
    simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero, hp]
    dsimp [a,b]
    omega
  · have he := coeff_eq_zero_iff_offset A B k a b 0 1 1
      (by dsimp [a]; omega) (by dsimp [b]; omega) (by decide) (by decide)
      (by dsimp [a,b]; omega)
    rw [he]
    simp [offsetPoly, falling, sumTo, choose, Int.pow_zero, hp]

theorem coeff_ne_zero_offset_two (A B k : Nat) (hm : A+B = 2*k+2) (h : A ≠ B) :
    coeff A B k ≠ 0 := fun hz => h ((coeff_offset_two_eq_zero_iff A B k hm).mp hz).1

theorem coeff_ne_zero_offset_two_ordered (A B k : Nat) (hm : A+B = 2*k+2) (h : A ≤ k) :
    coeff A B k ≠ 0 := coeff_ne_zero_offset_two A B k hm (by omega)

/-- The four conics, expressed using S=A+B and d=B-A. -/
def C4 (A B : Int) : Int := (A+B+1)^2 - 2*(B-A)^2 - 1
def C5 (A B : Int) : Int := 5*A^2 - 10*A*B + B^2 - 4*B + 3
def C6 (A B : Int) : Int := 3*(A+B+1)^2 - 4*(B-A)^2 - 11
def C6odd (A B : Int) : Int := (A+B+1)^2 - 4*(B-A)^2 - 9
def C8 (A B : Int) : Int := (A+B+1)^2 - 2*(B-A)^2 - 17

theorem offset_three_even (a b : Int) : offsetPoly a b 3 0 1 = 2*b - 6*a := by
  simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero]
  grind

theorem offset_four_even (a b : Int) : offsetPoly a b 4 0 2 = -C4 (2*a) (2*b) := by
  simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero, C4]
  grind

theorem offset_five_even (a b : Int) : offsetPoly a b 5 0 2 = C5 (2*a) (2*b+1) := by
  simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero, C5]
  grind

theorem offset_six_even (a b : Int) :
    offsetPoly a b 6 0 3 = (2*a - 2*b) * C6 (2*a) (2*b) := by
  simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero, C6]
  grind

theorem offset_six_odd (a b : Int) :
    offsetPoly a b 6 1 2 = -2 * C6odd (2*a+1) (2*b+1) := by
  simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero, C6odd]
  grind

theorem offset_eight_odd (a b : Int) :
    offsetPoly a b 8 1 3 = 8 * ((2*a+1) - (2*b+1)) * C8 (2*a+1) (2*b+1) := by
  simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero, C8]
  grind

theorem C6odd_ne_zero_ordered (A B k : Nat) (hm : A+B = 2*k+6) (hk : A ≤ k) :
    C6odd (A : Int) (B : Int) ≠ 0 := by
  intro hz
  let u := (A : Int)+B+1 - 2*((B : Int)-A)
  let v := (A : Int)+B+1 + 2*((B : Int)-A)
  have hv : 9 < v := by dsimp [v]; omega
  have hprod : u*v = 9 := by
    dsimp [C6odd] at hz
    dsimp [u,v]
    grind
  have hu : 0 < u := Int.pos_of_mul_pos_left (by omega : 0 < u*v) (by omega : 0 < v)
  have hle : v ≤ u*v := by
    simpa using Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ u) (by omega : 0 ≤ v)
  omega

theorem coeff_ne_zero_offset_six_odd (A B k : Nat) (hm : A+B = 2*k+6)
    (hk : A ≤ k) (hp : A % 2 = 1) : coeff A B k ≠ 0 := by
  let a := A/2
  let b := B/2
  have hA : A = 2*a+1 := by dsimp [a]; omega
  have hB : B = 2*b+1 := by dsimp [b]; omega
  intro hz
  have he := (coeff_eq_zero_iff_offset A B k a b 2 1 1 hA hB (by decide) (by decide)
    (by omega)).mp hz
  change offsetPoly (a : Int) (b : Int) 6 1 2 = 0 at he
  rw [offset_six_odd] at he
  have hC : C6odd (2*(a : Int)+1) (2*(b : Int)+1) = 0 :=
    (Int.mul_eq_zero.mp he).resolve_left (by decide)
  apply C6odd_ne_zero_ordered A B k hm hk
  simpa [hA, hB, Int.natCast_add, Int.natCast_mul,
    Int.natCast_one] using hC

end KrawtchoukZero
