import CliffordT.PathSum

/-!
# The amplitude recursion is matrix multiplication

`num` expands the first gate of a list.  This file proves that the result is the ordinary
product of gate matrices: concatenation of lists is a sum over all `2^n` intermediate basis
states, and each single gate has its standard matrix.
-/

namespace CliffordT
open ZOmega

/-- `Σ_{z < N} f z`. -/
def sumBelow : Nat → (Nat → ZOmega) → ZOmega
  | 0, _ => 0
  | k + 1, f => sumBelow k f + f k

theorem sumBelow_add (N f g) :
    sumBelow N (fun z => f z + g z) = sumBelow N f + sumBelow N g := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumBelow, ih]; ac_rfl

theorem sumBelow_mul (N c f) : sumBelow N (fun z => c * f z) = c * sumBelow N f := by
  induction N with
  | zero => exact (mul_zero c).symm
  | succ k ih => simp only [sumBelow, ih, mul_add]

theorem sumBelow_zero {N f} (h : ∀ z, z < N → f z = 0) : sumBelow N f = 0 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [sumBelow, ih (fun z hz => h z (by omega)), h k (by omega)]; rfl

theorem sumBelow_single {x : Nat} (f : Nat → ZOmega) : ∀ {N}, x < N →
    sumBelow N (fun z => (if x = z then 1 else 0) * f z) = f x := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    rw [sumBelow]
    by_cases hk : x = k
    · subst hk
      rw [sumBelow_zero]
      · simp [zero_add, one_mul]
      · intro z hz
        have : ¬ x = z := by omega
        simp [this, zero_mul]
    · rw [ih (by omega)]
      simp [hk, zero_mul, add_zero]

theorem xor_pow_lt {n x w : Nat} (hx : x < 2 ^ n) (hw : w < n) : x ^^^ 2 ^ w < 2 ^ n :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hw)

/-- Concatenation of gate lists is multiplication of `2^n × 2^n` matrices. -/
theorem num_append {n : Nat} (hs : List Gate) (y : Nat) : ∀ (gs : List Gate),
    wellFormed n gs → ∀ x, x < 2 ^ n →
    num (gs ++ hs) x y = sumBelow (2 ^ n) fun z => num gs x z * num hs z y := by
  intro gs
  induction gs with
  | nil => intro _ x hx; exact (sumBelow_single (fun z => num hs z y) hx).symm
  | cons g gs ih =>
    intro hwf x hx
    simp only [wellFormed, List.all_cons, Bool.and_eq_true] at hwf
    have ih := ih hwf.2
    have hv := hwf.1
    cases g <;> simp only [Gate.valid, Gate.wires, List.all_cons, List.all_nil,
      Bool.and_eq_true, Nat.blt_eq] at hv <;> simp only [List.cons_append, num]
    case h w =>
      have hw : w < n := by simpa using hv
      rw [ih _ (setBit_lt hx hw), ih _ (setBit_lt hx hw), ← sumBelow_mul, ← sumBelow_add]
      congr 1; funext z; rw [add_mul, mul_assoc]
    case x w => exact ih _ (xor_pow_lt hx (by simpa using hv))
    case cx c q =>
      split
      · exact ih _ (xor_pow_lt hx hv.1.2.1)
      · exact ih _ hx
    all_goals
      rw [ih _ hx, ← sumBelow_mul]
      congr 1; funext z; rw [mul_assoc]

/-! ## Single-gate matrices, each over `√2^(hCount)` -/

theorem h_entry (w x y : Nat) : num [.h w] x y
    = if setBit x w (y.testBit w) = y then sgn (x.testBit w && y.testBit w) else 0 := by
  have off : ∀ b, y.testBit w ≠ b → ¬ setBit x w b = y := by
    intro b hb h
    apply hb
    rw [← h, testBit_setBit]; simp
  simp only [num]
  cases hy : y.testBit w with
  | false =>
    simp only [off true (by simp [hy]), ite_false, mul_zero, add_zero, Bool.and_false]; rfl
  | true =>
    simp only [off false (by simp [hy]), ite_false, zero_add, Bool.and_true]
    split <;> simp [mul_one, mul_zero]

theorem x_entry (w x y : Nat) : num [.x w] x y = if x ^^^ 2 ^ w = y then 1 else 0 := rfl

theorem cx_entry (c q x y : Nat) : num [.cx c q] x y
    = if (if x.testBit c then x ^^^ 2 ^ q else x) = y then 1 else 0 := rfl

theorem t_entry (w x y : Nat) : num [.t w] x y
    = if x = y then (if x.testBit w then omega else 1) else 0 := by
  simp only [num, phase]
  split <;> split <;> simp [mul_one, mul_zero] <;> rfl

theorem tdg_entry (w x y : Nat) : num [.tdg w] x y
    = if x = y then (if x.testBit w then -(omega ^ 3) else 1) else 0 := by
  simp only [num, phase]
  split <;> split <;> simp [mul_one, mul_zero] <;> rfl

theorem s_entry (w x y : Nat) : num [.s w] x y
    = if x = y then (if x.testBit w then omega ^ 2 else 1) else 0 := by
  simp only [num, phase]
  split <;> split <;> simp [mul_one, mul_zero] <;> rfl

theorem sdg_entry (w x y : Nat) : num [.sdg w] x y
    = if x = y then (if x.testBit w then -(omega ^ 2) else 1) else 0 := by
  simp only [num, phase]
  split <;> split <;> simp [mul_one, mul_zero] <;> rfl

theorem z_entry (w x y : Nat) : num [.z w] x y
    = if x = y then sgn (x.testBit w) else 0 := by
  simp only [num, phase, sgn]
  split <;> split <;> simp [mul_one, mul_zero] <;> rfl

theorem ccz_entry (a b c x y : Nat) : num [.ccz a b c] x y
    = if x = y then sgn (x.testBit a && x.testBit b && x.testBit c) else 0 := by
  simp only [num, phase, sgn]
  split <;> split <;> simp [mul_one, mul_zero] <;> rfl

end CliffordT
