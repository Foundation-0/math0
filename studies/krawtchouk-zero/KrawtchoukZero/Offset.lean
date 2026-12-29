import KrawtchoukZero.Duality

namespace KrawtchoukZero

private theorem coeff_zero_left (B k : Nat) : coeff 0 B k = (choose B k : Int) := by
  unfold coeff
  rw [sumTo_succ_shift]
  have h : sumTo k (fun i => (-1 : Int)^(i+1) * (choose 0 (i+1) : Int) *
      (choose B (k-(i+1)) : Int)) = 0 := by
    apply sumTo_zero_fun
    intro i _
    simp [choose_zero_succ]
  rw [h]
  simp [choose_zero_right, Int.pow_zero]

private theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ_succ, choose_zero_right, ih, Nat.add_comm]

private theorem coeff_one (A B : Nat) : coeff A B 1 = (B : Int) - A := by
  unfold coeff
  rw [sumTo_succ, sumTo_succ, choose_zero_right, choose_one, choose_one, choose_zero_right]
  simp [sumTo, Int.pow_succ, Int.pow_zero, Int.sub_eq_add_neg]

private theorem coeff_pair (A B k : Nat) :
    coeff (A+1) (B+1) (k+2) = coeff A B (k+2) - coeff A B k := by
  rw [coeff_succ_left, coeff_succ_right, coeff_succ_right]
  change coeff A B (k+2) + coeff A B (k+1) - (coeff A B (k+1) + coeff A B k) = _
  omega

/-- Coefficients of (1-z²)^k (1+z)^m, in parity coordinates. -/
def reduced (k m a p : Nat) : Int :=
  sumTo (a+1) fun i => (-1 : Int)^i * (choose k i : Int) * (choose m (2*(a-i)+p) : Int)

theorem coeff_eq_reduced (k m a p : Nat) (hp : p < 2) :
    coeff k (k+m) (2*a+p) = reduced k m a p := by
  induction k generalizing a with
  | zero =>
    rw [Nat.zero_add, coeff_zero_left, reduced, sumTo_succ_shift]
    have h : sumTo a (fun i => (-1 : Int)^(i+1) * (choose 0 (i+1) : Int) *
        (choose m (2*(a-(i+1))+p) : Int)) = 0 := by
      apply sumTo_zero_fun
      intro i _
      simp [choose_zero_succ]
    rw [h]
    simp [choose_zero_right, Int.pow_zero]
  | succ k ih =>
    cases a with
    | zero =>
      have hp' : p = 0 ∨ p = 1 := by omega
      rcases hp' with rfl | rfl
      · rw [coeff_zero]
        simp [reduced, sumTo, choose_zero_right, Int.pow_zero]
      · rw [coeff_one]
        simp [reduced, sumTo, choose_zero_right, Int.pow_zero, choose_one]
        omega
    | succ a =>
      rw [show k+1+m = (k+m)+1 by omega, show 2*(a+1)+p = (2*a+p)+2 by omega,
        coeff_pair, show (2*a+p)+2 = 2*(a+1)+p by omega, ih (a+1), ih a]
      simp only [reduced, sumTo_succ_shift (a+1)]
      have ht : sumTo (a+1) (fun i => (-1 : Int)^(i+1) * (choose (k+1) (i+1) : Int) *
          (choose m (2*(a+1-(i+1))+p) : Int)) =
        sumTo (a+1) (fun i => (-1 : Int)^(i+1) * (choose k (i+1) : Int) *
          (choose m (2*(a+1-(i+1))+p) : Int)) - reduced k m a p := by
        rw [reduced, Int.sub_eq_add_neg, ← sumTo_neg, ← sumTo_add]
        apply sumTo_congr
        intro i _
        rw [choose_succ_succ, Int.natCast_add, Nat.add_sub_add_right,
          Int.mul_add, Int.add_mul, Int.pow_succ, Int.mul_neg_one, Int.neg_mul, Int.neg_mul, Int.add_comm]
      rw [ht, choose_zero_right, choose_zero_right, Int.add_sub_assoc]
      rfl

/-- Exact duality for k in the lower half, with A = 2a+p, p in {0,1}. -/
theorem choose_mul_coeff_dual (A B k m a p : Nat) (hA : A = 2*a+p)
    (hp : p < 2) (hm : A+B = 2*k+m) :
    (choose (A+B) A : Int) * coeff A B k = (choose (A+B) k : Int) * reduced k m a p := by
  rw [choose_mul_coeff_dual_raw, show A+B-k = k+m by omega, hA, coeff_eq_reduced k m a p hp]

/-- Falling factorial on the integers. -/
def falling (x : Int) : Nat → Int
  | 0 => 1
  | j+1 => x * falling (x-1) j

theorem factorial_split (a j : Nat) (hj : j ≤ a) :
    factorial a = falling (a : Int) j * factorial (a-j) := by
  induction j generalizing a with
  | zero => simp [falling]
  | succ j ih =>
    cases a with
    | zero => omega
    | succ a =>
      simp only [factorial, falling, Int.natCast_succ, Int.add_sub_cancel, Nat.add_sub_add_right]
      rw [Int.mul_assoc, ← ih a (by omega)]

theorem falling_eq_zero_of_lt (a j : Nat) (h : a < j) : falling (a : Int) j = 0 := by
  induction j generalizing a with
  | zero => omega
  | succ j ih =>
    cases a with
    | zero => simp [falling]
    | succ a =>
      simp only [falling, Int.natCast_succ, Int.add_sub_cancel, ih a (by omega), Int.mul_zero]

/-- The parity branch F, in coordinates A=2a+p, B=2b+r, m=2q+p+r. -/
def offsetPoly (a b : Int) (m p q : Nat) : Int :=
  2^q * sumTo (q+1) fun j =>
    (-1 : Int)^j * (choose m (p+2*j) : Int) * falling a j * falling b (q-j)

private theorem sign_reverse (a j : Nat) (hj : j ≤ a) :
    (-1 : Int)^(a-j) = (-1 : Int)^a * (-1 : Int)^j := by
  rw [← Int.pow_add, show a+j = (a-j)+2*j by omega, Int.pow_add, Int.pow_mul]
  simp [Int.one_pow]

private theorem reduced_scale (a b k q p r : Nat) (hr : r < 2) (hk : a+b = k+q) :
    factorial a * factorial b * reduced k (2*q+p+r) a p =
      (-1 : Int)^a * factorial k *
        sumTo (q+1) (fun j => (-1 : Int)^j * (choose (2*q+p+r) (p+2*j) : Int) *
          falling (a : Int) j * falling (b : Int) (q-j)) := by
  let m := 2*q+p+r
  let lhs := fun j => if j ≤ a then
    (-1 : Int)^(a-j) * (choose k (a-j) : Int) * (choose m (p+2*j) : Int) else 0
  let rhs := fun j => (-1 : Int)^j * (choose m (p+2*j) : Int) * falling (a : Int) j *
    falling (b : Int) (q-j)
  have rev : reduced k m a p = sumTo (a+1) lhs := by
    rw [reduced, ← sumTo_reverse a
      (fun i => (-1 : Int)^i * (choose k i : Int) * (choose m (2*(a-i)+p) : Int))]
    apply sumTo_congr
    intro j hj
    dsimp only [lhs]
    rw [ite_eq_left (show j ≤ a by omega), show 2*(a-(a-j))+p = p+2*j by omega]
  change factorial a * factorial b * reduced k m a p =
    (-1 : Int)^a * factorial k * sumTo (q+1) rhs
  rw [rev, ← sumTo_extend (a+1) (max a q + 1) lhs (by omega) (by
        intro j hj _
        exact ite_eq_right (by omega)),
      ← sumTo_extend (q+1) (max a q + 1) rhs (by omega) (by
        intro j hj _
        simp [rhs, choose_eq_zero_of_lt m (p+2*j) (by dsimp [m]; omega)]),
      sumTo_mul, sumTo_mul]
  apply sumTo_congr
  intro j _
  by_cases hq : j ≤ q
  · by_cases ha : j ≤ a
    · by_cases hb : q-j ≤ b
      · have hi : a-j ≤ k := by omega
        have hcomp : k-(a-j) = b-(q-j) := by omega
        have hfac := choose_mul_factorial k (a-j) hi
        rw [hcomp] at hfac
        dsimp only [lhs, rhs]
        rw [ite_eq_left ha, sign_reverse a j ha, factorial_split a j ha, factorial_split b (q-j) hb]
        calc
          _ = ((choose k (a-j) : Int) * (factorial (a-j) * factorial (b-(q-j)))) *
              ((-1 : Int)^a * ((-1 : Int)^j * (choose m (p+2*j) : Int) *
                falling (a : Int) j * falling (b : Int) (q-j))) := by ac_rfl
          _ = _ := by rw [hfac]; ac_rfl
      · simp [lhs, rhs, ha, choose_eq_zero_of_lt k (a-j) (by omega),
          falling_eq_zero_of_lt b (q-j) (by omega)]
    · simp [lhs, rhs, ha, falling_eq_zero_of_lt a j (by omega)]
  · have hz := choose_eq_zero_of_lt m (p+2*j) (by dsimp [m]; omega)
    by_cases ha : j ≤ a <;> simp [lhs, rhs, hz, ha]

/-- Equality with the falling-factorial branch after multiplying out every denominator. -/
theorem coeff_eq_scaled_offset (A B k a b q p r : Nat)
    (hA : A = 2*a+p) (hB : B = 2*b+r) (hp : p < 2) (hr : r < 2)
    (hk : a+b = k+q) :
    2^q * (factorial a * factorial b) * ((choose (A+B) A : Int) * coeff A B k) =
      (choose (A+B) k : Int) * ((-1 : Int)^a * factorial k) *
        offsetPoly (a : Int) (b : Int) (2*q+p+r) p q := by
  rw [choose_mul_coeff_dual A B k (2*q+p+r) a p hA hp (by omega)]
  unfold offsetPoly
  calc
    _ = (choose (A+B) k : Int) * 2^q *
          (factorial a * factorial b * reduced k (2*q+p+r) a p) := by ac_rfl
    _ = _ := by rw [reduced_scale a b k q p r hr hk]; ac_rfl

theorem coeff_eq_zero_iff_offset (A B k a b q p r : Nat)
    (hA : A = 2*a+p) (hB : B = 2*b+r) (hp : p < 2) (hr : r < 2)
    (hk : a+b = k+q) :
    coeff A B k = 0 ↔ offsetPoly (a : Int) (b : Int) (2*q+p+r) p q = 0 := by
  have he := coeff_eq_scaled_offset A B k a b q p r hA hB hp hr hk
  have hA' := choose_ne_zero (A+B) A (by omega)
  have hk' := choose_ne_zero (A+B) k (by omega)
  have hs (n : Nat) : (-1 : Int)^n ≠ 0 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)
  have ht (n : Nat) : (2 : Int)^n ≠ 0 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)
  constructor
  · intro h
    rw [h, Int.mul_zero, Int.mul_zero] at he
    simpa only [Int.mul_eq_zero, hk', hs, factorial_ne_zero, false_or, or_false] using he.symm
  · intro h
    rw [h, Int.mul_zero] at he
    simpa only [Int.mul_eq_zero, hA', ht, factorial_ne_zero, false_or, or_false] using he

end KrawtchoukZero
