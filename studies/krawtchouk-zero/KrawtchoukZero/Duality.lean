import KrawtchoukZero.Pascal

namespace KrawtchoukZero

theorem choose_eq_zero_of_lt (n j : Nat) (h : n < j) : choose n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => exact choose_zero_succ j
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [choose_succ_succ, ih j (by omega), ih (j+1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ_succ, ih, choose_eq_zero_of_lt n (n+1) (by omega)]

/-- Integer factorial, used to clear denominators. -/
def factorial : Nat → Int
  | 0 => 1
  | n + 1 => ((n : Int) + 1) * factorial n

theorem factorial_ne_zero (n : Nat) : factorial n ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => exact Int.mul_ne_zero (by omega) ih

theorem choose_mul_factorial (n j : Nat) (hj : j ≤ n) :
    (choose n j : Int) * (factorial j * factorial (n-j)) = factorial n := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => simp [choose_zero_right, factorial]
    | succ j =>
      by_cases h : j = n
      · subst j
        simp [choose_self, factorial]
      · have h₁ : j ≤ n := by omega
        have h₂ : j + 1 ≤ n := by omega
        have h₃ : n - j = (n - (j + 1)) + 1 := by omega
        rw [choose_succ_succ, Int.natCast_add, Int.add_mul, Nat.add_sub_add_right]
        calc
          _ = ((j : Int) + 1) * factorial n + (((n - (j+1) : Nat) : Int) + 1) * factorial n := by
            congr 1
            · rw [factorial]
              calc
                _ = ((j : Int) + 1) * ((choose n j : Int) * (factorial j * factorial (n-j))) := by ac_rfl
                _ = _ := by rw [ih j h₁]
            · rw [h₃]
              rw [show factorial (j+1) = ((j : Int) + 1) * factorial j from rfl, show factorial ((n - (j+1)) + 1) = (((n - (j+1) : Nat) : Int) + 1) * factorial (n - (j+1)) from rfl]
              calc
                _ = (((n - (j+1) : Nat) : Int) + 1) *
                    ((choose n (j+1) : Int) * (factorial (j+1) * factorial (n-(j+1)))) := by rw [show factorial (j+1) = ((j : Int) + 1) * factorial j from rfl]; ac_rfl
                _ = _ := by rw [ih (j+1) h₂]
          _ = factorial (n+1) := by
            rw [← Int.add_mul, factorial]
            congr 1
            omega

theorem sumTo_mul (n : Nat) (c : Int) (f : Nat → Int) :
    c * sumTo n f = sumTo n (fun j => c * f j) := by
  induction n with
  | zero => exact Int.mul_zero c
  | succ n ih => rw [sumTo_succ, sumTo_succ, Int.mul_add, ih]

theorem sumTo_extend (l n : Nat) (f : Nat → Int) (hl : l ≤ n)
    (hz : ∀ i, l ≤ i → i < n → f i = 0) : sumTo n f = sumTo l f := by
  induction n with
  | zero =>
    have : l = 0 := by omega
    subst l
    rfl
  | succ n ih =>
    by_cases h : l = n + 1
    · rw [h]
    · rw [sumTo_succ, ih (by omega) (fun i hil hin => hz i hil (by omega)),
        hz n (by omega) (by omega), Int.add_zero]

theorem sumTo_reverse (n : Nat) (f : Nat → Int) :
    sumTo (n+1) (fun i => f (n-i)) = sumTo (n+1) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ_shift (n+1) (fun i => f (n+1-i)), sumTo_succ (n+1) f,
      Nat.sub_zero, Int.add_comm]
    congr 1
    simpa only [Nat.add_sub_add_right] using ih f

private theorem dual_term (A B k j : Nat) (ha : j ≤ A) (hj : j ≤ k) :
    (choose (A+B) A : Int) * (choose A j * (choose B (k-j) : Int)) =
    (choose (A+B) k : Int) * (choose k j * (choose (A+B-k) (A-j) : Int)) := by
  by_cases hb : k-j ≤ B
  · have hk : k ≤ A+B := by omega
    have hc : A-j ≤ A+B-k := by omega
    have hd : (A+B-k)-(A-j) = B-(k-j) := by omega
    let w := factorial j * factorial (A-j) * factorial (k-j) * factorial (B-(k-j))
    have hw : w ≠ 0 := by
      exact Int.mul_ne_zero (Int.mul_ne_zero
        (Int.mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _))
        (factorial_ne_zero _)
    apply Int.eq_of_mul_eq_mul_left hw
    calc
      _ = (choose (A+B) A : Int) *
            ((choose A j : Int) * (factorial j * factorial (A-j))) *
            ((choose B (k-j) : Int) * (factorial (k-j) * factorial (B-(k-j)))) := by
        dsimp only [w]
        ac_rfl
      _ = factorial (A+B) := by
        rw [choose_mul_factorial A j ha, choose_mul_factorial B (k-j) hb, Int.mul_assoc]
        simpa only [Nat.add_sub_cancel_left] using choose_mul_factorial (A+B) A (by omega)
      _ = (choose (A+B) k : Int) *
            ((choose k j : Int) * (factorial j * factorial (k-j))) *
            ((choose (A+B-k) (A-j) : Int) * (factorial (A-j) * factorial (B-(k-j)))) := by
        rw [← hd, choose_mul_factorial k j hj, choose_mul_factorial (A+B-k) (A-j) hc,
          Int.mul_assoc, choose_mul_factorial (A+B) k hk]
      _ = _ := by dsimp only [w]; ac_rfl
  · rw [choose_eq_zero_of_lt B _ (by omega)]
    by_cases hk : k ≤ A+B
    · rw [choose_eq_zero_of_lt (A+B-k) (A-j) (by omega)]
      simp
    · rw [choose_eq_zero_of_lt (A+B) k (by omega)]
      simp

private theorem coeff_truncate (A B k : Nat) :
    coeff A B k =
      sumTo (min A k + 1) (fun j => (-1 : Int)^j * (choose A j : Int) * (choose B (k-j) : Int)) := by
  unfold coeff
  apply sumTo_extend _ _ _ (by omega)
  intro i hi hik
  rw [choose_eq_zero_of_lt A i (by omega)]
  simp

/-- Binomial-weighted duality, before specializing the degree to an offset. -/
theorem choose_mul_coeff_dual_raw (A B k : Nat) :
    (choose (A+B) A : Int) * coeff A B k =
      (choose (A+B) k : Int) * coeff k (A+B-k) A := by
  rw [coeff_truncate A B k, coeff_truncate k (A+B-k) A, Nat.min_comm k A, sumTo_mul, sumTo_mul]
  apply sumTo_congr
  intro j hj
  calc
    _ = (-1 : Int)^j * ((choose (A+B) A : Int) * (choose A j * (choose B (k-j) : Int))) := by ac_rfl
    _ = (-1 : Int)^j * ((choose (A+B) k : Int) * (choose k j * (choose (A+B-k) (A-j) : Int))) := by
      rw [dual_term A B k j (by omega) (by omega)]
    _ = _ := by ac_rfl

/-- Swapping the two binomial factors sends x to -x. -/
theorem coeff_swap (A B k : Nat) : coeff B A k = (-1 : Int)^k * coeff A B k := by
  unfold coeff
  rw [sumTo_mul, ← sumTo_reverse k (fun j => (-1 : Int)^j * (choose B j : Int) * (choose A (k-j) : Int))]
  apply sumTo_congr
  intro j hj
  rw [show k - (k-j) = j by omega]
  have hs : (-1 : Int)^k * (-1 : Int)^j = (-1 : Int)^(k-j) := by
    rw [← Int.pow_add, show k+j = k-j + 2*j by omega, Int.pow_add, Int.pow_mul]
    simp [Int.one_pow]
  calc
    _ = (-1 : Int)^(k-j) * (choose A j * (choose B (k-j) : Int)) := by ac_rfl
    _ = _ := by rw [← hs]; ac_rfl

theorem choose_reflect (n j : Nat) (hj : j ≤ n) : choose n (n-j) = choose n j := by
  have h := choose_mul_factorial n j hj
  have h' := choose_mul_factorial n (n-j) (by omega)
  rw [show n - (n-j) = j by omega, Int.mul_comm (factorial (n-j))] at h'
  have hc := Int.eq_of_mul_eq_mul_left
    (Int.mul_ne_zero (factorial_ne_zero j) (factorial_ne_zero (n-j)))
    (by simpa only [Int.mul_comm (factorial j * factorial (n-j))] using h'.trans h.symm)
  exact Int.ofNat_inj.mp hc

/-- Reflection about the total degree multiplies the coefficient by (-1)^A. -/
theorem coeff_reflect (A B k : Nat) (hk : k ≤ A+B) :
    coeff A B (A+B-k) = (-1 : Int)^A * coeff A B k := by
  let term := fun d j => (-1 : Int)^j * (choose A j : Int) * (choose B (d-j) : Int)
  have cover (d : Nat) : coeff A B d = sumTo (A+1) (fun j => if j ≤ d then term d j else 0) := by
    rw [coeff_truncate]
    let f := fun j => if j ≤ d then term d j else 0
    have h₀ : sumTo (min A d + 1) (term d) = sumTo (min A d + 1) f := by
      apply sumTo_congr
      intro j hj
      exact (ite_eq_left (by omega)).symm
    rw [h₀]
    symm
    exact sumTo_extend _ _ f (by omega) (fun i hi hi' => ite_eq_right (by omega))
  rw [cover (A+B-k), cover k, sumTo_mul, ← sumTo_reverse A
    (fun j => if j ≤ A+B-k then term (A+B-k) j else 0)]
  apply sumTo_congr
  intro j hj
  have hA : j ≤ A := by omega
  have hsign : (-1 : Int)^A * (-1 : Int)^j = (-1 : Int)^(A-j) := by
    rw [← Int.pow_add, show A+j = A-j + 2*j by omega, Int.pow_add, Int.pow_mul]
    simp [Int.one_pow]
  by_cases h₁ : j ≤ k
  · rw [ite_eq_left h₁]
    by_cases h₂ : k-j ≤ B
    · rw [ite_eq_left (show A-j ≤ A+B-k by omega)]
      dsimp [term]
      rw [choose_reflect A j hA, show A+B-k-(A-j) = B-(k-j) by omega,
        choose_reflect B (k-j) h₂, ← hsign]
      ac_rfl
    · rw [ite_eq_right (show ¬ A-j ≤ A+B-k by omega)]
      simp [term, choose_eq_zero_of_lt B (k-j) (by omega)]
  · rw [ite_eq_right h₁, ite_eq_left (show A-j ≤ A+B-k by omega)]
    simp [term, choose_eq_zero_of_lt B (A+B-k-(A-j)) (by omega)]

theorem choose_ne_zero (n j : Nat) (hj : j ≤ n) : (choose n j : Int) ≠ 0 := by
  intro h
  apply factorial_ne_zero n
  simpa only [h, Int.zero_mul] using (choose_mul_factorial n j hj).symm

end KrawtchoukZero
