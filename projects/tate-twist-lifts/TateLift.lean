import Init
namespace TateLift

theorem weaken {p x : Int} {a b : Nat} (h : a ≤ b) (d : p^b ∣ x) : p^a ∣ x := by
  obtain ⟨t, e⟩ := Nat.le.dest h
  rw [← e, Int.pow_add] at d
  exact Int.dvd_trans (Int.dvd_mul_right _ _) d

theorem scale {p x : Int} {a : Nat} (b : Nat) (d : p^a ∣ x) :
    p^(a+b) ∣ p^b*x := by
  rw [Nat.add_comm, Int.pow_add]
  exact Int.mul_dvd_mul_left _ d

def first (p : Int) (d : Nat → Int) (j : Nat) := d (j+2) + p^3*d j

-- The second convolution sampled on one parity, starting at depth 2 or 3.
theorem staircase (p : Int) (f : Nat → Int) (c : Nat)
    (base : p^c ∣ f 0)
    (h : ∀ j : Nat, p^(c+6*j+5) ∣ f (j+1) + p^5*f j) (t : Nat) :
    p^(c+5*t) ∣ f t := by
  induction t with
  | zero => exact base
  | succ j ih =>
    have ord : c+5*j+5 ≤ c+6*j+5 := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right j (by decide)) c) 5
    have e := Int.dvd_sub (weaken ord (h j)) (scale 5 ih)
    rw [Int.add_sub_cancel] at e
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact e

theorem inert (p : Int) (d : Nat → Int)
    (b2 : p^3 ∣ first p d 0) (b3 : p^5 ∣ first p d 1)
    (h : ∀ i : Nat, p^(8+3*i) ∣ first p d (i+2) + p^5*first p d i)
    (t : Nat) :
    p^(3+5*t) ∣ first p d (2*t) ∧ p^(5+5*t) ∣ first p d (2*t+1) := by
  constructor
  · apply staircase p (fun j => first p d (2*j)) 3 b2 _ t
    intro j
    change p^(3+6*j+5) ∣ first p d (2*(j+1)) + p^5*first p d (2*j)
    have z := h (2*j)
    rw [← Nat.mul_assoc] at z
    rw [Nat.mul_succ, Nat.add_right_comm 3]
    exact z
  · apply staircase p (fun j => first p d (2*j+1)) 5 b3 _ t
    intro j
    change p^(5+6*j+5) ∣ first p d (2*(j+1)+1) + p^5*first p d (2*j+1)
    rw [Nat.mul_succ, Nat.add_right_comm (2*j)]
    apply weaken _ (h (2*j+1))
    rw [Nat.mul_succ, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.add_right_comm 8, Nat.add_right_comm 5]
    exact Nat.add_le_add_right (by decide) _

-- Exactness propagates from the first depth where the new source has one spare digit.
theorem sharp (p : Int) (nz : p ≠ 0) (f : Nat → Int) (c : Nat)
    (base : ¬ p^(c+1) ∣ f 0)
    (h : ∀ j : Nat, p^(c+5*j+6) ∣ f (j+1) + p^5*f j) (t : Nat) :
    ¬ p^(c+5*t+1) ∣ f t := by
  induction t with
  | zero => exact base
  | succ j ih =>
    intro e
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_assoc (c+5*j)] at e
    have z := Int.dvd_sub (h j) e
    rw [Int.add_comm, Int.add_sub_cancel, show c+5*j+6 = 5+(c+5*j+1) by
      rw [Nat.add_comm 5, Nat.add_assoc], Int.pow_add p 5] at z
    exact ih ((Int.mul_dvd_mul_iff_left (Int.pow_ne_zero nz)).mp z)

-- A linear filter cancels a varying leading coefficient to quantified precision.
theorem linearLift (p u v x y : Int) (k b t : Nat)
    (cur : p^(b+t+k) ∣ x - p^(b+k)*u)
    (prev : p^(b+t) ∣ y - p^b*v)
    (matchUV : p^t ∣ u-v) :
    p^(b+t+k) ∣ x-p^k*y := by
  have a := Int.dvd_sub cur (scale k prev)
  have b' := scale k (scale b matchUV)
  rw [Nat.add_comm t b] at b'
  rw [← Int.mul_assoc, Int.mul_comm (p^k) (p^b),
      ← Int.pow_add, Int.mul_sub] at b'
  rw [Int.mul_sub, ← Int.mul_assoc (p^k) (p^b), Int.mul_comm (p^k) (p^b), ← Int.pow_add] at a
  have z := Int.dvd_add a b'
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg] at z ⊢
  rw [show x + -(p^(b+k)*u) + (-(p^k*y) + p^(b+k)*v) +
    (p^(b+k)*u + -(p^(b+k)*v)) = x + -(p^k*y) by
      rw [show ∀ i j l m : Int, i + -j + (l + m) + (j + -m) = i + l from by
        intro i j l m
        calc
          _ = (i+l) + ((-j+j)+(m+ -m)) := by ac_rfl
          _ = _ := by rw [Int.add_left_neg, Int.add_right_neg, Int.add_zero, Int.add_zero]]] at z
  exact z


def quad (p a : Int) (k : Nat) (f : Nat → Int) (j : Nat) :=
  f (j+2) - p^k*(a*f (j+1)) + p^(2*k+1)*f j

-- Two annihilated layers plus an arbitrary integral cubic remainder.
theorem cubicStep (p a : Int) (f : Nat → Int) (k c : Nat) (small : k ≤ 2)
    (h : ∀ j : Nat, p^(c+3*j) ∣ f j) (i : Nat) :
    p^(c+3*i+(2*k+1)) ∣ quad p a k f i := by
  apply Int.dvd_add
  · apply Int.dvd_sub
    · apply weaken _ (h (i+2))
      rw [Nat.mul_add, ← Nat.add_assoc c (3*i)]
      exact Nat.add_le_add_left (Nat.le_trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 small) 1) (by decide)) _
    · apply weaken _ (scale k (Int.dvd_mul_of_dvd_right (b := a) (h (i+1))))
      rw [Nat.mul_succ, ← Nat.add_assoc c (3*i), Nat.add_assoc (c+3*i) 3 k]
      apply Nat.add_le_add_left
      rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm 3]
      exact Nat.add_le_add_left (Nat.succ_le_succ small) _
  · exact scale _ (h i)

theorem cubicLoss (p a : Int) (f : Nat → Int)
    (h : ∀ j : Nat, p^(3*j) ∣ f j) (i : Nat) :
    p^(8+3*i) ∣ quad p a 2 (quad p a 1 f) i := by
  have g (j : Nat) : p^(3+3*j) ∣ quad p a 1 f j := by
    have e := cubicStep p a f 1 0 (by decide) (fun l => by rw [Nat.zero_add]; exact h l) j
    rw [Nat.zero_add, Nat.add_comm] at e
    exact e
  have e := cubicStep p a (quad p a 1 f) 2 3 (by decide) g i
  rw [Nat.add_right_comm] at e
  exact e

theorem quadAdd (p a : Int) (f g : Nat → Int) (k i : Nat) :
    quad p a k (fun j => f j + g j) i = quad p a k f i + quad p a k g i := by
  unfold quad
  simp only [Int.mul_add, Int.sub_eq_add_neg, Int.neg_add]
  ac_rfl

theorem twoLayers (p a : Int) (d u v e : Nat → Int)
    (decomp : ∀ j, d j = u j + v j + e j)
    (one : ∀ j, quad p a 1 u j = 0)
    (two : ∀ j, quad p a 2 v j = 0)
    (err : ∀ j : Nat, p^(3*j) ∣ e j) (i : Nat) :
    p^(8+3*i) ∣ quad p a 2 (quad p a 1 d) i := by
  have comm : quad p a 2 (quad p a 1 v) i = quad p a 1 (quad p a 2 v) i := by
    unfold quad
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    ac_rfl
  have row (j : Nat) : quad p a 1 d j = quad p a 1 v j + quad p a 1 e j := by
    calc
      _ = quad p a 1 (fun t => (u t + v t) + e t) j := by
        unfold quad
        rw [decomp, decomp (j+1), decomp j]
      _ = _ := by rw [quadAdd, quadAdd, one, Int.zero_add]
  have reduce : quad p a 2 (quad p a 1 d) i =
      quad p a 2 (quad p a 1 v) i + quad p a 2 (quad p a 1 e) i := by
    rw [← quadAdd]
    change quad p a 2 _ _ = _
    simp only [quad, show ∀ j, d (j+2) - p^1*(a*d (j+1)) + p^(2*1+1)*d j =
      quad p a 1 v j + quad p a 1 e j from row]
  rw [reduce, comm]
  have zero : quad p a 1 (quad p a 2 v) i = 0 := by
    change quad p a 2 v (i+2) - p^1*(a*quad p a 2 v (i+1)) + p^3*quad p a 2 v i = 0
    rw [two, two, two, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.sub_zero, Int.add_zero]
  rw [zero, Int.zero_add]
  exact cubicLoss p a e err i

#print axioms weaken
#print axioms scale
#print axioms staircase
#print axioms inert
#print axioms sharp
#print axioms linearLift
#print axioms cubicStep
#print axioms cubicLoss
#print axioms quadAdd
#print axioms twoLayers
end TateLift
