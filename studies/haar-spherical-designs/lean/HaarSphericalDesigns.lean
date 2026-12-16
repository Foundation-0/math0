import Init

namespace HaarSphericalDesigns

-- Integer arithmetic adapted from this repository’s Coxeter600CellHopfEpiJEPA/Poly.lean.
theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

theorem nat_add_4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, nat_add_left_comm b c d, ← Nat.add_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih, Nat.add_assoc (a * k) (b * k) (a + b), nat_add_left_comm (b * k) a b,
        ← Nat.add_assoc (a * k) a (b * k + b)]

theorem nat_sub_add_right (a b c : Nat) : (a + c) - (b + c) = a - b := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + k + 1) - (b + k + 1) = a - b
    rw [Nat.succ_sub_succ, ih]

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    rename_i m _
    refine ⟨k + 1, ?_⟩
    change m + 1 = a + (k + 1)
    rw [hk, Nat.add_assoc]

def ofPair (a b : Nat) : Int := Int.subNatNat a b

theorem ofPair_zero_right (a : Nat) : ofPair a 0 = Int.ofNat a := by
  change Int.subNatNat a 0 = Int.ofNat a
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem ofPair_zero_left (b : Nat) : ofPair 0 (b + 1) = Int.negSucc b := rfl

theorem ofPair_add_left (a b c : Nat) : ofPair (a + c) (b + c) = ofPair a b := by
  change Int.subNatNat (a + c) (b + c) = Int.subNatNat a b
  unfold Int.subNatNat
  rw [nat_sub_add_right a b c, nat_sub_add_right b a c]

theorem ofPair_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ofPair a b = ofPair c d := by
  have h1 : ofPair a b = ofPair (a + c) (b + c) := (ofPair_add_left a b c).symm
  have h2 : ofPair c d = ofPair (c + a) (d + a) := (ofPair_add_left c d a).symm
  have h3 : a + c = c + a := Nat.add_comm a c
  have h4 : b + c = d + a := by rw [Nat.add_comm b c, ← h, Nat.add_comm a d]
  rw [h1, h2, h3, h4]

def toPair : Int → Nat × Nat
  | Int.ofNat n => (n, 0)
  | Int.negSucc n => (0, n + 1)

theorem ofPair_toPair (x : Int) : ofPair (toPair x).1 (toPair x).2 = x := by
  cases x with
  | ofNat n => exact ofPair_zero_right n
  | negSucc _ => rfl

theorem ofPair_canonical (a b : Nat) :
    (∃ k : Nat, a = b + k ∧ ofPair a b = Int.ofNat k) ∨
    (∃ k : Nat, b = a + (k + 1) ∧ ofPair a b = Int.negSucc k) := by
  rcases Nat.le_total b a with hba | hab
  · rcases nat_exists_add_of_le hba with ⟨k, hk⟩
    refine Or.inl ⟨k, hk, ?_⟩
    rw [← ofPair_zero_right k]
    exact ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_comm])
  · rcases nat_exists_add_of_le hab with ⟨k, hk⟩
    cases k with
    | zero =>
      refine Or.inl ⟨0, ?_, ?_⟩
      · rw [hk, Nat.add_zero]
      · rw [← ofPair_zero_right 0]
        exact ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_zero, Nat.zero_add])
    | succ m =>
      refine Or.inr ⟨m, hk, ?_⟩
      rw [← ofPair_zero_left m]
      exact ofPair_eq_of_cross (by rw [Nat.zero_add, hk])

theorem ofPair_neg (a b : Nat) : -(ofPair a b) = ofPair b a := by
  rcases ofPair_canonical a b with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
  · rw [heq]
    have hr : ofPair b a = ofPair 0 k := ofPair_eq_of_cross (by rw [Nat.zero_add, hk, Nat.add_comm])
    rw [hr]
    cases k <;> rfl
  · rw [heq]
    have hr : ofPair b a = ofPair (k + 1) 0 := ofPair_eq_of_cross (by rw [Nat.add_zero, hk, Nat.add_comm])
    rw [hr, ofPair_zero_right]
    rfl

theorem ofPair_add_canon_ofNat (k1 k2 : Nat) :
    ofPair k1 0 + ofPair k2 0 = ofPair (k1 + k2) 0 := by
  rw [ofPair_zero_right, ofPair_zero_right, ofPair_zero_right]; rfl

theorem ofPair_add_canon_negSucc (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair 0 (k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1)) := by
  rw [ofPair_zero_left, ofPair_zero_left]
  change Int.negSucc (k1 + k2 + 1) = ofPair 0 (k1 + 1 + (k2 + 1))
  rw [← ofPair_zero_left (k1 + k2 + 1)]
  apply ofPair_eq_of_cross
  rw [Nat.zero_add, Nat.zero_add, Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1),
      ← Nat.add_assoc k1 (k2 + 1) 1]
  rfl

theorem ofPair_add_canon_mixed (k1 k2 : Nat) :
    ofPair k1 0 + ofPair 0 (k2 + 1) = ofPair k1 (k2 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

theorem ofPair_add_canon_mixed2 (k1 k2 : Nat) :
    ofPair 0 (k1 + 1) + ofPair k2 0 = ofPair k2 (k1 + 1) := by
  rw [ofPair_zero_right, ofPair_zero_left]; rfl

theorem ofPair_add (a b c d : Nat) : ofPair a b + ofPair c d = ofPair (a + c) (b + d) := by
  rcases ofPair_canonical a b with ⟨k1, hk1, heq1⟩ | ⟨k1, hk1, heq1⟩ <;>
  rcases ofPair_canonical c d with ⟨k2, hk2, heq2⟩ | ⟨k2, hk2, heq2⟩
  · have hr : ofPair (a + c) (b + d) = ofPair (k1 + k2) 0 := ofPair_eq_of_cross (by
      rw [Nat.add_zero, hk1, hk2, nat_add_4, Nat.add_comm (b + d) (k1 + k2)])
    rw [heq1, heq2, ← ofPair_zero_right k1, ← ofPair_zero_right k2, ofPair_add_canon_ofNat, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair k1 (k2 + 1) := ofPair_eq_of_cross (by
      rw [hk1, hk2, Nat.add_assoc b k1 c, nat_add_left_comm b k1 c,
          Nat.add_assoc k1 (b + c) (k2 + 1), Nat.add_assoc b c (k2 + 1)])
    rw [heq1, heq2, ← ofPair_zero_right k1, ← ofPair_zero_left k2, ofPair_add_canon_mixed, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair k2 (k1 + 1) := ofPair_eq_of_cross (by
      rw [hk1, hk2]
      calc
        (a + (d + k2)) + (k1 + 1) = ((a + d) + k2) + (k1 + 1) := by rw [Nat.add_assoc a d k2]
        _ = (a + d) + (k2 + (k1 + 1)) := Nat.add_assoc (a + d) k2 (k1 + 1)
        _ = (a + d) + ((k1 + 1) + k2) := by rw [Nat.add_comm k2 (k1 + 1)]
        _ = ((a + d) + (k1 + 1)) + k2 := (Nat.add_assoc (a + d) (k1 + 1) k2).symm
        _ = k2 + ((a + d) + (k1 + 1)) := Nat.add_comm _ k2
        _ = k2 + (a + (d + (k1 + 1))) := by rw [Nat.add_assoc a d (k1 + 1)]
        _ = k2 + (a + ((k1 + 1) + d)) := by rw [Nat.add_comm d (k1 + 1)]
        _ = k2 + ((a + (k1 + 1)) + d) := by rw [Nat.add_assoc a (k1 + 1) d])
    rw [heq1, heq2, ← ofPair_zero_left k1, ← ofPair_zero_right k2, ofPair_add_canon_mixed2, hr]
  · have hr : ofPair (a + c) (b + d) = ofPair 0 (k1 + 1 + (k2 + 1)) := ofPair_eq_of_cross (by
      rw [Nat.zero_add, hk1, hk2, nat_add_4])
    rw [heq1, heq2, ← ofPair_zero_left k1, ← ofPair_zero_left k2, ofPair_add_canon_negSucc, hr]

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_add, Nat.add_comm, Nat.add_comm (toPair x).2]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ← ofPair_toPair z]
  rw [ofPair_add, ofPair_add, ofPair_add, ofPair_add, Nat.add_assoc, Nat.add_assoc]

theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← int_add_assoc, int_add_comm a b, int_add_assoc]

theorem int_zero_add (x : Int) : (0 : Int) + x = x := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, hz, ofPair_add, Nat.zero_add, Nat.zero_add]

theorem int_add_zero (x : Int) : x + (0 : Int) = x := by
  rw [int_add_comm, int_zero_add]

theorem int_add_left_neg (x : Int) : -x + x = (0 : Int) := by
  have hz : (0 : Int) = ofPair 0 0 := (ofPair_zero_right 0).symm
  rw [← ofPair_toPair x, ofPair_neg, ofPair_add, hz]
  apply ofPair_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem int_add_right_neg (x : Int) : x + -x = (0 : Int) := by
  rw [int_add_comm, int_add_left_neg]

theorem int_neg_neg (x : Int) : -(-x) = x := by
  rw [← ofPair_toPair x, ofPair_neg, ofPair_neg]

theorem int_neg_add (x y : Int) : -(x + y) = -x + -y := by
  rw [← ofPair_toPair x, ← ofPair_toPair y, ofPair_add, ofPair_neg, ofPair_neg, ofPair_neg, ofPair_add]

theorem int_negOfNat_eq (n : Nat) : Int.negOfNat n = ofPair 0 n := by
  cases n <;> rfl

theorem int_neg_ofNat (n : Nat) : -(Int.ofNat n) = ofPair 0 n := by
  rw [← ofPair_zero_right n, ofPair_neg]

theorem int_zero_mul (x : Int) : (0 : Int) * x = (0 : Int) := by
  cases x with
  | ofNat n => change Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl

theorem int_neg_zero : -(0 : Int) = (0 : Int) := rfl

theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero =>
      have hz : -(Int.ofNat 0) = Int.ofNat 0 := rfl
      rw [hz]
      change (0 : Int) * y = -((0 : Int) * y)
      rw [int_zero_mul, int_neg_zero]
    | succ a' =>
      cases y with
      | ofNat b =>
        change Int.negOfNat ((a' + 1) * b) = -(Int.ofNat ((a' + 1) * b))
        rw [int_negOfNat_eq, int_neg_ofNat]
      | negSucc b =>
        change Int.ofNat ((a' + 1) * (b + 1)) = -(Int.negOfNat ((a' + 1) * (b + 1)))
        rw [int_negOfNat_eq, ofPair_neg, ofPair_zero_right]
  | negSucc a =>
    cases y with
    | ofNat b =>
      change Int.ofNat ((a + 1) * b) = -(Int.negOfNat ((a + 1) * b))
      rw [int_negOfNat_eq, ofPair_neg, ofPair_zero_right]
    | negSucc b =>
      change Int.negOfNat ((a + 1) * (b + 1)) = -(Int.ofNat ((a + 1) * (b + 1)))
      rw [int_negOfNat_eq, int_neg_ofNat]

theorem int_mul_comm (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.negOfNat (_ * _) = Int.negOfNat (_ * _); rw [Nat.mul_comm]
  · change Int.ofNat (_ * _) = Int.ofNat (_ * _); rw [Nat.mul_comm]

theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

theorem int_mul_zero (x : Int) : x * (0 : Int) = (0 : Int) := by
  rw [int_mul_comm, int_zero_mul]

theorem int_one_mul (x : Int) : (1 : Int) * x = x := by
  cases x with
  | ofNat n => change Int.ofNat (1 * n) = Int.ofNat n; rw [Nat.one_mul]
  | negSucc n => change Int.negOfNat (1 * (n + 1)) = Int.negSucc n; rw [Nat.one_mul]; rfl

theorem int_mul_one (x : Int) : x * (1 : Int) = x := by
  rw [int_mul_comm, int_one_mul]

theorem int_ofNat_succ_mul (k : Nat) (x : Int) :
    Int.ofNat (k + 1) * x = Int.ofNat k * x + x := by
  cases x with
  | ofNat b =>
    change Int.ofNat ((k + 1) * b) = Int.ofNat (k * b) + Int.ofNat b
    rw [nat_add_mul, Nat.one_mul]; rfl
  | negSucc b =>
    change Int.negOfNat ((k + 1) * (b + 1)) = Int.negOfNat (k * (b + 1)) + Int.negSucc b
    rw [int_negOfNat_eq, int_negOfNat_eq, ← ofPair_zero_left b, ofPair_add, Nat.zero_add]
    rw [nat_add_mul, Nat.one_mul]

theorem int_ofNat_mul_add (k : Nat) (y z : Int) :
    Int.ofNat k * (y + z) = Int.ofNat k * y + Int.ofNat k * z := by
  induction k with
  | zero =>
    change (0 : Int) * (y + z) = (0 : Int) * y + (0 : Int) * z
    rw [int_zero_mul, int_zero_mul, int_zero_mul, int_zero_add]
  | succ k ih =>
    rw [int_ofNat_succ_mul, ih, int_ofNat_succ_mul, int_ofNat_succ_mul]
    rw [int_add_assoc, int_add_assoc]
    apply congrArg (Int.ofNat k * y + ·)
    rw [← int_add_assoc y (Int.ofNat k * z) z, int_add_comm y (Int.ofNat k * z), int_add_assoc]

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat k => exact int_ofNat_mul_add k y z
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, int_neg_mul, int_neg_mul, int_neg_mul, int_ofNat_mul_add, int_neg_add]

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  cases x with
  | ofNat k =>
    induction k with
    | zero =>
      change ((0 : Int) * y) * z = (0 : Int) * (y * z)
      rw [int_zero_mul, int_zero_mul, int_zero_mul]
    | succ k ih =>
      rw [int_ofNat_succ_mul, int_add_mul, ih, int_ofNat_succ_mul]
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, int_neg_mul, int_neg_mul, int_neg_mul]
    have ih : (Int.ofNat (k + 1) * y) * z = Int.ofNat (k + 1) * (y * z) := by
      clear hneg
      induction (k + 1) with
      | zero =>
        change ((0 : Int) * y) * z = (0 : Int) * (y * z)
        rw [int_zero_mul, int_zero_mul, int_zero_mul]
      | succ m ihm =>
        rw [int_ofNat_succ_mul, int_add_mul, ihm, int_ofNat_succ_mul]
    rw [ih]

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← int_mul_assoc, int_mul_comm a b, int_mul_assoc]

theorem int_sub_eq_add_neg (x y : Int) : x - y = x + -y := by
  cases x <;> cases y <;> rfl

/-- Numerator of a field element with the denominator carried by the moment. -/
structure Q5 where
  a : Int
  b : Int

def plus (x y : Q5) : Q5 := ⟨x.a + y.a, x.b + y.b⟩
def times (x y : Q5) : Q5 :=
  ⟨x.a*y.a + 5*(x.b*y.b), x.a*y.b + x.b*y.a⟩
def scale (n : Int) (x : Q5) : Q5 := ⟨n*x.a, n*x.b⟩
def rat (n : Int) : Q5 := ⟨n,0⟩
def power (x : Q5) : Nat → Q5
  | 0 => rat 1
  | n+1 => times x (power x n)

-- Arithmetic on the common-denominator numerators.
theorem q_add_comm (x y : Q5) : plus x y = plus y x := by
  unfold plus
  rw [int_add_comm x.a, int_add_comm x.b]

theorem q_add_assoc (x y z : Q5) : plus (plus x y) z = plus x (plus y z) := by
  change Q5.mk ((x.a+y.a)+z.a) ((x.b+y.b)+z.b) = _
  rw [int_add_assoc, int_add_assoc]
  rfl

theorem q_mul_comm (x y : Q5) : times x y = times y x := by
  unfold times
  rw [int_mul_comm x.a y.a, int_mul_comm x.b y.b, int_mul_comm x.a y.b,
      int_mul_comm x.b y.a, int_add_comm (y.b*x.a)]

theorem interchange (a b c d : Int) : a+b+(c+d) = a+c+(b+d) := by
  rw [int_add_assoc, int_add_left_comm b c, ← int_add_assoc]

theorem q_distrib (x y z : Q5) : times x (plus y z) = plus (times x y) (times x z) := by
  change Q5.mk (x.a*(y.a+z.a)+5*(x.b*(y.b+z.b))) (x.a*(y.b+z.b)+x.b*(y.a+z.a)) = _
  rw [int_mul_add, int_mul_add x.b, int_mul_add 5, int_mul_add x.a, int_mul_add x.b,
      interchange, interchange (x.a*y.b)]
  rfl

theorem q_mul_assoc (x y z : Q5) : times (times x y) z = times x (times y z) := by
  apply congr (congrArg Q5.mk ?_) ?_
  · change (x.a*y.a+5*(x.b*y.b))*z.a + 5*((x.a*y.b+x.b*y.a)*z.b) =
      x.a*(y.a*z.a+5*(y.b*z.b)) + 5*(x.b*(y.a*z.b+y.b*z.a))
    rw [int_add_mul, int_add_mul, int_mul_add 5, int_mul_add x.a, int_mul_add x.b,
        int_mul_add 5, int_mul_assoc, int_mul_assoc 5, int_mul_assoc x.b,
        int_mul_assoc x.a, int_mul_assoc x.b, int_mul_left_comm x.a 5,
        interchange, int_add_comm (5*(x.b*(y.b*z.a)))]
  · change (x.a*y.a+5*(x.b*y.b))*z.b + (x.a*y.b+x.b*y.a)*z.a =
      x.a*(y.a*z.b+y.b*z.a) + x.b*(y.a*z.a+5*(y.b*z.b))
    rw [int_add_mul, int_add_mul, int_mul_add, int_mul_add x.b,
        int_mul_assoc, int_mul_assoc 5, int_mul_assoc x.b,
        int_mul_assoc x.a, int_mul_assoc x.b, int_mul_left_comm x.b 5,
        interchange, int_add_comm (5*(x.b*(y.b*z.b)))]

def opposite (x : Q5) : Q5 := ⟨-x.a,-x.b⟩
def conjugate (x : Q5) : Q5 := ⟨x.a,-x.b⟩

theorem q_cancel (x : Q5) : plus x (opposite x) = rat 0 := by
  change Q5.mk (x.a + -x.a) (x.b + -x.b) = _
  rw [int_add_right_neg, int_add_right_neg]
  rfl

theorem q_norm (x : Q5) : times x (conjugate x) = rat (x.a*x.a-5*(x.b*x.b)) := by
  change Q5.mk (x.a*x.a+5*(x.b * -x.b)) (x.a * -x.b+x.b*x.a) = _
  rw [int_mul_neg, int_mul_neg, int_mul_neg, int_mul_comm x.b x.a,
      int_add_left_neg, int_sub_eq_add_neg]
  rfl

theorem q_neg_mul (x y : Q5) : times (opposite x) y = opposite (times x y) := by
  change Q5.mk (-x.a*y.a+5*(-x.b*y.b)) (-x.a*y.b + -x.b*y.a) = _
  rw [int_neg_mul, int_neg_mul, int_neg_mul, int_neg_mul, int_mul_neg,
      ← int_neg_add, ← int_neg_add]
  rfl

theorem even_sign (x : Q5) (n : Nat) :
    power (opposite x) (2*n) = power x (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change times (opposite x) (times (opposite x) (power (opposite x) (2*n))) =
      times x (times x (power x (2*n)))
    rw [ih, ← q_mul_assoc, q_neg_mul x (opposite x), q_mul_comm x (opposite x), q_neg_mul x x,
        ← q_mul_assoc x x]
    have h : opposite (opposite (times x x)) = times x x := by
      change Q5.mk (- -(times x x).a) (- -(times x x).b) = _
      rw [int_neg_neg, int_neg_neg]
    rw [h]

theorem odd_sign_sum (x : Q5) (n : Nat) :
    plus (power x (2*n+1)) (power (opposite x) (2*n+1)) = rat 0 := by
  change plus (times x (power x (2*n))) (times (opposite x) (power (opposite x) (2*n))) = _
  rw [even_sign, q_neg_mul, q_cancel]

-- Haar analysis over integer numerators. A common sample denominator D
-- contributes the same factor D² to both sides of Parseval.
def sq (x : Int) := x*x

theorem twice (x : Int) : 2*x = x+x := by
  change Int.ofNat (1+1)*x = _
  rw [int_ofNat_succ_mul]
  exact congrArg (· + x) (int_one_mul x)

theorem haar_sum (a b : Int) : (a+b)+(a-b) = 2*a := by
  rw [int_sub_eq_add_neg, interchange, int_add_right_neg, int_add_zero, twice]

theorem haar_difference (a b : Int) : (a+b)-(a-b) = 2*b := by
  rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add, int_neg_neg,
      interchange, int_add_right_neg, int_zero_add, twice]

theorem haar_orthogonal (a b c d : Int) :
    (a+b)*(c+d)+(a-b)*(c-d) = 2*(a*c+b*d) := by
  rw [int_sub_eq_add_neg a, int_add_mul, int_add_mul, interchange,
      ← int_mul_add, haar_sum, int_neg_mul, ← int_sub_eq_add_neg,
      int_sub_eq_add_neg (b*(c+d)), ← int_mul_neg, ← int_mul_add,
      ← int_sub_eq_add_neg, haar_difference, int_mul_left_comm a,
      int_mul_left_comm b, int_mul_add]

theorem haar_pair (a b : Int) : sq (a+b)+sq (a-b) = 2*(sq a+sq b) :=
  haar_orthogonal a b a b

structure Budget where
  total : Int
  raw : Int
  detail : Int

-- On a block of length N, detail stores N/2 times the sum of octave
-- energies. The top detail is the difference of the two half sums.
def merge (u v : Budget) : Budget :=
  ⟨u.total + v.total, u.raw + v.raw,
   sq (u.total-v.total) + 2*(u.detail+v.detail)⟩

def balanced (n : Int) (u : Budget) := n*u.raw = sq u.total + u.detail

theorem merge_balance (n : Int) (u v : Budget) (hu : balanced n u) (hv : balanced n v) :
    balanced (2*n) (merge u v) := by
  change 2*n*(u.raw+v.raw) = sq (u.total+v.total) +
    (sq (u.total-v.total)+2*(u.detail+v.detail))
  unfold balanced at hu hv
  rw [int_mul_assoc, int_mul_add n, hu, hv, interchange, int_mul_add,
      ← haar_pair, int_add_assoc]

def Signal : Nat → Type
  | 0 => Int
  | n+1 => Signal n × Signal n

def analyse : (n : Nat) → Signal n → Budget
  | 0, x => ⟨x,sq x,0⟩
  | n+1, x => merge (analyse n x.1) (analyse n x.2)

def width : Nat → Int
  | 0 => 1
  | n+1 => 2*width n

theorem parseval (n : Nat) (x : Signal n) : balanced (width n) (analyse n x) := by
  induction n with
  | zero =>
    change 1*sq x = sq x + 0
    rw [int_one_mul, int_add_zero]
  | succ n ih => exact merge_balance _ _ _ (ih x.1) (ih x.2)

theorem zero_drift (n : Nat) (x : Signal n) :
    width n * (analyse n x).raw - sq (analyse n x).total - (analyse n x).detail = 0 := by
  have h := parseval n x
  unfold balanced at h
  rw [h, int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_comm (sq _),
      int_add_assoc _ (sq _) (-sq _), int_add_right_neg, int_add_zero, int_add_right_neg]

theorem synthesis_detail (m b : Int) : (m+b)-(m-b) = 2*b := haar_difference m b

theorem synthesis_square (m b : Int) : sq ((m+b)-(m-b)) = 4*sq b := by
  rw [synthesis_detail]
  unfold sq
  rw [int_mul_assoc, int_mul_left_comm b 2, ← int_mul_assoc 2 2]
  rfl

-- p/q represents 2^alpha. The coefficient square sum is
-- p^j / (4 * 2^j * (2q)^j), cancelling the detail multiplier.
theorem mul_assoc_nat (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a*b*c+a*b = a*(b*c+b)
    rw [ih, Nat.mul_add]

def energyNum (p j : Nat) := p^j
def energyDen (q j : Nat) := (2*q)^j

theorem coefficient_budget (p q j : Nat) :
    (4*2^j * p^j) * energyDen q j = energyNum p j * (4*2^j * (2*q)^j) := by
  rw [Nat.mul_comm (4*2^j), mul_assoc_nat]
  rfl

theorem octave_ratio (p q j : Nat) :
    energyNum p (j+1) * energyDen q j * (2*q) =
      energyNum p j * energyDen q (j+1) * p := by
  unfold energyNum energyDen
  rw [Nat.pow_succ, Nat.pow_succ, mul_assoc_nat _ ((2*q)^j),
      mul_assoc_nat _ p, Nat.mul_comm p, ← mul_assoc_nat]

theorem frequency_ratio (p q j : Nat) :
    energyNum p j * energyDen q (j+1) * p =
      energyNum p (j+1) * energyDen q j * (2*q) := (octave_ratio p q j).symm

theorem integer_slope (a j : Nat) :
    energyNum (2^a) (j+1) * energyDen 1 j * 2 =
      energyNum (2^a) j * energyDen 1 (j+1) * 2^a := octave_ratio _ 1 _

theorem pink_flat (j : Nat) : energyNum 2 j = energyDen 1 j := rfl

theorem pink_ratio (j : Nat) :
    energyNum 2 (j+1) * energyDen 1 j = energyNum 2 j * energyDen 1 (j+1) :=
  Nat.mul_comm _ _

theorem white_ratio (j : Nat) : energyDen 1 (j+1) = 2*energyDen 1 j := by
  unfold energyDen
  rw [Nat.pow_succ, Nat.mul_comm]

theorem brownian_ratio (j : Nat) :
    energyNum 4 (j+1) * energyDen 1 j = energyNum 4 j * energyDen 1 (j+1) * 2 := by
  unfold energyNum energyDen
  rw [Nat.pow_succ, Nat.pow_succ, mul_assoc_nat, Nat.mul_comm 4, mul_assoc_nat,
      mul_assoc_nat ((2*1)^j)]

theorem variance_ratio (a b p q k : Nat) (h : b*(2*q) = a*p) :
    b*(2*k)*q = a*k*p := by
  rw [mul_assoc_nat, Nat.mul_comm 2 k, mul_assoc_nat k, Nat.mul_comm k,
      ← mul_assoc_nat, h, mul_assoc_nat, Nat.mul_comm p, ← mul_assoc_nat]

theorem coarsening_ratio (a b p q : Nat) (h : b*q = a*p) :
    b*(2*q) = a*(2*p) := by
  rw [Nat.mul_comm 2, ← mul_assoc_nat, h, Nat.mul_comm 2, mul_assoc_nat]

theorem squares_even (n : Nat) : 2^(2*n) = (2^n)*(2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2^(2*n)*2*2 = 2^n*2*(2^n*2)
    rw [ih, mul_assoc_nat (2^n) (2^n), Nat.mul_comm (2^n) 2, ← mul_assoc_nat,
        mul_assoc_nat _ (2^n) 2, Nat.mul_comm (2^n) 2]

theorem squares_odd (n : Nat) : 2^(2*n+1) = (2^n)*(2^n) + (2^n)*(2^n) := by
  rw [Nat.pow_succ, squares_even]
  change _ * (1+1) = _
  rw [Nat.mul_add, Nat.mul_one]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- Compare constructors directly to keep Boolean checks constructive.
def equalI : Int → Int → Bool
  | .ofNat a, .ofNat b => a == b
  | .negSucc a, .negSucc b => a == b
  | .negSucc _, .ofNat _ => false
  | .ofNat _, .negSucc _ => false

-- Direct signal checks, independent of the recursive Parseval proof.
-- Samples use denominator 128. Coarsened numerators use denominator 256.
def sumI (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumI f n + f n

def amplitude (alpha j k : Nat) : Int :=
  let e := j * (2-alpha)
  if k ≤ e%2 then Int.ofNat (64 / 2^((e+1)/2)) else 0

def synth (alpha i : Nat) : Int :=
  sumI (fun j =>
    let b := amplitude alpha j (i / 2^(j+1))
    if (i / 2^j)%2 == 0 then b else -b) 7

def halfDifference (x : Nat → Int) (j k : Nat) : Int :=
  let h := 2^j
  let start := k*(2*h)
  sumI (fun r => x (start+r) - x (start+h+r)) h

-- Sum of squared half differences equals 2^j D² E_j for denominator D.
def octave (x : Nat → Int) (m j : Nat) : Int :=
  sumI (fun k => sq (halfDifference x j k)) (2^(m-1-j))

def profile (alpha : Nat) : Bool :=
  (List.range 7).all fun j =>
    equalI (octave (synth alpha) 7 j) (Int.ofNat (128^2 * (2^alpha)^j))

def zoom (x : Nat → Int) (i : Nat) := x (2*i) + x (2*i+1)

def shiftCheck (alpha : Nat) : Bool :=
  (List.range 6).all fun j =>
    equalI (octave (zoom (synth alpha)) 6 j) (octave (synth alpha) 7 (j+1))

theorem white_synthesis : profile 0 = true := by decide +kernel
theorem pink_synthesis : profile 1 = true := by decide +kernel
theorem brownian_synthesis : profile 2 = true := by decide +kernel
theorem white_zoom : shiftCheck 0 = true := by decide +kernel
theorem pink_zoom : shiftCheck 1 = true := by decide +kernel
theorem brownian_zoom : shiftCheck 2 = true := by decide +kernel

theorem ramp_boundary : ((List.range 6).all fun j =>
    equalI (octave Int.ofNat 7 (j+1)) (8 * octave Int.ofNat 7 j)) = true := by decide +kernel

structure Orbit where
  weight : Nat
  x : Q5
  y : Q5
  z : Q5
  w : Q5

-- Squared coordinates in sixteenths. Each row represents all independent signs.
def cell24 : List Orbit :=
  let h := rat 8
  let o := rat 0
  [⟨4,h,h,o,o⟩, ⟨4,h,o,h,o⟩, ⟨4,h,o,o,h⟩,
   ⟨4,o,h,h,o⟩, ⟨4,o,h,o,h⟩, ⟨4,o,o,h,h⟩]

def axes : List Orbit :=
  let u := rat 16
  let o := rat 0
  [⟨2,u,o,o,o⟩, ⟨2,o,u,o,o⟩, ⟨2,o,o,u,o⟩, ⟨2,o,o,o,u⟩]

def hurwitz : List Orbit :=
  let h := rat 4
  ⟨16,h,h,h,h⟩ :: axes

def cell600 : List Orbit :=
  let a := power ⟨1,1⟩ 2
  let b := rat 4
  let c := power ⟨-1,1⟩ 2
  let d := rat 0
  [⟨8,a,b,c,d⟩, ⟨8,a,c,d,b⟩, ⟨8,a,d,b,c⟩,
   ⟨8,b,a,d,c⟩, ⟨8,b,c,a,d⟩, ⟨8,b,d,c,a⟩,
   ⟨8,c,a,b,d⟩, ⟨8,c,b,d,a⟩, ⟨8,c,d,a,b⟩,
   ⟨8,d,a,c,b⟩, ⟨8,d,b,a,c⟩, ⟨8,d,c,b,a⟩] ++ hurwitz

def mass : List Orbit → Nat
  | [] => 0
  | r::rs => r.weight + mass rs

def evenSum (i j k l : Nat) : List Orbit → Q5
  | [] => rat 0
  | r::rs =>
    plus (scale r.weight (times (times (power r.x i) (power r.y j))
      (times (power r.z k) (power r.w l)))) (evenSum i j k l rs)

def oddProduct : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1) * oddProduct n

def denominator : Nat → Nat
  | 0 => 1
  | n+1 => (4+2*n) * denominator n

def same (x y : Q5) : Bool := equalI x.a y.a && equalI x.b y.b

-- Enumerate ordered weak compositions of n into four parts.
def splits (n : Nat) := (List.range (n+1)).map fun i => (i,n-i)
def allFour (n : Nat) (p : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (splits n).all fun (a,b) =>
    (splits a).all fun (i,j) => (splits b).all fun (k,l) => p i j k l


def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

-- Multinomial expansion of the ordered pair sum. Odd powers cancel.
def contribution (s : List Orbit) (i j k l : Nat) : Q5 :=
  let t := evenSum i j k l s
  let m := fact (2*(i+j+k+l)) /
    (fact (2*i) * fact (2*j) * fact (2*k) * fact (2*l))
  scale m (times t t)

def sumQ {α : Type} (xs : List α) (f : α → Q5) : Q5 :=
  xs.foldr (fun x acc => plus (f x) acc) (rat 0)

def pairSum (s : List Orbit) (n : Nat) : Q5 :=
  sumQ (splits n) fun (a,b) =>
    sumQ (splits a) fun (i,j) =>
      sumQ (splits b) fun (k,l) => contribution s i j k l

def welch (s : List Orbit) (n p q : Nat) : Prop :=
  scale q (pairSum s n) = rat (Int.ofNat (p * mass s ^ 2 * 16 ^ (2*n)))

theorem h4_w12 : welch cell600 6 133 4096 := by rfl
theorem d4_w6 : welch cell24 3 3 32 := by rfl

-- Orbit validation. A nonzero coordinate has two sign choices.
def signs (x : Q5) := if same x (rat 0) then 1 else 2
def valid (r : Orbit) : Bool :=
  same (plus (plus r.x r.y) (plus r.z r.w)) (rat 16) &&
    r.weight == signs r.x * signs r.y * signs r.z * signs r.w

def distinct : List Orbit → Bool
  | [] => true
  | r::rs => rs.all (fun t => !(same r.x t.x && same r.y t.y &&
      same r.z t.z && same r.w t.w)) && distinct rs

theorem d4_geometry : mass cell24 = 24 ∧ cell24.all valid = true ∧ distinct cell24 = true :=
  by decide +kernel
theorem h4_geometry : mass cell600 = 120 ∧ cell600.all valid = true ∧ distinct cell600 = true :=
  by decide +kernel
theorem hurwitz_geometry : mass hurwitz = 24 ∧ hurwitz.all valid = true ∧ distinct hurwitz = true :=
  by decide +kernel

-- The sign average is zero if any exponent is odd (odd_sign_sum).
-- Otherwise divide exponents by two and use the squared coordinates.
def moment (s : List Orbit) (i j k l : Nat) : Q5 :=
  if i%2+j%2+k%2+l%2 == 0 then evenSum (i/2) (j/2) (k/2) (l/2) s else rat 0

def spherical (i j k l : Nat) : Nat :=
  if i%2+j%2+k%2+l%2 == 0 then
    oddProduct (i/2)*oddProduct (j/2)*oddProduct (k/2)*oddProduct (l/2)
  else 0

def degree (s : List Orbit) (d : Nat) : Bool :=
  allFour d fun i j k l =>
    same (scale (denominator (d/2)) (moment s i j k l))
      (rat (Int.ofNat (mass s * 16^(d/2) * spherical i j k l)))

def design (s : List Orbit) (t : Nat) : Bool :=
  (List.range (t+1)).all (degree s)

theorem d4_design : design cell24 5 = true := by decide +kernel
theorem hurwitz_design : design hurwitz 5 = true := by decide +kernel
theorem h4_design : design cell600 11 = true := by decide +kernel
theorem d4_sharp : degree cell24 6 = false := by decide +kernel
theorem hurwitz_sharp : degree hurwitz 6 = false := by decide +kernel
theorem h4_sharp : degree cell600 12 = false := by decide +kernel

def axial (s : List Orbit) (k p q : Nat) : Prop :=
  scale q (moment s (2*k) 0 0 0) = rat (Int.ofNat (p * mass s * 16^k))

theorem d4_axis6 : axial cell24 3 1 16 := by rfl
theorem h4_axis12 : axial cell600 6 133 4096 := by rfl
theorem d4_rayleigh : axial cell24 1 1 4 := by rfl
theorem h4_rayleigh : axial cell600 1 1 4 := by rfl

def bound (k p q : Nat) : Prop := oddProduct k * q = denominator k * p
theorem sphere_2 : bound 1 1 4 := by rfl
theorem d4_w2 : welch cell24 1 1 4 := by rfl
theorem h4_w2 : welch cell600 1 1 4 := by rfl
theorem sphere_4 : bound 2 1 8 := by rfl
theorem d4_w4 : welch cell24 2 1 8 := by rfl
theorem h4_w4 : welch cell600 2 1 8 := by rfl
theorem sphere_6 : bound 3 5 64 := by rfl
theorem h4_w6 : welch cell600 3 5 64 := by rfl
theorem sphere_8 : bound 4 7 128 := by rfl
theorem h4_w8 : welch cell600 4 7 128 := by rfl
theorem sphere_10 : bound 5 21 512 := by rfl
theorem h4_w10 : welch cell600 5 21 512 := by rfl
theorem sphere_12 : bound 6 33 1024 := by rfl

def excess (s : List Orbit) (k p q : Nat) : Prop :=
  scale (Int.ofNat (q * denominator k)) (pairSum s k) =
    rat (Int.ofNat ((oddProduct k*q + p*denominator k) * mass s^2 * 16^(2*k)))

theorem d4_excess6 : excess cell24 3 1 64 := by rfl
theorem h4_excess12 : excess cell600 6 1 4096 := by rfl

def repeatedAxes (n : Nat) := (List.replicate n axes).flatten
def aligned (n : Nat) : List Orbit := [⟨n,rat 16,rat 0,rat 0,rat 0⟩]

theorem axes24_tight : welch (repeatedAxes 3) 1 1 4 := by rfl
theorem axes120_tight : welch (repeatedAxes 15) 1 1 4 := by rfl
theorem axes24_defect : excess (repeatedAxes 3) 2 1 8 := by rfl
theorem axes120_defect : excess (repeatedAxes 15) 2 1 8 := by rfl
theorem d4_no_defect : excess cell24 2 0 1 := by rfl
theorem h4_no_defect : excess cell600 2 0 1 := by rfl
theorem aligned24_defect : excess (aligned 24) 1 3 4 := by rfl
theorem aligned120_defect : excess (aligned 120) 1 3 4 := by rfl
theorem aligned_rayleigh : axial (aligned 24) 1 1 1 := by rfl

end HaarSphericalDesigns
