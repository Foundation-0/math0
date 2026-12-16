import Init

/- Integer arithmetic and polynomial reflection adapted from
the Coxeter 600-cell study’s Poly.lean (Git blob efbc08f13a3669febd8becc8aa48bab2f9ec9add). -/
namespace Exact

theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

theorem nat_add_4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, nat_add_left_comm b c d, ← Nat.add_assoc]

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, Nat.mul_add]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih, Nat.add_assoc (a * k) (b * k) (a + b), nat_add_left_comm (b * k) a b,
        ← Nat.add_assoc (a * k) a (b * k + b)]

theorem nat_succ_add (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change ((a + 1) + k) + 1 = ((a + k) + 1) + 1
    rw [ih]

theorem nat_add_right_cancel {a b k : Nat} (h : a + k = b + k) : a = b := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (Nat.succ.inj h)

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

inductive PExpr : Type where
  | var : Nat → PExpr
  | lit : Int → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def peval (env : Nat → Int) : PExpr → Int
  | .var i => env i
  | .lit c => c
  | .add a b => peval env a + peval env b
  | .sub a b => peval env a - peval env b
  | .neg a => -(peval env a)
  | .mul a b => peval env a * peval env b

def natCmp : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | x + 1, y + 1 => natCmp x y

def listNatCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => listNatCmp xs ys

theorem nat_eq_of_cmp_eq {x y : Nat} (h : natCmp x y = .eq) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ => cases h
  | succ x ih =>
    cases y with
    | zero => cases h
    | succ y => exact congrArg Nat.succ (ih h)

theorem listNat_eq_of_cmp_eq {xs ys : List Nat} (h : listNatCmp xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      unfold listNatCmp at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq =>
        rw [hc] at h
        rw [nat_eq_of_cmp_eq hc, ih h]

def natInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match natCmp x y with
    | .gt => y :: natInsert x ys
    | .lt => x :: y :: ys
    | .eq => x :: y :: ys

def natMerge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => natInsert x (natMerge xs ys)

def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | x :: xs => env x * evalMono env xs

theorem evalMono_insert (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMono env (natInsert x ys) = env x * evalMono env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold natInsert
    cases natCmp x y with
    | lt => rfl
    | eq => rfl
    | gt =>
      change env y * evalMono env (natInsert x ys) = env x * (env y * evalMono env ys)
      rw [ih, int_mul_left_comm]

theorem evalMono_merge (env : Nat → Int) (xs ys : List Nat) :
    evalMono env (natMerge xs ys) = evalMono env xs * evalMono env ys := by
  induction xs with
  | nil =>
    change evalMono env ys = 1 * evalMono env ys
    rw [int_one_mul]
  | cons x xs ih =>
    change evalMono env (natInsert x (natMerge xs ys)) = (env x * evalMono env xs) * evalMono env ys
    rw [evalMono_insert, ih, int_mul_assoc]

def pevalNorm (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * evalMono env m + pevalNorm env rest

def pinsertNonZero (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
  match p with
  | [] => [(m, c)]
  | (m', c') :: rest =>
    match listNatCmp m m' with
    | .lt => (m, c) :: (m', c') :: rest
    | .eq =>
      match c + c' with
      | Int.ofNat 0 => rest
      | Int.ofNat (k + 1) => (m, Int.ofNat (k + 1)) :: rest
      | Int.negSucc k => (m, Int.negSucc k) :: rest
    | .gt => (m', c') :: pinsertNonZero m c rest

def pinsertTerm (m : List Nat) (c : Int) (p : List (List Nat × Int)) : List (List Nat × Int) :=
  match c with
  | Int.ofNat 0 => p
  | Int.ofNat (k + 1) => pinsertNonZero m (Int.ofNat (k + 1)) p
  | Int.negSucc k => pinsertNonZero m (Int.negSucc k) p

theorem pevalNorm_pinsertNonZero (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pinsertNonZero m c p) = c * evalMono env m + pevalNorm env p := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    change pevalNorm env
        (match listNatCmp m m' with
        | .lt => (m, c) :: (m', c') :: rest
        | .eq =>
          match c + c' with
          | Int.ofNat 0 => rest
          | Int.ofNat (k + 1) => (m, Int.ofNat (k + 1)) :: rest
          | Int.negSucc k => (m, Int.negSucc k) :: rest
        | .gt => (m', c') :: pinsertNonZero m c rest) =
        c * evalMono env m + (c' * evalMono env m' + pevalNorm env rest)
    cases hc : listNatCmp m m' with
    | lt => rfl
    | gt =>
      change c' * evalMono env m' + pevalNorm env (pinsertNonZero m c rest) =
          c * evalMono env m + (c' * evalMono env m' + pevalNorm env rest)
      rw [ih, int_add_left_comm]
    | eq =>
      have hm : m = m' := listNat_eq_of_cmp_eq hc
      rw [← hm]
      cases hs : c + c' with
      | ofNat s =>
        cases s with
        | zero =>
          change pevalNorm env rest = c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
          rw [← int_add_assoc, ← int_add_mul, hs]
          change pevalNorm env rest = (0 : Int) * evalMono env m + pevalNorm env rest
          rw [int_zero_mul, int_zero_add]
        | succ r =>
          change Int.ofNat (r + 1) * evalMono env m + pevalNorm env rest =
              c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
          rw [← int_add_assoc, ← int_add_mul, hs]
      | negSucc r =>
        change Int.negSucc r * evalMono env m + pevalNorm env rest =
            c * evalMono env m + (c' * evalMono env m + pevalNorm env rest)
        rw [← int_add_assoc, ← int_add_mul, hs]

theorem pevalNorm_pinsertTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pinsertTerm m c p) = c * evalMono env m + pevalNorm env p := by
  cases c with
  | ofNat n =>
    cases n with
    | zero =>
      change pevalNorm env p = (0 : Int) * evalMono env m + pevalNorm env p
      rw [int_zero_mul, int_zero_add]
    | succ k => exact pevalNorm_pinsertNonZero env m (Int.ofNat (k + 1)) p
  | negSucc k => exact pevalNorm_pinsertNonZero env m (Int.negSucc k) p

def padd (p1 p2 : List (List Nat × Int)) : List (List Nat × Int) :=
  match p1 with
  | [] => p2
  | (m, c) :: rest => pinsertTerm m c (padd rest p2)

theorem pevalNorm_padd (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (padd p1 p2) = pevalNorm env p1 + pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change pevalNorm env p2 = 0 + pevalNorm env p2
    rw [int_zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (pinsertTerm m c (padd rest p2)) =
        (c * evalMono env m + pevalNorm env rest) + pevalNorm env p2
    rw [pevalNorm_pinsertTerm, ih, int_add_assoc]

def pneg : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => (m, -c) :: pneg rest

theorem pevalNorm_pneg (env : Nat → Int) (p : List (List Nat × Int)) :
    pevalNorm env (pneg p) = -(pevalNorm env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change (-c) * evalMono env m + pevalNorm env (pneg rest) =
        -(c * evalMono env m + pevalNorm env rest)
    rw [ih, int_neg_mul, int_neg_add]

def pmulTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => pinsertTerm (natMerge m m') (c * c') (pmulTerm m c rest)

theorem pevalNorm_pmulTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    pevalNorm env (pmulTerm m c p) = (c * evalMono env m) * pevalNorm env p := by
  induction p with
  | nil =>
    change (0 : Int) = (c * evalMono env m) * 0
    rw [int_mul_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    change pevalNorm env (pinsertTerm (natMerge m m') (c * c') (pmulTerm m c rest)) =
        (c * evalMono env m) * (c' * evalMono env m' + pevalNorm env rest)
    rw [pevalNorm_pinsertTerm, ih, evalMono_merge, int_mul_add]
    apply congrArg (· + (c * evalMono env m) * pevalNorm env rest)
    rw [int_mul_assoc c c' (evalMono env m * evalMono env m'),
        int_mul_left_comm c' (evalMono env m) (evalMono env m'),
        ← int_mul_assoc c (evalMono env m) (c' * evalMono env m')]

def pmul : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: rest, p2 => padd (pmulTerm m c p2) (pmul rest p2)

theorem pevalNorm_pmul (env : Nat → Int) (p1 p2 : List (List Nat × Int)) :
    pevalNorm env (pmul p1 p2) = pevalNorm env p1 * pevalNorm env p2 := by
  induction p1 with
  | nil =>
    change (0 : Int) = 0 * pevalNorm env p2
    rw [int_zero_mul]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩
    change pevalNorm env (padd (pmulTerm m c p2) (pmul rest p2)) =
        (c * evalMono env m + pevalNorm env rest) * pevalNorm env p2
    rw [pevalNorm_padd, pevalNorm_pmulTerm, ih, int_add_mul]

def pnorm : PExpr → List (List Nat × Int)
  | .var i => [([i], 1)]
  | .lit c => pinsertTerm [] c []
  | .add a b => padd (pnorm a) (pnorm b)
  | .sub a b => padd (pnorm a) (pneg (pnorm b))
  | .neg a => pneg (pnorm a)
  | .mul a b => pmul (pnorm a) (pnorm b)

theorem pevalNorm_pnorm (env : Nat → Int) (e : PExpr) :
    pevalNorm env (pnorm e) = peval env e := by
  induction e with
  | var i =>
    change 1 * (env i * 1) + 0 = env i
    rw [int_add_zero, int_one_mul, int_mul_one]
  | lit c =>
    change pevalNorm env (pinsertTerm [] c []) = c
    rw [pevalNorm_pinsertTerm]
    change c * 1 + 0 = c
    rw [int_add_zero, int_mul_one]
  | add a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pnorm b)) = peval env a + peval env b
    rw [pevalNorm_padd, iha, ihb]
  | sub a b iha ihb =>
    change pevalNorm env (padd (pnorm a) (pneg (pnorm b))) = peval env a - peval env b
    rw [pevalNorm_padd, pevalNorm_pneg, iha, ihb, int_sub_eq_add_neg]
  | neg a iha =>
    change pevalNorm env (pneg (pnorm a)) = -(peval env a)
    rw [pevalNorm_pneg, iha]
  | mul a b iha ihb =>
    change pevalNorm env (pmul (pnorm a) (pnorm b)) = peval env a * peval env b
    rw [pevalNorm_pmul, iha, ihb]

def intCmp : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.negSucc a, Int.negSucc b =>
    match natCmp a b with | .eq => true | .lt => false | .gt => false
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

theorem int_eq_of_intCmp {a b : Int} (h : intCmp a b = true) : a = b := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      change (match natCmp x y with | .eq => true | .lt => false | .gt => false) = true at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq => rw [nat_eq_of_cmp_eq hc]
    | negSucc => cases h
  | negSucc x =>
    cases b with
    | ofNat => cases h
    | negSucc y =>
      change (match natCmp x y with | .eq => true | .lt => false | .gt => false) = true at h
      cases hc : natCmp x y with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq => rw [nat_eq_of_cmp_eq hc]

def pnormEq : List (List Nat × Int) → List (List Nat × Int) → Bool
  | [], [] => true
  | (m1, c1) :: t1, (m2, c2) :: t2 =>
    match listNatCmp m1 m2 with
    | .eq =>
      match intCmp c1 c2 with
      | true => pnormEq t1 t2
      | false => false
    | .lt => false
    | .gt => false
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem pnorm_eq_of_pnormEq {p1 p2 : List (List Nat × Int)} (h : pnormEq p1 p2 = true) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons => cases h
  | cons hd1 t1 ih =>
    rcases hd1 with ⟨m1, c1⟩
    cases p2 with
    | nil => cases h
    | cons hd2 t2 =>
      rcases hd2 with ⟨m2, c2⟩
      unfold pnormEq at h
      cases hcmp : listNatCmp m1 m2 with
      | lt => rw [hcmp] at h; cases h
      | gt => rw [hcmp] at h; cases h
      | eq =>
        rw [hcmp] at h
        cases hint : intCmp c1 c2 with
        | false => rw [hint] at h; cases h
        | true =>
          rw [hint] at h
          rw [listNat_eq_of_cmp_eq hcmp, int_eq_of_intCmp hint, ih h]

theorem poly_eq (env : Nat → Int) (lhs rhs : PExpr) (h : pnormEq (pnorm lhs) (pnorm rhs) = true) :
    peval env lhs = peval env rhs := by
  rw [← pevalNorm_pnorm env lhs, ← pevalNorm_pnorm env rhs, pnorm_eq_of_pnormEq h]


set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

instance : Add PExpr := ⟨.add⟩
instance : Sub PExpr := ⟨.sub⟩
instance : Mul PExpr := ⟨.mul⟩
instance (n : Nat) : OfNat PExpr n := ⟨.lit (.ofNat n)⟩

/-- Only the leading n by n block is read. -/
abbrev Mat (R : Type) := Nat → Nat → R

section Matrix
variable {R : Type} [Add R] [Sub R] [Mul R] [∀ n, OfNat R n]

def total (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => total f n + f n

def diag (v : R) : Mat R := fun i j => if i == j then v else 0

def mm (n : Nat) (a b : Mat R) : Mat R :=
  fun i j => total (fun k => a i k * b k j) n

def power (n : Nat) (a : Mat R) : Nat → Mat R
  | 0 => diag 1
  | k+1 => mm n a (power n a k)

def p (n : Nat) (a : Mat R) (k : Nat) :=
  total (fun i => power n a k i i) n

def minor2 (a : Mat R) (i j : Nat) := a i i * a j j - a i j * a j i

def minor3 (a : Mat R) (i j k : Nat) :=
  a i i * minor2 a j k + a i j * (a j k * a k i - a j i * a k k) +
  a i k * (a j i * a k j - a j j * a k i)

def even2 (a : Mat R) :=
  a 0 0 * a 1 1

def odd2 (a : Mat R) :=
  a 0 1 * a 1 0

def even3 (a : Mat R) :=
  a 0 0 * a 1 1 * a 2 2 +
  a 0 1 * a 1 2 * a 2 0 +
  a 0 2 * a 1 0 * a 2 1

def odd3 (a : Mat R) :=
  a 0 0 * a 1 2 * a 2 1 +
  a 0 1 * a 1 0 * a 2 2 +
  a 0 2 * a 1 1 * a 2 0

def even4 (a : Mat R) :=
  a 0 0 * a 1 1 * a 2 2 * a 3 3 +
  a 0 0 * a 1 2 * a 2 3 * a 3 1 +
  a 0 0 * a 1 3 * a 2 1 * a 3 2 +
  a 0 1 * a 1 0 * a 2 3 * a 3 2 +
  a 0 1 * a 1 2 * a 2 0 * a 3 3 +
  a 0 1 * a 1 3 * a 2 2 * a 3 0 +
  a 0 2 * a 1 0 * a 2 1 * a 3 3 +
  a 0 2 * a 1 1 * a 2 3 * a 3 0 +
  a 0 2 * a 1 3 * a 2 0 * a 3 1 +
  a 0 3 * a 1 0 * a 2 2 * a 3 1 +
  a 0 3 * a 1 1 * a 2 0 * a 3 2 +
  a 0 3 * a 1 2 * a 2 1 * a 3 0

def odd4 (a : Mat R) :=
  a 0 0 * a 1 1 * a 2 3 * a 3 2 +
  a 0 0 * a 1 2 * a 2 1 * a 3 3 +
  a 0 0 * a 1 3 * a 2 2 * a 3 1 +
  a 0 1 * a 1 0 * a 2 2 * a 3 3 +
  a 0 1 * a 1 2 * a 2 3 * a 3 0 +
  a 0 1 * a 1 3 * a 2 0 * a 3 2 +
  a 0 2 * a 1 0 * a 2 3 * a 3 1 +
  a 0 2 * a 1 1 * a 2 0 * a 3 3 +
  a 0 2 * a 1 3 * a 2 1 * a 3 0 +
  a 0 3 * a 1 0 * a 2 1 * a 3 2 +
  a 0 3 * a 1 1 * a 2 2 * a 3 0 +
  a 0 3 * a 1 2 * a 2 0 * a 3 1

/-- The permutation tables below are defined for dimensions 2, 3 and 4 only. -/
def evenTerms (n : Nat) (a : Mat R) : R :=
  match n with
  | 2 => even2 a
  | 3 => even3 a
  | 4 => even4 a
  | _ => 0

def oddTerms (n : Nat) (a : Mat R) : R :=
  match n with
  | 2 => odd2 a
  | 3 => odd3 a
  | 4 => odd4 a
  | _ => 0

def det (n : Nat) (a : Mat R) := evenTerms n a - oddTerms n a
def per (n : Nat) (a : Mat R) := evenTerms n a + oddTerms n a

/-- Principal minors give integral representatives of the Newton coefficients. -/
def e (n : Nat) (a : Mat R) : Nat → R
  | 0 => 1
  | 1 => total (fun i => a i i) n
  | 2 => match n with
    | 3 => minor2 a 0 1 + minor2 a 0 2 + minor2 a 1 2
    | 4 => minor2 a 0 1 + minor2 a 0 2 + minor2 a 0 3 +
           minor2 a 1 2 + minor2 a 1 3 + minor2 a 2 3
    | _ => det n a
  | 3 => match n with
    | 4 => minor3 a 0 1 2 + minor3 a 0 1 3 + minor3 a 0 2 3 + minor3 a 1 2 3
    | _ => det n a
  | _ => det n a

def B (n : Nat) (a : Mat R) : Nat → Mat R
  | 0 => diag 1
  | k+1 => fun i j => diag (e n a (k+1)) i j - mm n a (B n a k) i j

def pencil (a : Mat R) (t u : R) : Mat R :=
  fun i j => diag t i j + u * a i j

def homogeneous (n : Nat) (a : Mat R) (t u : R) :=
  match n with
  | 2 => t*t + t*u*e n a 1 + u*u*e n a 2
  | 3 => t*t*t + t*t*u*e n a 1 + t*u*u*e n a 2 + u*u*u*e n a 3
  | _ => t*t*t*t + t*t*t*u*e n a 1 + t*t*u*u*e n a 2 +
         t*u*u*u*e n a 3 + u*u*u*u*e n a 4

/-- Factorial times e_k, calculated exclusively from traces for k ≤ 4. -/
def newton (n : Nat) (a : Mat R) : Nat → R
  | 0 => 1
  | 1 => p n a 1
  | 2 => p n a 1 * p n a 1 - p n a 2
  | 3 => (p n a 1 * p n a 1 - p n a 2) * p n a 1 - 2 * p n a 1 * p n a 2 + 2 * p n a 3
  | 4 => ((p n a 1 * p n a 1 - p n a 2) * p n a 1 - 2 * p n a 1 * p n a 2 + 2 * p n a 3) * p n a 1 - 3 * (p n a 1 * p n a 1 - p n a 2) * p n a 2 +
         6 * p n a 1 * p n a 3 - 6 * p n a 4
  | _ => 0

end Matrix

theorem splitFin {n : Nat} {P : Fin (n+1) → Prop}
    (z : P ⟨0, Nat.succ_pos n⟩) (s : ∀ i : Fin n, P i.succ) (i : Fin (n+1)) : P i := by
  cases i with
  | mk k h =>
    cases k with
    | zero => exact z
    | succ k => exact s ⟨k, Nat.le_of_succ_le_succ h⟩

def X : Mat PExpr := fun i j => .var (4*i+j)
def env (a : Mat Int) (t u : Int) (k : Nat) :=
  if k == 16 then t else if k == 17 then u else a (k / 4) (k % 4)

theorem newton2_1 (a : Mat Int) : newton 2 a 1 = 1 * e 2 a 1 :=
  poly_eq (env a 0 0) (newton 2 X 1) (1 * e 2 X 1) rfl

theorem newton2_2 (a : Mat Int) : newton 2 a 2 = 2 * e 2 a 2 :=
  poly_eq (env a 0 0) (newton 2 X 2) (2 * e 2 X 2) rfl

theorem detPencil2 (a : Mat Int) (t u : Int) :
    det 2 (pencil a t u) = homogeneous 2 a t u :=
  poly_eq (env a t u) (det 2 (pencil X (.var 16) (.var 17)))
    (homogeneous 2 X (.var 16) (.var 17)) rfl

theorem terminal2 (a : Mat Int) (i j : Fin 2) :
    mm 2 a (B 2 a 1) i j = diag (det 2 a) i j := by
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 2 X (B 2 X 1) 0 0) (diag (det 2 X) 0 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 2 X (B 2 X 1) 0 1) (diag (det 2 X) 0 1) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 2 X (B 2 X 1) 1 0) (diag (det 2 X) 1 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 2 X (B 2 X 1) 1 1) (diag (det 2 X) 1 1) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  exact Fin.elim0 i

theorem newton3_1 (a : Mat Int) : newton 3 a 1 = 1 * e 3 a 1 :=
  poly_eq (env a 0 0) (newton 3 X 1) (1 * e 3 X 1) rfl

theorem newton3_2 (a : Mat Int) : newton 3 a 2 = 2 * e 3 a 2 :=
  poly_eq (env a 0 0) (newton 3 X 2) (2 * e 3 X 2) rfl

theorem newton3_3 (a : Mat Int) : newton 3 a 3 = 6 * e 3 a 3 :=
  poly_eq (env a 0 0) (newton 3 X 3) (6 * e 3 X 3) rfl

theorem detPencil3 (a : Mat Int) (t u : Int) :
    det 3 (pencil a t u) = homogeneous 3 a t u :=
  poly_eq (env a t u) (det 3 (pencil X (.var 16) (.var 17)))
    (homogeneous 3 X (.var 16) (.var 17)) rfl

theorem terminal3 (a : Mat Int) (i j : Fin 3) :
    mm 3 a (B 3 a 2) i j = diag (det 3 a) i j := by
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 0 0) (diag (det 3 X) 0 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 0 1) (diag (det 3 X) 0 1) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 0 2) (diag (det 3 X) 0 2) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 1 0) (diag (det 3 X) 1 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 1 1) (diag (det 3 X) 1 1) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 1 2) (diag (det 3 X) 1 2) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 2 0) (diag (det 3 X) 2 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 2 1) (diag (det 3 X) 2 1) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 3 X (B 3 X 2) 2 2) (diag (det 3 X) 2 2) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  exact Fin.elim0 i

theorem newton4_1 (a : Mat Int) : newton 4 a 1 = 1 * e 4 a 1 :=
  poly_eq (env a 0 0) (newton 4 X 1) (1 * e 4 X 1) rfl

theorem newton4_2 (a : Mat Int) : newton 4 a 2 = 2 * e 4 a 2 :=
  poly_eq (env a 0 0) (newton 4 X 2) (2 * e 4 X 2) rfl

theorem newton4_3 (a : Mat Int) : newton 4 a 3 = 6 * e 4 a 3 :=
  poly_eq (env a 0 0) (newton 4 X 3) (6 * e 4 X 3) rfl

theorem newton4_4 (a : Mat Int) : newton 4 a 4 = 24 * e 4 a 4 :=
  poly_eq (env a 0 0) (newton 4 X 4) (24 * e 4 X 4) rfl

theorem detPencil4 (a : Mat Int) (t u : Int) :
    det 4 (pencil a t u) = homogeneous 4 a t u :=
  poly_eq (env a t u) (det 4 (pencil X (.var 16) (.var 17)))
    (homogeneous 4 X (.var 16) (.var 17)) rfl

theorem terminal4 (a : Mat Int) (i j : Fin 4) :
    mm 4 a (B 4 a 3) i j = diag (det 4 a) i j := by
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 0 0) (diag (det 4 X) 0 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 0 1) (diag (det 4 X) 0 1) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 0 2) (diag (det 4 X) 0 2) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 0 3) (diag (det 4 X) 0 3) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 1 0) (diag (det 4 X) 1 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 1 1) (diag (det 4 X) 1 1) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 1 2) (diag (det 4 X) 1 2) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 1 3) (diag (det 4 X) 1 3) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 2 0) (diag (det 4 X) 2 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 2 1) (diag (det 4 X) 2 1) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 2 2) (diag (det 4 X) 2 2) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 2 3) (diag (det 4 X) 2 3) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  cases i using splitFin
  · cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 3 0) (diag (det 4 X) 3 0) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 3 1) (diag (det 4 X) 3 1) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 3 2) (diag (det 4 X) 3 2) rfl
    rename_i j
    cases j using splitFin
    · exact poly_eq (env a 0 0) (mm 4 X (B 4 X 3) 3 3) (diag (det 4 X) 3 3) rfl
    rename_i j
    exact Fin.elim0 j
  rename_i i
  exact Fin.elim0 i


def bit : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => bit n

theorem modFuel (fuel x : Nat) (h : x < fuel) :
    Nat.modCore.go 2 (by decide) fuel x h = bit x := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_succ_le_zero x h)
  | succ f ih =>
    cases x with
    | zero => rfl
    | succ x =>
      cases x with
      | zero => rfl
      | succ x => exact ih x (Nat.le_of_succ_le (Nat.le_of_succ_le_succ h))

theorem modBit (x : Nat) : x % 2 = bit x := by
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => rfl
    | succ x => with_unfolding_all exact modFuel _ (x+2) (Nat.le_refl _)

theorem stepMod (x : Int) : (x+2) % 2 = x % 2 := by
  cases x with
  | ofNat n =>
    change Int.ofNat ((n+2)%2) = Int.ofNat (n%2)
    rw [modBit, modBit n]; rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change Int.subNatNat 2 (n%2).succ = Int.subNatNat 2 ((n+2)%2).succ
        rw [modBit, modBit (n+2)]; rfl

theorem shiftMod (x : Int) (n : Nat) : (x + 2 * Int.ofNat n) % 2 = x % 2 := by
  induction n with
  | zero => rw [show 2 * Int.ofNat 0 = (0:Int) from rfl, int_add_zero]
  | succ n ih =>
    change (x + 2 * (Int.ofNat n + 1)) % 2 = _
    rw [int_mul_add, int_mul_one, ← int_add_assoc, stepMod, ih]

theorem modTwo (x y : Int) : (x + 2*y) % 2 = x % 2 := by
  cases y with
  | ofNat n => exact shiftMod x n
  | negSucc n =>
    rw [← shiftMod (x + 2 * Int.negSucc n) (n+1), int_add_assoc, ← int_mul_add,
        show Int.negSucc n + Int.ofNat (n+1) = 0 from int_add_left_neg (Int.ofNat (n+1)),
        int_mul_zero, int_add_zero]

theorem paritySplit (u v : Int) : u + v = u - v + 2*v :=
  poly_eq (fun k => if k == 0 then u else v) (.add (.var 0) (.var 1))
    (.add (.sub (.var 0) (.var 1)) (.mul (.lit 2) (.var 1))) rfl

theorem difference (n : Nat) (a : Mat Int) :
    per n a - det n a = 2 * oddTerms n a := by
  rw [per, det, paritySplit, int_sub_eq_add_neg, int_add_comm (_ - _),
      int_add_assoc, int_add_right_neg, int_add_zero]

theorem parity (n : Nat) (a : Mat Int) : per n a % 2 = det n a % 2 := by
  rw [per, det, paritySplit, modTwo]

def H : Mat Int := fun i j => if i == 1 && j == 1 then -1 else 1
def J : Mat Int := fun _ _ => 1
def example3 : Mat Int := fun i j => if i == j then 2 else 1

theorem examples : per 2 H = 0 ∧ det 2 H = -2 ∧ per 2 J = 2 ∧ det 2 J = 0 ∧
    per 3 example3 = 16 ∧ det 3 example3 = 4 ∧ per 3 example3 % 2 = det 3 example3 % 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The two pencils have opposite signs at odd degrees. -/
def alternating : Nat → Int
  | 0 => 1
  | k+1 => -alternating k

def M (n : Nat) (a : Mat Int) (k : Nat) : Mat Int :=
  fun i j => alternating k * B n a k i j

theorem initial (n : Nat) (a : Mat Int) (i j : Nat) :
    B n a 0 i j = diag 1 i j ∧ M n a 0 i j = diag 1 i j :=
  ⟨rfl, int_one_mul _⟩

theorem reversed (n : Nat) (a : Mat Int) (k i j : Nat) :
    B n a (k+1) i j = diag (e n a (k+1)) i j - mm n a (B n a k) i j := rfl

theorem coefficient (n : Nat) (a : Mat Int) (k i j : Nat) :
    B n a (k+1) i j + mm n a (B n a k) i j = diag (e n a (k+1)) i j := by
  rw [reversed, int_sub_eq_add_neg, int_add_assoc, int_add_left_neg, int_add_zero]

theorem totalScale (c : Int) (f : Nat → Int) (n : Nat) :
    total (fun i => c * f i) n = c * total f n := by
  induction n with
  | zero => exact (int_mul_zero _).symm
  | succ n ih => rw [total, total, ih, int_mul_add]

theorem totalCongr (f g : Nat → Int) (h : ∀ i, f i = g i) (n : Nat) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih, h]

theorem standardStep (n : Nat) (a : Mat Int) (k i j : Nat) :
    M n a (k+1) i j = mm n a (M n a k) i j + alternating (k+1) * diag (e n a (k+1)) i j := by
  have h : mm n a (M n a k) i j = alternating k * mm n a (B n a k) i j := by
    unfold mm M
    rw [← totalScale]
    exact totalCongr _ _ (fun _ => int_mul_left_comm _ _ _) _
  rw [h, M, reversed, alternating, int_sub_eq_add_neg, int_mul_add,
      int_mul_neg, int_neg_mul, int_neg_mul, int_neg_neg, int_add_comm]

theorem standardCoefficient (n : Nat) (a : Mat Int) (k i j : Nat) :
    M n a (k+1) i j - mm n a (M n a k) i j = alternating (k+1) * diag (e n a (k+1)) i j := by
  rw [standardStep, int_sub_eq_add_neg, int_add_comm (mm _ _ _ _ _),
      int_add_assoc, int_add_right_neg, int_add_zero]

theorem finish (d n : Nat) (a : Mat Int) (i j : Nat)
    (h : mm d a (B d a n) i j = diag (e d a (n+1)) i j) :
    B d a (n+1) i j = 0 ∧ M d a (n+1) i j = 0 := by
  rw [M, reversed, h, int_sub_eq_add_neg, int_add_right_neg, int_mul_zero]
  exact ⟨rfl,rfl⟩

theorem cayleyHamilton2 (a : Mat Int) (i j : Fin 2) :
    B 2 a 2 i j = 0 ∧ M 2 a 2 i j = 0 :=
  finish 2 1 a i j (terminal2 a i j)

theorem cayleyHamilton3 (a : Mat Int) (i j : Fin 3) :
    B 3 a 3 i j = 0 ∧ M 3 a 3 i j = 0 :=
  finish 3 2 a i j (terminal3 a i j)

theorem cayleyHamilton4 (a : Mat Int) (i j : Fin 4) :
    B 4 a 4 i j = 0 ∧ M 4 a 4 i j = 0 :=
  finish 4 3 a i j (terminal4 a i j)

def wrong (n : Nat) (a : Mat Int) : Nat → Mat Int
  | 0 => diag 1
  | k+1 => fun i j => mm n a (wrong n a k) i j - diag (e n a (k+1)) i j

theorem wrongSigns :
    wrong 2 (diag 1) 1 0 0 + mm 2 (diag 1) (wrong 2 (diag 1) 0) 0 0 ≠ e 2 (diag 1) 1 ∧
    wrong 2 (diag 1) 2 0 0 = -2 ∧ M 2 (diag 1) 2 0 0 = 0 :=
  ⟨by decide, rfl, rfl⟩

/-- Binary words with the first coordinate split off. -/
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n

def plus : (n : Nat) → V n → V n → V n
  | 0, _, _ => ()
  | n+1, x, y => (x.1 ^^ y.1, plus n x.2 y.2)

def dot : (n : Nat) → V n → V n → Bool
  | 0, _, _ => false
  | n+1, x, y => (x.1 && y.1) ^^ dot n x.2 y.2

def sum : (n : Nat) → (V n → Int) → Int
  | 0, f => f ()
  | n+1, f => sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))

def size : Nat → Int
  | 0 => 1
  | n+1 => size n + size n

def sign (b : Bool) : Int := if b then -1 else 1

def chi (n : Nat) (a x : V n) := sign (dot n a x)
def W (n : Nat) (f : V n → Int) (a : V n) := sum n fun x => chi n a x * f x
def D (n : Nat) (f : V n → Int) (h x : V n) := f x * f (plus n x h)
def corr (n : Nat) (f : V n → Int) (h : V n) := sum n (D n f h)
def U2 (n : Nat) (f : V n → Int) :=
  sum n fun h => sum n fun k => sum n (D n (D n f h) k)
def cube (n : Nat) (f : V n → Int) (h k l x : V n) := D n (D n (D n f h) k) l x
def U3 (n : Nat) (f : V n → Int) :=
  sum n fun h => sum n fun k => sum n fun l => sum n (cube n f h k l)

def sq (a : Int) := a*a
def fourth (a : Int) := sq (sq a)
def eighth (a : Int) := sq (fourth a)
def moment (n : Nat) (f : V n → Int) (g : Int → Int) := sum n fun a => g (W n f a)

theorem addEq {a b c d : Int} (h : a = b) (k : c = d) : a+c = b+d := by rw [h,k]

theorem sum_congr (n : Nat) {f g : V n → Int} (h : ∀ x, f x = g x) :
    sum n f = sum n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact addEq (ih fun x => h (false,x)) (ih fun x => h (true,x))

theorem sum_add (n : Nat) (f g : V n → Int) :
    sum n (fun x => f x + g x) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, sum, ih, ih, int_add_assoc, int_add_left_comm
      (sum n (fun x => g (false,x))), ← int_add_assoc]

theorem scale (n : Nat) (c : Int) (f : V n → Int) :
    sum n (fun x => c * f x) = c * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih, ih, int_mul_add]

theorem scaleR (n : Nat) (f : V n → Int) (c : Int) :
    sum n (fun x => f x * c) = sum n f * c := by
  rw [sum_congr n (g := fun x => c * f x) (fun x => int_mul_comm _ _), scale, int_mul_comm]

theorem sum_const (n : Nat) (c : Int) : sum n (fun _ => c) = size n * c := by
  induction n with
  | zero => exact (int_one_mul c).symm
  | succ n ih => rw [sum, ih, size, int_add_mul]

theorem swap (m n : Nat) (f : V m → V n → Int) :
    sum m (fun x => sum n (f x)) = sum n (fun y => sum m (fun x => f x y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum, ih, ih, ← sum_add]
    rfl

theorem translate (n : Nat) (f : V n → Int) (a : V n) :
    sum n (fun x => f (plus n x a)) = sum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    cases b
    · exact addEq (ih (fun x => f (false,x)) a) (ih (fun x => f (true,x)) a)
    · exact (addEq (ih (fun x => f (true,x)) a)
        (ih (fun x => f (false,x)) a)).trans (int_add_comm _ _)

theorem plus_comm (n : Nat) (x y : V n) : plus n x y = plus n y x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [plus, plus, Bool.xor_comm, ih]

theorem cancelPlus (n : Nat) (x y : V n) : plus n x (plus n y x) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plus, plus, Bool.xor_comm y.1, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, ih]

theorem sign_xor (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> rfl

theorem shuffle (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by
  rw [int_mul_assoc, int_mul_left_comm b, ← int_mul_assoc]

theorem chi_split (n : Nat) (a x : V (n+1)) :
    chi (n+1) a x = sign (a.1 && x.1) * chi n a.2 x.2 :=
  sign_xor _ _

theorem chi_symm (n : Nat) (a x : V n) : chi n a x = chi n x a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chi_split, chi_split n x, Bool.and_comm, ih]

theorem chi_plus (n : Nat) (a x y : V n) :
    chi n a (plus n x y) = chi n a x * chi n a y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chi_split, chi_split n a x, chi_split n a y, plus]
    dsimp only
    rw [Bool.and_xor_distrib_left, sign_xor, ih, shuffle]

/-- Unnormalized identity kernel. -/
def spike : (n : Nat) → V n → V n → Int
  | 0, _, _ => 1
  | n+1, a, b => if a.1 ^^ b.1 then 0 else
      spike n a.2 b.2 + spike n a.2 b.2

theorem hadamard (n : Nat) (a b : V n) : W n (chi n a) b = spike n a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,a⟩ := a
    obtain ⟨v,b⟩ := b
    have row (t : Bool) :
        sum n (fun x => chi (n+1) (v,b) (t,x) * chi (n+1) (u,a) (t,x)) =
          (sign (v && t) * sign (u && t)) * spike n a b := by
      rw [← ih, W, ← scale]
      apply sum_congr
      intro x
      rw [chi_split, chi_split n (u,a), shuffle]
    rw [W, sum, row, row]
    cases u <;> cases v <;> change 1 * spike n a b + _ = _
    · change 1 * spike n a b + 1 * spike n a b = _
      rw [int_one_mul]; rfl
    · change 1 * spike n a b + (-1) * spike n a b = 0
      rw [int_neg_mul, int_one_mul, int_add_right_neg]
    · change 1 * spike n a b + (-1) * spike n a b = 0
      rw [int_neg_mul, int_one_mul, int_add_right_neg]
    · change 1 * spike n a b + 1 * spike n a b = _
      rw [int_one_mul]; rfl

theorem pick (n : Nat) (a : V n) (f : V n → Int) :
    sum n (fun x => spike n a x * f x) = size n * f a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,a⟩ := a
    have off (g : V n → Int) : sum n (fun x => 0 * g x) = 0 := by
      rw [scale, int_zero_mul]
    have on (g : V n → Int) :
        sum n (fun x => (spike n a x + spike n a x) * g x) = size (n+1) * g a := by
      rw [sum_congr n (g := fun x => spike n a x * g x + spike n a x * g x)
        (fun x => int_add_mul _ _ _), sum_add, ih, size, int_add_mul]
    cases u
    · exact (addEq (on (fun x => f (false,x))) (off (fun x => f (true,x)))).trans
        (int_add_zero _)
    · exact (addEq (off (fun x => f (false,x))) (on (fun x => f (true,x)))).trans
        (int_zero_add _)

theorem adjoint (n : Nat) (f g : V n → Int) :
    sum n (fun a => W n f a * g a) = sum n (fun x => f x * W n g x) := by
  unfold W
  rw [sum_congr n (g := fun a => sum n fun x => chi n a x * f x * g a)
    (fun a => (scaleR n _ _).symm), swap]
  apply sum_congr
  intro x
  rw [← scale]
  apply sum_congr
  intro a
  rw [chi_symm, int_mul_comm _ (f x), int_mul_assoc]

theorem inversion (n : Nat) (f : V n → Int) (a : V n) : W n (W n f) a = size n * f a := by
  rw [← pick n a f]
  exact (adjoint n (chi n a) f).symm.trans
    (sum_congr n fun x => congrArg (· * f x) (hadamard n a x))

theorem parseval (n : Nat) (f : V n → Int) :
    moment n f sq = size n * sum n (fun x => sq (f x)) := by
  unfold moment sq
  rw [adjoint n f (W n f), ← scale]
  apply sum_congr
  intro x
  rw [inversion, int_mul_left_comm]

theorem corrWalsh (n : Nat) (f : V n → Int) (a : V n) :
    W n (corr n f) a = sq (W n f a) := by
  unfold W corr sq
  rw [sum_congr n (g := fun h => sum n fun x => chi n a h * D n f h x)
    (fun h => (scale n _ _).symm), swap, ← scaleR]
  apply sum_congr
  intro x
  rw [← translate n (fun y => chi n a y * f y) x, ← scale]
  apply sum_congr
  intro h
  unfold D
  rw [plus_comm n h x, ← shuffle, ← chi_plus, plus_comm n x h,
      cancelPlus]

theorem sumCorr (n : Nat) (f : V n → Int) : sum n (corr n f) = sq (sum n f) := by
  unfold corr D sq
  rw [swap, ← scaleR]
  apply sum_congr
  intro x
  rw [scale]
  exact congrArg (f x * ·) ((sum_congr n (g := fun h => f (plus n h x))
    (fun h => congrArg f (plus_comm n x h))).trans (translate n f x))

theorem gowersTwo (n : Nat) (f : V n → Int) :
    moment n f fourth = size n * U2 n f := by
  calc
    _ = moment n (corr n f) sq :=
      sum_congr n fun a => congrArg sq (corrWalsh n f a).symm
    _ = _ := (parseval n _).trans (congrArg (size n * ·)
      (sum_congr n fun h => (sumCorr n (D n f h)).symm))

theorem derivativeAverage (n : Nat) (f : V n → Int) :
    U3 n f = sum n (fun h => U2 n (D n f h)) := rfl

theorem derivativeWalsh (n : Nat) (f : V n → Int) :
    sum n (fun h => moment n (D n f h) fourth) = size n * U3 n f :=
  (sum_congr n (fun h => gowersTwo n (D n f h))).trans (scale n _ _)

def diff (n : Nat) (q : V n → Bool) (h x : V n) := q x ^^ q (plus n x h)
def phase (n : Nat) (q : V n → Bool) (x : V n) := sign (q x)
def linear (n : Nat) (u : V n → Bool) := ∀ x h, u (plus n x h) = (u x ^^ u h)

/-- Finite XORs of constants, linear forms and products of two linear forms. -/
inductive Quadratic (n : Nat) : (V n → Bool) → Prop where
  | const (b : Bool) : Quadratic n (fun _ => b)
  | lin {u} : linear n u → Quadratic n u
  | pair {u v} : linear n u → linear n v → Quadratic n (fun x => u x && v x)
  | add {q r} : Quadratic n q → Quadratic n r → Quadratic n (fun x => q x ^^ r x)

theorem xorShuffle (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem diffAdd (n : Nat) (u v : V n → Bool) (h x : V n) :
    diff n (fun y => u y ^^ v y) h x = (diff n u h x ^^ diff n v h x) :=
  xorShuffle _ _ _ _

theorem polar (n : Nat) {u v : V n → Bool} (hu : linear n u) (hv : linear n v)
    (h k x : V n) : diff n (diff n (fun y => u y && v y) h) k x =
      ((u h && v k) ^^ (u k && v h)) := by
  unfold diff
  dsimp only
  rw [hu (plus n x k), hv (plus n x k), hu x h, hv x h, hu x k, hv x k]
  cases u x <;> cases v x <;> cases u h <;> cases v h <;> cases u k <;> cases v k <;> rfl

theorem annihilate (n : Nat) {q : V n → Bool} (hq : Quadratic n q) (h k l x : V n) :
    diff n (diff n (diff n q h) k) l x = false := by
  induction hq with
  | const b => exact Bool.xor_self _
  | @lin u hu =>
    unfold diff
    rw [hu (plus n (plus n x l) k), hu (plus n x k) h, hu (plus n x l) h, hu x h]
    have cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
    rw [cancel, cancel (u (plus n x k)), cancel (u (plus n x l)),
        cancel (u (plus n (plus n x l) k)), Bool.xor_self]
  | pair hu hv =>
    change (diff n (diff n _ h) k x ^^ diff n (diff n _ h) k (plus n x l)) = false
    rw [polar n hu hv, polar n hu hv, Bool.xor_self]
  | @add q r _ _ iq ir =>
    unfold diff at *
    rw [xorShuffle (q x), xorShuffle (q (plus n x k)), xorShuffle (q (plus n x l)),
      xorShuffle (q (plus n (plus n x l) k)),
      xorShuffle (q x ^^ _), xorShuffle (q (plus n x l) ^^ _),
      xorShuffle ((q x ^^ _) ^^ _), iq, ir]
    rfl

theorem cubePhase (n : Nat) {q : V n → Bool} (hq : Quadratic n q) (h k l x : V n) :
    cube n (phase n q) h k l x = 1 := by
  unfold cube D phase
  repeat rw [← sign_xor]
  exact congrArg sign (annihilate n hq h k l x)

theorem maximal (n : Nat) {q : V n → Bool} (hq : Quadratic n q) :
    U3 n (phase n q) = fourth (size n) := by
  have eq : U3 n (phase n q) = sum n (fun _ => sum n fun _ => sum n fun _ => sum n fun _ => 1) :=
    sum_congr n fun h => sum_congr n fun k => sum_congr n fun l => sum_congr n fun x =>
      cubePhase n hq h k l x
  rw [eq, sum_const, sum_const, sum_const, sum_const, int_mul_one, ← int_mul_assoc (size n) (size n)]
  rfl

theorem dotLinear (n : Nat) (a : V n) : linear n (dot n a) := by
  intro x h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, plus, dot, dot]
    dsimp only
    rw [Bool.and_xor_distrib_left, ih, xorShuffle]

theorem spikeSelf (n : Nat) (a : V n) : spike n a a = size n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spike, Bool.xor_self, ih]; rfl

theorem spikeChoice (n : Nat) (a b : V n) : spike n a b = 0 ∨ a = b := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    obtain ⟨u,a⟩ := a
    obtain ⟨v,b⟩ := b
    cases ih a b with
    | inl h =>
      left
      rw [spike]
      dsimp only
      rw [h]
      cases u <;> cases v <;> rfl
    | inr h =>
      cases h
      cases u <;> cases v
      · exact .inr rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr rfl

theorem collapse (n : Nat) (a b : V (n+1)) : W (n+1) (chi (n+1) a) b % 2 = 0 := by
  rw [hadamard]
  cases spikeChoice (n+1) a b with
  | inl h => rw [h]; rfl
  | inr h =>
    rw [h, spikeSelf, size]
    have even (x : Int) : (x+x) % 2 = 0 := by
      have t : x+x = 0 + 2*x := by
        rw [int_zero_add, show (2:Int) = 1+1 from rfl, int_add_mul, int_one_mul]
      rw [t, modTwo]; rfl
    exact even _

theorem characterTrap (n : Nat) (a : V n) :
    U3 n (chi n a) = fourth (size n) ∧ moment n (chi n a) eighth = eighth (size n) := by
  refine ⟨maximal n (.lin (dotLinear n a)), ?_⟩
  let g := fun x => x * sq x * fourth x
  have power (x : Int) : eighth x = x * g x := by
    unfold g eighth fourth sq
    repeat rw [int_mul_assoc]
  calc
    _ = sum n (fun x => spike n a x * g (spike n a x)) := by
      apply sum_congr
      intro x
      rw [hadamard, power]
    _ = _ := by rw [pick, spikeSelf, ← power]

@[reducible] def dim : Nat → Nat
  | 0 => 0
  | m+1 => dim m + 2

def pairs : (m : Nat) → V (dim m) → Bool
  | 0, _ => false
  | m+1, x => (x.1 && x.2.1) ^^ pairs m x.2.2

def bent (m : Nat) := phase (dim m) (pairs m)

theorem liftQuad (n : Nat) {q : V n → Bool} (hq : Quadratic n q) :
    Quadratic (n+1) (fun x => q x.2) := by
  induction hq with
  | const b => exact .const b
  | @lin u hu => exact .lin (fun x h => hu x.2 h.2)
  | @pair u v hu hv =>
    exact .pair (n := n+1) (u := fun x => u x.2) (v := fun x => v x.2)
      (fun x h => hu x.2 h.2) (fun x h => hv x.2 h.2)
  | add _ _ p q => exact .add p q

theorem pairsQuad (m : Nat) : Quadratic (dim m) (pairs m) := by
  induction m with
  | zero => exact .const false
  | succ m ih =>
    exact .add (.pair (n := dim m + 2) (u := fun x => x.1) (v := fun x => x.2.1)
      (fun _ _ => rfl) (fun _ _ => rfl)) (liftQuad _ (liftQuad _ ih))

theorem pairRow (m : Nat) (a b u v : Bool) (s : V (dim m)) :
    sum (dim m) (fun x => chi (dim m + 2) (a,b,s) (u,v,x) * bent (m+1) (u,v,x)) =
    (sign ((a && u) ^^ (b && v)) * sign (u && v)) * W (dim m) (bent m) s := by
  rw [W, ← scale]
  apply sum_congr
  intro x
  change sign ((a && u) ^^ ((b && v) ^^ dot (dim m) s x)) *
    sign ((u && v) ^^ pairs m x) = _ * (sign (dot (dim m) s x) * sign (pairs m x))
  rw [← Bool.xor_assoc, sign_xor, sign_xor (u && v), shuffle]

theorem butterfly (a b : Bool) (z : Int) :
    let row := fun u v => (sign ((a && u) ^^ (b && v)) * sign (u && v)) * z
    (row false false + row false true) + (row true false + row true true) =
      sign (a && b) * (z+z) := by
  cases a <;> cases b
  · change 1*z + 1*z + (1*z + (-1)*z) = 1*(z+z)
    rw [int_neg_mul, int_one_mul, int_add_right_neg, int_add_zero, int_one_mul]
  · change 1*z + (-1)*z + (1*z + 1*z) = 1*(z+z)
    rw [int_neg_mul, int_one_mul, int_add_right_neg, int_zero_add, int_one_mul]
  · change 1*z + 1*z + ((-1)*z + 1*z) = 1*(z+z)
    rw [int_neg_mul, int_one_mul, int_add_left_neg, int_add_zero, int_one_mul]
  · change 1*z + (-1)*z + ((-1)*z + (-1)*z) = (-1)*(z+z)
    rw [int_neg_mul, int_one_mul, int_add_right_neg, int_zero_add, int_mul_add, int_neg_mul, int_one_mul]

theorem flat (m : Nat) (s : V (dim m)) :
    W (dim m) (bent m) s = size m * bent m s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨a,b,s⟩ := s
    change W (dim m + 2) (bent (m+1)) (a,b,s) = _
    rw [W, sum, sum, sum, pairRow, pairRow, pairRow, pairRow, butterfly, ih]
    change _ = (size m + size m) * sign ((a && b) ^^ pairs m s)
    rw [sign_xor, ← int_add_mul, int_mul_left_comm]
    rfl

theorem flatAbs (m : Nat) (s : V (dim m)) :
    W (dim m) (bent m) s = size m ∨ W (dim m) (bent m) s = -size m := by
  rw [flat, bent, phase]
  cases pairs m s
  · exact .inl (int_mul_one _)
  · exact .inr ((int_mul_neg _ 1).trans (congrArg Neg.neg (int_mul_one _)))

theorem bentMoments (m : Nat) :
    moment (dim m) (bent m) fourth = size (dim m) * fourth (size m) ∧
    moment (dim m) (bent m) eighth = size (dim m) * eighth (size m) := by
  have h (s : V (dim m)) : sq (W (dim m) (bent m) s) = sq (size m) := by
    cases flatAbs m s with
    | inl t => rw [t]
    | inr t => rw [t, sq, int_neg_mul, int_mul_neg, int_neg_neg]; rfl
  exact ⟨(sum_congr _ (fun s => congrArg sq (h s))).trans (sum_const _ _),
         (sum_congr _ (fun s => congrArg sq (congrArg sq (h s)))).trans (sum_const _ _)⟩

theorem doubleInj {x y : Int} (h : x+x = y+y) : x = y := by
  have inj {a b : Nat} (t : a+a = b+b) : a = b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1)
    rw [Nat.mul_comm, Nat.mul_comm 2, Nat.mul_two, Nat.mul_two, t]
  cases x <;> cases y
  · exact congrArg Int.ofNat (inj (Int.ofNat.inj h))
  · cases h
  · cases h
  · exact congrArg Int.negSucc (inj (Nat.succ.inj (Int.negSucc.inj h)))

theorem cancelSize (n : Nat) {x y : Int} (h : size n * x = size n * y) : x = y := by
  induction n with
  | zero => rw [size, int_one_mul, int_one_mul] at h; exact h
  | succ n ih =>
    rw [size, int_add_mul, int_add_mul] at h
    exact ih (doubleInj h)

theorem bentU2 (m : Nat) : U2 (dim m) (bent m) = fourth (size m) :=
  cancelSize _ ((gowersTwo _ _).symm.trans (bentMoments m).1)

theorem bentU3 (m : Nat) : U3 (dim m) (bent m) = fourth (size (dim m)) :=
  maximal _ (pairsQuad m)

theorem normalizationCheck :
    moment 2 (bent 1) fourth ≠ 16 * U2 2 (bent 1) ∧
    sum 2 (fun h => moment 2 (D 2 (bent 1) h) fourth) ≠ 16 * U3 2 (bent 1) := by
  rw [derivativeWalsh, gowersTwo]
  change size 2 * U2 (dim 1) (bent 1) ≠ 16 * U2 (dim 1) (bent 1) ∧
    size 2 * U3 (dim 1) (bent 1) ≠ 16 * U3 (dim 1) (bent 1)
  rw [bentU2, bentU3]
  decide

/-- N is the order of the group. Compare both eighth moments over N^8. -/
def Separation (m : Nat) (N amplitude factor : Int) : Prop :=
  size (dim m) = N ∧
  (∀ s, W (dim m) (bent m) s = amplitude ∨ W (dim m) (bent m) s = -amplitude) ∧
  U2 (dim m) (bent m) * N = N*N*N ∧
  U3 (dim m) (bent m) = fourth N ∧
  moment (dim m) (bent m) eighth * factor = eighth N ∧
  moment (dim m) (bent m) eighth ≠ U3 (dim m) (bent m) * fourth N

theorem separation2 : Separation 1 4 2 64 := by
  unfold Separation
  rw [bentU2, bentU3, (bentMoments 1).2]
  exact ⟨rfl, flatAbs 1, rfl, rfl, rfl, by decide⟩

theorem separation4 : Separation 2 16 4 4096 := by
  unfold Separation
  rw [bentU2, bentU3, (bentMoments 2).2]
  exact ⟨rfl, flatAbs 2, rfl, rfl, rfl, by decide⟩

theorem separation6 : Separation 3 64 8 262144 := by
  unfold Separation
  rw [bentU2, bentU3, (bentMoments 3).2]
  exact ⟨rfl, flatAbs 3, rfl, rfl, rfl, by decide⟩

theorem hadamardGram (n : Nat) (a b : V n) :
    (a = b → sum n (fun x => chi n a x * chi n b x) = size n) ∧
    (a ≠ b → sum n (fun x => chi n a x * chi n b x) = 0) := by
  change (a = b → W n (chi n b) a = _) ∧ (a ≠ b → W n (chi n b) a = _)
  rw [hadamard]
  constructor
  · intro h
    rw [h, spikeSelf]
  · intro h
    cases spikeChoice n b a with
    | inl z => exact z
    | inr e => exact False.elim (h e.symm)

end Exact
