import Init

namespace EllipticTwistTrace2D

/- Constructive integer arithmetic adapted from KrzyzSchurLaguerreEnvelope
   and its source Coxeter600CellHopfEpiJEPA.Poly in this repository. -/
namespace Arithmetic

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

end Arithmetic
open Arithmetic

theorem square (x : Int) : x ^ 2 = x * x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (congrArg (· * n) (Nat.one_mul n))
  | negSucc n =>
    exact congrArg Int.ofNat (congrArg (· * (n+1)) (Nat.one_mul (n+1)))

theorem solve_sum {a b c : Int} (e : a = b + c) : b = a - c := by
  rw [e, int_sub_eq_add_neg, int_add_assoc, int_add_right_neg, int_add_zero]

structure Mat2 (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev M := Mat2 Int

def mul (g h : M) : M :=
  ⟨g.a*h.a + g.b*h.c, g.a*h.b + g.b*h.d, g.c*h.a + g.d*h.c, g.c*h.b + g.d*h.d⟩
def add (g h : M) : M := ⟨g.a+h.a, g.b+h.b, g.c+h.c, g.d+h.d⟩
def sub (g h : M) : M := ⟨g.a-h.a, g.b-h.b, g.c-h.c, g.d-h.d⟩
def smul (k : Int) (g : M) : M := ⟨k*g.a, k*g.b, k*g.c, k*g.d⟩
def id : M := ⟨1,0,0,1⟩
def zero : M := ⟨0,0,0,0⟩
def tr (g : M) := g.a + g.d
def det (g : M) := g.a*g.d - g.b*g.c
def adj (g : M) : M := ⟨g.d, -g.b, -g.c, g.a⟩
instance : Mul M := ⟨mul⟩
instance : Add M := ⟨add⟩
instance : Sub M := ⟨sub⟩

def pow (g : M) : Nat → M
  | 0 => id
  | n+1 => pow g n * g

theorem ext {g h : M} (a : g.a = h.a) (b : g.b = h.b)
    (c : g.c = h.c) (d : g.d = h.d) : g = h := by
  cases g; cases h
  congr

theorem entry_mul (g h : M) : g * h = mul g h := rfl
theorem entry_add (g h : M) : g + h = add g h := rfl

-- Exclude eq_self so reflexive goals close by rfl without propositional extensionality.
local macro "entries" : tactic => `(tactic|
  (try apply ext) <;>
    simp only [-eq_self, entry_mul, entry_add, mul, add, smul, tr, adj, det, id, int_sub_eq_add_neg,
      int_mul_add, int_add_mul, int_mul_zero, int_zero_mul, int_mul_one, int_one_mul,
      int_mul_neg, int_neg_mul, int_neg_add, int_neg_neg, int_mul_assoc, int_mul_left_comm,
      int_mul_comm, int_add_assoc, int_add_left_comm, int_add_comm, int_add_right_neg,
      int_add_left_neg, int_add_zero, int_zero_add] <;> rfl)

theorem mul_assoc (g h k : M) : g * h * k = g * (h * k) := by entries
theorem tr_mul_comm (g h : M) : tr (g * h) = tr (h * g) := by entries
theorem det_adj (h : M) : det (adj h) = det h := by entries
theorem tr_adj (h : M) : tr (adj h) = tr h := by entries
theorem adj_adj (h : M) : adj (adj h) = h := by entries
theorem adj_product (g h : M) : adj (g * h) = adj h * adj g := by entries
theorem add_adj (h : M) : h + adj h = smul (tr h) id := by entries
theorem mul_adj (h : M) : h * adj h = smul (det h) id := by entries
theorem adj_mul (h : M) : adj h * h = smul (det h) id := by entries
theorem mul_id (g : M) : g * id = g := by entries
theorem id_mul (g : M) : id * g = g := by entries
theorem mul_smul (k : Int) (g h : M) : g * smul k h = smul k (g * h) := by entries
theorem smul_mul (k : Int) (g h : M) : smul k g * h = smul k (g * h) := by entries
theorem mul_add (g h k : M) : g * (h + k) = g * h + g * k := by entries
theorem tr_add (g h : M) : tr (g + h) = tr g + tr h := by entries
theorem tr_smul (k : Int) (g : M) : tr (smul k g) = k * tr g := by entries

theorem det_mul (g h : M) : det (g * h) = det g * det h := by
  have e := mul_adj (g * h)
  rw [adj_product, mul_assoc g h, ← mul_assoc h, mul_adj, smul_mul, id_mul,
    mul_smul, mul_adj] at e
  have f := congrArg Mat2.a e.symm
  change det (g * h) * 1 = det h * (det g * 1) at f
  rw [int_mul_one, int_mul_one, int_mul_comm (det h)] at f
  exact f

theorem cayley_hamilton (h : M) : h * h + smul (det h) id = smul (tr h) h := by
  rw [← mul_adj, ← mul_add, add_adj, mul_smul, mul_id]

theorem trace_identity (g h : M) : tr g * tr h = tr (g * h) + tr (g * adj h) := by
  rw [← tr_add, ← mul_add, add_adj, mul_smul, mul_id, tr_smul, int_mul_comm]

theorem trace_inverse (g h hInv : M) (d : Int) (e : h * hInv = smul d id) :
    d * (tr g * tr h) = d * tr (g * h) + det h * tr (g * hInv) := by
  have f := congrArg (fun k => adj h * k) e
  change adj h * (h * hInv) = adj h * smul d id at f
  rw [← mul_assoc, adj_mul, smul_mul, id_mul, mul_smul, mul_id] at f
  rw [trace_identity, int_mul_add, ← tr_smul d (g * adj h), ← mul_smul, ← f, mul_smul, tr_smul]

theorem trace_sl2 (g h : M) (e : det h = 1) :
    tr g * tr h = tr (g * h) + tr (g * adj h) := by
  have f := trace_inverse g h (adj h) 1 (by rw [mul_adj, e])
  rw [e, int_one_mul, int_one_mul, int_one_mul] at f
  exact f

theorem trace_step (k g : M) :
    tr (k * g * g) = tr g * tr (k * g) - det g * tr k := by
  apply solve_sum
  have e := congrArg (fun x => tr (k * x)) (cayley_hamilton g).symm
  change tr (k * smul (tr g) g) = tr (k * (g * g + smul (det g) id)) at e
  rw [mul_smul, tr_smul, mul_add, ← mul_assoc, mul_smul, mul_id, tr_add, tr_smul] at e
  exact e

theorem trace_recurrence (g : M) (n : Nat) :
    tr (pow g (n+2)) = tr g * tr (pow g (n+1)) - det g * tr (pow g n) :=
  trace_step (pow g n) g

theorem trace_square (g : M) : tr (pow g 2) = tr g * tr g - 2 * det g := by
  have e := trace_recurrence g 0
  change tr (pow g 2) = tr g * tr (id * g) - det g * 2 at e
  rw [id_mul, int_mul_comm (det g)] at e
  exact e

theorem trace_gg (g : M) : tr (g * g) = tr g * tr g - 2 * det g := by
  have e := trace_square g
  change tr (id * g * g) = _ at e
  rw [id_mul] at e
  exact e

-- Pair gh with hg. The other term is cyclically equivalent to g²h².
theorem fricke_vogt (g h : M) :
    tr (g * h * adj g * adj h) =
      det h * (tr g)^2 + det g * (tr h)^2 + (tr (g * h))^2 -
      tr g * tr h * tr (g * h) - 2 * det g * det h := by
  have e := trace_identity (g * h) (h * g)
  rw [tr_mul_comm h g, adj_product, ← mul_assoc (g*h) (adj g), int_add_comm] at e
  rw [solve_sum e, ← mul_assoc (g*h) h, tr_mul_comm _ g, ← mul_assoc g (g*h),
    ← mul_assoc g g, trace_step, tr_mul_comm (g*g) h, ← mul_assoc h g,
    trace_step, tr_mul_comm h g, trace_gg, square, square, square]
  simp only [-eq_self, int_sub_eq_add_neg, int_mul_add, int_neg_add, int_mul_neg,
    int_neg_neg, int_mul_assoc, int_mul_comm, int_mul_left_comm, int_add_assoc,
    int_add_left_comm]
  rfl

theorem markoff_fricke (g h : M) (eg : det g = 1) (eh : det h = 1) :
    tr (g * h * adj g * adj h) =
      (tr g)^2 + (tr h)^2 + (tr (g * h))^2 - tr g * tr h * tr (g * h) - 2 := by
  rw [fricke_vogt, eg, eh, int_one_mul, int_one_mul, int_mul_one, int_mul_one]

theorem wrong_sign :
    tr id * tr id ≠ tr (id * id) - tr (id * adj id) := by decide

def frobenius (a p : Int) : M := ⟨a,-p,1,0⟩

theorem frobenius_bridge (a p : Int) :
    tr (frobenius a p) = a ∧ det (frobenius a p) = p ∧
    tr (pow (frobenius a p) 2) = a^2 - 2*p := by
  have t : tr (frobenius a p) = a := int_add_zero a
  have d : det (frobenius a p) = p := by
    change a * 0 - -p * 1 = p
    rw [int_mul_zero, int_mul_one, int_sub_eq_add_neg, int_neg_neg, int_zero_add]
  exact ⟨t, d, by rw [trace_square, t, d, square]⟩

/- Exact affine coordinates. Fractions need not be reduced. All denominators
   in a witness are positive, and equality is checked by cross multiplication. -/
structure Frac where
  num : Int
  den : Int

def plus (x y : Frac) : Frac := ⟨x.num*y.den + y.num*x.den, x.den*y.den⟩
def times (x y : Frac) : Frac := ⟨x.num*y.num, x.den*y.den⟩
abbrev same (x y : Frac) := x.num*y.den = y.num*x.den

structure Point where
  x : Frac
  y : Frac

abbrev onCurve (A B : Int) (r : Point) :=
  0 < r.x.den ∧ 0 < r.y.den ∧
  r.y.num^2 * r.x.den^3 =
    (r.x.num^3 + A*r.x.num*r.x.den^2 + B*r.x.den^3) * r.y.den^2

-- x₃ + x₁ + x₂ = m² and y₃ + y₁ = m(x₁ - x₃).
abbrev sumCoordinates (r s t : Point) (m : Frac) :=
  0 < m.den ∧ same (plus t.x (plus r.x s.x)) (times m m) ∧
  same (plus (plus t.y r.y) (times m t.x)) (times m r.x)

abbrev tangent (A B : Int) (r t : Point) (m : Frac) :=
  onCurve A B r ∧ onCurve A B t ∧ r.y.num ≠ 0 ∧
  same (times m (plus r.y r.y)) (plus (times ⟨3,1⟩ (times r.x r.x)) ⟨A,1⟩) ∧
  sumCoordinates r r t m

abbrev chord (A B : Int) (r s t : Point) (m : Frac) :=
  onCurve A B r ∧ onCurve A B s ∧ onCurve A B t ∧ ¬ same r.x s.x ∧
  same (plus (times m s.x) r.y) (plus (times m r.x) s.y) ∧
  sumCoordinates r s t m

def discriminant (A B : Int) := -16 * (4*A^3 + 27*B^2)

def P : Point := ⟨⟨25,4⟩, ⟨75,8⟩⟩
def twoP : Point := ⟨⟨1681,144⟩, ⟨-62279,1728⟩⟩
def threeP : Point := ⟨⟨127351225,2439844⟩, ⟨1430549626725,3811036328⟩⟩

theorem level32_double : tangent (-25) 0 P twoP ⟨59,12⟩ := by decide
theorem level32_add : chord (-25) 0 twoP P threeP ⟨-78479,9372⟩ := by decide

theorem level32_points : onCurve (-25) 0 P ∧ onCurve (-25) 0 twoP ∧
    onCurve (-25) 0 threeP :=
  ⟨level32_double.1, level32_double.2.1, level32_add.2.2.1⟩

theorem level32_nagell_lutz :
    discriminant (-25) 0 = 1000000 ∧ discriminant (-25) 0 ≠ 0 ∧
    Nat.gcd 25 4 = 1 ∧ (4 : Nat) ≠ 1 ∧ P.x.num % P.x.den ≠ 0 := by decide

theorem right_triangle :
    (3*3)^2 + (20*2)^2 = (41 : Nat)^2 ∧ 3*20 = 5*(2*2*3) := by decide

def Q : Point := ⟨⟨537,4⟩, ⟨-26109,8⟩⟩
def twoQ : Point := ⟨⟨-3891186615,14961424⟩, ⟨255081532234437,57870788032⟩⟩

theorem level11_double :
    tangent (-73008) 18032976 Q twoQ ⟨11223,3868⟩ := by decide

theorem level11_points : onCurve (-73008) 18032976 Q ∧ onCurve (-73008) 18032976 twoQ :=
  ⟨level11_double.1, level11_double.2.1⟩

theorem level11_nagell_lutz :
    discriminant (-73008) 18032976 = -115576038274904064 ∧
    discriminant (-73008) 18032976 = -(2^12 * 3^12 * 11 * 13^6) ∧
    discriminant (-73008) 18032976 ≠ 0 ∧
    Nat.gcd 537 4 = 1 ∧ (4 : Nat) ≠ 1 ∧ Q.x.num % Q.x.den ≠ 0 := by decide

/- Finite fields. Sum over the representatives 0,...,p-1 and include
   the point at infinity. No character formula is used for point counts. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow f n + f n

def roots (r p : Nat) : Nat :=
  sumBelow (fun y => if y*y % p = r % p then 1 else 0) p

def countE (A B p : Nat) : Nat :=
  1 + sumBelow (fun x => roots (x*x*x + A*x + B) p) p

def traceE (A B p : Nat) : Int := (p : Int) + 1 - (countE A B p : Int)

def legendre (d p : Nat) : Int :=
  if d % p = 0 then 0 else if roots d p = 0 then -1 else 1

def negResidue (a p : Nat) := (p - a % p) % p
def a1 (p : Nat) := traceE (negResidue 1 p) 0 p
def a5 (p : Nat) := traceE (negResidue 25 p) 0 p
def a11 (p : Nat) := traceE (negResidue 432 p) 8208 p
def a13Twist (p : Nat) := traceE (negResidue 73008 p) 18032976 p

def primes32 := [3,7,11,13,17,19,23,29,31,37,41,43,47]
def primes11 := [5,7,17,19,23,29,31,37,41,43,47]

abbrev twistData (a b : Nat → Int) (d p : Nat) :=
  b p = legendre d p * a p ∧ (a p)^2 ≤ 4*(p : Int) ∧ (b p)^2 ≤ 4*(p : Int)

theorem split_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem of_all {R : Nat → Prop} [DecidablePred R] {ps : List Nat}
    (check : ps.all (fun p => decide (R p)) = true) {p : Nat} (mem : p ∈ ps) : R p := by
  induction mem with
  | head =>
    apply of_decide_eq_true
    exact (split_and check).1
  | tail _ _ ih => exact ih (split_and check).2

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem level32_twist (p : Nat) (hp : p ∈ primes32) :
    twistData a1 a5 5 p ∧ (p % 4 = 3 → a1 p = 0 ∧ a5 p = 0) := by
  apply of_all (R := fun q => twistData a1 a5 5 q ∧
    (q % 4 = 3 → a1 q = 0 ∧ a5 q = 0)) _ hp
  decide

theorem level11_twist (p : Nat) (hp : p ∈ primes11) : twistData a11 a13Twist 13 p := by
  apply of_all (R := twistData a11 a13Twist 13) _ hp
  decide

theorem cm_vanishing (p : Nat) (hp : p ∈ primes32) (h : p % 4 = 3) :
    a1 p = 0 ∧ a5 p = 0 := (level32_twist p hp).2 h

theorem twist_coefficients :
    (-1 : Int)*5^2 = -25 ∧ (-432 : Int)*13^2 = -73008 ∧
    (8208 : Int)*13^3 = 18032976 := by decide

-- The matrix expression for the degree-two count, with the trace
-- obtained from the enumerator. This is a polynomial identity.
theorem degree_two_formula (A B p : Nat) :
    (p : Int)^2 + 1 - tr (pow (frobenius (traceE A B p) p) 2) =
    (p : Int)^2 + 1 - ((traceE A B p)^2 - 2*p) := by
  rw [(frobenius_bridge (traceE A B p) p).2.2]

end EllipticTwistTrace2D
