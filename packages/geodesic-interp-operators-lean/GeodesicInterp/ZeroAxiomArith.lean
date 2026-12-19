/-
SPDX-License-Identifier: Apache-2.0

Constructive Pure-Init zero-axiom arithmetic over Nat, Int, multivariate
Int polynomials, and unquotiented exact rationals RatZ.

Every theorem in this module depends on literally [] axioms (no propext,
no Classical.choice, no Quot.sound, no sorryAx, no native_decide).
-/

namespace GeodesicInterp

theorem congrArg2 {α β γ : Sort _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  cases ha
  cases hb
  rfl

/-! ## Part 1: Constructive Zero-Axiom `Nat` Helpers -/

theorem nat_add_zero (n : Nat) : n + 0 = n := rfl

theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

theorem nat_add_succ (a b : Nat) : a + Nat.succ b = Nat.succ (a + b) := rfl

theorem nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (nat_zero_add a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (nat_add_comm a b)) (nat_succ_add b a).symm

theorem nat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem nat_zero_mul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => nat_zero_mul n

theorem nat_succ_mul (a : Nat) : ∀ b : Nat, Nat.succ a * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    change Nat.succ a * b + Nat.succ a = (a * b + a) + Nat.succ b
    rw [nat_succ_mul a b]
    change Nat.succ ((a * b + b) + a) = Nat.succ ((a * b + a) + b)
    apply congrArg Nat.succ
    rw [nat_add_assoc, nat_add_comm b a, ← nat_add_assoc]

theorem nat_mul_comm (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (nat_zero_mul a).symm
  | b + 1 => by
    change a * b + a = Nat.succ b * a
    rw [nat_mul_comm a b, nat_succ_mul]

theorem nat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_mul_add a b c, nat_add_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm (a + b) c, nat_mul_add c a b, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_mul_add]

theorem nat_mul_one (a : Nat) : a * 1 = a := nat_zero_add a

theorem nat_one_mul (a : Nat) : 1 * a = a := by
  rw [nat_mul_comm 1 a]
  exact nat_mul_one a

theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by
    change Nat.pred (0 - n) = 0
    rw [nat_zero_sub n]
    rfl

theorem nat_succ_sub_succ (a : Nat) : ∀ b : Nat, Nat.succ a - Nat.succ b = a - b
  | 0 => rfl
  | b + 1 => by
    change Nat.pred (Nat.succ a - Nat.succ b) = Nat.pred (a - b)
    rw [nat_succ_sub_succ a b]

theorem nat_add_left_cancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => by
    rw [nat_zero_add b, nat_zero_add c] at h
    exact h
  | a + 1, b, c, h => by
    rw [nat_succ_add a b, nat_succ_add a c] at h
    exact nat_add_left_cancel (Nat.succ.inj h)

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [nat_add_comm a c, nat_add_comm b c] at h
  exact nat_add_left_cancel h

theorem nat_add_sub_cancel_right (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by
    change Nat.succ (a + b) - Nat.succ b = a
    rw [nat_succ_sub_succ]
    exact nat_add_sub_cancel_right a b

theorem nat_sub_self (a : Nat) : a - a = 0 := by
  have h := nat_add_sub_cancel_right 0 a
  rw [nat_zero_add] at h
  exact h

theorem nat_sub_add_right (a b : Nat) : ∀ c : Nat, (a + c) - (b + c) = a - b
  | 0 => rfl
  | c + 1 => by
    change Nat.succ (a + c) - Nat.succ (b + c) = a - b
    rw [nat_succ_sub_succ]
    exact nat_sub_add_right a b c

/-! ## Part 2: Constructive Zero-Axiom `Int` Ring via `Int.subNatNat` -/

theorem subNatNat_ofNat (a : Nat) : Int.subNatNat a 0 = Int.ofNat a := by
  unfold Int.subNatNat
  rw [nat_zero_sub]
  rfl

theorem subNatNat_zero_succ (b : Nat) : Int.subNatNat 0 (Nat.succ b) = Int.negSucc b := rfl

theorem subNatNat_succ_succ (a b : Nat) :
    Int.subNatNat (Nat.succ a) (Nat.succ b) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [nat_succ_sub_succ b a]
  cases (b - a) with
  | zero => exact congrArg Int.ofNat (nat_succ_sub_succ a b)
  | succ _ => rfl

theorem subNatNat_add_cancel_right (a b : Nat) :
    ∀ k : Nat, Int.subNatNat (a + k) (b + k) = Int.subNatNat a b
  | 0 => rfl
  | k + 1 => Eq.trans (subNatNat_succ_succ (a + k) (b + k)) (subNatNat_add_cancel_right a b k)

theorem subNatNat_self (a : Nat) : Int.subNatNat a a = 0 := by
  have h := subNatNat_add_cancel_right 0 0 a
  rw [nat_zero_add] at h
  exact h

theorem subNatNat_eq_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  calc
    Int.subNatNat a b = Int.subNatNat (a + d) (b + d) := (subNatNat_add_cancel_right a b d).symm
    _ = Int.subNatNat (c + b) (d + b) := by rw [h, nat_add_comm b d]
    _ = Int.subNatNat c d := subNatNat_add_cancel_right c d b

theorem subNatNat_cases : ∀ a b : Nat,
    (∃ k : Nat, a = k + b ∧ Int.subNatNat a b = Int.ofNat k) ∨
    (∃ k : Nat, b = a + (k + 1) ∧ Int.subNatNat a b = Int.negSucc k)
  | a, 0 => Or.inl ⟨a, rfl, subNatNat_ofNat a⟩
  | 0, b + 1 => Or.inr ⟨b, (nat_zero_add (b + 1)).symm, rfl⟩
  | a + 1, b + 1 =>
    match subNatNat_cases a b with
    | Or.inl ⟨k, hab, heq⟩ =>
      Or.inl ⟨k, congrArg Nat.succ hab, Eq.trans (subNatNat_succ_succ a b) heq⟩
    | Or.inr ⟨k, hba, heq⟩ =>
      Or.inr ⟨k, Eq.trans (congrArg Nat.succ hba) (nat_succ_add a (k + 1)).symm,
        Eq.trans (subNatNat_succ_succ a b) heq⟩

theorem subNatNat_eq_iff_add_eq (a b c d : Nat)
    (h : Int.subNatNat a b = Int.subNatNat c d) : a + d = c + b := by
  cases subNatNat_cases a b with
  | inl h1 =>
    rcases h1 with ⟨m, rfl, he1⟩
    cases subNatNat_cases c d with
    | inl h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2] at h
      have hmn : m = n := Int.ofNat.inj h
      rw [hmn, nat_add_assoc, nat_add_comm b d, ← nat_add_assoc]
    | inr h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2] at h
      exact False.elim (Int.noConfusion h)
  | inr h1 =>
    rcases h1 with ⟨m, rfl, he1⟩
    cases subNatNat_cases c d with
    | inl h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2] at h
      exact False.elim (Int.noConfusion h)
    | inr h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2] at h
      have hmn : m = n := Int.negSucc.inj h
      rw [hmn, ← nat_add_assoc a c (n + 1), nat_add_comm a c, nat_add_assoc c a (n + 1)]

theorem int_as_subNatNat : ∀ x : Int, ∃ a b : Nat, x = Int.subNatNat a b
  | Int.ofNat n => ⟨n, 0, (subNatNat_ofNat n).symm⟩
  | Int.negSucc n => ⟨0, n + 1, rfl⟩

theorem int_neg_subNatNat (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  cases subNatNat_cases a b with
  | inl h =>
    rcases h with ⟨k, rfl, heq⟩
    rw [heq]
    cases k with
    | zero =>
      rw [nat_zero_add, subNatNat_self]
      rfl
    | succ m =>
      apply Eq.trans (b := Int.subNatNat 0 (m + 1)) rfl
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add, nat_add_comm (m + 1) b]
  | inr h =>
    rcases h with ⟨k, rfl, heq⟩
    rw [heq]
    apply Eq.trans (b := Int.subNatNat (k + 1) 0) (subNatNat_ofNat (k + 1)).symm
    apply subNatNat_eq_of_add_eq
    exact nat_add_comm (k + 1) a

theorem int_add_subNatNat (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases subNatNat_cases a b with
  | inl h1 =>
    rcases h1 with ⟨m, rfl, he1⟩
    cases subNatNat_cases c d with
    | inl h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.ofNat (m + n) = Int.subNatNat (m + b + (n + d)) (b + d)
      rw [← subNatNat_ofNat (m + n)]
      apply subNatNat_eq_of_add_eq
      rw [nat_add_zero, nat_add_assoc m b (n + d), ← nat_add_assoc b n d, nat_add_comm b n,
        nat_add_assoc n b d, ← nat_add_assoc m n (b + d)]
    | inr h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.subNatNat m (n + 1) = Int.subNatNat (m + b + c) (b + (c + (n + 1)))
      apply subNatNat_eq_of_add_eq
      rw [← nat_add_assoc m b (c + (n + 1)), ← nat_add_assoc (m + b) c (n + 1)]
  | inr h1 =>
    rcases h1 with ⟨m, rfl, he1⟩
    cases subNatNat_cases c d with
    | inl h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.subNatNat n (m + 1) = Int.subNatNat (a + (n + d)) (a + (m + 1) + d)
      apply subNatNat_eq_of_add_eq
      rw [← nat_add_assoc n (a + (m + 1)) d, nat_add_comm n (a + (m + 1)),
        nat_add_assoc a (m + 1) n, nat_add_comm (m + 1) n, ← nat_add_assoc a n (m + 1),
        nat_add_assoc (a + n) (m + 1) d, nat_add_comm (m + 1) d, ← nat_add_assoc (a + n) d (m + 1),
        nat_add_assoc a n d]
    | inr h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.negSucc (Nat.succ (m + n)) = Int.subNatNat (a + c) (a + (m + 1) + (c + (n + 1)))
      have hns : Int.negSucc (Nat.succ (m + n)) = Int.subNatNat 0 (m + 1 + (n + 1)) := by
        rw [nat_add_succ, nat_succ_add]
        rfl
      rw [hns]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add, nat_add_assoc a (m + 1) (c + (n + 1)),
        ← nat_add_assoc (m + 1) c (n + 1), nat_add_comm (m + 1) c,
        nat_add_assoc c (m + 1) (n + 1), ← nat_add_assoc a c ((m + 1) + (n + 1))]

theorem int_sub_eq_add_neg (x y : Int) : x - y = x + (-y) := rfl

theorem int_mul_subNatNat (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  cases subNatNat_cases a b with
  | inl h1 =>
    rcases h1 with ⟨m, rfl, he1⟩
    cases subNatNat_cases c d with
    | inl h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.ofNat (m * n) = Int.subNatNat ((m + b) * (n + d) + b * d) ((m + b) * d + b * (n + d))
      rw [← subNatNat_ofNat (m * n)]
      apply subNatNat_eq_of_add_eq
      rw [nat_add_zero, nat_add_mul m b (n + d), nat_mul_add m n d, nat_mul_add b n d,
        nat_add_mul m b d]
      calc
        m * n + (m * d + b * d + (b * n + b * d))
            = (m * n + m * d) + (b * n + (b * d + b * d)) := by
              rw [nat_add_assoc (m * d) (b * d) (b * n + b * d),
                ← nat_add_assoc (b * d) (b * n) (b * d), nat_add_comm (b * d) (b * n),
                nat_add_assoc (b * n) (b * d) (b * d), ← nat_add_assoc (m * n) (m * d) (b * n + (b * d + b * d))]
        _ = (m * n + m * d) + (b * n + b * d) + b * d := by
              rw [← nat_add_assoc (b * n) (b * d) (b * d), ← nat_add_assoc (m * n + m * d) (b * n + b * d) (b * d)]
    | inr h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.negOfNat (m * (n + 1)) = Int.subNatNat ((m + b) * c + b * (c + (n + 1))) ((m + b) * (c + (n + 1)) + b * c)
      have hneg : Int.negOfNat (m * (n + 1)) = Int.subNatNat 0 (m * (n + 1)) := by
        cases hmn : m * (n + 1) with
        | zero => rfl
        | succ k => rfl
      rw [hneg]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add, nat_add_mul m b c, nat_mul_add b c (n + 1),
        nat_add_mul m b (c + (n + 1)), nat_mul_add m c (n + 1), nat_mul_add b c (n + 1)]
      calc
        (m * c + m * (n + 1)) + (b * c + b * (n + 1)) + b * c
            = (m * c + b * c) + (b * c + b * (n + 1)) + m * (n + 1) := by
              rw [nat_add_assoc (m * c) (m * (n + 1)) (b * c + b * (n + 1)),
                nat_add_comm (m * (n + 1)) (b * c + b * (n + 1)),
                ← nat_add_assoc (m * c) (b * c + b * (n + 1)) (m * (n + 1)),
                nat_add_assoc (m * c + (b * c + b * (n + 1))) (m * (n + 1)) (b * c),
                nat_add_comm (m * (n + 1)) (b * c),
                ← nat_add_assoc (m * c + (b * c + b * (n + 1))) (b * c) (m * (n + 1)),
                nat_add_assoc (m * c) (b * c + b * (n + 1)) (b * c),
                nat_add_comm (b * c + b * (n + 1)) (b * c),
                ← nat_add_assoc (m * c) (b * c) (b * c + b * (n + 1))]
  | inr h1 =>
    rcases h1 with ⟨m, rfl, he1⟩
    cases subNatNat_cases c d with
    | inl h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.negOfNat ((m + 1) * n) = Int.subNatNat (a * (n + d) + (a + (m + 1)) * d) (a * d + (a + (m + 1)) * (n + d))
      have hneg : Int.negOfNat ((m + 1) * n) = Int.subNatNat 0 ((m + 1) * n) := by
        cases hmn : (m + 1) * n with
        | zero => rfl
        | succ k => rfl
      rw [hneg]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add, nat_mul_add a n d, nat_add_mul a (m + 1) d,
        nat_add_mul a (m + 1) (n + d), nat_mul_add a n d, nat_mul_add (m + 1) n d]
      calc
        a * d + ((a * n + a * d) + ((m + 1) * n + (m + 1) * d))
            = (a * n + a * d) + (a * d + (m + 1) * d) + (m + 1) * n := by
              rw [nat_add_comm ((m + 1) * n) ((m + 1) * d),
                ← nat_add_assoc (a * n + a * d) ((m + 1) * d) ((m + 1) * n),
                ← nat_add_assoc (a * d) ((a * n + a * d) + (m + 1) * d) ((m + 1) * n),
                ← nat_add_assoc (a * d) (a * n + a * d) ((m + 1) * d),
                nat_add_comm (a * d) (a * n + a * d),
                nat_add_assoc (a * n + a * d) (a * d) ((m + 1) * d)]
    | inr h2 =>
      rcases h2 with ⟨n, rfl, he2⟩
      rw [he1, he2]
      change Int.ofNat ((m + 1) * (n + 1)) =
        Int.subNatNat (a * c + (a + (m + 1)) * (c + (n + 1))) (a * (c + (n + 1)) + (a + (m + 1)) * c)
      rw [← subNatNat_ofNat ((m + 1) * (n + 1))]
      apply subNatNat_eq_of_add_eq
      rw [nat_add_zero, nat_add_mul a (m + 1) (c + (n + 1)), nat_mul_add a c (n + 1),
        nat_mul_add (m + 1) c (n + 1), nat_add_mul a (m + 1) c]
      calc
        (m + 1) * (n + 1) + ((a * c + a * (n + 1)) + (a * c + (m + 1) * c))
            = a * c + ((a * c + a * (n + 1)) + ((m + 1) * c + (m + 1) * (n + 1))) := by
              rw [nat_add_comm ((m + 1) * (n + 1)) ((a * c + a * (n + 1)) + (a * c + (m + 1) * c)),
                nat_add_assoc (a * c + a * (n + 1)) (a * c + (m + 1) * c) ((m + 1) * (n + 1)),
                nat_add_assoc (a * c) ((m + 1) * c) ((m + 1) * (n + 1)),
                ← nat_add_assoc (a * c + a * (n + 1)) (a * c) ((m + 1) * c + (m + 1) * (n + 1)),
                nat_add_comm (a * c + a * (n + 1)) (a * c),
                nat_add_assoc (a * c) (a * c + a * (n + 1)) ((m + 1) * c + (m + 1) * (n + 1))]

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rcases int_as_subNatNat y with ⟨c, d, rfl⟩
  rw [int_add_subNatNat, int_add_subNatNat, nat_add_comm a c, nat_add_comm b d]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rcases int_as_subNatNat y with ⟨c, d, rfl⟩
  rcases int_as_subNatNat z with ⟨e, f, rfl⟩
  rw [int_add_subNatNat, int_add_subNatNat, int_add_subNatNat, int_add_subNatNat,
    nat_add_assoc, nat_add_assoc]

theorem int_zero_add (x : Int) : 0 + x = x := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  change Int.subNatNat 0 0 + Int.subNatNat a b = Int.subNatNat a b
  rw [int_add_subNatNat, nat_zero_add, nat_zero_add]

theorem int_add_zero (x : Int) : x + 0 = x := by
  rw [int_add_comm, int_zero_add]

theorem int_add_neg (x : Int) : x + (-x) = 0 := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rw [int_neg_subNatNat, int_add_subNatNat, nat_add_comm b a, subNatNat_self]

theorem int_neg_add (x : Int) : (-x) + x = 0 := by
  rw [int_add_comm, int_add_neg]

theorem int_sub_self (x : Int) : x - x = 0 := int_add_neg x

theorem int_sub_zero (x : Int) : x - 0 = x := int_add_zero x

theorem int_zero_sub (x : Int) : 0 - x = -x := int_zero_add (-x)

theorem int_neg_neg (x : Int) : -(-x) = x := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rw [int_neg_subNatNat, int_neg_subNatNat]

theorem int_neg_zero : -(0 : Int) = 0 := rfl

theorem int_neg_add_distrib (x y : Int) : -(x + y) = -x + -y := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rcases int_as_subNatNat y with ⟨c, d, rfl⟩
  rw [int_add_subNatNat, int_neg_subNatNat, int_neg_subNatNat, int_neg_subNatNat, int_add_subNatNat]

theorem int_neg_sub (x y : Int) : -(x - y) = y - x := by
  rw [int_sub_eq_add_neg, int_neg_add_distrib, int_neg_neg, int_add_comm, ← int_sub_eq_add_neg]

theorem int_mul_comm (x y : Int) : x * y = y * x := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rcases int_as_subNatNat y with ⟨c, d, rfl⟩
  rw [int_mul_subNatNat, int_mul_subNatNat, nat_mul_comm a c, nat_mul_comm b d,
    nat_mul_comm a d, nat_mul_comm b c, nat_add_comm (d * a) (c * b)]

theorem int_mul_zero (x : Int) : x * 0 = 0 := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  change Int.subNatNat a b * Int.subNatNat 0 0 = 0
  rw [int_mul_subNatNat, nat_mul_zero, nat_mul_zero, nat_add_zero]
  rfl

theorem int_zero_mul (x : Int) : 0 * x = 0 := by
  rw [int_mul_comm, int_mul_zero]

theorem int_mul_one (x : Int) : x * 1 = x := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  change Int.subNatNat a b * Int.subNatNat 1 0 = Int.subNatNat a b
  rw [int_mul_subNatNat, nat_mul_one, nat_mul_zero, nat_mul_zero, nat_mul_one,
    nat_add_zero, nat_zero_add]

theorem int_one_mul (x : Int) : 1 * x = x := by
  rw [int_mul_comm, int_mul_one]

theorem int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rcases int_as_subNatNat y with ⟨c, d, rfl⟩
  rw [int_neg_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_neg_subNatNat,
    nat_add_comm (b * c) (a * d), nat_add_comm (b * d) (a * c)]

theorem int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm, int_neg_mul, int_mul_comm]

theorem int_neg_mul_neg (x y : Int) : (-x) * (-y) = x * y := by
  rw [int_neg_mul, int_mul_neg, int_neg_neg]

theorem int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rcases int_as_subNatNat y with ⟨c, d, rfl⟩
  rcases int_as_subNatNat z with ⟨e, f, rfl⟩
  rw [int_add_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat,
    int_add_subNatNat, nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  apply congrArg2 Int.subNatNat
  · rw [nat_add_assoc (a * c) (a * e) (b * d + b * f),
      ← nat_add_assoc (a * e) (b * d) (b * f), nat_add_comm (a * e) (b * d),
      nat_add_assoc (b * d) (a * e) (b * f), ← nat_add_assoc (a * c) (b * d) (a * e + b * f)]
  · rw [nat_add_assoc (a * d) (a * f) (b * c + b * e),
      ← nat_add_assoc (a * f) (b * c) (b * e), nat_add_comm (a * f) (b * c),
      nat_add_assoc (b * c) (a * f) (b * e), ← nat_add_assoc (a * d) (b * c) (a * f + b * e)]

theorem int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm, int_mul_add, int_mul_comm z x, int_mul_comm z y]

theorem int_mul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg, int_mul_add, int_mul_neg, ← int_sub_eq_add_neg]

theorem int_sub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg, int_add_mul, int_neg_mul, ← int_sub_eq_add_neg]

theorem int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_as_subNatNat x with ⟨a, b, rfl⟩
  rcases int_as_subNatNat y with ⟨c, d, rfl⟩
  rcases int_as_subNatNat z with ⟨e, f, rfl⟩
  rw [int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat, int_mul_subNatNat]
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
    nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc,
    nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
  apply congrArg2 Int.subNatNat
  · rw [nat_add_assoc (a * (c * e)) (b * (d * e)) (a * (d * f) + b * (c * f)),
      ← nat_add_assoc (b * (d * e)) (a * (d * f)) (b * (c * f)),
      nat_add_comm (b * (d * e)) (a * (d * f)),
      nat_add_assoc (a * (d * f)) (b * (d * e)) (b * (c * f)),
      nat_add_comm (b * (d * e)) (b * (c * f)),
      ← nat_add_assoc (a * (c * e)) (a * (d * f)) (b * (c * f) + b * (d * e))]
  · rw [nat_add_assoc (a * (c * f)) (b * (d * f)) (a * (d * e) + b * (c * e)),
      ← nat_add_assoc (b * (d * f)) (a * (d * e)) (b * (c * e)),
      nat_add_comm (b * (d * f)) (a * (d * e)),
      nat_add_assoc (a * (d * e)) (b * (d * f)) (b * (c * e)),
      nat_add_comm (b * (d * f)) (b * (c * e)),
      ← nat_add_assoc (a * (c * f)) (a * (d * e)) (b * (c * e) + b * (d * f))]

theorem int_add_left_cancel {x y z : Int} (h : x + y = x + z) : y = z := by
  calc
    y = 0 + y := (int_zero_add y).symm
    _ = ((-x) + x) + y := by rw [int_neg_add]
    _ = (-x) + (x + y) := int_add_assoc (-x) x y
    _ = (-x) + (x + z) := by rw [h]
    _ = ((-x) + x) + z := (int_add_assoc (-x) x z).symm
    _ = 0 + z := by rw [int_neg_add]
    _ = z := int_zero_add z

theorem int_add_right_cancel {x y z : Int} (h : x + z = y + z) : x = y := by
  rw [int_add_comm x z, int_add_comm y z] at h
  exact int_add_left_cancel h

theorem int_eq_of_sub_eq_zero {x y : Int} (h : x - y = 0) : x = y := by
  apply int_add_right_cancel (z := -y)
  rw [← int_sub_eq_add_neg, h, int_add_neg]

theorem int_sub_eq_zero_of_eq {x y : Int} (h : x = y) : x - y = 0 := by
  rw [h, int_sub_self]

/-! ## Part 3: Constructive Zero-Axiom `Int` Order via `Int.NonNeg` -/

theorem int_nonneg_ofNat (n : Nat) : Int.NonNeg (Int.ofNat n) := Int.NonNeg.mk n

theorem int_le_iff_nonneg (a b : Int) : (a ≤ b) = Int.NonNeg (b - a) := rfl

theorem int_lt_iff_nonneg (a b : Int) : (a < b) = Int.NonNeg (b - (a + 1)) := rfl

theorem int_nonneg_zero : Int.NonNeg 0 := Int.NonNeg.mk 0

theorem int_nonneg_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a + b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n => exact Int.NonNeg.mk (m + n)

theorem int_nonneg_mul {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) :
    Int.NonNeg (a * b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n => exact Int.NonNeg.mk (m * n)

theorem int_not_nonneg_negSucc (n : Nat) : ¬ Int.NonNeg (Int.negSucc n) := by
  intro h
  cases h

theorem int_le_refl (a : Int) : a ≤ a := by
  change Int.NonNeg (a - a)
  rw [int_sub_self]
  exact int_nonneg_zero

theorem int_le_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have hsum : Int.NonNeg ((b - a) + (c - b)) := int_nonneg_add h1 h2
  have heq : (b - a) + (c - b) = c - a := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_comm b (-a),
      int_add_assoc (-a) b (c + -b), int_add_comm b (c + -b), int_add_assoc c (-b) b,
      int_neg_add, int_add_zero, int_add_comm (-a) c, ← int_sub_eq_add_neg]
  rw [heq] at hsum
  exact hsum

theorem int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : Int.NonNeg (b - (a + 1)) := h
  have h2 : Int.NonNeg 1 := Int.NonNeg.mk 1
  have hsum := int_nonneg_add h1 h2
  have heq : (b - (a + 1)) + 1 = b - a := by
    rw [int_sub_eq_add_neg, int_neg_add_distrib, int_add_assoc b (-a + -1) 1,
      int_add_assoc (-a) (-1) 1, int_neg_add, int_add_zero, ← int_sub_eq_add_neg]
  rw [heq] at hsum
  exact hsum

theorem int_lt_of_le_of_lt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have hsum : Int.NonNeg ((b - a) + (c - (b + 1))) := int_nonneg_add h1 h2
  have heq : (b - a) + (c - (b + 1)) = c - (a + 1) := by
    rw [int_sub_eq_add_neg b a, int_sub_eq_add_neg c (b + 1), int_neg_add_distrib b 1,
      int_add_comm b (-a), int_add_assoc (-a) b (c + (-b + -1)),
      int_add_comm b (c + (-b + -1)), int_add_assoc c (-b + -1) b,
      int_add_comm (-b) (-1), int_add_assoc (-1) (-b) b, int_neg_add, int_add_zero,
      int_add_comm (-a) (c + -1), int_add_assoc c (-1) (-a), int_add_comm (-1) (-a),
      ← int_neg_add_distrib a 1, ← int_sub_eq_add_neg]
  rw [heq] at hsum
  exact hsum

theorem int_lt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have hsum : Int.NonNeg ((b - (a + 1)) + (c - b)) := int_nonneg_add h1 h2
  have heq : (b - (a + 1)) + (c - b) = c - (a + 1) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_add_comm b (-(a + 1)),
      int_add_assoc (-(a + 1)) b (c + -b), int_add_comm b (c + -b),
      int_add_assoc c (-b) b, int_neg_add, int_add_zero, int_add_comm (-(a + 1)) c,
      ← int_sub_eq_add_neg]
  rw [heq] at hsum
  exact hsum

theorem int_lt_trans {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c :=
  int_lt_of_le_of_lt (int_le_of_lt h1) h2

theorem int_lt_irrefl (a : Int) : ¬ (a < a) := by
  intro h
  have h' : Int.NonNeg (a - (a + 1)) := h
  have heq : a - (a + 1) = Int.negSucc 0 := by
    rw [int_sub_eq_add_neg, int_neg_add_distrib, ← int_add_assoc, int_add_neg, int_zero_add]
    rfl
  rw [heq] at h'
  exact int_not_nonneg_negSucc 0 h'

theorem int_ne_of_lt {a b : Int} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact int_lt_irrefl b h

theorem int_ne_of_gt {a b : Int} (h : b < a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact int_lt_irrefl b h

theorem int_zero_le_iff_nonneg (a : Int) : (0 ≤ a) → Int.NonNeg a := by
  intro h
  have h' : Int.NonNeg (a - 0) := h
  rw [int_sub_zero] at h'
  exact h'

theorem int_zero_le_of_nonneg {a : Int} (h : Int.NonNeg a) : 0 ≤ a := by
  change Int.NonNeg (a - 0)
  rw [int_sub_zero]
  exact h

theorem int_zero_lt_iff_nonneg_sub_one {a : Int} (h : 0 < a) : Int.NonNeg (a - 1) := h

theorem int_zero_lt_of_nonneg_sub_one {a : Int} (h : Int.NonNeg (a - 1)) : 0 < a := h

theorem int_pos_of_nat_succ (n : Nat) : (0 : Int) < Int.ofNat (n + 1) := by
  change Int.NonNeg (Int.ofNat (n + 1) - 1)
  have heq : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
    change Int.subNatNat (n + 1) 1 = Int.ofNat n
    rw [subNatNat_succ_succ, subNatNat_ofNat]
  rw [heq]
  exact Int.NonNeg.mk n

theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hsum : Int.NonNeg ((b - a) + (d - c)) := int_nonneg_add h1 h2
  have heq : (b - a) + (d - c) = (b + d) - (a + c) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg, int_neg_add_distrib,
      int_add_assoc b (-a) (d + -c), ← int_add_assoc (-a) d (-c), int_add_comm (-a) d,
      int_add_assoc d (-a) (-c), ← int_add_assoc b d (-a + -c)]
  rw [heq] at hsum
  exact hsum

theorem int_add_lt_add_left {a b : Int} (h : a < b) (c : Int) : c + a < c + b := by
  have h' : Int.NonNeg (b - (a + 1)) := h
  have heq : b - (a + 1) = (c + b) - ((c + a) + 1) := by
    rw [int_sub_eq_add_neg b (a + 1), int_sub_eq_add_neg (c + b) ((c + a) + 1),
      int_neg_add_distrib a 1, int_neg_add_distrib (c + a) 1, int_neg_add_distrib c a,
      int_add_comm c b, int_add_assoc b c ((-c + -a) + -1),
      int_add_assoc (-c) (-a) (-1), ← int_add_assoc c (-c) (-a + -1),
      int_add_neg, int_zero_add]
  rw [heq] at h'
  exact h'

theorem int_add_lt_add_right {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  rw [int_add_comm a c, int_add_comm b c]
  exact int_add_lt_add_left h c

theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a :=
  int_zero_le_of_nonneg h

theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b :=
  int_zero_le_iff_nonneg (b - a) h

theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  have h' : Int.NonNeg (b - (a + 1)) := h
  have heq : b - (a + 1) = (b - a) - 1 := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
      int_neg_add_distrib, int_add_assoc]
  rw [heq] at h'
  exact h'

theorem int_lt_of_sub_pos {a b : Int} (h : 0 < b - a) : a < b := by
  have h' : Int.NonNeg ((b - a) - 1) := h
  have heq : (b - a) - 1 = b - (a + 1) := by
    rw [int_sub_eq_add_neg, int_sub_eq_add_neg, int_sub_eq_add_neg,
      int_neg_add_distrib, int_add_assoc]
  rw [heq] at h'
  exact h'

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  int_zero_le_of_nonneg (int_nonneg_mul (int_zero_le_iff_nonneg a ha) (int_zero_le_iff_nonneg b hb))

theorem int_pos_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha1 : Int.NonNeg (a - 1) := ha
  have hb1 : Int.NonNeg (b - 1) := hb
  generalize ha1_eq : a - 1 = d1 at ha1
  generalize hb1_eq : b - 1 = d2 at hb1
  cases ha1 with
  | mk m =>
    cases hb1 with
    | mk n =>
      have ha_eq : a = Int.ofNat (m + 1) := by
        apply int_add_right_cancel (z := -1)
        rw [← int_sub_eq_add_neg, ha1_eq]
        change Int.ofNat m = Int.subNatNat (m + 1) 1
        rw [subNatNat_succ_succ, subNatNat_ofNat]
      have hb_eq : b = Int.ofNat (n + 1) := by
        apply int_add_right_cancel (z := -1)
        rw [← int_sub_eq_add_neg, hb1_eq]
        change Int.ofNat n = Int.subNatNat (n + 1) 1
        rw [subNatNat_succ_succ, subNatNat_ofNat]
      rw [ha_eq, hb_eq]
      change (0 : Int) < Int.ofNat ((m + 1) * (n + 1))
      have hmul : (m + 1) * (n + 1) = (m * n + m + n) + 1 := by
        rw [nat_mul_add (m + 1) n 1, nat_mul_one, nat_add_mul m 1 n, nat_one_mul,
          ← nat_add_assoc (m * n + n) m 1, nat_add_assoc (m * n) n m, nat_add_comm n m,
          ← nat_add_assoc (m * n) m n]
      rw [hmul]
      exact int_pos_of_nat_succ (m * n + m + n)

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  apply int_le_of_sub_nonneg
  rw [← int_mul_sub]
  exact int_mul_nonneg hc (int_sub_nonneg_of_le h)

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hc h

theorem int_mul_lt_mul_of_pos_left {a b c : Int} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  apply int_lt_of_sub_pos
  rw [← int_mul_sub]
  exact int_pos_mul_pos hc (int_sub_pos_of_lt h)

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  rw [int_mul_comm a c, int_mul_comm b c]
  exact int_mul_lt_mul_of_pos_left hc h

theorem int_sq_nonneg : ∀ x : Int, 0 ≤ x * x
  | Int.ofNat n => int_zero_le_of_nonneg (Int.NonNeg.mk (n * n))
  | Int.negSucc n => by
    change 0 ≤ Int.ofNat (Nat.succ n * Nat.succ n)
    exact int_zero_le_of_nonneg (Int.NonNeg.mk (Nat.succ n * Nat.succ n))

theorem int_pos_of_nonneg_add_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + 0 ≤ a + 0 := int_add_le_add ha (int_le_refl 0)
  rw [int_add_zero, int_add_zero] at h1
  have h2 : a + 0 < a + b := int_add_lt_add_left hb a
  rw [int_add_zero] at h2
  exact int_lt_of_le_of_lt h1 h2

theorem int_pos_of_pos_add_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [int_add_comm]
  exact int_pos_of_nonneg_add_pos hb ha

theorem int_nonneg_of_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := int_add_le_add ha hb
  rw [int_add_zero] at h
  exact h

theorem int_mul_left_cancel_of_pos {a b c : Int} (ha : 0 < a) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [int_mul_sub, h, int_sub_self]
  cases hbc : b - c with
  | ofNat n =>
    cases n with
    | zero => exact int_eq_of_sub_eq_zero hbc
    | succ k =>
      have hpos : 0 < a * Int.ofNat (k + 1) := int_pos_mul_pos ha (int_pos_of_nat_succ k)
      rw [← hbc, hsub] at hpos
      exact False.elim (int_lt_irrefl 0 hpos)
  | negSucc k =>
    have hneg : Int.ofNat (k + 1) = -(b - c) := by
      rw [hbc]
      rfl
    have hpos : 0 < a * Int.ofNat (k + 1) := int_pos_mul_pos ha (int_pos_of_nat_succ k)
    rw [hneg, int_mul_neg, hsub, int_neg_zero] at hpos
    exact False.elim (int_lt_irrefl 0 hpos)

theorem int_mul_right_cancel_of_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  rw [int_mul_comm a c, int_mul_comm b c] at h
  exact int_mul_left_cancel_of_pos hc h

/-! ## Part 4: Constructive Zero-Axiom Multivariate `Int` Polynomial Normalizer -/

abbrev Mono := List Nat
abbrev Poly := List (Int × Mono)

def natLtBool : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLtBool a b

def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqBool a b

def insertVar (v : Nat) : Mono → Mono
  | [] => [v]
  | u :: rest =>
    match natLtBool v u with
    | true => v :: u :: rest
    | false => u :: insertVar v rest

def mulMono : Mono → Mono → Mono
  | [], m2 => m2
  | v :: rest, m2 => insertVar v (mulMono rest m2)

def cmpMono : Mono → Mono → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | a :: ra, b :: rb =>
    match natLtBool a b with
    | true => Ordering.lt
    | false =>
      match natEqBool a b with
      | true => cmpMono ra rb
      | false => Ordering.gt

def evalMono (env : Nat → Int) : Mono → Int
  | [] => 1
  | v :: rest => env v * evalMono env rest

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMono env m + evalPoly env rest

theorem evalMono_insertVar (env : Nat → Int) (v : Nat) :
    ∀ m : Mono, evalMono env (insertVar v m) = env v * evalMono env m
  | [] => rfl
  | u :: rest => by
    unfold insertVar
    cases natLtBool v u with
    | true => rfl
    | false =>
      change env u * evalMono env (insertVar v rest) = env v * (env u * evalMono env rest)
      rw [evalMono_insertVar env v rest, ← int_mul_assoc, int_mul_comm (env u) (env v),
        int_mul_assoc]

theorem evalMono_mulMono (env : Nat → Int) :
    ∀ m1 m2 : Mono, evalMono env (mulMono m1 m2) = evalMono env m1 * evalMono env m2
  | [], m2 => (int_one_mul (evalMono env m2)).symm
  | v :: rest, m2 => by
    change evalMono env (insertVar v (mulMono rest m2)) = (env v * evalMono env rest) * evalMono env m2
    rw [evalMono_insertVar, evalMono_mulMono env rest m2, int_mul_assoc]

theorem nat_eq_of_natEqBool : ∀ {a b : Nat}, natEqBool a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Bool.noConfusion h)
  | _ + 1, 0, h => False.elim (Bool.noConfusion h)
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_natEqBool h)

theorem mono_eq_of_cmpMono_eq : ∀ {m1 m2 : Mono}, cmpMono m1 m2 = Ordering.eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Ordering.noConfusion h)
  | _ :: _, [], h => False.elim (Ordering.noConfusion h)
  | a :: ra, b :: rb, h => by
    unfold cmpMono at h
    cases hlt : natLtBool a b with
    | true =>
      rw [hlt] at h
      exact False.elim (Ordering.noConfusion h)
    | false =>
      rw [hlt] at h
      cases heq : natEqBool a b with
      | true =>
        rw [heq] at h
        exact congrArg2 List.cons (nat_eq_of_natEqBool heq) (mono_eq_of_cmpMono_eq h)
      | false =>
        rw [heq] at h
        exact False.elim (Ordering.noConfusion h)

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

theorem eq_zero_of_isZeroInt : ∀ {x : Int}, isZeroInt x = true → x = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (_ + 1), h => Bool.noConfusion h
  | Int.negSucc _, h => Bool.noConfusion h

def addTerm (c : Int) (m : Mono) (p : Poly) : Poly :=
  match isZeroInt c with
  | true => p
  | false =>
    match p with
    | [] => [(c, m)]
    | (c', m') :: rest =>
      match cmpMono m m' with
      | Ordering.lt => (c, m) :: (c', m') :: rest
      | Ordering.eq =>
        match isZeroInt (c + c') with
        | true => rest
        | false => (c + c', m') :: rest
      | Ordering.gt => (c', m') :: addTerm c m rest

theorem evalPoly_addTerm (env : Nat → Int) (c : Int) (m : Mono) (p : Poly) :
    evalPoly env (addTerm c m p) = c * evalMono env m + evalPoly env p := by
  induction p with
  | nil =>
    unfold addTerm
    cases hz : isZeroInt c with
    | true =>
      have hc0 := eq_zero_of_isZeroInt hz
      rw [hc0, int_zero_mul, int_zero_add]
    | false =>
      change c * evalMono env m + 0 = c * evalMono env m + 0
      rfl
  | cons head rest ih =>
    cases head with
    | mk c' m' =>
      unfold addTerm
      cases hz : isZeroInt c with
      | true =>
        have hc0 := eq_zero_of_isZeroInt hz
        rw [hc0, int_zero_mul, int_zero_add]
      | false =>
        dsimp only
        cases hcmp : cmpMono m m' with
        | lt => rfl
        | eq =>
          have hm : m = m' := mono_eq_of_cmpMono_eq hcmp
          dsimp only
          cases hzs : isZeroInt (c + c') with
          | true =>
            have hs0 := eq_zero_of_isZeroInt hzs
            rw [hm]
            calc
              evalPoly env rest = 0 + evalPoly env rest := (int_zero_add _).symm
              _ = (c + c') * evalMono env m' + evalPoly env rest := by
                rw [hs0, int_zero_mul]
              _ = c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest) := by
                rw [int_add_mul, int_add_assoc]
          | false =>
            rw [hm]
            change (c + c') * evalMono env m' + evalPoly env rest =
              c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest)
            rw [int_add_mul, int_add_assoc]
        | gt =>
          change c' * evalMono env m' + evalPoly env (addTerm c m rest) =
            c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
          rw [ih, ← int_add_assoc,
            int_add_comm (c' * evalMono env m') (c * evalMono env m), int_add_assoc]

def addPoly : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: rest, q => addTerm c m (addPoly rest q)

theorem evalPoly_addPoly (env : Nat → Int) :
    ∀ p q : Poly, evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q
  | [], q => (int_zero_add (evalPoly env q)).symm
  | (c, m) :: rest, q => by
    change evalPoly env (addTerm c m (addPoly rest q)) =
      (c * evalMono env m + evalPoly env rest) + evalPoly env q
    rw [evalPoly_addTerm, evalPoly_addPoly env rest q, int_add_assoc]

def negPoly : Poly → Poly
  | [] => []
  | (c, m) :: rest => (-c, m) :: negPoly rest

theorem evalPoly_negPoly (env : Nat → Int) :
    ∀ p : Poly, evalPoly env (negPoly p) = -(evalPoly env p)
  | [] => rfl
  | (c, m) :: rest => by
    change (-c) * evalMono env m + evalPoly env (negPoly rest) =
      -(c * evalMono env m + evalPoly env rest)
    rw [evalPoly_negPoly env rest, int_neg_mul, int_neg_add_distrib]

def mulTermPoly (c : Int) (m : Mono) : Poly → Poly
  | [] => []
  | (c', m') :: rest => addTerm (c * c') (mulMono m m') (mulTermPoly c m rest)

theorem evalPoly_mulTermPoly (env : Nat → Int) (c : Int) (m : Mono) :
    ∀ q : Poly, evalPoly env (mulTermPoly c m q) = c * evalMono env m * evalPoly env q
  | [] => (int_mul_zero _).symm
  | (c', m') :: rest => by
    change evalPoly env (addTerm (c * c') (mulMono m m') (mulTermPoly c m rest)) =
      c * evalMono env m * (c' * evalMono env m' + evalPoly env rest)
    rw [evalPoly_addTerm, evalPoly_mulTermPoly env c m rest, evalMono_mulMono, int_mul_add]
    apply congrArg (· + c * evalMono env m * evalPoly env rest)
    rw [int_mul_assoc c c' (evalMono env m * evalMono env m'),
      ← int_mul_assoc c' (evalMono env m) (evalMono env m'),
      int_mul_comm c' (evalMono env m),
      int_mul_assoc (evalMono env m) c' (evalMono env m'),
      ← int_mul_assoc c (evalMono env m) (c' * evalMono env m')]

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: rest, q => addPoly (mulTermPoly c m q) (mulPoly rest q)

theorem evalPoly_mulPoly (env : Nat → Int) :
    ∀ p q : Poly, evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q
  | [], q => (int_zero_mul (evalPoly env q)).symm
  | (c, m) :: rest, q => by
    change evalPoly env (addPoly (mulTermPoly c m q) (mulPoly rest q)) =
      (c * evalMono env m + evalPoly env rest) * evalPoly env q
    rw [evalPoly_addPoly, evalPoly_mulTermPoly, evalPoly_mulPoly env rest q, int_add_mul]

inductive PExpr where
  | const (k : Int) : PExpr
  | var (i : Nat) : PExpr
  | add (a b : PExpr) : PExpr
  | sub (a b : PExpr) : PExpr
  | neg (a : PExpr) : PExpr
  | mul (a b : PExpr) : PExpr

def evalExpr (env : Nat → Int) : PExpr → Int
  | PExpr.const k => k
  | PExpr.var i => env i
  | PExpr.add a b => evalExpr env a + evalExpr env b
  | PExpr.sub a b => evalExpr env a - evalExpr env b
  | PExpr.neg a => -(evalExpr env a)
  | PExpr.mul a b => evalExpr env a * evalExpr env b

def normExpr : PExpr → Poly
  | PExpr.const k => addTerm k [] []
  | PExpr.var i => [(1, [i])]
  | PExpr.add a b => addPoly (normExpr a) (normExpr b)
  | PExpr.sub a b => addPoly (normExpr a) (negPoly (normExpr b))
  | PExpr.neg a => negPoly (normExpr a)
  | PExpr.mul a b => mulPoly (normExpr a) (normExpr b)

theorem evalPoly_normExpr (env : Nat → Int) :
    ∀ e : PExpr, evalExpr env e = evalPoly env (normExpr e)
  | PExpr.const k => by
    change k = evalPoly env (addTerm k [] [])
    rw [evalPoly_addTerm]
    change k = k * 1 + 0
    rw [int_mul_one, int_add_zero]
  | PExpr.var i => by
    change env i = 1 * (env i * 1) + 0
    rw [int_mul_one, int_one_mul, int_add_zero]
  | PExpr.add a b => by
    change evalExpr env a + evalExpr env b = evalPoly env (addPoly (normExpr a) (normExpr b))
    rw [evalPoly_addPoly, evalPoly_normExpr env a, evalPoly_normExpr env b]
  | PExpr.sub a b => by
    change evalExpr env a - evalExpr env b = evalPoly env (addPoly (normExpr a) (negPoly (normExpr b)))
    rw [evalPoly_addPoly, evalPoly_negPoly, ← evalPoly_normExpr env a,
      ← evalPoly_normExpr env b, int_sub_eq_add_neg]
  | PExpr.neg a => by
    change -(evalExpr env a) = evalPoly env (negPoly (normExpr a))
    rw [evalPoly_negPoly, ← evalPoly_normExpr env a]
  | PExpr.mul a b => by
    change evalExpr env a * evalExpr env b = evalPoly env (mulPoly (normExpr a) (normExpr b))
    rw [evalPoly_mulPoly, ← evalPoly_normExpr env a, ← evalPoly_normExpr env b]

theorem poly_eq {env : Nat → Int} {e₁ e₂ : PExpr} (h : normExpr e₁ = normExpr e₂) :
    evalExpr env e₁ = evalExpr env e₂ := by
  rw [evalPoly_normExpr env e₁, evalPoly_normExpr env e₂, h]

/-! ## Part 5: Unquotiented Exact Rationals `RatZ` (Literal `[]` Axioms) -/

structure RatZ where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RatZ

def mkPos (num : Int) (denPred : Nat) : RatZ :=
  ⟨num, Int.ofNat (denPred + 1), int_pos_of_nat_succ denPred⟩

def ofInt (n : Int) : RatZ := mkPos n 0

def equiv (a b : RatZ) : Prop := a.num * b.den = b.num * a.den

def lt (a b : RatZ) : Prop := a.num * b.den < b.num * a.den

def le (a b : RatZ) : Prop := a.num * b.den ≤ b.num * a.den

def add (a b : RatZ) : RatZ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, int_pos_mul_pos a.den_pos b.den_pos⟩

def neg (a : RatZ) : RatZ :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatZ) : RatZ :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, int_pos_mul_pos a.den_pos b.den_pos⟩

def mul (a b : RatZ) : RatZ :=
  ⟨a.num * b.num, a.den * b.den, int_pos_mul_pos a.den_pos b.den_pos⟩

theorem equiv_refl (a : RatZ) : equiv a a := rfl

theorem equiv_symm {a b : RatZ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RatZ} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  apply int_mul_right_cancel_of_pos b.den_pos
  calc
    a.num * c.den * b.den = (a.num * b.den) * c.den := by
      rw [int_mul_assoc, int_mul_comm c.den b.den, ← int_mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [h1]
    _ = (b.num * c.den) * a.den := by
      rw [int_mul_assoc, int_mul_comm a.den c.den, ← int_mul_assoc]
    _ = (c.num * b.den) * a.den := by rw [h2]
    _ = c.num * a.den * b.den := by
      rw [int_mul_assoc, int_mul_comm b.den a.den, ← int_mul_assoc]

end RatZ

end GeodesicInterp
