/-
SPDX-License-Identifier: Apache-2.0

Pure-Init zero-axiom arithmetic layer over Nat, Int, multivariate Int polynomials,
and exact unquotiented rationals RatZ.

Every theorem in this module depends on literally [] axioms (zero propext,
zero Classical.choice, zero Quot.sound, zero sorryAx, zero native_decide).
-/

namespace ContinuumWaveAlgebra

/-! ## Part 1: Constructive Zero-Axiom Nat Lemmas -/

theorem nat_add_zero (n : Nat) : n + 0 = n := rfl

theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

theorem nat_succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_zero (n : Nat) : n * 0 = 0 := rfl

theorem nat_zero_mul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => by
    change 0 * n + 0 = 0
    exact nat_zero_mul n

theorem nat_mul_one (n : Nat) : n * 1 = n := nat_zero_add n

theorem nat_one_mul (n : Nat) : 1 * n = n := by
  rw [Nat.mul_comm 1 n]
  exact nat_mul_one n

theorem nat_mul_assoc : ∀ a b c : Nat, (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [Nat.mul_add a (b * c) b, nat_mul_assoc a b c]

theorem nat_add_left_cancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => by
    rw [nat_zero_add b, nat_zero_add c] at h
    exact h
  | a + 1, b, c, h => by
    rw [nat_succ_add a b, nat_succ_add a c] at h
    exact nat_add_left_cancel (Nat.succ.inj h)

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_add_left_cancel h

theorem nat_le_of_succ_le_succ {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b :=
  Nat.le_of_succ_le_succ h

theorem nat_le_of_add_le_add_left : ∀ {a b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, b, c, h => by
    rw [nat_zero_add b, nat_zero_add c] at h
    exact h
  | a + 1, b, c, h => by
    rw [nat_succ_add a b, nat_succ_add a c] at h
    exact nat_le_of_add_le_add_left (nat_le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_le_of_add_le_add_left h

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact Nat.add_le_add_left h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nat_add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b :=
  Nat.add_le_add_left h c

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact nat_add_lt_add_left h c

theorem nat_lt_of_add_lt_add_left {a b c : Nat} (h : a + b < a + c) : b < c := by
  have h' : a + (b + 1) ≤ a + c := h
  exact nat_le_of_add_le_add_left h'

theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nat_lt_of_add_lt_add_left h

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact Nat.mul_le_mul_left c h

theorem nat_mul_lt_mul_of_pos_left : ∀ {a b c : Nat}, 0 < a → b < c → a * b < a * c
  | 0, _, _, ha, _ => False.elim (Nat.lt_irrefl 0 ha)
  | a + 1, b, c, _, hbc => by
    have h1 : (a + 1) * (b + 1) ≤ (a + 1) * c := Nat.mul_le_mul_left (a + 1) hbc
    have h2 : (a + 1) * b + (a + 1) ≤ (a + 1) * c := h1
    have h3 : (a + 1) * b + 1 ≤ (a + 1) * b + (a + 1) :=
      Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le a)) ((a + 1) * b)
    exact Nat.le_trans h3 h2

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (ha : 0 < a) (hbc : b < c) : b * a < c * a := by
  rw [Nat.mul_comm b a, Nat.mul_comm c a]
  exact nat_mul_lt_mul_of_pos_left ha hbc

theorem nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | _, 0 => Or.inr (Nat.zero_le _)
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, b + 1 =>
    match nat_lt_or_ge a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a :=
  match nat_lt_or_ge a b with
  | Or.inl h => Or.inl (Nat.le_of_lt h)
  | Or.inr h => Or.inr h

theorem nat_mul_left_cancel {a b c : Nat} (ha : 0 < a) (h : a * b = a * c) : b = c :=
  match nat_lt_or_ge b c with
  | Or.inl hlt =>
    have hmlt := nat_mul_lt_mul_of_pos_left ha hlt
    False.elim (Nat.lt_irrefl (a * c) (h ▸ hmlt))
  | Or.inr hge =>
    match nat_lt_or_ge c b with
    | Or.inl hlt =>
      have hmlt := nat_mul_lt_mul_of_pos_left ha hlt
      False.elim (Nat.lt_irrefl (a * b) (h.symm ▸ hmlt))
    | Or.inr hle => Nat.le_antisymm hle hge

theorem nat_mul_right_cancel {a b c : Nat} (ha : 0 < a) (h : b * a = c * a) : b = c := by
  rw [Nat.mul_comm b a, Nat.mul_comm c a] at h
  exact nat_mul_left_cancel ha h

theorem nat_le_of_mul_le_mul_left {a b c : Nat} (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c :=
  match nat_lt_or_ge c b with
  | Or.inl hlt =>
    have hmlt := nat_mul_lt_mul_of_pos_left ha hlt
    False.elim (Nat.lt_irrefl (a * c) (Nat.lt_of_lt_of_le hmlt h))
  | Or.inr hle => hle

theorem nat_sub_zero (n : Nat) : n - 0 = n := rfl

theorem nat_zero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => by
    change Nat.pred (0 - n) = 0
    rw [nat_zero_sub n]
    rfl

theorem nat_succ_sub_succ : ∀ a b : Nat, (a + 1) - (b + 1) = a - b
  | a, 0 => rfl
  | a, b + 1 => by
    change Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b)
    rw [nat_succ_sub_succ a b]

theorem nat_sub_self : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => by
    rw [nat_succ_sub_succ n n]
    exact nat_sub_self n

theorem nat_sub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b]
    exact congrArg Nat.succ (nat_sub_add_cancel (nat_le_of_succ_le_succ h))

theorem nat_add_sub_cancel : ∀ a b : Nat, (a + b) - b = a
  | a, 0 => rfl
  | a, b + 1 => by
    change ((a + b) + 1) - (b + 1) = a
    rw [nat_succ_sub_succ (a + b) b]
    exact nat_add_sub_cancel a b

theorem nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm a b]
  exact nat_add_sub_cancel b a

theorem nat_sub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => nat_zero_sub b
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b]
    exact nat_sub_eq_zero_of_le (nat_le_of_succ_le_succ h)

theorem nat_le_of_sub_eq_zero : ∀ {a b : Nat}, a - b = 0 → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | a + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ a b] at h
    exact Nat.succ_le_succ (nat_le_of_sub_eq_zero h)

theorem nat_succ_sub_of_le : ∀ {a b : Nat}, b ≤ a → (a + 1) - b = (a - b) + 1
  | a, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ (a + 1) b, nat_succ_sub_succ a b]
    exact nat_succ_sub_of_le (nat_le_of_succ_le_succ h)

theorem nat_sub_eq_succ_of_lt {a b : Nat} (h : a < b) : ∃ k : Nat, b - a = k + 1 := by
  cases b with
  | zero => cases h
  | succ b' =>
    have hle : a ≤ b' := nat_le_of_succ_le_succ h
    exact ⟨b' - a, nat_succ_sub_of_le hle⟩

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := nat_mul_lt_mul_of_pos_left ha hb
  rw [nat_mul_zero a] at h
  exact h

theorem nat_pow_pos {b : Nat} (hb : 0 < b) : ∀ n : Nat, 0 < b ^ n
  | 0 => Nat.succ_le_succ (Nat.zero_le 0)
  | n + 1 => nat_mul_pos (nat_pow_pos hb n) hb

theorem nat_pow_add (b : Nat) : ∀ m n : Nat, b ^ (m + n) = b ^ m * b ^ n
  | m, 0 => by
    change b ^ m = b ^ m * 1
    exact (nat_mul_one (b ^ m)).symm
  | m, n + 1 => by
    change b ^ (m + n) * b = b ^ m * (b ^ n * b)
    rw [nat_pow_add b m n, nat_mul_assoc]

theorem nat_eq_zero_of_le_zero {a : Nat} (h : a ≤ 0) : a = 0 :=
  Nat.le_antisymm h (Nat.zero_le a)

theorem nat_mul_sub_left {a b c : Nat} (h : c ≤ b) : a * (b - c) = a * b - a * c := by
  have h1 : a * (b - c) + a * c = a * b := by
    rw [← Nat.mul_add, nat_sub_add_cancel h]
  have h2 : (a * (b - c) + a * c) - a * c = a * b - a * c := congrArg (· - a * c) h1
  rw [nat_add_sub_cancel] at h2
  exact h2

theorem nat_mul_sub_right {a b c : Nat} (h : b ≤ a) : (a - b) * c = a * c - b * c := by
  rw [Nat.mul_comm (a - b) c, Nat.mul_comm a c, Nat.mul_comm b c]
  exact nat_mul_sub_left h

theorem nat_euclid_div (x y : Nat) (hy : 0 < y) : ∃ q r : Nat, r < y ∧ x = y * q + r := by
  refine Nat.strongRecOn x ?_
  intro n ih
  match nat_lt_or_ge n y with
  | Or.inl hlt =>
    exact ⟨0, n, hlt, by rw [nat_mul_zero, nat_zero_add]⟩
  | Or.inr hge =>
    have hsub_lt : n - y < n := by
      have h1 : (n - y) + 0 < (n - y) + y := nat_add_lt_add_left hy (n - y)
      rw [nat_add_zero, nat_sub_add_cancel hge] at h1
      exact h1
    match ih (n - y) hsub_lt with
    | ⟨q, r, hr, hrec⟩ =>
      refine ⟨q + 1, r, hr, ?_⟩
      rw [Nat.mul_add, nat_mul_one]
      calc
        n = (n - y) + y := (nat_sub_add_cancel hge).symm
        _ = (y * q + r) + y := congrArg (· + y) hrec
        _ = y * q + (r + y) := Nat.add_assoc _ _ _
        _ = y * q + (y + r) := congrArg (y * q + ·) (Nat.add_comm r y)
        _ = y * q + y + r := (Nat.add_assoc _ _ _).symm

/-! ## Part 2: Constructive Zero-Axiom Int Ring and Order via `Int.subNatNat` -/

def posPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def negPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem ofNat_eq_subNatNat (n : Nat) : Int.ofNat n = Int.subNatNat n 0 := by
  unfold Int.subNatNat
  rw [nat_zero_sub n]
  rfl

theorem int_eq_subNatNat : ∀ x : Int, x = Int.subNatNat (posPart x) (negPart x)
  | Int.ofNat n => ofNat_eq_subNatNat n
  | Int.negSucc _ => rfl

theorem subNatNat_of_ge {a b : Nat} (h : b ≤ a) : Int.subNatNat a b = Int.ofNat (a - b) := by
  unfold Int.subNatNat
  rw [nat_sub_eq_zero_of_le h]

theorem subNatNat_of_lt {a b : Nat} (h : a < b) :
    ∃ k : Nat, b - a = k + 1 ∧ Int.subNatNat a b = Int.negSucc k := by
  match nat_sub_eq_succ_of_lt h with
  | ⟨k, hk⟩ =>
    refine ⟨k, hk, ?_⟩
    unfold Int.subNatNat
    rw [hk]

theorem subNatNat_eq_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  match nat_lt_or_ge a b with
  | Or.inl hab =>
    have hcd : c < d := by
      have h1 : c + b < b + d := by
        rw [← h]
        exact nat_add_lt_add_right hab d
      rw [Nat.add_comm b d] at h1
      exact nat_lt_of_add_lt_add_right h1
    match subNatNat_of_lt hab, subNatNat_of_lt hcd with
    | ⟨k1, hk1, heq1⟩, ⟨k2, hk2, heq2⟩ =>
      rw [heq1, heq2]
      have hsub : b - a = d - c := by
        have hleft : (b - a) + (a + c) = b + c := by
          rw [← Nat.add_assoc, nat_sub_add_cancel (Nat.le_of_lt hab)]
        have hright : (d - c) + (a + c) = b + c := by
          rw [Nat.add_comm a c, ← Nat.add_assoc, nat_sub_add_cancel (Nat.le_of_lt hcd),
              Nat.add_comm d a, h, Nat.add_comm c b]
        exact nat_add_right_cancel (hleft.trans hright.symm)
      have hk : k1 + 1 = k2 + 1 := hk1.symm.trans (hsub.trans hk2)
      exact congrArg Int.negSucc (Nat.succ.inj hk)
  | Or.inr hba =>
    have hdc : d ≤ c := by
      have h1 : b + d ≤ c + b := by
        rw [← h]
        exact nat_add_le_add_right hba d
      rw [Nat.add_comm c b] at h1
      exact nat_le_of_add_le_add_left h1
    rw [subNatNat_of_ge hba, subNatNat_of_ge hdc]
    have hsub : a - b = c - d := by
      have hleft : (a - b) + (b + d) = a + d := by
        rw [← Nat.add_assoc, nat_sub_add_cancel hba]
      have hright : (c - d) + (b + d) = a + d := by
        rw [Nat.add_comm b d, ← Nat.add_assoc, nat_sub_add_cancel hdc]
        exact h.symm
      exact nat_add_right_cancel (hleft.trans hright.symm)
    exact congrArg Int.ofNat hsub

theorem add_eq_of_subNatNat_eq {a b c d : Nat} (h : Int.subNatNat a b = Int.subNatNat c d) :
    a + d = c + b := by
  match nat_lt_or_ge a b, nat_lt_or_ge c d with
  | Or.inl hab, Or.inl hcd =>
    match subNatNat_of_lt hab, subNatNat_of_lt hcd with
    | ⟨k1, hk1, heq1⟩, ⟨k2, hk2, heq2⟩ =>
      rw [heq1, heq2] at h
      have hk : k1 = k2 := Int.negSucc.inj h
      have hsub : b - a = d - c := hk1.trans ((congrArg Nat.succ hk).trans hk2.symm)
      have h1 : (b - a) + (a + c) = (d - c) + (a + c) := congrArg (· + (a + c)) hsub
      have hL : (b - a) + (a + c) = b + c := by
        rw [← Nat.add_assoc, nat_sub_add_cancel (Nat.le_of_lt hab)]
      have hR : (d - c) + (a + c) = d + a := by
        rw [Nat.add_comm a c, ← Nat.add_assoc, nat_sub_add_cancel (Nat.le_of_lt hcd)]
      rw [hL, hR] at h1
      calc
        a + d = d + a := Nat.add_comm a d
        _ = b + c := h1.symm
        _ = c + b := Nat.add_comm b c
  | Or.inl hab, Or.inr hdc =>
    match subNatNat_of_lt hab with
    | ⟨k1, _, heq1⟩ =>
      rw [heq1, subNatNat_of_ge hdc] at h
      cases h
  | Or.inr hba, Or.inl hcd =>
    match subNatNat_of_lt hcd with
    | ⟨k2, _, heq2⟩ =>
      rw [subNatNat_of_ge hba, heq2] at h
      cases h
  | Or.inr hba, Or.inr hdc =>
    rw [subNatNat_of_ge hba, subNatNat_of_ge hdc] at h
    have hsub : a - b = c - d := Int.ofNat.inj h
    have h1 : (a - b) + (b + d) = (c - d) + (b + d) := congrArg (· + (b + d)) hsub
    have hL : (a - b) + (b + d) = a + d := by
      rw [← Nat.add_assoc, nat_sub_add_cancel hba]
    have hR : (c - d) + (b + d) = c + b := by
      rw [Nat.add_comm b d, ← Nat.add_assoc, nat_sub_add_cancel hdc]
    rw [hL, hR] at h1
    exact h1

theorem negOfNat_eq_subNatNat : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n
  | 0 => rfl
  | _ + 1 => rfl

theorem subNatNat_neg (a b : Nat) : -(Int.subNatNat a b) = Int.subNatNat b a := by
  match nat_lt_or_ge a b with
  | Or.inl hab =>
    match subNatNat_of_lt hab with
    | ⟨k, hk, heq⟩ =>
      rw [heq]
      change Int.ofNat (k + 1) = Int.subNatNat b a
      rw [subNatNat_of_ge (Nat.le_of_lt hab), hk]
  | Or.inr hba =>
    rw [subNatNat_of_ge hba]
    change Int.negOfNat (a - b) = Int.subNatNat b a
    rw [negOfNat_eq_subNatNat (a - b)]
    apply subNatNat_eq_of_add_eq
    rw [nat_zero_add, Nat.add_comm b (a - b), nat_sub_add_cancel hba]

theorem subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  match nat_lt_or_ge a b, nat_lt_or_ge c d with
  | Or.inr hba, Or.inr hdc =>
    rw [subNatNat_of_ge hba, subNatNat_of_ge hdc]
    change Int.ofNat ((a - b) + (c - d)) = Int.subNatNat (a + c) (b + d)
    rw [subNatNat_of_ge (nat_add_le_add hba hdc)]
    have hEq : (a - b) + (c - d) = (a + c) - (b + d) := by
      apply nat_add_right_cancel (c := b + d)
      rw [nat_sub_add_cancel (nat_add_le_add hba hdc)]
      calc
        ((a - b) + (c - d)) + (b + d)
            = ((a - b) + b) + ((c - d) + d) := by
              rw [Nat.add_assoc (a - b) (c - d) (b + d),
                  ← Nat.add_assoc (c - d) b d,
                  Nat.add_comm (c - d) b,
                  Nat.add_assoc b (c - d) d,
                  ← Nat.add_assoc (a - b) b ((c - d) + d)]
        _ = a + c := by rw [nat_sub_add_cancel hba, nat_sub_add_cancel hdc]
    exact congrArg Int.ofNat hEq
  | Or.inr hba, Or.inl hcd =>
    match subNatNat_of_lt hcd with
    | ⟨k, hk, heq⟩ =>
      rw [subNatNat_of_ge hba, heq]
      change Int.subNatNat (a - b) (k + 1) = Int.subNatNat (a + c) (b + d)
      rw [← hk]
      apply subNatNat_eq_of_add_eq
      calc
        (a - b) + (b + d) = ((a - b) + b) + d := (Nat.add_assoc _ _ _).symm
        _ = a + d := congrArg (· + d) (nat_sub_add_cancel hba)
        _ = a + ((d - c) + c) := congrArg (a + ·) (nat_sub_add_cancel (Nat.le_of_lt hcd)).symm
        _ = (a + c) + (d - c) := by
              rw [Nat.add_comm (d - c) c, ← Nat.add_assoc]
  | Or.inl hab, Or.inr hdc =>
    match subNatNat_of_lt hab with
    | ⟨k, hk, heq⟩ =>
      rw [heq, subNatNat_of_ge hdc]
      change Int.subNatNat (c - d) (k + 1) = Int.subNatNat (a + c) (b + d)
      rw [← hk]
      apply subNatNat_eq_of_add_eq
      calc
        (c - d) + (b + d) = ((c - d) + d) + b := by
              rw [Nat.add_comm b d, ← Nat.add_assoc]
        _ = c + b := congrArg (· + b) (nat_sub_add_cancel hdc)
        _ = c + ((b - a) + a) := congrArg (c + ·) (nat_sub_add_cancel (Nat.le_of_lt hab)).symm
        _ = (a + c) + (b - a) := by
              rw [Nat.add_comm (b - a) a, ← Nat.add_assoc, Nat.add_comm c a]
  | Or.inl hab, Or.inl hcd =>
    match subNatNat_of_lt hab, subNatNat_of_lt hcd with
    | ⟨k1, hk1, heq1⟩, ⟨k2, hk2, heq2⟩ =>
      rw [heq1, heq2]
      change Int.negSucc ((k1 + k2) + 1) = Int.subNatNat (a + c) (b + d)
      have hlt : a + c < b + d := by
        have h1 : a + c < b + c := nat_add_lt_add_right hab c
        have h2 : b + c < b + d := nat_add_lt_add_left hcd b
        exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt h2)
      match subNatNat_of_lt hlt with
      | ⟨k3, hk3, heq3⟩ =>
        rw [heq3]
        have hk : (k1 + k2) + 1 + 1 = k3 + 1 := by
          have hs1 : (k1 + 1) + (k2 + 1) = (k1 + k2) + 1 + 1 := by
            rw [Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1),
                ← Nat.add_assoc k1 (k2 + 1) 1, ← Nat.add_assoc k1 k2 1]
          rw [← hs1, ← hk1, ← hk2, ← hk3]
          apply nat_add_right_cancel (c := a + c)
          rw [nat_sub_add_cancel (Nat.le_of_lt hlt)]
          calc
            ((b - a) + (d - c)) + (a + c)
                = ((b - a) + a) + ((d - c) + c) := by
                  rw [Nat.add_assoc (b - a) (d - c) (a + c),
                      ← Nat.add_assoc (d - c) a c,
                      Nat.add_comm (d - c) a,
                      Nat.add_assoc a (d - c) c,
                      ← Nat.add_assoc (b - a) a ((d - c) + c)]
            _ = b + d := by
                  rw [nat_sub_add_cancel (Nat.le_of_lt hab),
                      nat_sub_add_cancel (Nat.le_of_lt hcd)]
        exact congrArg Int.negSucc (Nat.succ.inj hk)

theorem subNatNat_sub (a b c d : Nat) :
    Int.subNatNat a b - Int.subNatNat c d = Int.subNatNat (a + d) (b + c) := by
  change Int.subNatNat a b + -(Int.subNatNat c d) = Int.subNatNat (a + d) (b + c)
  rw [subNatNat_neg c d, subNatNat_add a b d c]

theorem subNatNat_mul (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  match nat_lt_or_ge a b, nat_lt_or_ge c d with
  | Or.inr hba, Or.inr hdc =>
    rw [subNatNat_of_ge hba, subNatNat_of_ge hdc]
    change Int.ofNat ((a - b) * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
    rw [ofNat_eq_subNatNat]
    apply subNatNat_eq_of_add_eq
    rw [nat_add_zero]
    have h1 : (a - b) * (c - d) + (a - b) * d = (a - b) * c := by
      rw [← Nat.mul_add, nat_sub_add_cancel hdc]
    have h2 : (a - b) * d + b * d = a * d := by
      rw [← nat_add_mul, nat_sub_add_cancel hba]
    have h3 : (a - b) * c + b * c = a * c := by
      rw [← nat_add_mul, nat_sub_add_cancel hba]
    apply nat_add_right_cancel (c := (a - b) * d)
    calc
      (a - b) * (c - d) + (a * d + b * c) + (a - b) * d
          = ((a - b) * (c - d) + (a - b) * d) + (a * d + b * c) := by
            rw [Nat.add_assoc ((a - b) * (c - d)), Nat.add_comm (a * d + b * c),
                ← Nat.add_assoc ((a - b) * (c - d))]
      _ = (a - b) * c + (a * d + b * c) := by rw [h1]
      _ = ((a - b) * c + b * c) + a * d := by
            rw [Nat.add_comm (a * d) (b * c), ← Nat.add_assoc]
      _ = a * c + a * d := by rw [h3]
      _ = a * c + ((a - b) * d + b * d) := by rw [h2]
      _ = (a * c + b * d) + (a - b) * d := by
            rw [Nat.add_comm ((a - b) * d) (b * d), ← Nat.add_assoc]
  | Or.inr hba, Or.inl hcd =>
    match subNatNat_of_lt hcd with
    | ⟨k, hk, heq⟩ =>
      rw [subNatNat_of_ge hba, heq]
      change Int.negOfNat ((a - b) * (k + 1)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [negOfNat_eq_subNatNat, ← hk]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have h1 : (a - b) * (d - c) + (a - b) * c = (a - b) * d := by
        rw [← Nat.mul_add, nat_sub_add_cancel (Nat.le_of_lt hcd)]
      have h2 : (a - b) * d + b * d = a * d := by
        rw [← nat_add_mul, nat_sub_add_cancel hba]
      have h3 : (a - b) * c + b * c = a * c := by
        rw [← nat_add_mul, nat_sub_add_cancel hba]
      apply nat_add_right_cancel (c := (a - b) * c)
      calc
        (a * d + b * c) + (a - b) * c
            = a * d + ((a - b) * c + b * c) := by
              rw [Nat.add_assoc, Nat.add_comm (b * c)]
        _ = a * d + a * c := by rw [h3]
        _ = ((a - b) * d + b * d) + a * c := by rw [h2]
        _ = (a * c + b * d) + (a - b) * d := by
              rw [Nat.add_comm ((a - b) * d) (b * d),
                  Nat.add_comm (b * d + (a - b) * d) (a * c),
                  ← Nat.add_assoc]
        _ = (a * c + b * d) + ((a - b) * (d - c) + (a - b) * c) := by rw [h1]
        _ = ((a * c + b * d) + (a - b) * (d - c)) + (a - b) * c := (Nat.add_assoc _ _ _).symm
  | Or.inl hab, Or.inr hdc =>
    match subNatNat_of_lt hab with
    | ⟨k, hk, heq⟩ =>
      rw [heq, subNatNat_of_ge hdc]
      change Int.negOfNat ((k + 1) * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [negOfNat_eq_subNatNat, ← hk]
      apply subNatNat_eq_of_add_eq
      rw [nat_zero_add]
      have h1 : (b - a) * (c - d) + (b - a) * d = (b - a) * c := by
        rw [← Nat.mul_add, nat_sub_add_cancel hdc]
      have h2 : (b - a) * d + a * d = b * d := by
        rw [← nat_add_mul, nat_sub_add_cancel (Nat.le_of_lt hab)]
      have h3 : (b - a) * c + a * c = b * c := by
        rw [← nat_add_mul, nat_sub_add_cancel (Nat.le_of_lt hab)]
      apply nat_add_right_cancel (c := (b - a) * d)
      calc
        (a * d + b * c) + (b - a) * d
            = ((b - a) * d + a * d) + b * c := by
              rw [Nat.add_comm (a * d) (b * c), Nat.add_assoc,
                  Nat.add_comm (b * c), Nat.add_comm (a * d)]
        _ = b * d + b * c := by rw [h2]
        _ = b * d + ((b - a) * c + a * c) := by rw [h3]
        _ = (a * c + b * d) + (b - a) * c := by
              rw [Nat.add_comm ((b - a) * c) (a * c), ← Nat.add_assoc,
                  Nat.add_comm (b * d) (a * c)]
        _ = (a * c + b * d) + ((b - a) * (c - d) + (b - a) * d) := by rw [h1]
        _ = ((a * c + b * d) + (b - a) * (c - d)) + (b - a) * d := (Nat.add_assoc _ _ _).symm
  | Or.inl hab, Or.inl hcd =>
    match subNatNat_of_lt hab, subNatNat_of_lt hcd with
    | ⟨k1, hk1, heq1⟩, ⟨k2, hk2, heq2⟩ =>
      rw [heq1, heq2]
      change Int.ofNat ((k1 + 1) * (k2 + 1)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [ofNat_eq_subNatNat, ← hk1, ← hk2]
      apply subNatNat_eq_of_add_eq
      rw [nat_add_zero]
      have h1 : (b - a) * (d - c) + (b - a) * c = (b - a) * d := by
        rw [← Nat.mul_add, nat_sub_add_cancel (Nat.le_of_lt hcd)]
      have h2 : (b - a) * d + a * d = b * d := by
        rw [← nat_add_mul, nat_sub_add_cancel (Nat.le_of_lt hab)]
      have h3 : (b - a) * c + a * c = b * c := by
        rw [← nat_add_mul, nat_sub_add_cancel (Nat.le_of_lt hab)]
      apply nat_add_right_cancel (c := (b - a) * c)
      calc
        (b - a) * (d - c) + (a * d + b * c) + (b - a) * c
            = ((b - a) * (d - c) + (b - a) * c) + (a * d + b * c) := by
              rw [Nat.add_assoc ((b - a) * (d - c)), Nat.add_comm (a * d + b * c),
                  ← Nat.add_assoc ((b - a) * (d - c))]
        _ = (b - a) * d + (a * d + b * c) := by rw [h1]
        _ = ((b - a) * d + a * d) + b * c := (Nat.add_assoc _ _ _).symm
        _ = b * d + b * c := by rw [h2]
        _ = b * d + ((b - a) * c + a * c) := by rw [h3]
        _ = (a * c + b * d) + (b - a) * c := by
              rw [Nat.add_comm ((b - a) * c) (a * c), ← Nat.add_assoc,
                  Nat.add_comm (b * d) (a * c)]

theorem subNatNat_nonneg_of_le {a b : Nat} (h : b ≤ a) : (Int.subNatNat a b).NonNeg := by
  rw [subNatNat_of_ge h]
  exact Int.NonNeg.mk (a - b)

theorem le_of_subNatNat_nonneg {a b : Nat} (h : (Int.subNatNat a b).NonNeg) : b ≤ a := by
  match nat_lt_or_ge a b with
  | Or.inr hba => exact hba
  | Or.inl hab =>
    match subNatNat_of_lt hab with
    | ⟨k, _, heq⟩ =>
      rw [heq] at h
      cases h

theorem subNatNat_le_of_add_le {a b c d : Nat} (h : a + d ≤ c + b) :
    Int.subNatNat a b ≤ Int.subNatNat c d := by
  change (Int.subNatNat c d - Int.subNatNat a b).NonNeg
  rw [subNatNat_sub c d a b]
  apply subNatNat_nonneg_of_le
  rw [Nat.add_comm d a]
  exact h

theorem add_le_of_subNatNat_le {a b c d : Nat} (h : Int.subNatNat a b ≤ Int.subNatNat c d) :
    a + d ≤ c + b := by
  change (Int.subNatNat c d - Int.subNatNat a b).NonNeg at h
  rw [subNatNat_sub c d a b] at h
  have hle := le_of_subNatNat_nonneg h
  rw [Nat.add_comm d a] at hle
  exact hle

theorem subNatNat_lt_of_add_lt {a b c d : Nat} (h : a + d < c + b) :
    Int.subNatNat a b < Int.subNatNat c d := by
  change Int.subNatNat a b + Int.subNatNat 1 0 ≤ Int.subNatNat c d
  rw [subNatNat_add]
  apply subNatNat_le_of_add_le
  rw [nat_add_zero]
  calc
    (a + 1) + d = (a + d) + 1 := nat_succ_add a d
    _ ≤ c + b := h

theorem add_lt_of_subNatNat_lt {a b c d : Nat} (h : Int.subNatNat a b < Int.subNatNat c d) :
    a + d < c + b := by
  change Int.subNatNat a b + Int.subNatNat 1 0 ≤ Int.subNatNat c d at h
  rw [subNatNat_add] at h
  have hle := add_le_of_subNatNat_le h
  rw [nat_add_zero, nat_succ_add a d] at hle
  exact hle

/-! ### Zero-Axiom Int Ring Laws -/

theorem iadd_comm (x y : Int) : x + y = y + x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, subNatNat_add, subNatNat_add,
      Nat.add_comm (posPart x), Nat.add_comm (negPart x)]

theorem iadd_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      subNatNat_add, subNatNat_add, subNatNat_add, subNatNat_add,
      Nat.add_assoc, Nat.add_assoc]

theorem iadd_zero (x : Int) : x + 0 = x := by
  rw [int_eq_subNatNat x]
  change Int.subNatNat (posPart x) (negPart x) + Int.subNatNat 0 0 = _
  rw [subNatNat_add, nat_add_zero, nat_add_zero]

theorem izero_add (x : Int) : 0 + x = x := by
  rw [iadd_comm, iadd_zero]

theorem iadd_neg (x : Int) : x + (-x) = 0 := by
  rw [int_eq_subNatNat x, subNatNat_neg, subNatNat_add]
  change Int.subNatNat (posPart x + negPart x) (negPart x + posPart x) = Int.subNatNat 0 0
  apply subNatNat_eq_of_add_eq
  rw [nat_add_zero, nat_zero_add, Nat.add_comm]

theorem ineg_add_self (x : Int) : (-x) + x = 0 := by
  rw [iadd_comm, iadd_neg]

theorem isub_eq (x y : Int) : x - y = x + (-y) := rfl

theorem isub_self (x : Int) : x - x = 0 := iadd_neg x

theorem ineg_neg (x : Int) : -(-x) = x := by
  rw [int_eq_subNatNat x, subNatNat_neg, subNatNat_neg]

theorem ineg_add (x y : Int) : -(x + y) = (-x) + (-y) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, subNatNat_add, subNatNat_neg,
      subNatNat_neg, subNatNat_neg, subNatNat_add]

theorem ineg_sub (x y : Int) : -(x - y) = y - x := by
  rw [isub_eq, isub_eq, ineg_add, ineg_neg, iadd_comm]

theorem imul_comm (x y : Int) : x * y = y * x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, subNatNat_mul, subNatNat_mul]
  apply subNatNat_eq_of_add_eq
  have h1 : posPart x * posPart y + negPart x * negPart y =
      posPart y * posPart x + negPart y * negPart x := by
    rw [Nat.mul_comm (posPart x), Nat.mul_comm (negPart x)]
  have h2 : posPart x * negPart y + negPart x * posPart y =
      posPart y * negPart x + negPart y * posPart x := by
    rw [Nat.add_comm, Nat.mul_comm (negPart x), Nat.mul_comm (posPart x)]
  rw [h1, h2]

theorem imul_one (x : Int) : x * 1 = x := by
  rw [int_eq_subNatNat x]
  change Int.subNatNat (posPart x) (negPart x) * Int.subNatNat 1 0 = _
  rw [subNatNat_mul, nat_mul_one, nat_mul_zero, nat_add_zero, nat_mul_zero,
      nat_mul_one, nat_zero_add]

theorem ione_mul (x : Int) : 1 * x = x := by
  rw [imul_comm, imul_one]

theorem imul_zero (x : Int) : x * 0 = 0 := by
  rw [int_eq_subNatNat x]
  change Int.subNatNat (posPart x) (negPart x) * Int.subNatNat 0 0 = Int.subNatNat 0 0
  rw [subNatNat_mul, nat_mul_zero, nat_mul_zero]

theorem izero_mul (x : Int) : 0 * x = 0 := by
  rw [imul_comm, imul_zero]

theorem imul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, subNatNat_neg, subNatNat_mul,
      subNatNat_mul, subNatNat_neg]

theorem ineg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [imul_comm, imul_neg, imul_comm]

theorem ineg_one_mul (x : Int) : (-1) * x = -x := by
  rw [ineg_mul, ione_mul]

theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      subNatNat_add, subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_add]
  apply subNatNat_eq_of_add_eq
  have h1 :
      posPart x * (posPart y + posPart z) + negPart x * (negPart y + negPart z) =
      (posPart x * posPart y + negPart x * negPart y) +
      (posPart x * posPart z + negPart x * negPart z) := by
    rw [Nat.mul_add, Nat.mul_add]
    rw [Nat.add_assoc (posPart x * posPart y),
        ← Nat.add_assoc (posPart x * posPart z) (negPart x * negPart y),
        Nat.add_comm (posPart x * posPart z) (negPart x * negPart y),
        Nat.add_assoc (negPart x * negPart y),
        ← Nat.add_assoc (posPart x * posPart y)]
  have h2 :
      posPart x * (negPart y + negPart z) + negPart x * (posPart y + posPart z) =
      (posPart x * negPart y + negPart x * posPart y) +
      (posPart x * negPart z + negPart x * posPart z) := by
    rw [Nat.mul_add, Nat.mul_add]
    rw [Nat.add_assoc (posPart x * negPart y),
        ← Nat.add_assoc (posPart x * negPart z) (negPart x * posPart y),
        Nat.add_comm (posPart x * negPart z) (negPart x * posPart y),
        Nat.add_assoc (negPart x * posPart y),
        ← Nat.add_assoc (posPart x * negPart y)]
  rw [h1, h2]

theorem iadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [imul_comm, imul_add, imul_comm z x, imul_comm z y]

theorem imul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [isub_eq, isub_eq, imul_add, imul_neg]

theorem isub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [isub_eq, isub_eq, iadd_mul, ineg_mul]

theorem imul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      subNatNat_mul, subNatNat_mul, subNatNat_mul, subNatNat_mul]
  apply subNatNat_eq_of_add_eq
  let a := posPart x
  let b := negPart x
  let c := posPart y
  let d := negPart y
  let e := posPart z
  let f := negPart z
  have hL :
      (a * c + b * d) * e + (a * d + b * c) * f =
      a * (c * e + d * f) + b * (c * f + d * e) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [Nat.add_assoc (a * (c * e)),
        ← Nat.add_assoc (b * (d * e)) (a * (d * f)),
        Nat.add_comm (b * (d * e)) (a * (d * f)),
        Nat.add_assoc (a * (d * f)),
        ← Nat.add_assoc (a * (c * e)),
        Nat.add_comm (b * (d * e)) (b * (c * f))]
  have hR :
      (a * c + b * d) * f + (a * d + b * c) * e =
      a * (c * f + d * e) + b * (c * e + d * f) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [Nat.add_assoc (a * (c * f)),
        ← Nat.add_assoc (b * (d * f)) (a * (d * e)),
        Nat.add_comm (b * (d * f)) (a * (d * e)),
        Nat.add_assoc (a * (d * e)),
        ← Nat.add_assoc (a * (c * f)),
        Nat.add_comm (b * (d * f)) (b * (c * e))]
  change ((a * c + b * d) * e + (a * d + b * c) * f) + (a * (c * f + d * e) + b * (c * e + d * f)) =
    (a * (c * e + d * f) + b * (c * f + d * e)) + ((a * c + b * d) * f + (a * d + b * c) * e)
  rw [hL, hR]

theorem iadd_left_cancel {x y z : Int} (h : x + y = x + z) : y = z := by
  have h1 : (-x) + (x + y) = (-x) + (x + z) := congrArg ((-x) + ·) h
  rw [← iadd_assoc, ← iadd_assoc, ineg_add_self, izero_add, izero_add] at h1
  exact h1

theorem iadd_right_cancel {x y z : Int} (h : x + z = y + z) : x = y := by
  rw [iadd_comm x z, iadd_comm y z] at h
  exact iadd_left_cancel h

theorem ieq_of_sub_eq_zero {x y : Int} (h : x - y = 0) : x = y := by
  have h1 : (x - y) + y = 0 + y := congrArg (· + y) h
  rw [isub_eq, iadd_assoc, ineg_add_self, iadd_zero, izero_add] at h1
  exact h1

theorem isub_eq_zero_of_eq {x y : Int} (h : x = y) : x - y = 0 := by
  rw [h, isub_self]

/-! ### Zero-Axiom Int Order Laws -/

theorem ile_refl (x : Int) : x ≤ x := by
  rw [int_eq_subNatNat x]
  exact subNatNat_le_of_add_le Nat.le.refl

theorem ile_trans {x y z : Int} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y] at h1
  rw [int_eq_subNatNat y, int_eq_subNatNat z] at h2
  rw [int_eq_subNatNat x, int_eq_subNatNat z]
  have k1 := add_le_of_subNatNat_le h1
  have k2 := add_le_of_subNatNat_le h2
  apply subNatNat_le_of_add_le
  have hsum := nat_add_le_add k1 k2
  apply nat_le_of_add_le_add_right (c := posPart y + negPart y)
  have hL : (posPart x + negPart z) + (posPart y + negPart y) =
      (posPart x + negPart y) + (posPart y + negPart z) := by
    rw [Nat.add_assoc (posPart x), ← Nat.add_assoc (negPart z),
        Nat.add_comm (negPart z) (posPart y), Nat.add_assoc (posPart y),
        Nat.add_comm (negPart z) (negPart y), ← Nat.add_assoc (posPart y),
        Nat.add_comm (posPart y) (negPart y), Nat.add_assoc (negPart y),
        ← Nat.add_assoc (posPart x)]
  have hR : (posPart y + negPart x) + (posPart z + negPart y) =
      (posPart z + negPart x) + (posPart y + negPart y) := by
    rw [Nat.add_assoc (posPart y), ← Nat.add_assoc (negPart x) (posPart z),
        Nat.add_comm (negPart x) (posPart z), Nat.add_assoc (posPart z),
        ← Nat.add_assoc (posPart y), Nat.add_comm (posPart y) (posPart z),
        Nat.add_assoc (posPart z) (posPart y), Nat.add_comm (posPart y) (negPart x + negPart y),
        Nat.add_assoc (negPart x), Nat.add_comm (negPart y) (posPart y),
        ← Nat.add_assoc (posPart z)]
  rw [hL, ← hR]
  exact hsum

theorem ile_antisymm {x y : Int} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y] at h1 h2 ⊢
  exact subNatNat_eq_of_add_eq (Nat.le_antisymm (add_le_of_subNatNat_le h1) (add_le_of_subNatNat_le h2))

theorem ile_of_lt {x y : Int} (h : x < y) : x ≤ y := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y] at h ⊢
  exact subNatNat_le_of_add_le (Nat.le_of_lt (add_lt_of_subNatNat_lt h))

theorem ilt_irrefl (x : Int) : ¬ (x < x) := by
  intro h
  rw [int_eq_subNatNat x] at h
  exact Nat.lt_irrefl _ (add_lt_of_subNatNat_lt h)

theorem ilt_of_lt_of_le {x y z : Int} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  have h1' : x + 1 ≤ y := h1
  exact ile_trans h1' h2

theorem iadd_le_add_right {x y : Int} (h : x ≤ y) (z : Int) : x + z ≤ y + z := by
  change ((y + z) - (x + z)).NonNeg
  have hsub : (y + z) - (x + z) = y - x := by
    rw [isub_eq, ineg_add, iadd_assoc y z (-x + -z), iadd_comm (-x) (-z),
        ← iadd_assoc z (-z) (-x), iadd_neg, izero_add]
    rfl
  rw [hsub]
  exact h

theorem iadd_le_add_left {x y : Int} (h : x ≤ y) (z : Int) : z + x ≤ z + y := by
  rw [iadd_comm z x, iadd_comm z y]
  exact iadd_le_add_right h z

theorem iadd_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  ile_trans (iadd_le_add_right h1 c) (iadd_le_add_left h2 b)

theorem iadd_lt_add_right {x y : Int} (h : x < y) (z : Int) : x + z < y + z := by
  change (x + z) + 1 ≤ y + z
  have h1 : (x + 1) + z ≤ y + z := iadd_le_add_right h z
  rw [iadd_assoc x 1 z, iadd_comm 1 z, ← iadd_assoc x z 1] at h1
  exact h1

theorem iadd_lt_add_left {x y : Int} (h : x < y) (z : Int) : z + x < z + y := by
  rw [iadd_comm z x, iadd_comm z y]
  exact iadd_lt_add_right h z

theorem iadd_lt_add_of_le_of_lt {a b c d : Int} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d := by
  have k1 : a + c ≤ b + c := iadd_le_add_right h1 c
  have k2 : b + c < b + d := iadd_lt_add_left h2 b
  have k1' : (a + c) + 1 ≤ (b + c) + 1 := iadd_le_add_right k1 1
  exact ile_trans k1' k2

theorem iadd_lt_add_of_lt_of_le {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  ilt_of_lt_of_le (iadd_lt_add_right h1 c) (iadd_le_add_left h2 b)

theorem ilt_of_le_of_lt {x y z : Int} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  have k1 : x + 1 ≤ y + 1 := iadd_le_add_right h1 1
  exact ile_trans k1 h2

theorem ilt_trans {x y z : Int} (h1 : x < y) (h2 : y < z) : x < z :=
  ilt_of_lt_of_le h1 (ile_of_lt h2)

theorem ine_of_lt {x y : Int} (h : x < y) : x ≠ y := by
  intro heq
  rw [heq] at h
  exact ilt_irrefl y h

theorem ine_of_gt {x y : Int} (h : y < x) : x ≠ y := by
  intro heq
  rw [heq] at h
  exact ilt_irrefl y h

theorem ile_of_sub_nonneg {x y : Int} (h : 0 ≤ y - x) : x ≤ y := by
  have h1 : 0 + x ≤ (y - x) + x := iadd_le_add_right h x
  rw [izero_add, isub_eq, iadd_assoc, ineg_add_self, iadd_zero] at h1
  exact h1

theorem isub_nonneg_of_le {x y : Int} (h : x ≤ y) : 0 ≤ y - x := by
  have h1 : x + (-x) ≤ y + (-x) := iadd_le_add_right h (-x)
  rw [iadd_neg] at h1
  exact h1

theorem isub_pos_of_lt {x y : Int} (h : x < y) : 0 < y - x := by
  have h1 : x + (-x) < y + (-x) := iadd_lt_add_right h (-x)
  rw [iadd_neg] at h1
  exact h1

theorem ilt_of_sub_pos {x y : Int} (h : 0 < y - x) : x < y := by
  have h1 : 0 + x < (y - x) + x := iadd_lt_add_right h x
  rw [izero_add, isub_eq, iadd_assoc, ineg_add_self, iadd_zero] at h1
  exact h1

theorem ineg_le_neg_of_le {x y : Int} (h : x ≤ y) : -y ≤ -x := by
  apply ile_of_sub_nonneg
  have heq : (-x) - (-y) = y - x := by
    rw [isub_eq, ineg_neg, iadd_comm]
    rfl
  rw [heq]
  exact isub_nonneg_of_le h

theorem ineg_lt_neg_of_lt {x y : Int} (h : x < y) : -y < -x := by
  apply ilt_of_sub_pos
  have heq : (-x) - (-y) = y - x := by
    rw [isub_eq, ineg_neg, iadd_comm]
    rfl
  rw [heq]
  exact isub_pos_of_lt h

theorem ineg_pos_of_neg {x : Int} (h : x < 0) : 0 < -x := by
  have h1 := ineg_lt_neg_of_lt h
  exact h1

theorem ilt_or_ge (x y : Int) : x < y ∨ y ≤ x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y]
  match nat_lt_or_ge (posPart x + negPart y) (posPart y + negPart x) with
  | Or.inl h => exact Or.inl (subNatNat_lt_of_add_lt h)
  | Or.inr h => exact Or.inr (subNatNat_le_of_add_le h)

theorem ile_total (x y : Int) : x ≤ y ∨ y ≤ x :=
  match ilt_or_ge x y with
  | Or.inl h => Or.inl (ile_of_lt h)
  | Or.inr h => Or.inr h

theorem ieq_ofNat_of_nonneg {x : Int} (h : 0 ≤ x) : ∃ n : Nat, x = Int.ofNat n := by
  cases x with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc n =>
    change (Int.negSucc n - 0).NonNeg at h
    have h0 : Int.negSucc n - 0 = Int.negSucc n := iadd_zero (Int.negSucc n)
    rw [h0] at h
    cases h

theorem ieq_ofNat_succ_of_pos {x : Int} (h : 0 < x) : ∃ n : Nat, x = Int.ofNat (n + 1) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (ilt_irrefl 0 h)
    | succ k => exact ⟨k, rfl⟩
  | negSucc n =>
    change (Int.negSucc n - (0 + 1)).NonNeg at h
    have hneg : Int.negSucc n - (0 + 1) = Int.negSucc (n + 1) := rfl
    rw [hneg] at h
    cases h

theorem imul_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  match ieq_ofNat_of_nonneg hx, ieq_ofNat_of_nonneg hy with
  | ⟨m, hm⟩, ⟨n, hn⟩ =>
    rw [hm, hn]
    exact Int.NonNeg.mk (m * n)

theorem imul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  match ieq_ofNat_succ_of_pos hx, ieq_ofNat_succ_of_pos hy with
  | ⟨m, hm⟩, ⟨n, hn⟩ =>
    rw [hm, hn]
    change Int.ofNat 0 < Int.ofNat ((m + 1) * (n + 1))
    rw [ofNat_eq_subNatNat 0, ofNat_eq_subNatNat ((m + 1) * (n + 1))]
    apply subNatNat_lt_of_add_lt
    rw [nat_zero_add, nat_add_zero]
    exact nat_mul_pos (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le n))

theorem imul_le_mul_of_nonneg_left {a b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply ile_of_sub_nonneg
  rw [← imul_sub]
  exact imul_nonneg ha (isub_nonneg_of_le hbc)

theorem imul_le_mul_of_nonneg_right {a b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) : b * a ≤ c * a := by
  rw [imul_comm b a, imul_comm c a]
  exact imul_le_mul_of_nonneg_left ha hbc

theorem imul_lt_mul_of_pos_left {a b c : Int} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply ilt_of_sub_pos
  rw [← imul_sub]
  exact imul_pos ha (isub_pos_of_lt hbc)

theorem imul_lt_mul_of_pos_right {a b c : Int} (ha : 0 < a) (hbc : b < c) : b * a < c * a := by
  rw [imul_comm b a, imul_comm c a]
  exact imul_lt_mul_of_pos_left ha hbc

theorem ile_of_mul_le_mul_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  match ilt_or_ge b a with
  | Or.inr hle => hle
  | Or.inl hgt =>
    False.elim (ilt_irrefl (b * c) (ilt_of_lt_of_le (imul_lt_mul_of_pos_right hc hgt) h))

theorem ilt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b :=
  match ilt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge =>
    False.elim (ilt_irrefl (a * c) (ilt_of_lt_of_le h (imul_le_mul_of_nonneg_right (ile_of_lt hc) hge)))

theorem ieq_zero_or_eq_zero_of_mul_eq_zero {x y : Int} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  match ilt_or_ge 0 x with
  | Or.inl hxpos =>
    match ilt_or_ge 0 y with
    | Or.inl hypos =>
      have hp := imul_pos hxpos hypos
      rw [h] at hp
      exact False.elim (ilt_irrefl 0 hp)
    | Or.inr hyle =>
      match ilt_or_ge y 0 with
      | Or.inl hyneg =>
        have hp := imul_pos hxpos (ineg_pos_of_neg hyneg)
        rw [imul_neg, h] at hp
        exact False.elim (ilt_irrefl 0 hp)
      | Or.inr hyge => exact Or.inr (ile_antisymm hyle hyge)
  | Or.inr hxle =>
    match ilt_or_ge x 0 with
    | Or.inl hxneg =>
      match ilt_or_ge 0 y with
      | Or.inl hypos =>
        have hp := imul_pos (ineg_pos_of_neg hxneg) hypos
        rw [ineg_mul, h] at hp
        exact False.elim (ilt_irrefl 0 hp)
      | Or.inr hyle =>
        match ilt_or_ge y 0 with
        | Or.inl hyneg =>
          have hp := imul_pos (ineg_pos_of_neg hxneg) (ineg_pos_of_neg hyneg)
          rw [ineg_mul, imul_neg, ineg_neg, h] at hp
          exact False.elim (ilt_irrefl 0 hp)
        | Or.inr hyge => exact Or.inr (ile_antisymm hyle hyge)
    | Or.inr hxge => exact Or.inl (ile_antisymm hxle hxge)

theorem imul_left_cancel_of_ne_zero {a b c : Int} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [imul_sub, h, isub_self]
  match ieq_zero_or_eq_zero_of_mul_eq_zero hsub with
  | Or.inl h0 => exact False.elim (ha h0)
  | Or.inr hbc => exact ieq_of_sub_eq_zero hbc

theorem imul_right_cancel_of_ne_zero {a b c : Int} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  rw [imul_comm b a, imul_comm c a] at h
  exact imul_left_cancel_of_ne_zero ha h

theorem isq_nonneg (x : Int) : 0 ≤ x * x :=
  match ilt_or_ge x 0 with
  | Or.inr hge => imul_nonneg hge hge
  | Or.inl hlt => by
    have hp := imul_nonneg (ile_of_lt (ineg_pos_of_neg hlt)) (ile_of_lt (ineg_pos_of_neg hlt))
    rw [ineg_mul, imul_neg, ineg_neg] at hp
    exact hp

theorem isq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x :=
  match ilt_or_ge 0 x with
  | Or.inl hpos => imul_pos hpos hpos
  | Or.inr hle =>
    match ilt_or_ge x 0 with
    | Or.inl hneg => by
      have hp := imul_pos (ineg_pos_of_neg hneg) (ineg_pos_of_neg hneg)
      rw [ineg_mul, imul_neg, ineg_neg] at hp
      exact hp
    | Or.inr hge => False.elim (hx (ile_antisymm hle hge))

theorem iofNat_add (m n : Nat) : Int.ofNat (m + n) = Int.ofNat m + Int.ofNat n := rfl

theorem iofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

theorem iofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n := Int.NonNeg.mk n

theorem iofNat_pos_of_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  change Int.ofNat 0 < Int.ofNat n
  rw [ofNat_eq_subNatNat 0, ofNat_eq_subNatNat n]
  apply subNatNat_lt_of_add_lt
  rw [nat_zero_add, nat_add_zero]
  exact h

/-! ### Zero-Axiom Int Divisibility -/

def IntDvd (d x : Int) : Prop := ∃ k : Int, x = d * k

theorem idvd_zero (d : Int) : IntDvd d 0 := ⟨0, (imul_zero d).symm⟩

theorem idvd_refl (d : Int) : IntDvd d d := ⟨1, (imul_one d).symm⟩

theorem idvd_add {d x y : Int} (hx : IntDvd d x) (hy : IntDvd d y) : IntDvd d (x + y) :=
  match hx, hy with
  | ⟨kx, hkx⟩, ⟨ky, hky⟩ => ⟨kx + ky, by rw [hkx, hky, imul_add]⟩

theorem idvd_neg {d x : Int} (hx : IntDvd d x) : IntDvd d (-x) :=
  match hx with
  | ⟨k, hk⟩ => ⟨-k, by rw [hk, imul_neg]⟩

theorem idvd_sub {d x y : Int} (hx : IntDvd d x) (hy : IntDvd d y) : IntDvd d (x - y) :=
  idvd_add hx (idvd_neg hy)

theorem idvd_mul_right {d x : Int} (hx : IntDvd d x) (c : Int) : IntDvd d (x * c) :=
  match hx with
  | ⟨k, hk⟩ => ⟨k * c, by rw [hk, imul_assoc]⟩

theorem idvd_mul_left {d x : Int} (c : Int) (hx : IntDvd d x) : IntDvd d (c * x) := by
  rw [imul_comm]
  exact idvd_mul_right hx c

theorem idvd_of_nat_dvd {p n : Nat} (h : p ∣ n) : IntDvd (Int.ofNat p) (Int.ofNat n) :=
  match h with
  | ⟨k, hk⟩ => ⟨Int.ofNat k, by rw [hk, iofNat_mul]⟩

/-! ## Part 3: Zero-Axiom Reflective Commutative-Ring Normalizer over `Int` -/

abbrev Mono := List Nat
abbrev Poly := List (Mono × Int)

def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

def natBlt (a b : Nat) : Bool := natBle (a + 1) b

def intIsZero : Int → Bool
  | Int.ofNat Nat.zero => true
  | Int.ofNat (Nat.succ _) => false
  | Int.negSucc _ => false

theorem int_eq_zero_of_isZero : ∀ c : Int, intIsZero c = true → c = 0
  | Int.ofNat Nat.zero, _ => rfl
  | Int.ofNat (Nat.succ _), h => by cases h
  | Int.negSucc _, h => by cases h

private theorem nat_eq_of_blt_false : ∀ a b : Nat, natBlt a b = false → natBlt b a = false → a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, h, _ => by cases h
  | _ + 1, 0, _, h => by cases h
  | a + 1, b + 1, h1, h2 => congrArg Nat.succ (nat_eq_of_blt_false a b h1 h2)

def monoInsert (x : Nat) : Mono → Mono
  | [] => [x]
  | y :: ys =>
    match natBle x y with
    | true => x :: y :: ys
    | false => y :: monoInsert x ys

def monoMerge : Mono → Mono → Mono
  | [], ys => ys
  | x :: xs, ys => monoInsert x (monoMerge xs ys)

def monoCmp : Mono → Mono → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys =>
    match natBlt x y with
    | true => Ordering.lt
    | false =>
      match natBlt y x with
      | true => Ordering.gt
      | false => monoCmp xs ys

def evalMono (env : Nat → Int) : Mono → Int
  | [] => 1
  | v :: vs => env v * evalMono env vs

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (m, c) :: rest => c * evalMono env m + evalPoly env rest

def polyNeg : Poly → Poly
  | [] => []
  | (m, c) :: rest => (m, -c) :: polyNeg rest

def polyInsert (m : Mono) (c : Int) : Poly → Poly
  | [] =>
    match intIsZero c with
    | true => []
    | false => [(m, c)]
  | (m', c') :: rest =>
    match monoCmp m m' with
    | Ordering.lt =>
      match intIsZero c with
      | true => (m', c') :: rest
      | false => (m, c) :: (m', c') :: rest
    | Ordering.eq =>
      let s := c + c'
      match intIsZero s with
      | true => rest
      | false => (m', s) :: rest
    | Ordering.gt => (m', c') :: polyInsert m c rest

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: rest, q => polyInsert m c (polyAdd rest q)

def polyScaleTerm (m : Mono) (c : Int) : Poly → Poly
  | [] => []
  | (m', c') :: rest => polyInsert (monoMerge m m') (c * c') (polyScaleTerm m c rest)

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: rest, q => polyAdd (polyScaleTerm m c q) (polyMul rest q)

inductive RingExpr where
  | const : Int → RingExpr
  | var : Nat → RingExpr
  | add : RingExpr → RingExpr → RingExpr
  | sub : RingExpr → RingExpr → RingExpr
  | neg : RingExpr → RingExpr
  | mul : RingExpr → RingExpr → RingExpr

def evalExpr (env : Nat → Int) : RingExpr → Int
  | RingExpr.const c => c
  | RingExpr.var i => env i
  | RingExpr.add a b => evalExpr env a + evalExpr env b
  | RingExpr.sub a b => evalExpr env a - evalExpr env b
  | RingExpr.neg a => -(evalExpr env a)
  | RingExpr.mul a b => evalExpr env a * evalExpr env b

def normExpr : RingExpr → Poly
  | RingExpr.const c =>
    match intIsZero c with
    | true => []
    | false => [([], c)]
  | RingExpr.var i => [([i], 1)]
  | RingExpr.add a b => polyAdd (normExpr a) (normExpr b)
  | RingExpr.sub a b => polyAdd (normExpr a) (polyNeg (normExpr b))
  | RingExpr.neg a => polyNeg (normExpr a)
  | RingExpr.mul a b => polyMul (normExpr a) (normExpr b)

private theorem evalMono_insert (env : Nat → Int) (x : Nat) :
    ∀ ys : Mono, evalMono env (monoInsert x ys) = env x * evalMono env ys
  | [] => rfl
  | y :: ys => by
    unfold monoInsert
    cases natBle x y with
    | true => rfl
    | false =>
      change env y * evalMono env (monoInsert x ys) = env x * (env y * evalMono env ys)
      rw [evalMono_insert env x ys, ← imul_assoc (env y) (env x), imul_comm (env y) (env x),
          imul_assoc]

private theorem evalMono_merge (env : Nat → Int) :
    ∀ m1 m2 : Mono, evalMono env (monoMerge m1 m2) = evalMono env m1 * evalMono env m2
  | [], m2 => (ione_mul (evalMono env m2)).symm
  | x :: xs, m2 => by
    change evalMono env (monoInsert x (monoMerge xs m2)) =
      (env x * evalMono env xs) * evalMono env m2
    rw [evalMono_insert, evalMono_merge env xs m2, imul_assoc]

private theorem mono_eq_of_cmp_eq : ∀ m1 m2 : Mono, monoCmp m1 m2 = Ordering.eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h
    cases h1 : natBlt x y with
    | true =>
      rw [h1] at h
      cases h
    | false =>
      rw [h1] at h
      cases h2 : natBlt y x with
      | true =>
        rw [h2] at h
        cases h
      | false =>
        rw [h2] at h
        rw [nat_eq_of_blt_false x y h1 h2, mono_eq_of_cmp_eq xs ys h]

private theorem evalPoly_neg (env : Nat → Int) :
    ∀ p : Poly, evalPoly env (polyNeg p) = -(evalPoly env p)
  | [] => rfl
  | (m, c) :: rest => by
    change (-c) * evalMono env m + evalPoly env (polyNeg rest) =
      -(c * evalMono env m + evalPoly env rest)
    rw [evalPoly_neg env rest, ineg_mul, ineg_add]

private theorem evalPoly_insert (env : Nat → Int) (m : Mono) (c : Int) :
    ∀ p : Poly, evalPoly env (polyInsert m c p) = c * evalMono env m + evalPoly env p
  | [] => by
    unfold polyInsert
    cases h0 : intIsZero c with
    | true =>
      have hc : c = 0 := int_eq_zero_of_isZero c h0
      rw [hc, izero_mul, izero_add]
    | false => rfl
  | (m', c') :: rest => by
    unfold polyInsert
    cases hcmp : monoCmp m m' with
    | lt =>
      dsimp only
      cases h0 : intIsZero c with
      | true =>
        have hc : c = 0 := int_eq_zero_of_isZero c h0
        rw [hc, izero_mul, izero_add]
      | false => rfl
    | eq =>
      dsimp only
      have hmm : m = m' := mono_eq_of_cmp_eq m m' hcmp
      cases h0 : intIsZero (c + c') with
      | true =>
        have hsum : c + c' = 0 := int_eq_zero_of_isZero (c + c') h0
        change evalPoly env rest = c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
        rw [hmm, ← iadd_assoc, ← iadd_mul, hsum, izero_mul, izero_add]
      | false =>
        change (c + c') * evalMono env m' + evalPoly env rest =
          c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
        rw [hmm, iadd_mul, iadd_assoc]
    | gt =>
      dsimp only
      change c' * evalMono env m' + evalPoly env (polyInsert m c rest) =
        c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
      rw [evalPoly_insert env m c rest, ← iadd_assoc, iadd_comm (c' * evalMono env m'),
          iadd_assoc]

private theorem evalPoly_add (env : Nat → Int) :
    ∀ p q : Poly, evalPoly env (polyAdd p q) = evalPoly env p + evalPoly env q
  | [], q => (izero_add _).symm
  | (m, c) :: rest, q => by
    change evalPoly env (polyInsert m c (polyAdd rest q)) =
      (c * evalMono env m + evalPoly env rest) + evalPoly env q
    rw [evalPoly_insert, evalPoly_add env rest q, iadd_assoc]

private theorem evalPoly_scaleTerm (env : Nat → Int) (m : Mono) (c : Int) :
    ∀ q : Poly, evalPoly env (polyScaleTerm m c q) = (c * evalMono env m) * evalPoly env q
  | [] => (imul_zero _).symm
  | (m', c') :: rest => by
    change evalPoly env (polyInsert (monoMerge m m') (c * c') (polyScaleTerm m c rest)) =
      (c * evalMono env m) * (c' * evalMono env m' + evalPoly env rest)
    rw [evalPoly_insert, evalPoly_scaleTerm env m c rest, evalMono_merge, imul_add]
    have hterm : (c * c') * (evalMono env m * evalMono env m') =
        (c * evalMono env m) * (c' * evalMono env m') := by
      rw [imul_assoc c c', ← imul_assoc c' (evalMono env m) (evalMono env m'),
          imul_comm c' (evalMono env m), imul_assoc (evalMono env m) c',
          ← imul_assoc c (evalMono env m)]
    rw [hterm]

private theorem evalPoly_mul (env : Nat → Int) :
    ∀ p q : Poly, evalPoly env (polyMul p q) = evalPoly env p * evalPoly env q
  | [], q => (izero_mul _).symm
  | (m, c) :: rest, q => by
    change evalPoly env (polyAdd (polyScaleTerm m c q) (polyMul rest q)) =
      (c * evalMono env m + evalPoly env rest) * evalPoly env q
    rw [evalPoly_add, evalPoly_scaleTerm, evalPoly_mul env rest q, iadd_mul]

theorem evalPoly_normExpr (env : Nat → Int) :
    ∀ e : RingExpr, evalPoly env (normExpr e) = evalExpr env e
  | RingExpr.const c => by
    unfold normExpr
    cases h0 : intIsZero c with
    | true => exact (int_eq_zero_of_isZero c h0).symm
    | false =>
      change c * 1 + 0 = c
      rw [imul_one, iadd_zero]
  | RingExpr.var i => by
    change 1 * (env i * 1) + 0 = env i
    rw [imul_one, ione_mul, iadd_zero]
  | RingExpr.add a b => by
    change evalPoly env (polyAdd (normExpr a) (normExpr b)) = evalExpr env a + evalExpr env b
    rw [evalPoly_add, evalPoly_normExpr env a, evalPoly_normExpr env b]
  | RingExpr.sub a b => by
    change evalPoly env (polyAdd (normExpr a) (polyNeg (normExpr b))) =
      evalExpr env a - evalExpr env b
    rw [evalPoly_add, evalPoly_neg, evalPoly_normExpr env a, evalPoly_normExpr env b]
    rfl
  | RingExpr.neg a => by
    change evalPoly env (polyNeg (normExpr a)) = -(evalExpr env a)
    rw [evalPoly_neg, evalPoly_normExpr env a]
  | RingExpr.mul a b => by
    change evalPoly env (polyMul (normExpr a) (normExpr b)) = evalExpr env a * evalExpr env b
    rw [evalPoly_mul, evalPoly_normExpr env a, evalPoly_normExpr env b]

theorem ring_eq (env : Nat → Int) (e1 e2 : RingExpr) (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_normExpr env e1, ← evalPoly_normExpr env e2, h]

/-! ## Part 4: Exact Unquotiented Rationals `RatZ` (Zero `Quot.sound`) -/

structure RatZ where
  num : Int
  den : Int
  den_pos : (0 : Int) < den

namespace RatZ

def ofInt (n : Int) : RatZ := ⟨n, 1, by decide⟩

def zero : RatZ := ofInt 0

def one : RatZ := ofInt 1

def eqv (a b : RatZ) : Prop := a.num * b.den = b.num * a.den

def le (a b : RatZ) : Prop := a.num * b.den ≤ b.num * a.den

def lt (a b : RatZ) : Prop := a.num * b.den < b.num * a.den

instance instDecidableEqv (a b : RatZ) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

instance instDecidableLe (a b : RatZ) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance instDecidableLt (a b : RatZ) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def neg (a : RatZ) : RatZ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatZ) : RatZ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, imul_pos a.den_pos b.den_pos⟩

def sub (a b : RatZ) : RatZ :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, imul_pos a.den_pos b.den_pos⟩

def mul (a b : RatZ) : RatZ :=
  ⟨a.num * b.num, a.den * b.den, imul_pos a.den_pos b.den_pos⟩

def divPos (a b : RatZ) (hb : (0 : Int) < b.num) : RatZ :=
  ⟨a.num * b.den, a.den * b.num, imul_pos a.den_pos hb⟩

def minQ (a b : RatZ) : RatZ :=
  if a.num * b.den ≤ b.num * a.den then a else b

theorem eqv_refl (a : RatZ) : eqv a a := rfl

theorem eqv_symm {a b : RatZ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatZ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
        rw [imul_assoc, imul_comm c.den b.den, ← imul_assoc]
      _ = (b.num * a.den) * c.den := congrArg (· * c.den) hab
      _ = (b.num * c.den) * a.den := by
        rw [imul_assoc, imul_comm a.den c.den, ← imul_assoc]
      _ = (c.num * b.den) * a.den := congrArg (· * a.den) hbc
      _ = (c.num * a.den) * b.den := by
        rw [imul_assoc, imul_comm b.den a.den, ← imul_assoc]
  exact imul_right_cancel_of_ne_zero (ine_of_gt b.den_pos) h1

theorem le_refl (a : RatZ) : le a a := ile_refl _

theorem le_trans {a b c : RatZ} (hab : le a b) (hbc : le b c) : le a c := by
  apply ile_of_mul_le_mul_right b.den_pos
  have h1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [imul_assoc, imul_comm c.den b.den, ← imul_assoc]
  have h2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [imul_assoc, imul_comm a.den c.den, ← imul_assoc]
  have h3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [imul_assoc, imul_comm b.den a.den, ← imul_assoc]
  rw [h1]
  have step1 := imul_le_mul_of_nonneg_right (ile_of_lt c.den_pos) hab
  have step2 := imul_le_mul_of_nonneg_right (ile_of_lt a.den_pos) hbc
  rw [h2] at step1
  rw [h3] at step2
  exact ile_trans step1 step2

theorem le_of_lt {a b : RatZ} (h : lt a b) : le a b := ile_of_lt h

theorem lt_of_num_pos {a : RatZ} (h : (0 : Int) < a.num) : lt zero a := by
  change (0 : Int) * a.den < a.num * 1
  rw [izero_mul, imul_one]
  exact h

theorem num_pos_of_lt_zero {a : RatZ} (h : lt zero a) : (0 : Int) < a.num := by
  change (0 : Int) * a.den < a.num * 1 at h
  rw [izero_mul, imul_one] at h
  exact h

theorem le_zero_of_num_nonpos {a : RatZ} (h : a.num ≤ 0) : le a zero := by
  change a.num * 1 ≤ 0 * a.den
  rw [imul_one, izero_mul]
  exact h

theorem num_nonpos_of_le_zero {a : RatZ} (h : le a zero) : a.num ≤ 0 := by
  change a.num * 1 ≤ 0 * a.den at h
  rw [imul_one, izero_mul] at h
  exact h

theorem minQ_le_left (a b : RatZ) : le (minQ a b) a := by
  unfold minQ
  split
  · exact le_refl a
  · rename_i hnot
    match ilt_or_ge (b.num * a.den) (a.num * b.den) with
    | Or.inl hlt => exact ile_of_lt hlt
    | Or.inr hle => exact False.elim (hnot hle)

theorem minQ_le_right (a b : RatZ) : le (minQ a b) b := by
  unfold minQ
  split
  · rename_i hle
    exact hle
  · exact le_refl b

theorem lt_irrefl (a : RatZ) : ¬ lt a a := ilt_irrefl _

theorem not_eqv_of_lt {a b : RatZ} (h : lt a b) : ¬ eqv a b := ine_of_lt h

theorem lt_trans {a b c : RatZ} (hab : lt a b) (hbc : lt b c) : lt a c := by
  apply ilt_of_mul_lt_mul_right b.den_pos
  have h1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [imul_assoc, imul_comm c.den b.den, ← imul_assoc]
  have h2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [imul_assoc, imul_comm a.den c.den, ← imul_assoc]
  have h3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [imul_assoc, imul_comm b.den a.den, ← imul_assoc]
  rw [h1]
  have step1 := imul_lt_mul_of_pos_right c.den_pos hab
  have step2 := imul_lt_mul_of_pos_right a.den_pos hbc
  rw [h2] at step1
  rw [h3] at step2
  exact ilt_trans step1 step2

theorem lt_of_eqv_left {a a' b : RatZ} (heq : eqv a a') (hlt : lt a b) : lt a' b := by
  apply ilt_of_mul_lt_mul_right a.den_pos
  have h1 : (a'.num * b.den) * a.den = (a'.num * a.den) * b.den := by
    rw [imul_assoc, imul_comm b.den a.den, ← imul_assoc]
  have h2 : (a.num * a'.den) * b.den = (a.num * b.den) * a'.den := by
    rw [imul_assoc, imul_comm a'.den b.den, ← imul_assoc]
  have h3 : (b.num * a.den) * a'.den = (b.num * a'.den) * a.den := by
    rw [imul_assoc, imul_comm a.den a'.den, ← imul_assoc]
  rw [h1, ← heq, h2, ← h3]
  exact imul_lt_mul_of_pos_right a'.den_pos hlt

theorem lt_of_eqv_right {a b b' : RatZ} (heq : eqv b b') (hlt : lt a b) : lt a b' := by
  apply ilt_of_mul_lt_mul_right b.den_pos
  have h1 : (a.num * b'.den) * b.den = (a.num * b.den) * b'.den := by
    rw [imul_assoc, imul_comm b'.den b.den, ← imul_assoc]
  have h2 : (b.num * a.den) * b'.den = (b.num * b'.den) * a.den := by
    rw [imul_assoc, imul_comm a.den b'.den, ← imul_assoc]
  have h3 : (b'.num * b.den) * a.den = (b'.num * a.den) * b.den := by
    rw [imul_assoc, imul_comm b.den a.den, ← imul_assoc]
  rw [h1]
  have step := imul_lt_mul_of_pos_right b'.den_pos hlt
  rw [h2, heq, h3] at step
  exact step

def pow (a : RatZ) : Nat → RatZ
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem pow_pos {a : RatZ} (ha : (0 : Int) < a.num) : ∀ n : Nat, (0 : Int) < (pow a n).num
  | 0 => by change (0 : Int) < 1; decide
  | n + 1 => imul_pos (pow_pos ha n) ha

theorem eqv_add {a a' b b' : RatZ} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  change (a.num * b.den + b.num * a.den) * (a'.den * b'.den) =
    (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den)
  have h1 : (a.num * b.den) * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by
    rw [imul_assoc, ← imul_assoc b.den a'.den b'.den, imul_comm b.den a'.den,
        imul_assoc a'.den b.den b'.den, ← imul_assoc]
  have h2 : (a'.num * b'.den) * (a.den * b.den) = (a'.num * a.den) * (b.den * b'.den) := by
    rw [imul_assoc, ← imul_assoc b'.den a.den b.den, imul_comm b'.den a.den,
        imul_assoc a.den b'.den b.den, imul_comm b'.den b.den, ← imul_assoc]
  have h3 : (b.num * a.den) * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by
    rw [imul_assoc, imul_comm a'.den b'.den, ← imul_assoc a.den b'.den a'.den,
        imul_comm a.den b'.den, imul_assoc b'.den a.den a'.den, ← imul_assoc]
  have h4 : (b'.num * a'.den) * (a.den * b.den) = (b'.num * b.den) * (a.den * a'.den) := by
    rw [imul_assoc, imul_comm a.den b.den, ← imul_assoc a'.den b.den a.den,
        imul_comm a'.den b.den, imul_assoc b.den a'.den a.den, imul_comm a'.den a.den,
        ← imul_assoc]
  rw [iadd_mul, iadd_mul, h1, h2, h3, h4, ha, hb]

theorem eqv_mul {a a' b b' : RatZ} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  change (a.num * b.num) * (a'.den * b'.den) = (a'.num * b'.num) * (a.den * b.den)
  have h1 : (a.num * b.num) * (a'.den * b'.den) = (a.num * a'.den) * (b.num * b'.den) := by
    rw [imul_assoc, ← imul_assoc b.num a'.den b'.den, imul_comm b.num a'.den,
        imul_assoc a'.den b.num b'.den, ← imul_assoc]
  have h2 : (a'.num * b'.num) * (a.den * b.den) = (a'.num * a.den) * (b'.num * b.den) := by
    rw [imul_assoc, ← imul_assoc b'.num a.den b.den, imul_comm b'.num a.den,
        imul_assoc a.den b'.num b.den, ← imul_assoc]
  rw [h1, h2, ha, hb]

theorem eqv_divPos {a a' b b' : RatZ} (hbpos : (0 : Int) < b.num) (hb'pos : (0 : Int) < b'.num)
    (ha : eqv a a') (hb : eqv b b') :
    eqv (divPos a b hbpos) (divPos a' b' hb'pos) := by
  change (a.num * b.den) * (a'.den * b'.num) = (a'.num * b'.den) * (a.den * b.num)
  have h1 : (a.num * b.den) * (a'.den * b'.num) = (a.num * a'.den) * (b'.num * b.den) := by
    rw [imul_assoc, ← imul_assoc b.den a'.den b'.num, imul_comm b.den a'.den,
        imul_assoc a'.den b.den b'.num, imul_comm b.den b'.num, ← imul_assoc]
  have h2 : (a'.num * b'.den) * (a.den * b.num) = (a'.num * a.den) * (b.num * b'.den) := by
    rw [imul_assoc, ← imul_assoc b'.den a.den b.num, imul_comm b'.den a.den,
        imul_assoc a.den b'.den b.num, imul_comm b'.den b.num, ← imul_assoc]
  rw [h1, h2, ha, hb]

end RatZ

theorem iadd_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) : (0 : Int) < a + b := by
  have h := iadd_lt_add_of_lt_of_le ha (ile_of_lt hb)
  rw [iadd_zero] at h
  exact h

end ContinuumWaveAlgebra
