/-
  HammingH34Equitable.lean
  Pure-Init Lean 4.36.0 formalization (zero Mathlib, zero axioms, purely kernel-verified).

  Main results on the 64-vertex Hamming graph H(3,4) = K_4 □ K_4 □ K_4:
  1. Universal Two-Singleton 3-Divisibility Obstruction:
     Every equitable partition of H(3,4) with exactly two singleton blocks {u}, {v}
     places at least 48 vertices into blocks whose sizes are divisible by 3,
     with exact distance-stratified sharp lower bounds:
       - d_H(u,v) = 1: exactly 60 vertices in 3-divisible blocks
       - d_H(u,v) = 2: at least 48 vertices in 3-divisible blocks
       - d_H(u,v) = 3: at least 54 vertices in 3-divisible blocks
  2. Impossibility for the Genetic-Code Multiset (6^3, 4^5, 3^2, 2^9, 1^2):
     Since this multiset has exactly 2 singletons and only 3*6 + 2*3 = 24 < 48
     vertices in 3-divisible blocks, H(3,4) admits NO equitable 21-block partition
     with block-size multiset (6^3, 4^5, 3^2, 2^9, 1^2).
  3. Exact Sharpness Witnesses:
     Explicit equitable partitions attaining 60 (d=1), 48 (d=2), and 54 (d=3).
  4. Singleton Phase-Diagram Boundaries:
     - 1 singleton forces at least 36 vertices in 3-divisible blocks.
     - Exactly 3 singletons is impossible in any equitable partition of H(3,4).
     - 4 singletons admits an explicit 21-block equitable partition (8^2, 4^7, 2^8, 1^4)
       with 0 vertices in 3-divisible blocks.
  5. Explicit Standard Genetic Code Witness:
     Exact 64-codon table, multiset (6^3, 4^5, 3^2, 2^9, 1^2), d_H(AUG, UGG) = 2,
     non-equitability, and exact defect counts (11/21 blocks, 77/441 pairs, L^1 spread 89).
-/

namespace HammingH34Equitable

/-! ## Section 1: Pure-Init List & Arithmetic Helpers (Zero Axioms) -/

def countList {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (match p x with | true => 1 | false => 0) + countList p xs

def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

inductive NodupList {α : Type} : List α → Prop where
  | nil : NodupList []
  | cons {a : α} {as : List α} : (a ∉ as) → NodupList as → NodupList (a :: as)

def memNat (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (k == x) || memNat k xs

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    match memNat x rest with
    | true => rest
    | false => x :: rest

theorem bool_eq_of_beq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem bool_of_imp {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  rw [ha] at h; exact h

theorem ite_pos {p : Prop} [h : Decidable p] {α : Type} {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact absurd hp hn

theorem ite_neg {p : Prop} [h : Decidable p] {α : Type} {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by
  cases h with
  | isTrue ht => exact absurd ht hp
  | isFalse _ => rfl

theorem nat_add_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

theorem forall_of_list_all {α : Type} {p : α → Bool} :
    ∀ (xs : List α), xs.all p = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, h => nomatch h
  | a :: as, hall, x, hmem =>
    match hpa : p a, hrec : as.all p with
    | true, true =>
      match hmem with
      | .head _ => hpa
      | .tail _ htl => forall_of_list_all as hrec x htl
    | false, _ => by
      have h1 : (a :: as).all p = false := by
        change (p a && as.all p) = false
        rw [hpa]; rfl
      rw [h1] at hall
      exact Bool.noConfusion hall
    | true, false => by
      have h1 : (a :: as).all p = false := by
        change (p a && as.all p) = false
        rw [hpa, hrec]; rfl
      rw [h1] at hall
      exact Bool.noConfusion hall

theorem countList_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ x, x ∈ xs → p x = true → q x = true) →
      countList p xs ≤ countList q xs
  | [], _ => Nat.le_refl 0
  | x :: xs, himp => by
    unfold countList
    have ih := countList_le_of_imp xs (fun y hy hp => himp y (.tail _ hy) hp)
    cases hpx : p x
    · exact Nat.le_trans (Nat.zero_add _ ▸ ih) (Nat.le_add_left _ _)
    · have hqx : q x = true := himp x (.head _) hpx
      rw [hqx]
      exact Nat.add_le_add_left ih 1

theorem countList_congr {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ x, x ∈ xs → p x = q x) → countList p xs = countList q xs
  | [], _ => rfl
  | x :: xs, heq => by
    unfold countList
    rw [heq x (.head _), countList_congr xs (fun y hy => heq y (.tail _ hy))]

theorem sumList_congr {α : Type} {f g : α → Nat} :
    ∀ (xs : List α), (∀ x, x ∈ xs → f x = g x) → sumList f xs = sumList g xs
  | [], _ => rfl
  | x :: xs, heq => by
    unfold sumList
    rw [heq x (.head _), sumList_congr xs (fun y hy => heq y (.tail _ hy))]

theorem sumList_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), sumList (fun x => f x + g x) xs = sumList f xs + sumList g xs
  | [] => rfl
  | x :: xs => by
    unfold sumList
    rw [sumList_add f g xs]
    exact nat_add_four_swap (f x) (g x) (sumList f xs) (sumList g xs)

theorem sumList_zero {α : Type} :
    ∀ (xs : List α), sumList (fun _ => 0) xs = 0
  | [] => rfl
  | _ :: xs => by
    unfold sumList
    rw [Nat.zero_add]
    exact sumList_zero xs

theorem sumList_swap {α β : Type} (f : α → β → Nat) :
    ∀ (xs : List α) (ys : List β),
      sumList (fun x => sumList (fun y => f x y) ys) xs =
      sumList (fun y => sumList (fun x => f x y) xs) ys
  | [], ys => by
    change 0 = sumList (fun y => 0) ys
    exact (sumList_zero ys).symm
  | x :: xs, ys => by
    change sumList (fun y => f x y) ys + sumList (fun a => sumList (fun y => f a y) ys) xs =
      sumList (fun y => f x y + sumList (fun a => f a y) xs) ys
    rw [sumList_swap f xs ys]
    exact (sumList_add (fun y => f x y) (fun y => sumList (fun a => f a y) xs) ys).symm

theorem nat_add_left_cancel : ∀ {n m k : Nat}, n + m = n + k → m = k
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, m, k, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_add_left_cancel (Nat.succ.inj h)

theorem nat_le_of_add_le_add_left : ∀ {n m k : Nat}, n + m ≤ n + k → m ≤ k
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, m, k, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_le_of_add_le_add_left (Nat.le_of_succ_le_succ h)

theorem nat_add_mul : ∀ (a b c : Nat), (a + b) * c = a * c + b * c
  | 0, b, c => by rw [Nat.zero_add, Nat.zero_mul, Nat.zero_add]
  | a + 1, b, c => by
    rw [Nat.succ_add, Nat.succ_mul, Nat.succ_mul, nat_add_mul a b c,
        Nat.add_assoc, Nat.add_comm (b * c) c, ← Nat.add_assoc]

theorem nat_mul_assoc : ∀ (a b c : Nat), (a * b) * c = a * (b * c)
  | 0, b, c => by rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | a + 1, b, c => by
    rw [Nat.succ_mul, Nat.succ_mul, nat_add_mul, nat_mul_assoc a b c]

theorem nat_beq_refl : ∀ (n : Nat), (n == n) = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

theorem nat_dvd_add {d a b : Nat} : d ∣ a → d ∣ b → d ∣ a + b
  | ⟨x, hx⟩, ⟨y, hy⟩ =>
    ⟨x + y, by rw [hx, hy, Nat.mul_comm d x, Nat.mul_comm d y, ← nat_add_mul, Nat.mul_comm]⟩

theorem countList_le_length {α : Type} (p : α → Bool) :
    ∀ (xs : List α), countList p xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold countList List.length
    have ih := countList_le_length p xs
    cases p x
    · dsimp only; rw [Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_right _ 1)
    · dsimp only; rw [Nat.add_comm 1]
      exact Nat.add_le_add_right ih 1

theorem mod_three_eq_zero_of_dvd_le_64 {n : Nat} (hle : n ≤ 64) : 3 ∣ n → n % 3 = 0
  | ⟨q, hq⟩ => by
    rw [hq] at hle ⊢
    match q with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
    | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
    | k + 22 =>
      have h66 : 66 ≤ 3 * (k + 22) := by
        rw [Nat.mul_comm 3, nat_add_mul k 22 3]
        exact Nat.le_add_left 66 (k * 3)
      exact absurd (Nat.le_trans h66 hle) (by decide)

def memDec {α : Type} [DecidableEq α] (k : α) : List α → Bool
  | [] => false
  | x :: xs => decide (k = x) || memDec k xs

theorem memDec_iff {α : Type} [DecidableEq α] (k : α) :
    ∀ (xs : List α), memDec k xs = true ↔ k ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | x :: xs => by
    unfold memDec
    constructor
    · intro h
      cases hkx : decide (k = x)
      · rw [hkx] at h
        exact .tail _ ((memDec_iff k xs).mp h)
      · rw [of_decide_eq_true hkx]; exact .head _
    · intro h
      cases h with
      | head => rw [decide_eq_true rfl]; rfl
      | tail _ htl =>
        rw [(memDec_iff k xs).mpr htl]
        cases decide (k = x) <;> rfl

def nodupDecBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !memDec x xs && nodupDecBool xs

theorem nodup_of_nodupDecBool {α : Type} [DecidableEq α] :
    ∀ (xs : List α), nodupDecBool xs = true → NodupList xs
  | [], _ => .nil
  | x :: xs, h => by
    unfold nodupDecBool at h
    cases hm : memDec x xs
    · rw [hm] at h
      exact .cons (fun hmem => Bool.noConfusion (hm.symm.trans ((memDec_iff x xs).mpr hmem)))
        (nodup_of_nodupDecBool xs h)
    · rw [hm] at h; exact Bool.noConfusion h

theorem sumList_const_on_pred {α : Type} (p : α → Bool) (f : α → Nat) (k : Nat) :
    ∀ (xs : List α), (∀ x, x ∈ xs → p x = true → f x = k) →
      sumList (fun x => match p x with | true => f x | false => 0) xs = countList p xs * k
  | [], _ => (Nat.zero_mul k).symm
  | x :: xs, hconst => by
    unfold sumList countList
    have ih := sumList_const_on_pred p f k xs (fun y hy hp => hconst y (.tail _ hy) hp)
    cases hpx : p x
    · rw [ih, Nat.zero_add, Nat.zero_add]
    · rw [hconst x (.head _) hpx, ih, nat_add_mul, Nat.one_mul]

theorem countList_eq_sumList {α : Type} (p : α → Bool) :
    ∀ (xs : List α), countList p xs = sumList (fun x => match p x with | true => 1 | false => 0) xs
  | [] => rfl
  | x :: xs => by
    unfold countList sumList
    rw [countList_eq_sumList p xs]

theorem countList_pos_of_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), x ∈ xs → p x = true → 0 < countList p xs
  | [], _, h, _ => nomatch h
  | a :: as, x, hmem, hp => by
    unfold countList
    cases hmem with
    | head =>
      rw [hp]; dsimp only; rw [Nat.add_comm 1]
      exact Nat.succ_pos _
    | tail _ htl =>
      have ih := countList_pos_of_mem p as x htl hp
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_left _ _)

theorem countList_eq_zero_of_all_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x, x ∈ xs → p x = false) → countList p xs = 0
  | [], _ => rfl
  | a :: as, hall => by
    unfold countList
    rw [hall a (.head _), Nat.zero_add]
    exact countList_eq_zero_of_all_false p as (fun y hy => hall y (.tail _ hy))

theorem countList_mem_false_of_zero {α : Type} (p : α → Bool) :
    ∀ (xs : List α), countList p xs = 0 → ∀ x, x ∈ xs → p x = false
  | [], _, _, h => nomatch h
  | a :: as, hzero, x, hmem => by
    unfold countList at hzero
    cases hpa : p a
    · rw [hpa, Nat.zero_add] at hzero
      cases hmem with
      | head => exact hpa
      | tail _ htl => exact countList_mem_false_of_zero p as hzero x htl
    · rw [hpa] at hzero
      have h1 : 1 + countList p as = Nat.succ (countList p as) := Nat.add_comm 1 _
      rw [h1] at hzero
      exact Nat.noConfusion hzero

theorem countList_eq_one_unique {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NodupList xs → countList p xs = 1 →
      ∀ {x y : α}, x ∈ xs → p x = true → y ∈ xs → p y = true → x = y
  | [], _, _, _, _, hx, _, _, _ => nomatch hx
  | a :: as, .cons _ hnd, h1, x, y, hx, hpx, hy, hpy => by
    unfold countList at h1
    cases hpa : p a
    · rw [hpa, Nat.zero_add] at h1
      cases hx with
      | head => rw [hpa] at hpx; exact Bool.noConfusion hpx
      | tail _ hx' =>
        cases hy with
        | head => rw [hpa] at hpy; exact Bool.noConfusion hpy
        | tail _ hy' => exact countList_eq_one_unique p hnd h1 hx' hpx hy' hpy
    · rw [hpa] at h1; dsimp only at h1
      have hrest : countList p as = 0 :=
        Nat.succ.inj ((Nat.add_comm (countList p as) 1).trans h1)
      cases hx with
      | head =>
        cases hy with
        | head => rfl
        | tail _ hy' =>
          have hf := countList_mem_false_of_zero p as hrest y hy'
          rw [hf] at hpy; exact Bool.noConfusion hpy
      | tail _ hx' =>
        have hf := countList_mem_false_of_zero p as hrest x hx'
        rw [hf] at hpx; exact Bool.noConfusion hpx

theorem countList_eq_one_of_unique {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NodupList xs → ∀ (x : α), x ∈ xs → p x = true →
      (∀ y, y ∈ xs → p y = true → y = x) → countList p xs = 1
  | [], _, _, hx, _, _ => nomatch hx
  | a :: as, .cons hna hnd, x, hx, hpx, huniq => by
    unfold countList
    cases hx with
    | head =>
      rw [hpx]
      have hrest : countList p as = 0 :=
        countList_eq_zero_of_all_false p as (fun y hy =>
          match hpy : p y with
          | false => rfl
          | true =>
            let heq : y = a := huniq y (.tail _ hy) hpy
            False.elim (hna (heq ▸ hy)))
      rw [hrest]
    | tail _ hx' =>
      have hpa : p a = false :=
        match h : p a with
        | false => rfl
        | true =>
          let heq : a = x := huniq a (.head _) h
          False.elim (hna (heq ▸ hx'))
      rw [hpa, Nat.zero_add]
      exact countList_eq_one_of_unique p hnd x hx' hpx
        (fun y hy hpy => huniq y (.tail _ hy) hpy)

theorem countList_ge_two_of_ne {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NodupList xs → ∀ {x y : α},
      x ∈ xs → y ∈ xs → x ≠ y → p x = true → p y = true → 2 ≤ countList p xs
  | [], _, _, _, hx, _, _, _, _ => nomatch hx
  | a :: as, .cons _ hnd, x, y, hx, hy, hne, hpx, hpy => by
    unfold countList
    cases hx with
    | head =>
      cases hy with
      | head => exact False.elim (hne rfl)
      | tail _ hy' =>
        rw [hpx]
        have hpos := countList_pos_of_mem p as y hy' hpy
        exact Nat.add_le_add_left hpos 1
    | tail _ hx' =>
      cases hy with
      | head =>
        rw [hpy]
        have hpos := countList_pos_of_mem p as x hx' hpx
        exact Nat.add_le_add_left hpos 1
      | tail _ hy' =>
        have ih := countList_ge_two_of_ne p hnd hx' hy' hne hpx hpy
        exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem countList_split {α : Type} (p q : α → Bool) :
    ∀ (xs : List α),
      countList p xs = countList (fun x => p x && q x) xs + countList (fun x => p x && !q x) xs
  | [] => rfl
  | x :: xs => by
    unfold countList
    rw [countList_split p q xs]
    cases p x <;> cases q x
    · change 0 + (countList _ xs + countList _ xs) = (0 + _) + (0 + _)
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
    · change 0 + (countList _ xs + countList _ xs) = (0 + _) + (0 + _)
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
    · change 1 + (countList _ xs + countList _ xs) = (0 + _) + (1 + _)
      rw [Nat.zero_add, ← Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc]
    · change 1 + (countList _ xs + countList _ xs) = (1 + _) + (0 + _)
      rw [Nat.zero_add, Nat.add_assoc]

theorem countList_ge_three_of_ne {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ {xs : List α}, NodupList xs → ∀ {x y z : α},
      x ∈ xs → y ∈ xs → z ∈ xs →
      x ≠ y → x ≠ z → y ≠ z →
      p x = true → p y = true → p z = true → 3 ≤ countList p xs := by
  intro xs hnd x y z hx hy hz hxy hxz hyz hpx hpy hpz
  have hsp := countList_split p (fun w => decide (w = x)) xs
  have h1 : countList (fun w => p w && decide (w = x)) xs = 1 :=
    countList_eq_one_of_unique _ hnd x hx
      (by rw [hpx, decide_eq_true rfl]; rfl)
      (fun w _ hw => by
        cases hwx : decide (w = x)
        · rw [hwx] at hw; cases hp : p w <;> (rw [hp] at hw; exact Bool.noConfusion hw)
        · exact of_decide_eq_true hwx)
  have h2 : 2 ≤ countList (fun w => p w && !decide (w = x)) xs :=
    countList_ge_two_of_ne _ hnd hy hz hyz
      (by rw [hpy, decide_eq_false (fun h => hxy h.symm)]; rfl)
      (by rw [hpz, decide_eq_false (fun h => hxz h.symm)]; rfl)
  rw [hsp, h1]
  exact Nat.add_le_add_left h2 1

theorem exists_mem_of_countList_pos {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, 0 < countList p xs → ∃ x, x ∈ xs ∧ p x = true
  | [], h => nomatch h
  | a :: as, h => by
    unfold countList at h
    cases hpa : p a
    · rw [hpa, Nat.zero_add] at h
      match exists_mem_of_countList_pos p h with
      | ⟨x, hx, hpx⟩ => exact ⟨x, .tail _ hx, hpx⟩
    · exact ⟨a, .head _, hpa⟩

theorem exists_two_of_countList_ge_two {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NodupList xs → 2 ≤ countList p xs →
      ∃ x y, x ∈ xs ∧ y ∈ xs ∧ x ≠ y ∧ p x = true ∧ p y = true
  | [], _, h => nomatch h
  | a :: as, .cons hna hnd, h => by
    unfold countList at h
    cases hpa : p a
    · rw [hpa, Nat.zero_add] at h
      match exists_two_of_countList_ge_two p hnd h with
      | ⟨x, y, hx, hy, hne, hpx, hpy⟩ =>
        exact ⟨x, y, .tail _ hx, .tail _ hy, hne, hpx, hpy⟩
    · rw [hpa] at h
      have hpos : 0 < countList p as := Nat.lt_of_succ_le (nat_le_of_add_le_add_left h)
      match exists_mem_of_countList_pos p hpos with
      | ⟨y, hy, hpy⟩ =>
        exact ⟨a, y, .head _, .tail _ hy, fun heq => hna (heq ▸ hy), hpa, hpy⟩

theorem exists_three_of_countList_ge_three {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ {xs : List α}, NodupList xs → 3 ≤ countList p xs →
      ∃ x y z, x ∈ xs ∧ y ∈ xs ∧ z ∈ xs ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        p x = true ∧ p y = true ∧ p z = true
  | [], _, h => nomatch h
  | a :: as, .cons hna hnd, h => by
    unfold countList at h
    cases hpa : p a
    · rw [hpa, Nat.zero_add] at h
      match exists_three_of_countList_ge_three p hnd h with
      | ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hpx, hpy, hpz⟩ =>
        exact ⟨x, y, z, .tail _ hx, .tail _ hy, .tail _ hz, hxy, hxz, hyz, hpx, hpy, hpz⟩
    · rw [hpa] at h
      have h2 : 2 ≤ countList p as := nat_le_of_add_le_add_left h
      match exists_two_of_countList_ge_two p hnd h2 with
      | ⟨y, z, hy, hz, hyz, hpy, hpz⟩ =>
        exact ⟨a, y, z, .head _, .tail _ hy, .tail _ hz,
          fun heq => hna (heq ▸ hy), fun heq => hna (heq ▸ hz), hyz, hpa, hpy, hpz⟩

theorem countList_disjoint_or {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x, x ∈ xs → !(p x && q x) = true) →
      countList (fun x => p x || q x) xs = countList p xs + countList q xs
  | [], _ => rfl
  | x :: xs, hdisj => by
    unfold countList
    have ih := countList_disjoint_or p q xs (fun y hy => hdisj y (.tail _ hy))
    have hx := hdisj x (.head _)
    cases hpx : p x <;> cases hqx : q x
    · change 0 + countList _ xs = (0 + _) + (0 + _)
      rw [ih, Nat.zero_add, Nat.zero_add, Nat.zero_add]
    · change 1 + countList _ xs = (0 + _) + (1 + _)
      rw [ih, Nat.zero_add, ← Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc]
    · change 1 + countList _ xs = (1 + _) + (0 + _)
      rw [ih, Nat.zero_add, Nat.add_assoc]
    · rw [hpx, hqx] at hx; exact Bool.noConfusion hx

theorem countList_le_of_inj_into {α β : Type} [DecidableEq β]
    (f : α → β) (p : α → Bool) (q : β → Bool) :
    ∀ (xs : List α) (ys : List β),
      NodupList xs → NodupList ys →
      (∀ x1 x2, x1 ∈ xs → x2 ∈ xs → f x1 = f x2 → x1 = x2) →
      (∀ x, x ∈ xs → p x = true → f x ∈ ys ∧ q (f x) = true) →
      countList p xs ≤ countList q ys := by
  intro xs ys
  revert q
  induction xs with
  | nil =>
    intro q _ _ _ _
    exact Nat.zero_le _
  | cons a as ih =>
    intro q hndxs hndys hinj hmap
    cases hndxs with
    | cons hna hndas =>
      change (match p a with | true => 1 | false => 0) + countList p as ≤ countList q ys
      cases hpa : p a
      · dsimp only; rw [Nat.zero_add]
        exact ih q hndas hndys
          (fun x1 x2 h1 h2 heq => hinj x1 x2 (.tail _ h1) (.tail _ h2) heq)
          (fun x hx hp => hmap x (.tail _ hx) hp)
      · dsimp only
        have hfa := hmap a (.head _) hpa
        have hsp := countList_split q (fun y => decide (y = f a)) ys
        have h1 : countList (fun y => q y && decide (y = f a)) ys = 1 :=
          countList_eq_one_of_unique _ hndys (f a) hfa.1
            (by rw [hfa.2, decide_eq_true rfl]; rfl)
            (fun y _ hy => by
              cases hyfa : decide (y = f a)
              · rw [hyfa] at hy; cases hqy : q y <;> (rw [hqy] at hy; exact Bool.noConfusion hy)
              · exact of_decide_eq_true hyfa)
        have hrest : countList p as ≤ countList (fun y => q y && !decide (y = f a)) ys :=
          ih (fun y => q y && !decide (y = f a)) hndas hndys
            (fun x1 x2 h1 h2 heq => hinj x1 x2 (.tail _ h1) (.tail _ h2) heq)
            (fun x hx hp =>
              let hfx := hmap x (.tail _ hx) hp
              have hne : f x ≠ f a := fun heq =>
                let hxa := hinj x a (.tail _ hx) (.head _) heq
                hna (hxa ▸ hx)
              ⟨hfx.1, by rw [hfx.2, decide_eq_false hne]; rfl⟩)
        rw [hsp, h1]
        exact Nat.add_le_add_left hrest 1

theorem memNat_iff (k : Nat) : ∀ (xs : List Nat), memNat k xs = true ↔ k ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | x :: xs => by
    unfold memNat
    constructor
    · intro h
      cases hkx : (k == x)
      · rw [hkx] at h
        exact .tail _ ((memNat_iff k xs).mp h)
      · have heq : k = x := Nat.eq_of_beq_eq_true hkx
        rw [heq]; exact .head _
    · intro h
      cases h with
      | head =>
        have hkk : (k == k) = true := nat_beq_refl k
        rw [hkk]; rfl
      | tail _ htl =>
        have htail := (memNat_iff k xs).mpr htl
        rw [htail]
        cases (k == x) <;> rfl

theorem dedupNat_nodup : ∀ (xs : List Nat), NodupList (dedupNat xs)
  | [] => .nil
  | x :: xs => by
    cases hm : memNat x (dedupNat xs)
    · dsimp only [dedupNat]; rw [hm]
      exact .cons (fun hmem => Bool.noConfusion (hm.symm.trans ((memNat_iff x _).mpr hmem)))
        (dedupNat_nodup xs)
    · dsimp only [dedupNat]; rw [hm]
      exact dedupNat_nodup xs

theorem mem_dedupNat_iff (k : Nat) : ∀ (xs : List Nat), k ∈ dedupNat xs ↔ k ∈ xs
  | [] => ⟨fun h => h, fun h => h⟩
  | x :: xs => by
    cases hm : memNat x (dedupNat xs)
    · dsimp only [dedupNat]; rw [hm]
      constructor
      · intro h
        cases h with
        | head => exact .head _
        | tail _ htl => exact .tail _ ((mem_dedupNat_iff k xs).mp htl)
      · intro h
        cases h with
        | head => exact .head _
        | tail _ htl => exact .tail _ ((mem_dedupNat_iff k xs).mpr htl)
    · dsimp only [dedupNat]; rw [hm]
      constructor
      · intro h
        exact .tail _ ((mem_dedupNat_iff k xs).mp h)
      · intro h
        cases h with
        | head => exact (memNat_iff k (dedupNat xs)).mp hm
        | tail _ htl => exact (mem_dedupNat_iff k xs).mpr htl

theorem mem_map_of_mem {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ∈ xs.map f
  | [], _, h => nomatch h
  | a :: as, x, h => by
    cases h with
    | head => exact .head _
    | tail _ htl => exact .tail _ (mem_map_of_mem f htl)

theorem exists_of_mem_map {α β : Type} (f : α → β) :
    ∀ {xs : List α} {y : β}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | [], _, h => nomatch h
  | a :: as, y, h => by
    cases h with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ htl =>
      match exists_of_mem_map f htl with
      | ⟨x, hx, hfx⟩ => exact ⟨x, .tail _ hx, hfx⟩

theorem mem_filter_iff {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α), x ∈ xs.filter p ↔ x ∈ xs ∧ p x = true
  | [], _ => ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | a :: as, x => by
    unfold List.filter
    cases hpa : p a
    · constructor
      · intro h
        have ih := (mem_filter_iff p as x).mp h
        exact ⟨.tail _ ih.1, ih.2⟩
      · intro h
        cases h.1 with
        | head => rw [hpa] at h; exact Bool.noConfusion h.2
        | tail _ htl => exact (mem_filter_iff p as x).mpr ⟨htl, h.2⟩
    · constructor
      · intro h
        cases h with
        | head => exact ⟨.head _, hpa⟩
        | tail _ htl =>
          have ih := (mem_filter_iff p as x).mp htl
          exact ⟨.tail _ ih.1, ih.2⟩
      · intro h
        cases h.1 with
        | head => exact .head _
        | tail _ htl => exact .tail _ ((mem_filter_iff p as x).mpr ⟨htl, h.2⟩)

theorem countList_by_colors {α : Type} (c : α → Nat) (p : α → Bool) :
    ∀ (ks : List Nat) (xs : List α), NodupList ks →
      sumList (fun k => countList (fun x => p x && decide (c x = k)) xs) ks =
      countList (fun x => p x && memNat (c x) ks) xs
  | [], xs, _ => by
    unfold sumList
    exact (countList_eq_zero_of_all_false _ xs (fun x _ => by cases p x <;> rfl)).symm
  | k :: ks, xs, .cons hnk hnd => by
    unfold sumList
    rw [countList_by_colors c p ks xs hnd]
    have hdisj : ∀ x, x ∈ xs →
        !((p x && decide (c x = k)) && (p x && memNat (c x) ks)) = true := by
      intro x _
      cases p x
      · rfl
      · cases hck : decide (c x = k)
        · rfl
        · have heq : c x = k := of_decide_eq_true hck
          cases hm : memNat (c x) ks
          · rfl
          · have hmem : k ∈ ks := heq ▸ (memNat_iff (c x) ks).mp hm
            exact False.elim (hnk hmem)
    rw [← countList_disjoint_or _ _ xs hdisj]
    exact countList_congr xs (fun x _ => by
      cases p x
      · rfl
      · change ((c x == k) || memNat (c x) ks) = (decide (c x = k) || memNat (c x) ks)
        cases hck : (c x == k)
        · have hne : c x ≠ k := fun heq => by
            have hkk : (k == k) = true := nat_beq_refl k
            rw [heq, hkk] at hck; exact Bool.noConfusion hck
          rw [decide_eq_false hne]
        · have heq : c x = k := Nat.eq_of_beq_eq_true hck
          rw [decide_eq_true heq])

theorem exists_term_one_or_two_of_sum_one_or_two {α : Type} (f : α → Nat) :
    ∀ (xs : List α), (sumList f xs = 1 ∨ sumList f xs = 2) →
      ∃ x, x ∈ xs ∧ (f x = 1 ∨ f x = 2)
  | [], h => by
    unfold sumList at h
    cases h with
    | inl h1 => exact Nat.noConfusion h1
    | inr h2 => exact Nat.noConfusion h2
  | a :: as, h => by
    unfold sumList at h
    match hfa : f a with
    | 0 =>
      rw [hfa, Nat.zero_add] at h
      match exists_term_one_or_two_of_sum_one_or_two f as h with
      | ⟨x, hx, hfx⟩ => exact ⟨x, .tail _ hx, hfx⟩
    | 1 => exact ⟨a, .head _, Or.inl hfa⟩
    | 2 => exact ⟨a, .head _, Or.inr hfa⟩
    | n + 3 =>
      rw [hfa] at h
      have hge3 : 3 ≤ (n + 3) + sumList f as :=
        Nat.le_trans (Nat.le_add_left 3 n) (Nat.le_add_right _ _)
      cases h with
      | inl h1 => rw [h1] at hge3; exact absurd hge3 (by decide)
      | inr h2 => rw [h2] at hge3; exact absurd hge3 (by decide)

theorem dvd_three_of_dvd_two_mul : ∀ {n : Nat}, 3 ∣ 2 * n → 3 ∣ n
  | 0, _ => ⟨0, rfl⟩
  | 1, ⟨q, hq⟩ => by
    match q with
    | 0 => exact Nat.noConfusion hq
    | k + 1 =>
      have h3 : 3 ≤ 3 * (k + 1) := by
        rw [Nat.mul_comm 3, Nat.succ_mul]
        exact Nat.le_add_left 3 (k * 3)
      rw [← hq] at h3
      exact absurd h3 (by decide)
  | 2, ⟨q, hq⟩ => by
    match q with
    | 0 => exact absurd hq (by decide)
    | 1 => exact absurd hq (by decide)
    | k + 2 =>
      have h6 : 6 ≤ 3 * (k + 2) := by
        rw [Nat.mul_comm 3, nat_add_mul k 2 3]
        exact Nat.le_add_left 6 (k * 3)
      rw [← hq] at h6
      exact absurd h6 (by decide)
  | n + 3, ⟨q, hq⟩ => by
    have hlhs : 2 * (n + 3) = 6 + 2 * n := by
      rw [Nat.mul_comm 2, nat_add_mul n 3 2, Nat.mul_comm n 2, Nat.add_comm]
    rw [hlhs] at hq
    match q with
    | 0 =>
      have h6 : 6 ≤ 6 + 2 * n := Nat.le_add_right 6 (2 * n)
      rw [hq] at h6; exact absurd h6 (by decide)
    | 1 =>
      have h6 : 6 ≤ 6 + 2 * n := Nat.le_add_right 6 (2 * n)
      rw [hq] at h6; exact absurd h6 (by decide)
    | k + 2 =>
      have hrhs : 3 * (k + 2) = 6 + 3 * k := by
        rw [Nat.mul_comm 3, nat_add_mul k 2 3, Nat.mul_comm k 3, Nat.add_comm]
      rw [hrhs] at hq
      have h2n : 2 * n = 3 * k := nat_add_left_cancel hq
      match dvd_three_of_dvd_two_mul ⟨k, h2n⟩ with
      | ⟨m, hm⟩ =>
        refine ⟨m + 1, ?_⟩
        rw [Nat.mul_comm 3, Nat.succ_mul, Nat.mul_comm m 3, ← hm]

theorem dvd_three_of_mul_eq_one_or_two {a b d e : Nat}
    (hdc : a * d = b * e) (hb : 3 ∣ b) (hd : d = 1 ∨ d = 2) : 3 ∣ a := by
  match hb with
  | ⟨q, hq⟩ =>
    cases hd with
    | inl hd1 =>
      rw [hd1, Nat.mul_one, hq, nat_mul_assoc] at hdc
      exact ⟨q * e, hdc⟩
    | inr hd2 =>
      rw [hd2, Nat.mul_comm a 2, hq, nat_mul_assoc] at hdc
      exact dvd_three_of_dvd_two_mul ⟨q * e, hdc⟩

/-! ## Section 2: Hamming Graph H(3,4) = K_4 □ K_4 □ K_4 -/

inductive Base : Type where
  | b0 | b1 | b2 | b3
  deriving DecidableEq, Repr

structure Vert : Type where
  c0 : Base
  c1 : Base
  c2 : Base
  deriving DecidableEq, Repr

def allBases : List Base := [.b0, .b1, .b2, .b3]

def allVerts : List Vert :=
  allBases.flatMap (fun a =>
    allBases.flatMap (fun b =>
      allBases.map (fun c => ⟨a, b, c⟩)))

def vert000 : Vert := ⟨.b0, .b0, .b0⟩
def vert100 : Vert := ⟨.b1, .b0, .b0⟩
def vert110 : Vert := ⟨.b1, .b1, .b0⟩
def vert111 : Vert := ⟨.b1, .b1, .b1⟩

def hammingDist (u v : Vert) : Nat :=
  (if u.c0 = v.c0 then 0 else 1) +
  (if u.c1 = v.c1 then 0 else 1) +
  (if u.c2 = v.c2 then 0 else 1)

def adj (u v : Vert) : Bool :=
  hammingDist u v == 1

def countVerts (p : Vert → Bool) : Nat :=
  countList p allVerts

def sumVerts (f : Vert → Nat) : Nat :=
  sumList f allVerts

theorem mem_allVerts (v : Vert) : v ∈ allVerts :=
  (memDec_iff v allVerts).mp (by
    cases v with | mk a b c => cases a <;> cases b <;> cases c <;> decide)

theorem countVerts_le_of_imp (p q : Vert → Bool)
    (himp : ∀ x, p x = true → q x = true) : countVerts p ≤ countVerts q :=
  countList_le_of_imp (p := p) (q := q) allVerts (fun x _ hx => himp x hx)

theorem countVerts_pos_of_mem (p : Vert → Bool) (x : Vert) (hp : p x = true) :
    0 < countVerts p :=
  countList_pos_of_mem p allVerts x (mem_allVerts x) hp

theorem countVerts_congr (p q : Vert → Bool) (heq : ∀ x, p x = q x) :
    countVerts p = countVerts q :=
  countList_congr allVerts (fun x _ => heq x)

theorem nodup_allVerts : NodupList allVerts :=
  nodup_of_nodupDecBool allVerts (by decide)

theorem allVerts_length : allVerts.length = 64 := rfl

theorem forall_verts_of_all {p : Vert → Bool} (h : allVerts.all p = true) :
    ∀ v : Vert, p v = true :=
  fun v => forall_of_list_all allVerts h v (mem_allVerts v)

theorem baseDiff_symm (a b : Base) :
    (if a = b then (0 : Nat) else 1) = (if b = a then 0 else 1) := by
  cases a <;> cases b <;> rfl

theorem hammingDist_symm (u v : Vert) : hammingDist u v = hammingDist v u := by
  unfold hammingDist
  rw [baseDiff_symm u.c0 v.c0, baseDiff_symm u.c1 v.c1, baseDiff_symm u.c2 v.c2]

theorem adj_symm (u v : Vert) : adj u v = adj v u := by
  unfold adj; rw [hammingDist_symm]

theorem adj_irrefl (u : Vert) : adj u u = false := by
  unfold adj hammingDist
  rw [ite_pos rfl, ite_pos rfl, ite_pos rfl]
  rfl

def otherBases : Base → List Base
  | .b0 => [.b1, .b2, .b3]
  | .b1 => [.b0, .b2, .b3]
  | .b2 => [.b0, .b1, .b3]
  | .b3 => [.b0, .b1, .b2]

def neighbors (u : Vert) : List Vert :=
  (otherBases u.c0).map (fun a => ⟨a, u.c1, u.c2⟩) ++
  (otherBases u.c1).map (fun b => ⟨u.c0, b, u.c2⟩) ++
  (otherBases u.c2).map (fun c => ⟨u.c0, u.c1, c⟩)

theorem countList_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), countList p (xs ++ ys) = countList p xs + countList p ys
  | [], ys => by unfold countList; rw [Nat.zero_add]; rfl
  | x :: xs, ys => by
    change (match p x with | true => 1 | false => 0) + countList p (xs ++ ys) =
      ((match p x with | true => 1 | false => 0) + countList p xs) + countList p ys
    rw [countList_append p xs ys, Nat.add_assoc]

theorem countList_map {α β : Type} (p : β → Bool) (f : α → β) :
    ∀ (xs : List α), countList p (xs.map f) = countList (fun a => p (f a)) xs
  | [] => rfl
  | x :: xs => by
    change (match p (f x) with | true => 1 | false => 0) + countList p (xs.map f) =
      (match p (f x) with | true => 1 | false => 0) + countList (fun a => p (f a)) xs
    rw [countList_map p f xs]

theorem mem_append_or {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys
  | [], _ => ⟨fun h => Or.inr h, fun h => by cases h with | inl h1 => exact nomatch h1 | inr h2 => exact h2⟩
  | a :: as, ys => by
    constructor
    · intro h
      cases h with
      | head => exact Or.inl (.head _)
      | tail _ htl =>
        cases (mem_append_or (xs := as) (ys := ys)).mp htl with
        | inl h1 => exact Or.inl (.tail _ h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | head => exact .head _
        | tail _ htl => exact .tail _ ((mem_append_or (xs := as) (ys := ys)).mpr (Or.inl htl))
      | inr h2 => exact .tail _ ((mem_append_or (xs := as) (ys := ys)).mpr (Or.inr h2))

theorem nodup_append {α : Type} :
    ∀ {xs ys : List α}, NodupList xs → NodupList ys →
      (∀ x, x ∈ xs → x ∉ ys) → NodupList (xs ++ ys)
  | [], _, _, hys, _ => hys
  | a :: as, ys, .cons hna hnd, hys, hdisj =>
    .cons
      (fun hm => by
        cases (mem_append_or (xs := as) (ys := ys)).mp hm with
        | inl h1 => exact hna h1
        | inr h2 => exact hdisj a (.head _) h2)
      (nodup_append hnd hys (fun x hx => hdisj x (.tail _ hx)))

theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, NodupList xs → NodupList (xs.map f)
  | [], .nil => .nil
  | a :: _as, .cons hna hnd =>
    .cons
      (fun hm => match exists_of_mem_map f hm with
        | ⟨x, hx, hfx⟩ => hna (hinj x a hfx ▸ hx))
      (nodup_map_inj f hinj hnd)

theorem nodup_otherBases (a : Base) : NodupList (otherBases a) :=
  nodup_of_nodupDecBool (otherBases a) (by cases a <;> decide)

theorem mem_otherBases_iff (a b : Base) : b ∈ otherBases a ↔ b ≠ a := by
  constructor
  · intro h heq
    have hm := (memDec_iff b (otherBases a)).mpr h
    rw [heq] at hm
    cases a <;> exact Bool.noConfusion hm
  · intro hne
    apply (memDec_iff b (otherBases a)).mp
    cases a <;> cases b <;> first | exact absurd rfl hne | rfl

theorem nodup_neighbors (u : Vert) : NodupList (neighbors u) := by
  unfold neighbors
  have h0 : NodupList ((otherBases u.c0).map (fun a => (⟨a, u.c1, u.c2⟩ : Vert))) :=
    nodup_map_inj _ (fun _ _ h => by cases h; rfl) (nodup_otherBases u.c0)
  have h1 : NodupList ((otherBases u.c1).map (fun b => (⟨u.c0, b, u.c2⟩ : Vert))) :=
    nodup_map_inj _ (fun _ _ h => by cases h; rfl) (nodup_otherBases u.c1)
  have h2 : NodupList ((otherBases u.c2).map (fun c => (⟨u.c0, u.c1, c⟩ : Vert))) :=
    nodup_map_inj _ (fun _ _ h => by cases h; rfl) (nodup_otherBases u.c2)
  have h01 : NodupList ((otherBases u.c0).map (fun a => (⟨a, u.c1, u.c2⟩ : Vert)) ++
      (otherBases u.c1).map (fun b => (⟨u.c0, b, u.c2⟩ : Vert))) :=
    nodup_append h0 h1 (fun x hx hy =>
      match exists_of_mem_map _ hx, exists_of_mem_map _ hy with
      | ⟨a, ha, hax⟩, ⟨b, _, hby⟩ => by
        have heq := hax.trans hby.symm
        cases heq
        exact ((mem_otherBases_iff _ _).mp ha) rfl)
  exact nodup_append h01 h2 (fun x hx hy =>
    match exists_of_mem_map _ hy with
    | ⟨c, hc, hcx⟩ => by
      cases (mem_append_or (xs := _) (ys := _)).mp hx with
      | inl h0x =>
        match exists_of_mem_map _ h0x with
        | ⟨a, ha, hax⟩ =>
          have heq := hax.trans hcx.symm
          cases heq
          exact ((mem_otherBases_iff _ _).mp ha) rfl
      | inr h1x =>
        match exists_of_mem_map _ h1x with
        | ⟨b, hb, hbx⟩ =>
          have heq := hbx.trans hcx.symm
          cases heq
          exact ((mem_otherBases_iff _ _).mp hb) rfl)

theorem mem_neighbors_iff (u v : Vert) : v ∈ neighbors u ↔ adj u v = true := by
  unfold neighbors adj hammingDist
  constructor
  · intro h
    cases (mem_append_or (xs := _) (ys := _)).mp h with
    | inl h01 =>
      cases (mem_append_or (xs := _) (ys := _)).mp h01 with
      | inl h0 =>
        match exists_of_mem_map _ h0 with
        | ⟨a, ha, hax⟩ =>
          have hne : u.c0 ≠ a := fun e => ((mem_otherBases_iff u.c0 a).mp ha) e.symm
          rw [← hax]; dsimp; rw [ite_neg hne, ite_pos rfl, ite_pos rfl]; rfl
      | inr h1 =>
        match exists_of_mem_map _ h1 with
        | ⟨b, hb, hbx⟩ =>
          have hne : u.c1 ≠ b := fun e => ((mem_otherBases_iff u.c1 b).mp hb) e.symm
          rw [← hbx]; dsimp; rw [ite_pos rfl, ite_neg hne, ite_pos rfl]; rfl
    | inr h2 =>
      match exists_of_mem_map _ h2 with
      | ⟨c, hc, hcx⟩ =>
        have hne : u.c2 ≠ c := fun e => ((mem_otherBases_iff u.c2 c).mp hc) e.symm
        rw [← hcx]; dsimp; rw [ite_pos rfl, ite_pos rfl, ite_neg hne]; rfl
  · intro hadj
    have h1 : (if u.c0 = v.c0 then 0 else 1) + (if u.c1 = v.c1 then 0 else 1) +
        (if u.c2 = v.c2 then 0 else 1) = 1 := Nat.eq_of_beq_eq_true hadj
    cases h0 : decide (u.c0 = v.c0) <;> cases h1b : decide (u.c1 = v.c1) <;> cases h2 : decide (u.c2 = v.c2)
    · rw [ite_neg (of_decide_eq_false h0), ite_neg (of_decide_eq_false h1b), ite_neg (of_decide_eq_false h2)] at h1
      exact absurd h1 (by decide)
    · rw [ite_neg (of_decide_eq_false h0), ite_neg (of_decide_eq_false h1b), ite_pos (of_decide_eq_true h2)] at h1
      exact absurd h1 (by decide)
    · rw [ite_neg (of_decide_eq_false h0), ite_pos (of_decide_eq_true h1b), ite_neg (of_decide_eq_false h2)] at h1
      exact absurd h1 (by decide)
    · have e1 := of_decide_eq_true h1b
      have e2 := of_decide_eq_true h2
      have n0 : v.c0 ≠ u.c0 := fun e => of_decide_eq_false h0 e.symm
      have hv : v = ⟨v.c0, u.c1, u.c2⟩ := by cases v; dsimp at e1 e2; rw [e1, e2]
      rw [hv]
      exact (mem_append_or).mpr (Or.inl ((mem_append_or).mpr (Or.inl
        (mem_map_of_mem _ ((mem_otherBases_iff u.c0 v.c0).mpr n0)))))
    · rw [ite_pos (of_decide_eq_true h0), ite_neg (of_decide_eq_false h1b), ite_neg (of_decide_eq_false h2)] at h1
      exact absurd h1 (by decide)
    · have e0 := of_decide_eq_true h0
      have e2 := of_decide_eq_true h2
      have n1 : v.c1 ≠ u.c1 := fun e => of_decide_eq_false h1b e.symm
      have hv : v = ⟨u.c0, v.c1, u.c2⟩ := by cases v; dsimp at e0 e2; rw [e0, e2]
      rw [hv]
      exact (mem_append_or).mpr (Or.inl ((mem_append_or).mpr (Or.inr
        (mem_map_of_mem _ ((mem_otherBases_iff u.c1 v.c1).mpr n1)))))
    · have e0 := of_decide_eq_true h0
      have e1 := of_decide_eq_true h1b
      have n2 : v.c2 ≠ u.c2 := fun e => of_decide_eq_false h2 e.symm
      have hv : v = ⟨u.c0, u.c1, v.c2⟩ := by cases v; dsimp at e0 e1; rw [e0, e1]
      rw [hv]
      exact (mem_append_or).mpr (Or.inr
        (mem_map_of_mem _ ((mem_otherBases_iff u.c2 v.c2).mpr n2)))
    · rw [ite_pos (of_decide_eq_true h0), ite_pos (of_decide_eq_true h1b), ite_pos (of_decide_eq_true h2)] at h1
      exact absurd h1 (by decide)

theorem countVerts_adj_eq_neighbors (u : Vert) (p : Vert → Bool) :
    countVerts (fun v => adj u v && p v) = countList p (neighbors u) := by
  apply Nat.le_antisymm
  · exact countList_le_of_inj_into id (fun v => adj u v && p v) p allVerts (neighbors u)
      nodup_allVerts (nodup_neighbors u) (fun _ _ _ _ h => h)
      (fun v _ hv => by
        cases hadj : adj u v
        · rw [hadj] at hv; exact Bool.noConfusion hv
        · rw [hadj] at hv; exact ⟨(mem_neighbors_iff u v).mpr hadj, hv⟩)
  · exact countList_le_of_inj_into id p (fun v => adj u v && p v) (neighbors u) allVerts
      (nodup_neighbors u) nodup_allVerts (fun _ _ _ _ h => h)
      (fun v hv hp => ⟨mem_allVerts v, by dsimp only [id]; rw [(mem_neighbors_iff u v).mp hv, hp]; rfl⟩)

theorem h34_nine_regular (u : Vert) : countVerts (adj u) = 9 := by
  have h1 : countVerts (adj u) = countVerts (fun v => adj u v && true) :=
    countList_congr allVerts (fun v _ => by cases adj u v <;> rfl)
  rw [h1, countVerts_adj_eq_neighbors u (fun _ => true)]
  unfold neighbors
  rw [countList_append, countList_append, countList_map, countList_map, countList_map]
  have h3 : ∀ a : Base, countList (fun _ => true) (otherBases a) = 3 := fun a => by cases a <;> rfl
  rw [h3 u.c0, h3 u.c1, h3 u.c2]

theorem hammingDist_eq_zero_iff (u v : Vert) : hammingDist u v = 0 ↔ u = v := by
  unfold hammingDist
  constructor
  · intro h0
    cases h0b : decide (u.c0 = v.c0) <;> cases h1b : decide (u.c1 = v.c1) <;> cases h2b : decide (u.c2 = v.c2)
    · rw [ite_neg (of_decide_eq_false h0b), ite_neg (of_decide_eq_false h1b), ite_neg (of_decide_eq_false h2b)] at h0; exact Nat.noConfusion h0
    · rw [ite_neg (of_decide_eq_false h0b), ite_neg (of_decide_eq_false h1b), ite_pos (of_decide_eq_true h2b)] at h0; exact Nat.noConfusion h0
    · rw [ite_neg (of_decide_eq_false h0b), ite_pos (of_decide_eq_true h1b), ite_neg (of_decide_eq_false h2b)] at h0; exact Nat.noConfusion h0
    · rw [ite_neg (of_decide_eq_false h0b), ite_pos (of_decide_eq_true h1b), ite_pos (of_decide_eq_true h2b)] at h0; exact Nat.noConfusion h0
    · rw [ite_pos (of_decide_eq_true h0b), ite_neg (of_decide_eq_false h1b), ite_neg (of_decide_eq_false h2b)] at h0; exact Nat.noConfusion h0
    · rw [ite_pos (of_decide_eq_true h0b), ite_neg (of_decide_eq_false h1b), ite_pos (of_decide_eq_true h2b)] at h0; exact Nat.noConfusion h0
    · rw [ite_pos (of_decide_eq_true h0b), ite_pos (of_decide_eq_true h1b), ite_neg (of_decide_eq_false h2b)] at h0; exact Nat.noConfusion h0
    · have e0 := of_decide_eq_true h0b
      have e1 := of_decide_eq_true h1b
      have e2 := of_decide_eq_true h2b
      cases u; cases v; dsimp at e0 e1 e2; rw [e0, e1, e2]
  · intro heq
    rw [heq, ite_pos rfl, ite_pos rfl, ite_pos rfl]

theorem hammingDist_le_three (u v : Vert) : hammingDist u v ≤ 3 := by
  unfold hammingDist
  have hle : ∀ a b : Base, (if a = b then (0 : Nat) else 1) ≤ 1 := fun a b => by
    cases a <;> cases b <;> decide
  exact Nat.add_le_add (Nat.add_le_add (hle u.c0 v.c0) (hle u.c1 v.c1)) (hle u.c2 v.c2)

theorem hammingDist_eq_one_iff_adj (u v : Vert) : hammingDist u v = 1 ↔ adj u v = true := by
  unfold adj
  exact ⟨fun h => by rw [h]; rfl, fun h => Nat.eq_of_beq_eq_true h⟩

/-! ## Section 3: Equitable Partitions, Double Counting & Shell Invariance -/

def blockSize (c : Vert → Nat) (k : Nat) : Nat :=
  countVerts (fun v => decide (c v = k))

def degToBlock (c : Vert → Nat) (u : Vert) (k : Nat) : Nat :=
  countVerts (fun v => adj u v && decide (c v = k))

def degToSet (u : Vert) (S : Vert → Bool) : Nat :=
  countVerts (fun v => adj u v && S v)

def IsEquitable (c : Vert → Nat) : Prop :=
  ∀ u v : Vert, c u = c v → ∀ k : Nat, degToBlock c u k = degToBlock c v k

def IsUnionOfBlocks (c : Vert → Nat) (S : Vert → Bool) : Prop :=
  ∀ x y : Vert, c x = c y → S x = S y

def colorsIn (c : Vert → Nat) (S : Vert → Bool) : List Nat :=
  dedupNat ((allVerts.filter S).map c)

def countVerticesWithBlockSize (c : Vert → Nat) (sz : Nat) : Nat :=
  countVerts (fun v => decide (blockSize c (c v) = sz))

def countThreeDivVertices (c : Vert → Nat) : Nat :=
  countVerts (fun v => decide (blockSize c (c v) % 3 = 0))

theorem blockSize_pos (c : Vert → Nat) (u : Vert) : 0 < blockSize c (c u) :=
  countVerts_pos_of_mem (fun v => decide (c v = c u)) u (decide_eq_true rfl)

theorem blockSize_le_64 (c : Vert → Nat) (k : Nat) : blockSize c k ≤ 64 := by
  unfold blockSize countVerts
  rw [← allVerts_length]
  exact countList_le_length _ allVerts

theorem blockSize_eq_one_iff (c : Vert → Nat) (u : Vert) :
    blockSize c (c u) = 1 ↔ ∀ v : Vert, c v = c u → v = u := by
  constructor
  · intro h1 v hv
    exact countList_eq_one_unique (fun w => decide (c w = c u)) nodup_allVerts h1
      (mem_allVerts v) (decide_eq_true hv) (mem_allVerts u) (decide_eq_true rfl)
  · intro huniq
    exact countList_eq_one_of_unique (fun w => decide (c w = c u)) nodup_allVerts u
      (mem_allVerts u) (decide_eq_true rfl)
      (fun v _ hv => huniq v (of_decide_eq_true hv))

theorem degToSet_eq_neighbors (u : Vert) (S : Vert → Bool) :
    degToSet u S = countList S (neighbors u) :=
  countVerts_adj_eq_neighbors u S

theorem degToBlock_eq_neighbors (c : Vert → Nat) (u : Vert) (k : Nat) :
    degToBlock c u k = countList (fun v => decide (c v = k)) (neighbors u) :=
  countVerts_adj_eq_neighbors u (fun v => decide (c v = k))

theorem degToBlock_singleton (c : Vert → Nat) (u x : Vert) (hu : blockSize c (c u) = 1) :
    degToBlock c x (c u) = match adj x u with | true => 1 | false => 0 := by
  have huniq := (blockSize_eq_one_iff c u).mp hu
  unfold degToBlock countVerts
  cases hadj : adj x u
  · exact countList_eq_zero_of_all_false _ allVerts (fun v _ => by
      cases hcv : decide (c v = c u)
      · cases adj x v <;> rfl
      · have hvu : v = u := huniq v (of_decide_eq_true hcv)
        rw [hvu, hadj]; rfl)
  · exact countList_eq_one_of_unique _ nodup_allVerts u (mem_allVerts u)
      (by rw [hadj, decide_eq_true rfl]; rfl)
      (fun v _ hv => by
        cases hcv : decide (c v = c u)
        · rw [hcv] at hv; cases ha : adj x v <;> (rw [ha] at hv; exact Bool.noConfusion hv)
        · exact huniq v (of_decide_eq_true hcv))

theorem mem_colorsIn_iff (c : Vert → Nat) (S : Vert → Bool) (hU : IsUnionOfBlocks c S) (v : Vert) :
    memNat (c v) (colorsIn c S) = S v := by
  cases hsv : S v
  · cases hm : memNat (c v) (colorsIn c S)
    · rfl
    · have h1 : c v ∈ (allVerts.filter S).map c :=
        (mem_dedupNat_iff (c v) _).mp ((memNat_iff (c v) _).mp hm)
      match exists_of_mem_map c h1 with
      | ⟨w, hw, hcw⟩ =>
        have hsw : S w = true := ((mem_filter_iff S allVerts w).mp hw).2
        have hsv' : S v = true := (hU w v hcw).symm.trans hsw
        rw [hsv] at hsv'; exact Bool.noConfusion hsv'
  · have hmem : c v ∈ (allVerts.filter S).map c :=
      mem_map_of_mem c ((mem_filter_iff S allVerts v).mpr ⟨mem_allVerts v, hsv⟩)
    exact (memNat_iff (c v) (colorsIn c S)).mpr ((mem_dedupNat_iff (c v) _).mpr hmem)

theorem degToSet_eq_sum_colorsIn (c : Vert → Nat) (S : Vert → Bool)
    (hU : IsUnionOfBlocks c S) (u : Vert) :
    degToSet u S = sumList (fun k => degToBlock c u k) (colorsIn c S) := by
  have h1 := countList_by_colors c (adj u) (colorsIn c S) allVerts (dedupNat_nodup _)
  unfold degToSet degToBlock countVerts
  rw [h1]
  exact countList_congr allVerts (fun v _ => by
    rw [mem_colorsIn_iff c S hU v])

theorem degToSet_eq_of_same_color (c : Vert → Nat) (heq : IsEquitable c)
    (S : Vert → Bool) (hU : IsUnionOfBlocks c S) (x y : Vert) (hc : c x = c y) :
    degToSet x S = degToSet y S := by
  rw [degToSet_eq_sum_colorsIn c S hU x, degToSet_eq_sum_colorsIn c S hU y]
  exact sumList_congr (colorsIn c S) (fun k _ => heq x y hc k)

theorem equitable_double_counting (c : Vert → Nat) (heq : IsEquitable c) (x y : Vert) :
    blockSize c (c x) * degToBlock c x (c y) = blockSize c (c y) * degToBlock c y (c x) := by
  let f : Vert → Vert → Nat := fun a b =>
    match decide (c a = c x) with
    | true => match adj a b && decide (c b = c y) with | true => 1 | false => 0
    | false => 0
  have hlhs : sumList (fun a => sumList (fun b => f a b) allVerts) allVerts =
      blockSize c (c x) * degToBlock c x (c y) := by
    have hcongr : sumList (fun a => sumList (fun b => f a b) allVerts) allVerts =
        sumList (fun a => match decide (c a = c x) with | true => degToBlock c a (c y) | false => 0) allVerts :=
      sumList_congr allVerts (fun a _ => by
        cases hca : decide (c a = c x)
        · have hz : sumList (fun b => f a b) allVerts = sumList (fun _ => 0) allVerts :=
            sumList_congr allVerts (fun b _ => by dsimp [f]; rw [hca])
          rw [hz, sumList_zero]
        · have hs : sumList (fun b => f a b) allVerts =
              sumList (fun b => match adj a b && decide (c b = c y) with | true => 1 | false => 0) allVerts :=
            sumList_congr allVerts (fun b _ => by dsimp [f]; rw [hca])
          rw [hs, ← countList_eq_sumList]; rfl)
    rw [hcongr]
    exact sumList_const_on_pred (fun a => decide (c a = c x)) (fun a => degToBlock c a (c y))
      (degToBlock c x (c y)) allVerts (fun a _ hca => heq a x (of_decide_eq_true hca) (c y))
  have hrhs : sumList (fun b => sumList (fun a => f a b) allVerts) allVerts =
      blockSize c (c y) * degToBlock c y (c x) := by
    have hcongr : sumList (fun b => sumList (fun a => f a b) allVerts) allVerts =
        sumList (fun b => match decide (c b = c y) with | true => degToBlock c b (c x) | false => 0) allVerts :=
      sumList_congr allVerts (fun b _ => by
        cases hcb : decide (c b = c y)
        · have hz : sumList (fun a => f a b) allVerts = sumList (fun _ => 0) allVerts :=
            sumList_congr allVerts (fun a _ => by
              dsimp [f]; cases decide (c a = c x)
              · rfl
              · rw [hcb]; cases adj a b <;> rfl)
          rw [hz, sumList_zero]
        · have hs : sumList (fun a => f a b) allVerts =
              sumList (fun a => match adj b a && decide (c a = c x) with | true => 1 | false => 0) allVerts :=
            sumList_congr allVerts (fun a _ => by
              dsimp [f]; rw [hcb, adj_symm a b]
              cases decide (c a = c x) <;> cases adj b a <;> rfl)
          rw [hs, ← countList_eq_sumList]; rfl)
    rw [hcongr]
    exact sumList_const_on_pred (fun b => decide (c b = c y)) (fun b => degToBlock c b (c x))
      (degToBlock c y (c x)) allVerts (fun b _ hcb => heq b y (of_decide_eq_true hcb) (c x))
  rw [← hlhs, ← hrhs]
  exact sumList_swap f allVerts allVerts

theorem count_otherBases_eq_base (x0 u0 : Base) :
    countList (fun a => decide (u0 = a)) (otherBases x0) =
      match decide (u0 = x0) with | true => 0 | false => 1 := by
  cases x0 <;> cases u0 <;> rfl

theorem degToN1_of_dist (u x : Vert) :
    (hammingDist x u = 2 → degToSet x (adj u) = 2) ∧
    (hammingDist x u = 3 → degToSet x (adj u) = 0) := by
  have hdecomp : degToSet x (adj u) =
      countList (fun a => adj u ⟨a, x.c1, x.c2⟩) (otherBases x.c0) +
      countList (fun b => adj u ⟨x.c0, b, x.c2⟩) (otherBases x.c1) +
      countList (fun c => adj u ⟨x.c0, x.c1, c⟩) (otherBases x.c2) := by
    rw [degToSet_eq_neighbors]
    unfold neighbors
    rw [countList_append, countList_append, countList_map, countList_map, countList_map]
  have hsum_zero : ∀ (base0 : Base) (p : Base → Bool),
      (∀ a, p a = false) → countList p (otherBases base0) = 0 := fun base0 p hp =>
    countList_eq_zero_of_all_false p (otherBases base0) (fun a _ => hp a)
  constructor
  · intro h2
    rw [hdecomp]
    unfold hammingDist at h2
    cases h0b : decide (u.c0 = x.c0) <;> cases h1b : decide (u.c1 = x.c1) <;> cases h2b : decide (u.c2 = x.c2)
    · rw [ite_neg (fun e => of_decide_eq_false h0b e.symm),
          ite_neg (fun e => of_decide_eq_false h1b e.symm),
          ite_neg (fun e => of_decide_eq_false h2b e.symm)] at h2; exact absurd h2 (by decide)
    · have e2 := of_decide_eq_true h2b
      have n0 := of_decide_eq_false h0b
      have n1 := of_decide_eq_false h1b
      have s0 : countList (fun a => adj u ⟨a, x.c1, x.c2⟩) (otherBases x.c0) = 1 := by
        have hcg : countList (fun a => adj u ⟨a, x.c1, x.c2⟩) (otherBases x.c0) =
            countList (fun a => decide (u.c0 = a)) (otherBases x.c0) :=
          countList_congr _ (fun a _ => by
            unfold adj hammingDist; dsimp
            rw [ite_neg n1, ite_pos e2]
            cases ha : decide (u.c0 = a)
            · rw [ite_neg (of_decide_eq_false ha)]; rfl
            · rw [ite_pos (of_decide_eq_true ha)]; rfl)
        rw [hcg, count_otherBases_eq_base, h0b]
      have s1 : countList (fun b => adj u ⟨x.c0, b, x.c2⟩) (otherBases x.c1) = 1 := by
        have hcg : countList (fun b => adj u ⟨x.c0, b, x.c2⟩) (otherBases x.c1) =
            countList (fun b => decide (u.c1 = b)) (otherBases x.c1) :=
          countList_congr _ (fun b _ => by
            unfold adj hammingDist; dsimp
            rw [ite_neg n0, ite_pos e2]
            cases hb : decide (u.c1 = b)
            · rw [ite_neg (of_decide_eq_false hb)]; rfl
            · rw [ite_pos (of_decide_eq_true hb)]; rfl)
        rw [hcg, count_otherBases_eq_base, h1b]
      have s2 : countList (fun c => adj u ⟨x.c0, x.c1, c⟩) (otherBases x.c2) = 0 :=
        hsum_zero x.c2 _ (fun c => by
          unfold adj hammingDist; dsimp
          rw [ite_neg n0, ite_neg n1]
          cases hc : decide (u.c2 = c)
          · rw [ite_neg (of_decide_eq_false hc)]; rfl
          · rw [ite_pos (of_decide_eq_true hc)]; rfl)
      rw [s0, s1, s2]
    · have e1 := of_decide_eq_true h1b
      have n0 := of_decide_eq_false h0b
      have n2 := of_decide_eq_false h2b
      have s0 : countList (fun a => adj u ⟨a, x.c1, x.c2⟩) (otherBases x.c0) = 1 := by
        have hcg : countList (fun a => adj u ⟨a, x.c1, x.c2⟩) (otherBases x.c0) =
            countList (fun a => decide (u.c0 = a)) (otherBases x.c0) :=
          countList_congr _ (fun a _ => by
            unfold adj hammingDist; dsimp
            rw [ite_pos e1, ite_neg n2]
            cases ha : decide (u.c0 = a)
            · rw [ite_neg (of_decide_eq_false ha)]; rfl
            · rw [ite_pos (of_decide_eq_true ha)]; rfl)
        rw [hcg, count_otherBases_eq_base, h0b]
      have s1 : countList (fun b => adj u ⟨x.c0, b, x.c2⟩) (otherBases x.c1) = 0 :=
        hsum_zero x.c1 _ (fun b => by
          unfold adj hammingDist; dsimp
          rw [ite_neg n0, ite_neg n2]
          cases hb : decide (u.c1 = b)
          · rw [ite_neg (of_decide_eq_false hb)]; rfl
          · rw [ite_pos (of_decide_eq_true hb)]; rfl)
      have s2 : countList (fun c => adj u ⟨x.c0, x.c1, c⟩) (otherBases x.c2) = 1 := by
        have hcg : countList (fun c => adj u ⟨x.c0, x.c1, c⟩) (otherBases x.c2) =
            countList (fun c => decide (u.c2 = c)) (otherBases x.c2) :=
          countList_congr _ (fun c _ => by
            unfold adj hammingDist; dsimp
            rw [ite_neg n0, ite_pos e1]
            cases hc : decide (u.c2 = c)
            · rw [ite_neg (of_decide_eq_false hc)]; rfl
            · rw [ite_pos (of_decide_eq_true hc)]; rfl)
        rw [hcg, count_otherBases_eq_base, h2b]
      rw [s0, s1, s2]
    · rw [ite_neg (fun e => of_decide_eq_false h0b e.symm),
          ite_pos (of_decide_eq_true h1b).symm,
          ite_pos (of_decide_eq_true h2b).symm] at h2; exact absurd h2 (by decide)
    · have e0 := of_decide_eq_true h0b
      have n1 := of_decide_eq_false h1b
      have n2 := of_decide_eq_false h2b
      have s0 : countList (fun a => adj u ⟨a, x.c1, x.c2⟩) (otherBases x.c0) = 0 :=
        hsum_zero x.c0 _ (fun a => by
          unfold adj hammingDist; dsimp
          rw [ite_neg n1, ite_neg n2]
          cases ha : decide (u.c0 = a)
          · rw [ite_neg (of_decide_eq_false ha)]; rfl
          · rw [ite_pos (of_decide_eq_true ha)]; rfl)
      have s1 : countList (fun b => adj u ⟨x.c0, b, x.c2⟩) (otherBases x.c1) = 1 := by
        have hcg : countList (fun b => adj u ⟨x.c0, b, x.c2⟩) (otherBases x.c1) =
            countList (fun b => decide (u.c1 = b)) (otherBases x.c1) :=
          countList_congr _ (fun b _ => by
            unfold adj hammingDist; dsimp
            rw [ite_pos e0, ite_neg n2]
            cases hb : decide (u.c1 = b)
            · rw [ite_neg (of_decide_eq_false hb)]; rfl
            · rw [ite_pos (of_decide_eq_true hb)]; rfl)
        rw [hcg, count_otherBases_eq_base, h1b]
      have s2 : countList (fun c => adj u ⟨x.c0, x.c1, c⟩) (otherBases x.c2) = 1 := by
        have hcg : countList (fun c => adj u ⟨x.c0, x.c1, c⟩) (otherBases x.c2) =
            countList (fun c => decide (u.c2 = c)) (otherBases x.c2) :=
          countList_congr _ (fun c _ => by
            unfold adj hammingDist; dsimp
            rw [ite_pos e0, ite_neg n1]
            cases hc : decide (u.c2 = c)
            · rw [ite_neg (of_decide_eq_false hc)]; rfl
            · rw [ite_pos (of_decide_eq_true hc)]; rfl)
        rw [hcg, count_otherBases_eq_base, h2b]
      rw [s0, s1, s2]
    · rw [ite_pos (of_decide_eq_true h0b).symm,
          ite_neg (fun e => of_decide_eq_false h1b e.symm),
          ite_pos (of_decide_eq_true h2b).symm] at h2; exact absurd h2 (by decide)
    · rw [ite_pos (of_decide_eq_true h0b).symm,
          ite_pos (of_decide_eq_true h1b).symm,
          ite_neg (fun e => of_decide_eq_false h2b e.symm)] at h2; exact absurd h2 (by decide)
    · rw [ite_pos (of_decide_eq_true h0b).symm,
          ite_pos (of_decide_eq_true h1b).symm,
          ite_pos (of_decide_eq_true h2b).symm] at h2; exact absurd h2 (by decide)
  · intro h3
    rw [hdecomp]
    unfold hammingDist at h3
    cases h0b : decide (u.c0 = x.c0) <;> cases h1b : decide (u.c1 = x.c1) <;> cases h2b : decide (u.c2 = x.c2)
    · have n0 := of_decide_eq_false h0b
      have n1 := of_decide_eq_false h1b
      have n2 := of_decide_eq_false h2b
      have s0 : countList (fun a => adj u ⟨a, x.c1, x.c2⟩) (otherBases x.c0) = 0 :=
        hsum_zero x.c0 _ (fun a => by
          unfold adj hammingDist; dsimp; rw [ite_neg n1, ite_neg n2]
          cases ha : decide (u.c0 = a)
          · rw [ite_neg (of_decide_eq_false ha)]; rfl
          · rw [ite_pos (of_decide_eq_true ha)]; rfl)
      have s1 : countList (fun b => adj u ⟨x.c0, b, x.c2⟩) (otherBases x.c1) = 0 :=
        hsum_zero x.c1 _ (fun b => by
          unfold adj hammingDist; dsimp; rw [ite_neg n0, ite_neg n2]
          cases hb : decide (u.c1 = b)
          · rw [ite_neg (of_decide_eq_false hb)]; rfl
          · rw [ite_pos (of_decide_eq_true hb)]; rfl)
      have s2 : countList (fun c => adj u ⟨x.c0, x.c1, c⟩) (otherBases x.c2) = 0 :=
        hsum_zero x.c2 _ (fun c => by
          unfold adj hammingDist; dsimp; rw [ite_neg n0, ite_neg n1]
          cases hc : decide (u.c2 = c)
          · rw [ite_neg (of_decide_eq_false hc)]; rfl
          · rw [ite_pos (of_decide_eq_true hc)]; rfl)
      rw [s0, s1, s2]
    · rw [ite_neg (fun e => of_decide_eq_false h0b e.symm), ite_neg (fun e => of_decide_eq_false h1b e.symm), ite_pos (of_decide_eq_true h2b).symm] at h3; exact absurd h3 (by decide)
    · rw [ite_neg (fun e => of_decide_eq_false h0b e.symm), ite_pos (of_decide_eq_true h1b).symm, ite_neg (fun e => of_decide_eq_false h2b e.symm)] at h3; exact absurd h3 (by decide)
    · rw [ite_neg (fun e => of_decide_eq_false h0b e.symm), ite_pos (of_decide_eq_true h1b).symm, ite_pos (of_decide_eq_true h2b).symm] at h3; exact absurd h3 (by decide)
    · rw [ite_pos (of_decide_eq_true h0b).symm, ite_neg (fun e => of_decide_eq_false h1b e.symm), ite_neg (fun e => of_decide_eq_false h2b e.symm)] at h3; exact absurd h3 (by decide)
    · rw [ite_pos (of_decide_eq_true h0b).symm, ite_neg (fun e => of_decide_eq_false h1b e.symm), ite_pos (of_decide_eq_true h2b).symm] at h3; exact absurd h3 (by decide)
    · rw [ite_pos (of_decide_eq_true h0b).symm, ite_pos (of_decide_eq_true h1b).symm, ite_neg (fun e => of_decide_eq_false h2b e.symm)] at h3; exact absurd h3 (by decide)
    · rw [ite_pos (of_decide_eq_true h0b).symm, ite_pos (of_decide_eq_true h1b).symm, ite_pos (of_decide_eq_true h2b).symm] at h3; exact absurd h3 (by decide)

theorem singleton_shell_invariance (c : Vert → Nat) (heq : IsEquitable c)
    (u : Vert) (hu : blockSize c (c u) = 1) (x y : Vert) (hxy : c x = c y) :
    hammingDist x u = hammingDist y u := by
  have huniq := (blockSize_eq_one_iff c u).mp hu
  have hN1_union : IsUnionOfBlocks c (adj u) := by
    intro a b hab
    have hda := degToBlock_singleton c u a hu
    have hdb := degToBlock_singleton c u b hu
    have hdeq : degToBlock c a (c u) = degToBlock c b (c u) := heq a b hab (c u)
    rw [hda, hdb, adj_symm a u, adj_symm b u] at hdeq
    cases ha : adj u a <;> cases hb : adj u b
    · rfl
    · rw [ha, hb] at hdeq; exact Nat.noConfusion hdeq
    · rw [ha, hb] at hdeq; exact Nat.noConfusion hdeq
    · rfl
  have hxle := hammingDist_le_three x u
  have hyle := hammingDist_le_three y u
  match hdx : hammingDist x u, hdy : hammingDist y u with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 3, 3 => rfl
  | 0, n + 1 =>
    have hxu : x = u := (hammingDist_eq_zero_iff x u).mp hdx
    have hyu : y = u := huniq y (hxy.symm.trans (hxu ▸ rfl))
    have hy0 : hammingDist y u = 0 := (hammingDist_eq_zero_iff y u).mpr hyu
    rw [hdy] at hy0; exact Nat.noConfusion hy0
  | n + 1, 0 =>
    have hyu : y = u := (hammingDist_eq_zero_iff y u).mp hdy
    have hxu : x = u := huniq x (hxy.trans (hyu ▸ rfl))
    have hx0 : hammingDist x u = 0 := (hammingDist_eq_zero_iff x u).mpr hxu
    rw [hdx] at hx0; exact Nat.noConfusion hx0
  | 1, 2 =>
    have hax : adj u x = true := (adj_symm x u) ▸ (hammingDist_eq_one_iff_adj x u).mp hdx
    have hay : adj u y = true := (hN1_union x y hxy).symm.trans hax
    have hy1 : hammingDist y u = 1 := (hammingDist_eq_one_iff_adj y u).mpr ((adj_symm u y) ▸ hay)
    rw [hdy] at hy1; exact absurd hy1 (by decide)
  | 1, 3 =>
    have hax : adj u x = true := (adj_symm x u) ▸ (hammingDist_eq_one_iff_adj x u).mp hdx
    have hay : adj u y = true := (hN1_union x y hxy).symm.trans hax
    have hy1 : hammingDist y u = 1 := (hammingDist_eq_one_iff_adj y u).mpr ((adj_symm u y) ▸ hay)
    rw [hdy] at hy1; exact absurd hy1 (by decide)
  | 2, 1 =>
    have hay : adj u y = true := (adj_symm y u) ▸ (hammingDist_eq_one_iff_adj y u).mp hdy
    have hax : adj u x = true := (hN1_union x y hxy).trans hay
    have hx1 : hammingDist x u = 1 := (hammingDist_eq_one_iff_adj x u).mpr ((adj_symm u x) ▸ hax)
    rw [hdx] at hx1; exact absurd hx1 (by decide)
  | 3, 1 =>
    have hay : adj u y = true := (adj_symm y u) ▸ (hammingDist_eq_one_iff_adj y u).mp hdy
    have hax : adj u x = true := (hN1_union x y hxy).trans hay
    have hx1 : hammingDist x u = 1 := (hammingDist_eq_one_iff_adj x u).mpr ((adj_symm u x) ▸ hax)
    rw [hdx] at hx1; exact absurd hx1 (by decide)
  | 2, 3 =>
    have hdn := degToSet_eq_of_same_color c heq (adj u) hN1_union x y hxy
    rw [(degToN1_of_dist u x).1 hdx, (degToN1_of_dist u y).2 hdy] at hdn
    exact absurd hdn (by decide)
  | 3, 2 =>
    have hdn := degToSet_eq_of_same_color c heq (adj u) hN1_union x y hxy
    rw [(degToN1_of_dist u x).2 hdx, (degToN1_of_dist u y).1 hdy] at hdn
    exact absurd hdn (by decide)
  | n + 4, _ => rw [hdx] at hxle; exact absurd hxle (by
      have : 4 ≤ n + 4 := Nat.le_add_left 4 n
      intro h; exact absurd (Nat.le_trans this h) (by decide))
  | _, n + 4 => rw [hdy] at hyle; exact absurd hyle (by
      have : 4 ≤ n + 4 := Nat.le_add_left 4 n
      intro h; exact absurd (Nat.le_trans this h) (by decide))

theorem biShell_union (c : Vert → Nat) (heq : IsEquitable c)
    (u v : Vert) (hu : blockSize c (c u) = 1) (hv : blockSize c (c v) = 1)
    (i j : Nat) :
    IsUnionOfBlocks c (fun x => (hammingDist x u == i) && (hammingDist x v == j)) := by
  intro x y hxy
  dsimp only
  rw [singleton_shell_invariance c heq u hu x y hxy,
      singleton_shell_invariance c heq v hv x y hxy]

theorem three_div_transfer (c : Vert → Nat) (heq : IsEquitable c)
    (S : Vert → Bool) (hU : IsUnionOfBlocks c S)
    (hS3 : ∀ z : Vert, S z = true → 3 ∣ blockSize c (c z))
    (x : Vert) (hdeg : degToSet x S = 1 ∨ degToSet x S = 2) :
    3 ∣ blockSize c (c x) := by
  rw [degToSet_eq_sum_colorsIn c S hU x] at hdeg
  match exists_term_one_or_two_of_sum_one_or_two (fun k => degToBlock c x k) (colorsIn c S) hdeg with
  | ⟨k, hkmem, hdk⟩ =>
    have hklist : k ∈ (allVerts.filter S).map c := (mem_dedupNat_iff k _).mp hkmem
    match exists_of_mem_map c hklist with
    | ⟨y, hyfilt, hcy⟩ =>
      have hsy : S y = true := ((mem_filter_iff S allVerts y).mp hyfilt).2
      rw [← hcy] at hdk
      exact dvd_three_of_mul_eq_one_or_two (equitable_double_counting c heq x y) (hS3 y hsy) hdk

theorem shell_size_three_indivisible (c : Vert → Nat)
    (S : Vert → Bool) (hU : IsUnionOfBlocks c S)
    (hsz3 : countVerts S = 3)
    (hno1 : ∀ z : Vert, S z = true → blockSize c (c z) ≠ 1)
    (x : Vert) (hsx : S x = true) :
    blockSize c (c x) = 3 := by
  have hle : blockSize c (c x) ≤ countVerts S := by
    unfold blockSize
    exact countVerts_le_of_imp _ _ (fun w hcw => by
      have heq : c w = c x := of_decide_eq_true hcw
      exact (hU w x heq).trans hsx)
  rw [hsz3] at hle
  have hpos := blockSize_pos c x
  have hne1 := hno1 x hsx
  match hbx : blockSize c (c x) with
  | 0 => rw [hbx] at hpos; exact absurd hpos (by decide)
  | 1 => exact absurd hbx hne1
  | 3 => rfl
  | 2 =>
    have hsp := countList_split S (fun w => decide (c w = c x)) allVerts
    have hpart1 : countList (fun w => S w && decide (c w = c x)) allVerts = 2 := by
      have hcg : countList (fun w => S w && decide (c w = c x)) allVerts = blockSize c (c x) := by
        unfold blockSize countVerts
        exact countList_congr allVerts (fun w _ => by
          cases hcw : decide (c w = c x)
          · cases S w <;> rfl
          · have heq : c w = c x := of_decide_eq_true hcw
            rw [(hU w x heq).trans hsx]; rfl)
      rw [hcg, hbx]
    have hpart2 : countList (fun w => S w && !decide (c w = c x)) allVerts = 1 := by
      have hsz3' : countList S allVerts = 3 := hsz3
      have h3 : 3 = 2 + countList (fun w => S w && !decide (c w = c x)) allVerts := by
        rw [← hsz3', ← hpart1]; exact hsp
      have h3' : 2 + 1 = 2 + countList (fun w => S w && !decide (c w = c x)) allVerts := h3
      exact (nat_add_left_cancel h3').symm
    match exists_mem_of_countList_pos (fun w => S w && !decide (c w = c x)) (xs := allVerts)
        (by rw [hpart2]; exact Nat.succ_pos 0) with
    | ⟨z, _, hsz_ne⟩ =>
      have hsz : S z = true := by
        cases h : S z
        · rw [h] at hsz_ne; exact Bool.noConfusion hsz_ne
        · rfl
      have hcz_ne : c z ≠ c x := by
        intro heq
        rw [hsz, decide_eq_true heq] at hsz_ne
        exact Bool.noConfusion hsz_ne
      have hbz_le : blockSize c (c z) ≤ 1 := by
        unfold blockSize countVerts
        rw [← hpart2]
        exact countList_le_of_imp allVerts (fun w _ hcw => by
            have heq : c w = c z := of_decide_eq_true hcw
            have hsw : S w = true := (hU w z heq).trans hsz
            have hne : c w ≠ c x := fun h => hcz_ne (heq.symm.trans h)
            rw [hsw, decide_eq_false hne]; rfl)
      have hbz_pos := blockSize_pos c z
      have hbz1 : blockSize c (c z) = 1 := Nat.le_antisymm hbz_le hbz_pos
      exact absurd hbz1 (hno1 z hsz)
  | n + 4 =>
    rw [hbx] at hle
    exact absurd (Nat.le_trans (Nat.le_add_left 4 n) hle) (by decide)

/-! ## Section 4: Exact Automorphism Reduction to Representatives (100, 110, 111) -/

def swapBase (a b x : Base) : Base :=
  if x = a then b else if x = b then a else x

def basePairMap (u v x : Base) : Base :=
  let y := swapBase u .b0 x
  let v1 := swapBase u .b0 v
  if v1 = .b0 then y else swapBase v1 .b1 y

def basePairInv (u v y : Base) : Base :=
  let v1 := swapBase u .b0 v
  let x1 := if v1 = .b0 then y else swapBase v1 .b1 y
  swapBase u .b0 x1

theorem basePairInv_left (u v x : Base) : basePairInv u v (basePairMap u v x) = x := by
  cases u <;> cases v <;> cases x <;> rfl

theorem basePairInv_right (u v y : Base) : basePairMap u v (basePairInv u v y) = y := by
  cases u <;> cases v <;> cases y <;> rfl

theorem basePairMap_u (u v : Base) : basePairMap u v u = .b0 := by
  cases u <;> cases v <;> rfl

theorem basePairMap_v_eq (u v : Base) (h : u = v) : basePairMap u v v = .b0 := by
  rw [h]; exact basePairMap_u v v

theorem basePairMap_v_ne (u v : Base) (h : u ≠ v) : basePairMap u v v = .b1 := by
  cases u <;> cases v <;> first | exact absurd rfl h | rfl

theorem basePairMap_eq_iff (u v x y : Base) :
    (basePairMap u v x = basePairMap u v y) ↔ (x = y) := by
  constructor
  · intro h
    have h1 := congrArg (basePairInv u v) h
    rw [basePairInv_left, basePairInv_left] at h1
    exact h1
  · intro h; rw [h]

inductive AxisPerm : Type where
  | p012 | p021 | p102 | p120 | p201 | p210

def applyPerm (p : AxisPerm) (x : Vert) : Vert :=
  match p with
  | .p012 => ⟨x.c0, x.c1, x.c2⟩
  | .p021 => ⟨x.c0, x.c2, x.c1⟩
  | .p102 => ⟨x.c1, x.c0, x.c2⟩
  | .p120 => ⟨x.c1, x.c2, x.c0⟩
  | .p201 => ⟨x.c2, x.c0, x.c1⟩
  | .p210 => ⟨x.c2, x.c1, x.c0⟩

def invPerm : AxisPerm → AxisPerm
  | .p012 => .p012
  | .p021 => .p021
  | .p102 => .p102
  | .p120 => .p201
  | .p201 => .p120
  | .p210 => .p210

theorem applyPerm_inv_left (p : AxisPerm) (x : Vert) :
    applyPerm (invPerm p) (applyPerm p x) = x := by
  cases p <;> cases x <;> rfl

theorem applyPerm_inv_right (p : AxisPerm) (x : Vert) :
    applyPerm p (applyPerm (invPerm p) x) = x := by
  cases p <;> cases x <;> rfl

theorem add3_021 (a b c : Nat) : (a + c) + b = (a + b) + c := by
  rw [Nat.add_assoc, Nat.add_comm c b, ← Nat.add_assoc]

theorem add3_102 (a b c : Nat) : (b + a) + c = (a + b) + c := by
  rw [Nat.add_comm b a]

theorem add3_120 (a b c : Nat) : (b + c) + a = (a + b) + c := by
  rw [Nat.add_comm (b + c) a, ← Nat.add_assoc]

theorem add3_201 (a b c : Nat) : (c + a) + b = (a + b) + c := by
  rw [Nat.add_comm c a, Nat.add_assoc, Nat.add_comm c b, ← Nat.add_assoc]

theorem add3_210 (a b c : Nat) : (c + b) + a = (a + b) + c := by
  rw [Nat.add_comm (c + b) a, Nat.add_comm c b, ← Nat.add_assoc]

theorem applyPerm_dist (p : AxisPerm) (x y : Vert) :
    hammingDist (applyPerm p x) (applyPerm p y) = hammingDist x y := by
  cases p <;> unfold applyPerm hammingDist
  · rfl
  · exact add3_021 _ _ _
  · exact add3_102 _ _ _
  · exact add3_120 _ _ _
  · exact add3_201 _ _ _
  · exact add3_210 _ _ _

def chooseAxisPerm (u v : Vert) : AxisPerm :=
  match decide (u.c0 = v.c0), decide (u.c1 = v.c1), decide (u.c2 = v.c2) with
  | false, true, true => .p012
  | true, false, true => .p102
  | true, true, false => .p201
  | false, false, true => .p012
  | false, true, false => .p021
  | true, false, false => .p120
  | true, true, true => .p012
  | false, false, false => .p012

def autMap (u v x : Vert) : Vert :=
  applyPerm (chooseAxisPerm u v)
    ⟨basePairMap u.c0 v.c0 x.c0, basePairMap u.c1 v.c1 x.c1, basePairMap u.c2 v.c2 x.c2⟩

def autInv (u v y : Vert) : Vert :=
  let z := applyPerm (invPerm (chooseAxisPerm u v)) y
  ⟨basePairInv u.c0 v.c0 z.c0, basePairInv u.c1 v.c1 z.c1, basePairInv u.c2 v.c2 z.c2⟩

theorem autInv_left (u v x : Vert) : autInv u v (autMap u v x) = x := by
  unfold autInv autMap
  rw [applyPerm_inv_left]
  cases x with | mk a b c =>
  dsimp
  rw [basePairInv_left, basePairInv_left, basePairInv_left]

theorem autInv_right (u v y : Vert) : autMap u v (autInv u v y) = y := by
  unfold autMap autInv
  dsimp
  rw [basePairInv_right, basePairInv_right, basePairInv_right]
  exact applyPerm_inv_right _ y

theorem autMap_dist (u v x y : Vert) :
    hammingDist (autMap u v x) (autMap u v y) = hammingDist x y := by
  unfold autMap
  rw [applyPerm_dist]
  unfold hammingDist
  dsimp
  have h0 : (if basePairMap u.c0 v.c0 x.c0 = basePairMap u.c0 v.c0 y.c0 then 0 else 1) =
      (if x.c0 = y.c0 then 0 else 1) := by
    cases hx : decide (x.c0 = y.c0)
    · have hne : x.c0 ≠ y.c0 := of_decide_eq_false hx
      have hne' : basePairMap u.c0 v.c0 x.c0 ≠ basePairMap u.c0 v.c0 y.c0 :=
        fun h => hne ((basePairMap_eq_iff _ _ _ _).mp h)
      rw [ite_neg hne', ite_neg hne]
    · have heq : x.c0 = y.c0 := of_decide_eq_true hx
      rw [heq, ite_pos rfl, ite_pos rfl]
  have h1 : (if basePairMap u.c1 v.c1 x.c1 = basePairMap u.c1 v.c1 y.c1 then 0 else 1) =
      (if x.c1 = y.c1 then 0 else 1) := by
    cases hx : decide (x.c1 = y.c1)
    · have hne : x.c1 ≠ y.c1 := of_decide_eq_false hx
      have hne' : basePairMap u.c1 v.c1 x.c1 ≠ basePairMap u.c1 v.c1 y.c1 :=
        fun h => hne ((basePairMap_eq_iff _ _ _ _).mp h)
      rw [ite_neg hne', ite_neg hne]
    · have heq : x.c1 = y.c1 := of_decide_eq_true hx
      rw [heq, ite_pos rfl, ite_pos rfl]
  have h2 : (if basePairMap u.c2 v.c2 x.c2 = basePairMap u.c2 v.c2 y.c2 then 0 else 1) =
      (if x.c2 = y.c2 then 0 else 1) := by
    cases hx : decide (x.c2 = y.c2)
    · have hne : x.c2 ≠ y.c2 := of_decide_eq_false hx
      have hne' : basePairMap u.c2 v.c2 x.c2 ≠ basePairMap u.c2 v.c2 y.c2 :=
        fun h => hne ((basePairMap_eq_iff _ _ _ _).mp h)
      rw [ite_neg hne', ite_neg hne]
    · have heq : x.c2 = y.c2 := of_decide_eq_true hx
      rw [heq, ite_pos rfl, ite_pos rfl]
  rw [h0, h1, h2]

theorem autMap_adj (u v x y : Vert) : adj (autMap u v x) (autMap u v y) = adj x y := by
  unfold adj
  rw [autMap_dist]

theorem autInv_adj (u v x y : Vert) : adj (autInv u v x) (autInv u v y) = adj x y := by
  rw [← autMap_adj u v (autInv u v x) (autInv u v y), autInv_right, autInv_right]

theorem autMap_u (u v : Vert) : autMap u v u = vert000 := by
  unfold autMap
  rw [basePairMap_u, basePairMap_u, basePairMap_u]
  cases chooseAxisPerm u v <;> rfl

theorem autMap_v_cases (u v : Vert) (hne : u ≠ v) :
    (hammingDist u v = 1 ∧ autMap u v v = vert100) ∨
    (hammingDist u v = 2 ∧ autMap u v v = vert110) ∨
    (hammingDist u v = 3 ∧ autMap u v v = vert111) := by
  cases u with | mk u0 u1 u2 =>
  cases v with | mk v0 v1 v2 =>
  cases h0 : decide (u0 = v0) <;> cases h1 : decide (u1 = v1) <;> cases h2 : decide (u2 = v2)
  · -- all three differ -> d = 3
    have hn0 := of_decide_eq_false h0
    have hn1 := of_decide_eq_false h1
    have hn2 := of_decide_eq_false h2
    right; right
    constructor
    · unfold hammingDist; dsimp; rw [ite_neg hn0, ite_neg hn1, ite_neg hn2]
    · unfold autMap chooseAxisPerm; dsimp
      rw [h0, h1, h2, basePairMap_v_ne _ _ hn0, basePairMap_v_ne _ _ hn1, basePairMap_v_ne _ _ hn2]
      rfl
  · -- c0, c1 differ, c2 eq -> d = 2
    have hn0 := of_decide_eq_false h0
    have hn1 := of_decide_eq_false h1
    have he2 := of_decide_eq_true h2
    right; left
    constructor
    · unfold hammingDist; dsimp; rw [ite_neg hn0, ite_neg hn1, ite_pos he2]
    · unfold autMap chooseAxisPerm; dsimp
      rw [h0, h1, h2, basePairMap_v_ne _ _ hn0, basePairMap_v_ne _ _ hn1, basePairMap_v_eq _ _ he2]
      rfl
  · -- c0, c2 differ, c1 eq -> d = 2
    have hn0 := of_decide_eq_false h0
    have he1 := of_decide_eq_true h1
    have hn2 := of_decide_eq_false h2
    right; left
    constructor
    · unfold hammingDist; dsimp; rw [ite_neg hn0, ite_pos he1, ite_neg hn2]
    · unfold autMap chooseAxisPerm; dsimp
      rw [h0, h1, h2, basePairMap_v_ne _ _ hn0, basePairMap_v_eq _ _ he1, basePairMap_v_ne _ _ hn2]
      rfl
  · -- only c0 differs -> d = 1
    have hn0 := of_decide_eq_false h0
    have he1 := of_decide_eq_true h1
    have he2 := of_decide_eq_true h2
    left
    constructor
    · unfold hammingDist; dsimp; rw [ite_neg hn0, ite_pos he1, ite_pos he2]
    · unfold autMap chooseAxisPerm; dsimp
      rw [h0, h1, h2, basePairMap_v_ne _ _ hn0, basePairMap_v_eq _ _ he1, basePairMap_v_eq _ _ he2]
      rfl
  · -- c1, c2 differ, c0 eq -> d = 2
    have he0 := of_decide_eq_true h0
    have hn1 := of_decide_eq_false h1
    have hn2 := of_decide_eq_false h2
    right; left
    constructor
    · unfold hammingDist; dsimp; rw [ite_pos he0, ite_neg hn1, ite_neg hn2]
    · unfold autMap chooseAxisPerm; dsimp
      rw [h0, h1, h2, basePairMap_v_eq _ _ he0, basePairMap_v_ne _ _ hn1, basePairMap_v_ne _ _ hn2]
      rfl
  · -- only c1 differs -> d = 1
    have he0 := of_decide_eq_true h0
    have hn1 := of_decide_eq_false h1
    have he2 := of_decide_eq_true h2
    left
    constructor
    · unfold hammingDist; dsimp; rw [ite_pos he0, ite_neg hn1, ite_pos he2]
    · unfold autMap chooseAxisPerm; dsimp
      rw [h0, h1, h2, basePairMap_v_eq _ _ he0, basePairMap_v_ne _ _ hn1, basePairMap_v_eq _ _ he2]
      rfl
  · -- only c2 differs -> d = 1
    have he0 := of_decide_eq_true h0
    have he1 := of_decide_eq_true h1
    have hn2 := of_decide_eq_false h2
    left
    constructor
    · unfold hammingDist; dsimp; rw [ite_pos he0, ite_pos he1, ite_neg hn2]
    · unfold autMap chooseAxisPerm; dsimp
      rw [h0, h1, h2, basePairMap_v_eq _ _ he0, basePairMap_v_eq _ _ he1, basePairMap_v_ne _ _ hn2]
      rfl
  · -- all equal -> contradicts u ≠ v
    have he0 := of_decide_eq_true h0
    have he1 := of_decide_eq_true h1
    have he2 := of_decide_eq_true h2
    rw [he0, he1, he2] at hne
    exact absurd rfl hne

theorem countVerts_bij (f g : Vert → Vert)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) (p : Vert → Bool) :
    countVerts (fun x => p (f x)) = countVerts p := by
  unfold countVerts
  apply Nat.le_antisymm
  · exact countList_le_of_inj_into f (fun x => p (f x)) p allVerts allVerts
      nodup_allVerts nodup_allVerts
      (fun x1 x2 _ _ heq => by rw [← hl x1, ← hl x2, heq])
      (fun x _ hpx => ⟨mem_allVerts (f x), hpx⟩)
  · exact countList_le_of_inj_into g p (fun x => p (f x)) allVerts allVerts
      nodup_allVerts nodup_allVerts
      (fun y1 y2 _ _ heq => by rw [← hr y1, ← hr y2, heq])
      (fun y _ hpy => ⟨mem_allVerts (g y), by rw [hr y]; exact hpy⟩)

def transportColor (u v : Vert) (c : Vert → Nat) : Vert → Nat :=
  fun y => c (autInv u v y)

theorem transport_blockSize (u v : Vert) (c : Vert → Nat) (k : Nat) :
    blockSize (transportColor u v c) k = blockSize c k := by
  unfold blockSize transportColor
  exact countVerts_bij (autInv u v) (autMap u v) (autInv_right u v) (autInv_left u v)
    (fun x => decide (c x = k))

theorem transport_degToBlock (u v : Vert) (c : Vert → Nat) (y : Vert) (k : Nat) :
    degToBlock (transportColor u v c) y k = degToBlock c (autInv u v y) k := by
  unfold degToBlock transportColor
  have h1 : countVerts (fun w => adj y w && decide (c (autInv u v w) = k)) =
      countVerts (fun w => adj (autInv u v y) (autInv u v w) && decide (c (autInv u v w) = k)) :=
    countList_congr allVerts (fun w _ => by rw [autInv_adj])
  rw [h1]
  exact countVerts_bij (autInv u v) (autMap u v) (autInv_right u v) (autInv_left u v)
    (fun z => adj (autInv u v y) z && decide (c z = k))

theorem transport_isEquitable (u v : Vert) (c : Vert → Nat) (heq : IsEquitable c) :
    IsEquitable (transportColor u v c) := by
  intro x y hxy k
  rw [transport_degToBlock, transport_degToBlock]
  exact heq (autInv u v x) (autInv u v y) hxy k

theorem transport_countWithBlockSize (u v : Vert) (c : Vert → Nat) (sz : Nat) :
    countVerticesWithBlockSize (transportColor u v c) sz = countVerticesWithBlockSize c sz := by
  unfold countVerticesWithBlockSize
  have h1 : countVerts (fun y => decide (blockSize (transportColor u v c) (transportColor u v c y) = sz)) =
      countVerts (fun y => decide (blockSize c (c (autInv u v y)) = sz)) :=
    countList_congr allVerts (fun y _ => by rw [transport_blockSize]; rfl)
  rw [h1]
  exact countVerts_bij (autInv u v) (autMap u v) (autInv_right u v) (autInv_left u v)
    (fun x => decide (blockSize c (c x) = sz))

theorem transport_countThreeDiv (u v : Vert) (c : Vert → Nat) :
    countThreeDivVertices (transportColor u v c) = countThreeDivVertices c := by
  unfold countThreeDivVertices
  have h1 : countVerts (fun y => decide (blockSize (transportColor u v c) (transportColor u v c y) % 3 = 0)) =
      countVerts (fun y => decide (blockSize c (c (autInv u v y)) % 3 = 0)) :=
    countList_congr allVerts (fun y _ => by rw [transport_blockSize]; rfl)
  rw [h1]
  exact countVerts_bij (autInv u v) (autMap u v) (autInv_right u v) (autInv_left u v)
    (fun x => decide (blockSize c (c x) % 3 = 0))

theorem two_singletons_only (c : Vert → Nat) (u v : Vert) (hne : u ≠ v)
    (hu : blockSize c (c u) = 1) (hv : blockSize c (c v) = 1)
    (h2 : countVerticesWithBlockSize c 1 = 2) :
    ∀ z : Vert, blockSize c (c z) = 1 → z = u ∨ z = v := by
  intro z hz
  cases hzu : decide (z = u)
  · cases hzv : decide (z = v)
    · have hne1 : z ≠ u := of_decide_eq_false hzu
      have hne2 : z ≠ v := of_decide_eq_false hzv
      have hge3 : 3 ≤ countVerticesWithBlockSize c 1 :=
        countList_ge_three_of_ne (fun w => decide (blockSize c (c w) = 1)) nodup_allVerts
          (mem_allVerts u) (mem_allVerts v) (mem_allVerts z)
          hne (fun h => hne1 h.symm) (fun h => hne2 h.symm)
          (decide_eq_true hu) (decide_eq_true hv) (decide_eq_true hz)
      rw [h2] at hge3
      exact absurd hge3 (by decide)
    · exact Or.inr (of_decide_eq_true hzv)
  · exact Or.inl (of_decide_eq_true hzu)

/-! ## Section 5: Case d = 2 (Sharp Bound >= 48) -/

def d2_S13 (x : Vert) : Bool := (hammingDist x vert000 == 1) && (hammingDist x vert110 == 3)
def d2_S31 (x : Vert) : Bool := (hammingDist x vert000 == 3) && (hammingDist x vert110 == 1)
def d2_S23 (x : Vert) : Bool := (hammingDist x vert000 == 2) && (hammingDist x vert110 == 3)
def d2_S32 (x : Vert) : Bool := (hammingDist x vert000 == 3) && (hammingDist x vert110 == 2)
def d2_S22_6 (x : Vert) : Bool :=
  (hammingDist x vert000 == 2) && (hammingDist x vert110 == 2) && (x.c2 != .b0)
def d2_S33 (x : Vert) : Bool := (hammingDist x vert000 == 3) && (hammingDist x vert110 == 3)
def d2_forced (x : Vert) : Bool :=
  d2_S13 x || d2_S31 x || d2_S23 x || d2_S32 x || d2_S22_6 x || d2_S33 x

theorem d2_count_S13 : countVerts d2_S13 = 3 := by decide
theorem d2_count_S31 : countVerts d2_S31 = 3 := by decide
theorem d2_count_forced : countVerts d2_forced = 48 := by decide
theorem d2_S13_ne_uv :
    allVerts.all (fun x => !d2_S13 x || (x != vert000 && x != vert110)) = true := by decide
theorem d2_S31_ne_uv :
    allVerts.all (fun x => !d2_S31 x || (x != vert000 && x != vert110)) = true := by decide
theorem d2_deg_S23 :
    allVerts.all (fun x => !d2_S23 x || (countList d2_S13 (neighbors x) == 1)) = true := by decide
theorem d2_deg_S32 :
    allVerts.all (fun x => !d2_S32 x || (countList d2_S31 (neighbors x) == 1)) = true := by decide
theorem d2_deg_S22_6 :
    allVerts.all (fun x => !d2_S22_6 x || (countList d2_S13 (neighbors x) == 1)) = true := by decide
theorem d2_deg_S33 :
    allVerts.all (fun x => !d2_S33 x || (countList d2_S23 (neighbors x) == 2)) = true := by decide

theorem d2_forty_eight_three_div (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1) (hv : blockSize c (c vert110) = 1)
    (h2 : countVerticesWithBlockSize c 1 = 2) :
    48 ≤ countThreeDivVertices c := by
  have honly := two_singletons_only c vert000 vert110 (by decide) hu hv h2
  have hU13 : IsUnionOfBlocks c d2_S13 := biShell_union c heq vert000 vert110 hu hv 1 3
  have hU31 : IsUnionOfBlocks c d2_S31 := biShell_union c heq vert000 vert110 hu hv 3 1
  have hU23 : IsUnionOfBlocks c d2_S23 := biShell_union c heq vert000 vert110 hu hv 2 3
  have hS13_3 : ∀ z, d2_S13 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have h3 := shell_size_three_indivisible c d2_S13 hU13 d2_count_S13
      (fun w hw h1 => by
        have hcheck := bool_of_imp (forall_verts_of_all d2_S13_ne_uv w) hw
        cases honly w h1 with
        | inl h0 => rw [h0] at hcheck; exact Bool.noConfusion hcheck
        | inr h1 => rw [h1] at hcheck; exact Bool.noConfusion hcheck)
      z hz
    rw [h3]; exact ⟨1, rfl⟩
  have hS31_3 : ∀ z, d2_S31 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have h3 := shell_size_three_indivisible c d2_S31 hU31 d2_count_S31
      (fun w hw h1 => by
        have hcheck := bool_of_imp (forall_verts_of_all d2_S31_ne_uv w) hw
        cases honly w h1 with
        | inl h0 => rw [h0] at hcheck; exact Bool.noConfusion hcheck
        | inr h1 => rw [h1] at hcheck; exact Bool.noConfusion hcheck)
      z hz
    rw [h3]; exact ⟨1, rfl⟩
  have hS23_3 : ∀ z, d2_S23 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d2_S13 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d2_deg_S23 z) hz)
    exact three_div_transfer c heq d2_S13 hU13 hS13_3 z (Or.inl hdeg)
  have hS32_3 : ∀ z, d2_S32 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d2_S31 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d2_deg_S32 z) hz)
    exact three_div_transfer c heq d2_S31 hU31 hS31_3 z (Or.inl hdeg)
  have hS22_3 : ∀ z, d2_S22_6 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d2_S13 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d2_deg_S22_6 z) hz)
    exact three_div_transfer c heq d2_S13 hU13 hS13_3 z (Or.inl hdeg)
  have hS33_3 : ∀ z, d2_S33 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d2_S23 = 2 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d2_deg_S33 z) hz)
    exact three_div_transfer c heq d2_S23 hU23 hS23_3 z (Or.inr hdeg)
  unfold countThreeDivVertices
  rw [← d2_count_forced]
  exact countVerts_le_of_imp _ _ (fun z hfz => by
    have hdvd : 3 ∣ blockSize c (c z) := by
      unfold d2_forced at hfz
      cases h1 : d2_S13 z
      · cases h2 : d2_S31 z
        · cases h3 : d2_S23 z
          · cases h4 : d2_S32 z
            · cases h5 : d2_S22_6 z
              · cases h6 : d2_S33 z
                · rw [h1, h2, h3, h4, h5, h6] at hfz; exact Bool.noConfusion hfz
                · exact hS33_3 z h6
              · exact hS22_3 z h5
            · exact hS32_3 z h4
          · exact hS23_3 z h3
        · exact hS31_3 z h2
      · exact hS13_3 z h1
    exact decide_eq_true (mod_three_eq_zero_of_dvd_le_64 (blockSize_le_64 c (c z)) hdvd))

/-! ## Section 6: Case d = 3 (Sharp Bound >= 54) -/

def d3_S12 (x : Vert) : Bool := (hammingDist x vert000 == 1) && (hammingDist x vert111 == 2)
def d3_S21 (x : Vert) : Bool := (hammingDist x vert000 == 2) && (hammingDist x vert111 == 1)
def d3_S13 (x : Vert) : Bool := (hammingDist x vert000 == 1) && (hammingDist x vert111 == 3)
def d3_S31 (x : Vert) : Bool := (hammingDist x vert000 == 3) && (hammingDist x vert111 == 1)
def d3_S22 (x : Vert) : Bool := (hammingDist x vert000 == 2) && (hammingDist x vert111 == 2)
def d3_S23 (x : Vert) : Bool := (hammingDist x vert000 == 2) && (hammingDist x vert111 == 3)
def d3_S32 (x : Vert) : Bool := (hammingDist x vert000 == 3) && (hammingDist x vert111 == 2)
def d3_forced (x : Vert) : Bool :=
  d3_S12 x || d3_S21 x || d3_S13 x || d3_S31 x || d3_S22 x || d3_S23 x || d3_S32 x

theorem d3_count_S12 : countVerts d3_S12 = 3 := by decide
theorem d3_count_S21 : countVerts d3_S21 = 3 := by decide
theorem d3_count_forced : countVerts d3_forced = 54 := by decide
theorem d3_S12_ne_uv :
    allVerts.all (fun x => !d3_S12 x || (x != vert000 && x != vert111)) = true := by decide
theorem d3_S21_ne_uv :
    allVerts.all (fun x => !d3_S21 x || (x != vert000 && x != vert111)) = true := by decide
theorem d3_deg_S13 :
    allVerts.all (fun x => !d3_S13 x || (countList d3_S12 (neighbors x) == 1)) = true := by decide
theorem d3_deg_S31 :
    allVerts.all (fun x => !d3_S31 x || (countList d3_S21 (neighbors x) == 1)) = true := by decide
theorem d3_deg_S22 :
    allVerts.all (fun x => !d3_S22 x || (countList d3_S12 (neighbors x) == 1)) = true := by decide
theorem d3_deg_S23 :
    allVerts.all (fun x => !d3_S23 x || (countList d3_S13 (neighbors x) == 2)) = true := by decide
theorem d3_deg_S32 :
    allVerts.all (fun x => !d3_S32 x || (countList d3_S31 (neighbors x) == 2)) = true := by decide

theorem d3_fifty_four_three_div (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1) (hv : blockSize c (c vert111) = 1)
    (h2 : countVerticesWithBlockSize c 1 = 2) :
    54 ≤ countThreeDivVertices c := by
  have honly := two_singletons_only c vert000 vert111 (by decide) hu hv h2
  have hU12 : IsUnionOfBlocks c d3_S12 := biShell_union c heq vert000 vert111 hu hv 1 2
  have hU21 : IsUnionOfBlocks c d3_S21 := biShell_union c heq vert000 vert111 hu hv 2 1
  have hU13 : IsUnionOfBlocks c d3_S13 := biShell_union c heq vert000 vert111 hu hv 1 3
  have hU31 : IsUnionOfBlocks c d3_S31 := biShell_union c heq vert000 vert111 hu hv 3 1
  have hS12_3 : ∀ z, d3_S12 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have h3 := shell_size_three_indivisible c d3_S12 hU12 d3_count_S12
      (fun w hw h1 => by
        have hcheck := bool_of_imp (forall_verts_of_all d3_S12_ne_uv w) hw
        cases honly w h1 with
        | inl h0 => rw [h0] at hcheck; exact Bool.noConfusion hcheck
        | inr h1 => rw [h1] at hcheck; exact Bool.noConfusion hcheck)
      z hz
    rw [h3]; exact ⟨1, rfl⟩
  have hS21_3 : ∀ z, d3_S21 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have h3 := shell_size_three_indivisible c d3_S21 hU21 d3_count_S21
      (fun w hw h1 => by
        have hcheck := bool_of_imp (forall_verts_of_all d3_S21_ne_uv w) hw
        cases honly w h1 with
        | inl h0 => rw [h0] at hcheck; exact Bool.noConfusion hcheck
        | inr h1 => rw [h1] at hcheck; exact Bool.noConfusion hcheck)
      z hz
    rw [h3]; exact ⟨1, rfl⟩
  have hS13_3 : ∀ z, d3_S13 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d3_S12 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d3_deg_S13 z) hz)
    exact three_div_transfer c heq d3_S12 hU12 hS12_3 z (Or.inl hdeg)
  have hS31_3 : ∀ z, d3_S31 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d3_S21 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d3_deg_S31 z) hz)
    exact three_div_transfer c heq d3_S21 hU21 hS21_3 z (Or.inl hdeg)
  have hS22_3 : ∀ z, d3_S22 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d3_S12 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d3_deg_S22 z) hz)
    exact three_div_transfer c heq d3_S12 hU12 hS12_3 z (Or.inl hdeg)
  have hS23_3 : ∀ z, d3_S23 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d3_S13 = 2 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d3_deg_S23 z) hz)
    exact three_div_transfer c heq d3_S13 hU13 hS13_3 z (Or.inr hdeg)
  have hS32_3 : ∀ z, d3_S32 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d3_S31 = 2 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d3_deg_S32 z) hz)
    exact three_div_transfer c heq d3_S31 hU31 hS31_3 z (Or.inr hdeg)
  unfold countThreeDivVertices
  rw [← d3_count_forced]
  exact countVerts_le_of_imp _ _ (fun z hfz => by
    have hdvd : 3 ∣ blockSize c (c z) := by
      unfold d3_forced at hfz
      cases h1 : d3_S12 z
      · cases h2 : d3_S21 z
        · cases h3 : d3_S13 z
          · cases h4 : d3_S31 z
            · cases h5 : d3_S22 z
              · cases h6 : d3_S23 z
                · cases h7 : d3_S32 z
                  · rw [h1, h2, h3, h4, h5, h6, h7] at hfz; exact Bool.noConfusion hfz
                  · exact hS32_3 z h7
                · exact hS23_3 z h6
              · exact hS22_3 z h5
            · exact hS31_3 z h4
          · exact hS13_3 z h3
        · exact hS21_3 z h2
      · exact hS12_3 z h1
    exact decide_eq_true (mod_three_eq_zero_of_dvd_le_64 (blockSize_le_64 c (c z)) hdvd))

/-! ## Section 7: Case d = 1 (Exact Equality = 60 via Triangle Non-Splitting Lemma) -/

def d1_S11 (x : Vert) : Bool := (hammingDist x vert000 == 1) && (hammingDist x vert100 == 1)
def d1_S12 (x : Vert) : Bool := (hammingDist x vert000 == 1) && (hammingDist x vert100 == 2)
def d1_S21 (x : Vert) : Bool := (hammingDist x vert000 == 2) && (hammingDist x vert100 == 1)
def d1_S22 (x : Vert) : Bool := (hammingDist x vert000 == 2) && (hammingDist x vert100 == 2)
def d1_S23 (x : Vert) : Bool := (hammingDist x vert000 == 2) && (hammingDist x vert100 == 3)
def d1_S32 (x : Vert) : Bool := (hammingDist x vert000 == 3) && (hammingDist x vert100 == 2)
def d1_S33 (x : Vert) : Bool := (hammingDist x vert000 == 3) && (hammingDist x vert100 == 3)
def d1_forced (x : Vert) : Bool :=
  d1_S12 x || d1_S21 x || d1_S22 x || d1_S23 x || d1_S32 x || d1_S33 x

theorem d1_count_forced : countVerts d1_forced = 60 := by decide
theorem d1_count_S11 : countVerts d1_S11 = 2 := by decide
theorem d1_deg_S23 :
    allVerts.all (fun x => !d1_S23 x || (countList d1_S12 (neighbors x) == 2)) = true := by decide
theorem d1_deg_S32 :
    allVerts.all (fun x => !d1_S32 x || (countList d1_S21 (neighbors x) == 2)) = true := by decide
theorem d1_deg_S22 :
    allVerts.all (fun x => !d1_S22 x || (countList d1_S12 (neighbors x) == 1)) = true := by decide
theorem d1_deg_S33 :
    allVerts.all (fun x => !d1_S33 x || (countList d1_S23 (neighbors x) == 1)) = true := by decide
theorem d1_cover :
    allVerts.all (fun x => d1_forced x || x == vert000 || x == vert100 || d1_S11 x) = true := by decide

/-
  Generic 2-Triangle Non-Splitting Lemma for a fixed coordinate a ∈ {b0, b1}:
  Consider the two disjoint triangles T1(a) = {(a, y, b0) : y ≠ b0} and T2(a) = {(a, b0, z) : z ≠ b0}
  forming shell S(a) = T1(a) ∪ T2(a) (size 6), and their product grid G(a) = {(a, y, z) : y,z ≠ b0}.
  If S(a) and G(a) are unions of blocks, and NO vertex of S(a) ∪ G(a) is a singleton,
  then EVERY vertex of T1(a) has the same color and EVERY vertex of T2(a) has the same color!
-/
def sliceS (a : Base) (x : Vert) : Bool :=
  (x.c0 == a) && (((x.c1 != .b0) && (x.c2 == .b0)) || ((x.c1 == .b0) && (x.c2 != .b0)))

def sliceG (a : Base) (x : Vert) : Bool :=
  (x.c0 == a) && (x.c1 != .b0) && (x.c2 != .b0)

theorem d1_S12_eq_sliceS : ∀ x : Vert, d1_S12 x = sliceS .b0 x := by
  have h : allVerts.all (fun x => d1_S12 x == sliceS .b0 x) = true := by decide
  exact fun x => bool_eq_of_beq (forall_verts_of_all h x)

theorem d1_S21_eq_sliceS : ∀ x : Vert, d1_S21 x = sliceS .b1 x := by
  have h : allVerts.all (fun x => d1_S21 x == sliceS .b1 x) = true := by decide
  exact fun x => bool_eq_of_beq (forall_verts_of_all h x)

theorem d1_S23_eq_sliceG : ∀ x : Vert, d1_S23 x = sliceG .b0 x := by
  have h : allVerts.all (fun x => d1_S23 x == sliceG .b0 x) = true := by decide
  exact fun x => bool_eq_of_beq (forall_verts_of_all h x)

theorem d1_S32_eq_sliceG : ∀ x : Vert, d1_S32 x = sliceG .b1 x := by
  have h : allVerts.all (fun x => d1_S32 x == sliceG .b1 x) = true := by decide
  exact fun x => bool_eq_of_beq (forall_verts_of_all h x)

theorem three_elem_isolated_color (k1 k2 k3 : Nat) (hnot : ¬(k1 = k2 ∧ k2 = k3)) :
    (k1 ≠ k2 ∧ k1 ≠ k3) ∨ (k2 ≠ k1 ∧ k2 ≠ k3) ∨ (k3 ≠ k1 ∧ k3 ≠ k2) := by
  cases h12 : decide (k1 = k2)
  · cases h13 : decide (k1 = k3)
    · exact Or.inl ⟨of_decide_eq_false h12, of_decide_eq_false h13⟩
    · have e13 := of_decide_eq_true h13
      have n12 := of_decide_eq_false h12
      exact Or.inr (Or.inl ⟨fun h => n12 h.symm, fun h => n12 (e13.trans h.symm)⟩)
  · cases h23 : decide (k2 = k3)
    · have e12 := of_decide_eq_true h12
      have n23 := of_decide_eq_false h23
      exact Or.inr (Or.inr ⟨fun h => n23 (e12.symm.trans h.symm), fun h => n23 h.symm⟩)
    · exact absurd ⟨of_decide_eq_true h12, of_decide_eq_true h23⟩ hnot

theorem slice_pair_forces_grid_singleton (c : Vert → Nat) (heq : IsEquitable c) (a : Base)
    (hUS : IsUnionOfBlocks c (sliceS a))
    (hUG : IsUnionOfBlocks c (sliceG a))
    (y0 z0 : Base) (hy0 : y0 ≠ .b0) (hz0 : z0 ≠ .b0)
    (hblock : ∀ x : Vert, c x = c ⟨a, y0, .b0⟩ ↔ x = ⟨a, y0, .b0⟩ ∨ x = ⟨a, .b0, z0⟩) :
    blockSize c (c ⟨a, y0, z0⟩) = 1 := by
  let p : Vert := ⟨a, y0, .b0⟩
  let q : Vert := ⟨a, .b0, z0⟩
  let w : Vert := ⟨a, y0, z0⟩
  have hwp : adj w p = true := by
    cases a <;> cases y0 <;> cases z0 <;>
      first | exact absurd rfl hy0 | exact absurd rfl hz0 | rfl
  have hwq : adj w q = true := by
    cases a <;> cases y0 <;> cases z0 <;>
      first | exact absurd rfl hy0 | exact absurd rfl hz0 | rfl
  have hpq : p ≠ q := fun h => by
    injection h with _ hc1 _
    exact hy0 hc1
  have hdeg_w : 2 ≤ degToBlock c w (c p) := by
    unfold degToBlock countVerts
    exact countList_ge_two_of_ne (fun v => adj w v && decide (c v = c p)) nodup_allVerts
      (mem_allVerts p) (mem_allVerts q) hpq
      (by rw [hwp, decide_eq_true rfl]; rfl)
      (by rw [hwq, decide_eq_true ((hblock q).mpr (Or.inr rfl))]; rfl)
  apply (blockSize_eq_one_iff c w).mpr
  intro w' hcw'
  have hw'G : sliceG a w' = true := by
    have hwG : sliceG a w = true := by
      cases a <;> cases y0 <;> cases z0 <;>
        first | exact absurd rfl hy0 | exact absurd rfl hz0 | rfl
    exact (hUG w' w hcw').trans hwG
  have hdeg_w' : 2 ≤ degToBlock c w' (c p) := by
    rw [heq w' w hcw' (c p)]; exact hdeg_w
  -- Every neighbor of w' in block (c p) is p or q, so w' must be adjacent to both p and q!
  match exists_two_of_countList_ge_two (fun v => adj w' v && decide (c v = c p)) nodup_allVerts hdeg_w' with
  | ⟨u1, u2, _, _, hu12, h1, h2⟩ =>
    have hu1_adj : adj w' u1 = true := by
      cases hadj : adj w' u1
      · rw [hadj] at h1; exact Bool.noConfusion h1
      · rfl
    have hu1_c : c u1 = c p := by
      cases hc1 : decide (c u1 = c p)
      · rw [hc1] at h1; cases ha : adj w' u1 <;> (rw [ha] at h1; exact Bool.noConfusion h1)
      · exact of_decide_eq_true hc1
    have hu2_adj : adj w' u2 = true := by
      cases hadj : adj w' u2
      · rw [hadj] at h2; exact Bool.noConfusion h2
      · rfl
    have hu2_c : c u2 = c p := by
      cases hc2 : decide (c u2 = c p)
      · rw [hc2] at h2; cases ha : adj w' u2 <;> (rw [ha] at h2; exact Bool.noConfusion h2)
      · exact of_decide_eq_true hc2
    have hboth : adj w' p = true ∧ adj w' q = true := by
      cases (hblock u1).mp hu1_c with
      | inl h1p =>
        cases (hblock u2).mp hu2_c with
        | inl h2p => exact absurd (h1p.trans h2p.symm) hu12
        | inr h2q => exact ⟨by change adj w' ⟨a, y0, .b0⟩ = true; rw [← h1p]; exact hu1_adj,
                            by change adj w' ⟨a, .b0, z0⟩ = true; rw [← h2q]; exact hu2_adj⟩
      | inr h1q =>
        cases (hblock u2).mp hu2_c with
        | inl h2p => exact ⟨by change adj w' ⟨a, y0, .b0⟩ = true; rw [← h2p]; exact hu2_adj,
                            by change adj w' ⟨a, .b0, z0⟩ = true; rw [← h1q]; exact hu1_adj⟩
        | inr h2q => exact absurd (h1q.trans h2q.symm) hu12
    -- Unique vertex in sliceG a adjacent to both p and q is w!
    have huniq_pq : allVerts.all (fun x =>
        !sliceG a x || !adj x ⟨a, y0, .b0⟩ || !adj x ⟨a, .b0, z0⟩ || decide (x = ⟨a, y0, z0⟩)) = true := by
      cases a <;> cases y0 <;> cases z0 <;>
        first | exact absurd rfl hy0 | exact absurd rfl hz0 | decide
    have hchk := forall_verts_of_all huniq_pq w'
    rw [hw'G, hboth.1, hboth.2] at hchk
    exact of_decide_eq_true hchk

theorem slice_isolated_t1_impossible (c : Vert → Nat) (heq : IsEquitable c) (a : Base)
    (hUS : IsUnionOfBlocks c (sliceS a))
    (hUG : IsUnionOfBlocks c (sliceG a))
    (hno1S : ∀ x, sliceS a x = true → blockSize c (c x) ≠ 1)
    (hno1G : ∀ x, sliceG a x = true → blockSize c (c x) ≠ 1)
    (y0 : Base) (hy0 : y0 ≠ .b0)
    (hiso : ∀ y : Base, y ≠ .b0 → y ≠ y0 → c ⟨a, y, .b0⟩ ≠ c ⟨a, y0, .b0⟩) :
    False := by
  let p : Vert := ⟨a, y0, .b0⟩
  have hpS : sliceS a p = true := by
    cases a <;> cases y0 <;> first | exact absurd rfl hy0 | rfl
  -- Step 1: p has 0 neighbors in its own block!
  have hdeg0 : degToBlock c p (c p) = 0 := by
    apply countList_eq_zero_of_all_false
    intro x _
    cases hcx : decide (c x = c p)
    · cases adj p x <;> rfl
    · have heqc : c x = c p := of_decide_eq_true hcx
      have hxS : sliceS a x = true := (hUS x p heqc).trans hpS
      -- Every vertex in sliceS a adjacent to p has form ⟨a, y, .b0⟩ with y ≠ .b0, y ≠ y0
      cases hadj : adj p x
      · rfl
      · have hform : x.c0 = a ∧ x.c2 = .b0 ∧ x.c1 ≠ .b0 ∧ x.c1 ≠ y0 := by
          cases a <;> cases y0 <;> cases x with | mk x0 x1 x2 =>
          cases x0 <;> cases x1 <;> cases x2 <;>
            first | exact absurd rfl hy0
                  | exact Bool.noConfusion hxS
                  | exact Bool.noConfusion hadj
                  | exact ⟨rfl, rfl, by decide, by decide⟩
        have hx_eq : x = ⟨a, x.c1, .b0⟩ := by
          cases x with | mk x0 x1 x2 =>
          dsimp at hform
          rw [hform.1, hform.2.1]
        rw [hx_eq] at heqc
        exact absurd heqc (hiso x.c1 hform.2.2.1 hform.2.2.2)
  -- Step 2: Check which vertices of T2(a) have color c p.
  -- At most one can (since any two distinct vertices of T2(a) are adjacent!),
  -- and at least one must (otherwise blockSize c (c p) = 1!).
  have ht2_at_most_one : ∀ z1 z2 : Base, z1 ≠ .b0 → z2 ≠ .b0 →
      c ⟨a, .b0, z1⟩ = c p → c ⟨a, .b0, z2⟩ = c p → z1 = z2 := by
    intro z1 z2 hz1 hz2 h1 h2
    cases hzeq : decide (z1 = z2)
    · have hne : z1 ≠ z2 := of_decide_eq_false hzeq
      have hadj12 : adj ⟨a, .b0, z1⟩ ⟨a, .b0, z2⟩ = true := by
        cases a <;> cases z1 <;> cases z2 <;>
          first | exact absurd rfl hne | rfl
      have hpos : 0 < degToBlock c ⟨a, .b0, z1⟩ (c p) :=
        countVerts_pos_of_mem (fun v => adj ⟨a, .b0, z1⟩ v && decide (c v = c p)) ⟨a, .b0, z2⟩
          (by rw [hadj12, decide_eq_true h2]; rfl)
      rw [heq ⟨a, .b0, z1⟩ p h1 (c p), hdeg0] at hpos
      exact absurd hpos (by decide)
    · exact of_decide_eq_true hzeq
  -- Does any z0 ∈ {b1, b2, b3} satisfy c ⟨a, b0, z0⟩ = c p?
  have hex_t2 : ∃ z0 : Base, z0 ≠ .b0 ∧ c ⟨a, .b0, z0⟩ = c p := by
    cases h1 : decide (c ⟨a, .b0, .b1⟩ = c p)
    · cases h2 : decide (c ⟨a, .b0, .b2⟩ = c p)
      · cases h3 : decide (c ⟨a, .b0, .b3⟩ = c p)
        · -- None of T2(a) has color c p -> {p} is a singleton block!
          have hp1 : blockSize c (c p) = 1 := by
            apply (blockSize_eq_one_iff c p).mpr
            intro x hcx
            have hxS : sliceS a x = true := (hUS x p hcx).trans hpS
            cases x with | mk x0 x1 x2 =>
            cases hx0 : decide (x0 = a)
            · have hne0 := of_decide_eq_false hx0
              unfold sliceS at hxS
              have hbf : (x0 == a) = false := by
                cases x0 <;> cases a <;> first | exact absurd rfl hne0 | rfl
              rw [hbf] at hxS; exact Bool.noConfusion hxS
            · have he0 := of_decide_eq_true hx0
              rw [he0] at hxS hcx ⊢
              cases x1 <;> cases x2
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · exact absurd hcx (of_decide_eq_false h1)
              · exact absurd hcx (of_decide_eq_false h2)
              · exact absurd hcx (of_decide_eq_false h3)
              · cases hyeq : decide (Base.b1 = y0)
                · exact absurd hcx (hiso .b1 (by decide) (of_decide_eq_false hyeq))
                · rw [of_decide_eq_true hyeq]
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · cases hyeq : decide (Base.b2 = y0)
                · exact absurd hcx (hiso .b2 (by decide) (of_decide_eq_false hyeq))
                · rw [of_decide_eq_true hyeq]
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · cases hyeq : decide (Base.b3 = y0)
                · exact absurd hcx (hiso .b3 (by decide) (of_decide_eq_false hyeq))
                · rw [of_decide_eq_true hyeq]
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
              · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          exact absurd hp1 (hno1S p hpS)
        · exact ⟨.b3, by decide, of_decide_eq_true h3⟩
      · exact ⟨.b2, by decide, of_decide_eq_true h2⟩
    · exact ⟨.b1, by decide, of_decide_eq_true h1⟩
  match hex_t2 with
  | ⟨z0, hz0, hcz0⟩ =>
    have hblock : ∀ x : Vert, c x = c p ↔ x = p ∨ x = ⟨a, .b0, z0⟩ := by
      intro x
      constructor
      · intro hcx
        have hxS : sliceS a x = true := (hUS x p hcx).trans hpS
        cases x with | mk x0 x1 x2 =>
        cases hx0 : decide (x0 = a)
        · have hne0 := of_decide_eq_false hx0
          unfold sliceS at hxS
          have hbf : (x0 == a) = false := by
            cases x0 <;> cases a <;> first | exact absurd rfl hne0 | rfl
          rw [hbf] at hxS; exact Bool.noConfusion hxS
        · have he0 := of_decide_eq_true hx0
          rw [he0] at hxS hcx ⊢
          cases x1 <;> cases x2
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · exact Or.inr (by rw [ht2_at_most_one .b1 z0 (by decide) hz0 hcx hcz0])
          · exact Or.inr (by rw [ht2_at_most_one .b2 z0 (by decide) hz0 hcx hcz0])
          · exact Or.inr (by rw [ht2_at_most_one .b3 z0 (by decide) hz0 hcx hcz0])
          · cases hyeq : decide (Base.b1 = y0)
            · exact absurd hcx (hiso .b1 (by decide) (of_decide_eq_false hyeq))
            · exact Or.inl (by rw [of_decide_eq_true hyeq])
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · cases hyeq : decide (Base.b2 = y0)
            · exact absurd hcx (hiso .b2 (by decide) (of_decide_eq_false hyeq))
            · exact Or.inl (by rw [of_decide_eq_true hyeq])
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · cases hyeq : decide (Base.b3 = y0)
            · exact absurd hcx (hiso .b3 (by decide) (of_decide_eq_false hyeq))
            · exact Or.inl (by rw [of_decide_eq_true hyeq])
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
          · unfold sliceS at hxS; cases a <;> exact Bool.noConfusion hxS
      · intro hor
        cases hor with
        | inl h => rw [h]
        | inr h => rw [h]; exact hcz0
    have hw1 := slice_pair_forces_grid_singleton c heq a hUS hUG y0 z0 hy0 hz0 hblock
    have hwG : sliceG a ⟨a, y0, z0⟩ = true := by
      cases a <;> cases y0 <;> cases z0 <;>
        first | exact absurd rfl hy0 | exact absurd rfl hz0 | rfl
    exact hno1G ⟨a, y0, z0⟩ hwG hw1

theorem slice_t1_monochrome (c : Vert → Nat) (heq : IsEquitable c) (a : Base)
    (hUS : IsUnionOfBlocks c (sliceS a))
    (hUG : IsUnionOfBlocks c (sliceG a))
    (hno1S : ∀ x, sliceS a x = true → blockSize c (c x) ≠ 1)
    (hno1G : ∀ x, sliceG a x = true → blockSize c (c x) ≠ 1) :
    c ⟨a, .b1, .b0⟩ = c ⟨a, .b2, .b0⟩ ∧ c ⟨a, .b2, .b0⟩ = c ⟨a, .b3, .b0⟩ := by
  cases h12 : decide (c ⟨a, .b1, .b0⟩ = c ⟨a, .b2, .b0⟩)
  · cases h23 : decide (c ⟨a, .b2, .b0⟩ = c ⟨a, .b3, .b0⟩)
    · have hnot : ¬(c ⟨a, .b1, .b0⟩ = c ⟨a, .b2, .b0⟩ ∧ c ⟨a, .b2, .b0⟩ = c ⟨a, .b3, .b0⟩) :=
        fun h => of_decide_eq_false h12 h.1
      cases three_elem_isolated_color _ _ _ hnot with
      | inl hi =>
        exact False.elim (slice_isolated_t1_impossible c heq a hUS hUG hno1S hno1G .b1 (by decide)
          (fun y hy hne => by
            cases y
            · exact absurd rfl hy
            · exact absurd rfl hne
            · exact fun h => hi.1 h.symm
            · exact fun h => hi.2 h.symm))
      | inr hor =>
        cases hor with
        | inl hi =>
          exact False.elim (slice_isolated_t1_impossible c heq a hUS hUG hno1S hno1G .b2 (by decide)
            (fun y hy hne => by
              cases y
              · exact absurd rfl hy
              · exact fun h => hi.1 h.symm
              · exact absurd rfl hne
              · exact fun h => hi.2 h.symm))
        | inr hi =>
          exact False.elim (slice_isolated_t1_impossible c heq a hUS hUG hno1S hno1G .b3 (by decide)
            (fun y hy hne => by
              cases y
              · exact absurd rfl hy
              · exact fun h => hi.1 h.symm
              · exact fun h => hi.2 h.symm
              · exact absurd rfl hne))
    · have hnot : ¬(c ⟨a, .b1, .b0⟩ = c ⟨a, .b2, .b0⟩ ∧ c ⟨a, .b2, .b0⟩ = c ⟨a, .b3, .b0⟩) :=
        fun h => of_decide_eq_false h12 h.1
      have e23 := of_decide_eq_true h23
      have n12 := of_decide_eq_false h12
      exact False.elim (slice_isolated_t1_impossible c heq a hUS hUG hno1S hno1G .b1 (by decide)
        (fun y hy hne => by
          cases y
          · exact absurd rfl hy
          · exact absurd rfl hne
          · exact fun h => n12 h.symm
          · exact fun h => n12 (h.symm.trans e23.symm)))
  · cases h23 : decide (c ⟨a, .b2, .b0⟩ = c ⟨a, .b3, .b0⟩)
    · have e12 := of_decide_eq_true h12
      have n23 := of_decide_eq_false h23
      exact False.elim (slice_isolated_t1_impossible c heq a hUS hUG hno1S hno1G .b3 (by decide)
        (fun y hy hne => by
          cases y
          · exact absurd rfl hy
          · exact fun h => n23 (e12.symm.trans h)
          · exact fun h => n23 h
          · exact absurd rfl hne))
    · exact ⟨of_decide_eq_true h12, of_decide_eq_true h23⟩

theorem slice_t2_monochrome (c : Vert → Nat) (heq : IsEquitable c) (a : Base)
    (hUS : IsUnionOfBlocks c (sliceS a))
    (hUG : IsUnionOfBlocks c (sliceG a))
    (hno1S : ∀ x, sliceS a x = true → blockSize c (c x) ≠ 1)
    (hno1G : ∀ x, sliceG a x = true → blockSize c (c x) ≠ 1) :
    c ⟨a, .b0, .b1⟩ = c ⟨a, .b0, .b2⟩ ∧ c ⟨a, .b0, .b2⟩ = c ⟨a, .b0, .b3⟩ := by
  -- Swap coordinates c1 and c2 via axis permutation p021!
  let c' : Vert → Nat := fun x => c (applyPerm .p021 x)
  have heq' : IsEquitable c' := by
    intro u v huv k
    have hdeg : ∀ w, degToBlock c' w k = degToBlock c (applyPerm .p021 w) k := fun w => by
      unfold degToBlock c'
      have h1 : countVerts (fun z => adj w z && decide (c (applyPerm .p021 z) = k)) =
          countVerts (fun z => adj (applyPerm .p021 w) (applyPerm .p021 z) &&
            decide (c (applyPerm .p021 z) = k)) := by
        unfold countVerts
        exact countList_congr allVerts (fun z _ => by unfold adj; rw [applyPerm_dist])
      rw [h1]
      exact countVerts_bij (applyPerm .p021) (applyPerm .p021)
        (applyPerm_inv_left .p021) (applyPerm_inv_right .p021)
        (fun z => adj (applyPerm .p021 w) z && decide (c z = k))
    rw [hdeg u, hdeg v]
    exact heq (applyPerm .p021 u) (applyPerm .p021 v) huv k
  have hbs' : ∀ k, blockSize c' k = blockSize c k := fun k =>
    countVerts_bij (applyPerm .p021) (applyPerm .p021)
      (applyPerm_inv_left .p021) (applyPerm_inv_right .p021) (fun z => decide (c z = k))
  have hs_inv : ∀ x, sliceS a (applyPerm .p021 x) = sliceS a x := fun x => by
    cases a <;> cases x with | mk x0 x1 x2 =>
    cases x0 <;> cases x1 <;> cases x2 <;> rfl
  have hg_inv : ∀ x, sliceG a (applyPerm .p021 x) = sliceG a x := fun x => by
    cases a <;> cases x with | mk x0 x1 x2 =>
    cases x0 <;> cases x1 <;> cases x2 <;> rfl
  have hUS' : IsUnionOfBlocks c' (sliceS a) := fun x y hxy => by
    rw [← hs_inv x, ← hs_inv y]; exact hUS _ _ hxy
  have hUG' : IsUnionOfBlocks c' (sliceG a) := fun x y hxy => by
    rw [← hg_inv x, ← hg_inv y]; exact hUG _ _ hxy
  have hno1S' : ∀ x, sliceS a x = true → blockSize c' (c' x) ≠ 1 := fun x hx => by
    rw [hbs']; exact hno1S (applyPerm .p021 x) (by rw [hs_inv]; exact hx)
  have hno1G' : ∀ x, sliceG a x = true → blockSize c' (c' x) ≠ 1 := fun x hx => by
    rw [hbs']; exact hno1G (applyPerm .p021 x) (by rw [hg_inv]; exact hx)
  exact slice_t1_monochrome c' heq' a hUS' hUG' hno1S' hno1G'

theorem slice_three_div (c : Vert → Nat) (heq : IsEquitable c) (a : Base)
    (hUS : IsUnionOfBlocks c (sliceS a))
    (hUG : IsUnionOfBlocks c (sliceG a))
    (hno1S : ∀ x, sliceS a x = true → blockSize c (c x) ≠ 1)
    (hno1G : ∀ x, sliceG a x = true → blockSize c (c x) ≠ 1) :
    ∀ x : Vert, sliceS a x = true → 3 ∣ blockSize c (c x) := by
  have ht1 := slice_t1_monochrome c heq a hUS hUG hno1S hno1G
  have ht2 := slice_t2_monochrome c heq a hUS hUG hno1S hno1G
  have hsz_t1 : countVerts (fun x => (x.c0 == a) && (x.c1 != .b0) && (x.c2 == .b0)) = 3 := by
    cases a <;> decide
  have hsz_t2 : countVerts (fun x => (x.c0 == a) && (x.c1 == .b0) && (x.c2 != .b0)) = 3 := by
    cases a <;> decide
  have hsz_s : countVerts (sliceS a) = 6 := by cases a <;> decide
  have ht1_all : ∀ x, ((x.c0 == a) && (x.c1 != .b0) && (x.c2 == .b0)) = true →
      c x = c ⟨a, .b1, .b0⟩ := by
    intro x hx
    cases a <;> cases x with | mk x0 x1 x2 =>
    cases x0 <;> cases x1 <;> cases x2 <;>
      first | exact Bool.noConfusion hx
            | rfl
            | exact ht1.1.symm
            | exact (ht1.1.trans ht1.2).symm
  have ht2_all : ∀ x, ((x.c0 == a) && (x.c1 == .b0) && (x.c2 != .b0)) = true →
      c x = c ⟨a, .b0, .b1⟩ := by
    intro x hx
    cases a <;> cases x with | mk x0 x1 x2 =>
    cases x0 <;> cases x1 <;> cases x2 <;>
      first | exact Bool.noConfusion hx
            | rfl
            | exact ht2.1.symm
            | exact (ht2.1.trans ht2.2).symm
  intro x hxS
  have hmem : ((x.c0 == a) && (x.c1 != .b0) && (x.c2 == .b0)) = true ∨
      ((x.c0 == a) && (x.c1 == .b0) && (x.c2 != .b0)) = true := by
    cases a <;> cases x with | mk x0 x1 x2 =>
    cases x0 <;> cases x1 <;> cases x2 <;>
      first | exact Bool.noConfusion hxS | exact Or.inl rfl | exact Or.inr rfl
  cases hsame : decide (c ⟨a, .b1, .b0⟩ = c ⟨a, .b0, .b1⟩)
  · -- T1 and T2 have different colors -> blockSize is 3!
    have hne := of_decide_eq_false hsame
    cases hmem with
    | inl h1 =>
      have hcx : c x = c ⟨a, .b1, .b0⟩ := ht1_all x h1
      have hbs3 : blockSize c (c x) = 3 := by
        rw [hcx, ← hsz_t1]
        unfold blockSize countVerts
        exact countList_congr allVerts (fun w _ => by
          cases hw : ((w.c0 == a) && (w.c1 != .b0) && (w.c2 == .b0))
          · cases hcw : decide (c w = c ⟨a, .b1, .b0⟩)
            · rfl
            · have heqw : c w = c ⟨a, .b1, .b0⟩ := of_decide_eq_true hcw
              have hwS : sliceS a w = true := (hUS w ⟨a, .b1, .b0⟩ heqw).trans
                (by cases a <;> rfl)
              have hw2 : ((w.c0 == a) && (w.c1 == .b0) && (w.c2 != .b0)) = true := by
                cases a <;> cases w with | mk w0 w1 w2 =>
                cases w0 <;> cases w1 <;> cases w2 <;>
                  first | exact Bool.noConfusion hwS | exact Bool.noConfusion hw | rfl
              exact absurd (heqw.symm.trans (ht2_all w hw2)) hne
          · exact decide_eq_true (ht1_all w hw))
      rw [hbs3]; exact ⟨1, rfl⟩
    | inr h2 =>
      have hcx : c x = c ⟨a, .b0, .b1⟩ := ht2_all x h2
      have hbs3 : blockSize c (c x) = 3 := by
        rw [hcx, ← hsz_t2]
        unfold blockSize countVerts
        exact countList_congr allVerts (fun w _ => by
          cases hw : ((w.c0 == a) && (w.c1 == .b0) && (w.c2 != .b0))
          · cases hcw : decide (c w = c ⟨a, .b0, .b1⟩)
            · rfl
            · have heqw : c w = c ⟨a, .b0, .b1⟩ := of_decide_eq_true hcw
              have hwS : sliceS a w = true := (hUS w ⟨a, .b0, .b1⟩ heqw).trans
                (by cases a <;> rfl)
              have hw1 : ((w.c0 == a) && (w.c1 != .b0) && (w.c2 == .b0)) = true := by
                cases a <;> cases w with | mk w0 w1 w2 =>
                cases w0 <;> cases w1 <;> cases w2 <;>
                  first | exact Bool.noConfusion hwS | exact Bool.noConfusion hw | rfl
              exact absurd ((ht1_all w hw1).symm.trans heqw) hne
          · exact decide_eq_true (ht2_all w hw))
      rw [hbs3]; exact ⟨1, rfl⟩
  · -- T1 and T2 have the same color -> entire sliceS a is one 6-block!
    have heq12 := of_decide_eq_true hsame
    have hcx : c x = c ⟨a, .b1, .b0⟩ := by
      cases hmem with
      | inl h1 => exact ht1_all x h1
      | inr h2 => exact (ht2_all x h2).trans heq12.symm
    have hbs6 : blockSize c (c x) = 6 := by
      rw [hcx, ← hsz_s]
      unfold blockSize countVerts
      exact countList_congr allVerts (fun w _ => by
        cases hw : sliceS a w
        · cases hcw : decide (c w = c ⟨a, .b1, .b0⟩)
          · rfl
          · have hwS : sliceS a w = true :=
              (hUS w ⟨a, .b1, .b0⟩ (of_decide_eq_true hcw)).trans (by cases a <;> rfl)
            rw [hw] at hwS; exact Bool.noConfusion hwS
        · have hwmem : ((w.c0 == a) && (w.c1 != .b0) && (w.c2 == .b0)) = true ∨
              ((w.c0 == a) && (w.c1 == .b0) && (w.c2 != .b0)) = true := by
            cases a <;> cases w with | mk w0 w1 w2 =>
            cases w0 <;> cases w1 <;> cases w2 <;>
              first | exact Bool.noConfusion hw | exact Or.inl rfl | exact Or.inr rfl
          cases hwmem with
          | inl h1 => exact decide_eq_true (ht1_all w h1)
          | inr h2 => exact decide_eq_true ((ht2_all w h2).trans heq12.symm))
    rw [hbs6]; exact ⟨2, rfl⟩

theorem d1_exact_sixty_three_div (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1) (hv : blockSize c (c vert100) = 1)
    (h2 : countVerticesWithBlockSize c 1 = 2) :
    countThreeDivVertices c = 60 := by
  have honly := two_singletons_only c vert000 vert100 (by decide) hu hv h2
  have hU12 : IsUnionOfBlocks c d1_S12 := biShell_union c heq vert000 vert100 hu hv 1 2
  have hU21 : IsUnionOfBlocks c d1_S21 := biShell_union c heq vert000 vert100 hu hv 2 1
  have hU23 : IsUnionOfBlocks c d1_S23 := biShell_union c heq vert000 vert100 hu hv 2 3
  have hU32 : IsUnionOfBlocks c d1_S32 := biShell_union c heq vert000 vert100 hu hv 3 2
  have hU11 : IsUnionOfBlocks c d1_S11 := biShell_union c heq vert000 vert100 hu hv 1 1
  have hS12_3 : ∀ z, d1_S12 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    rw [d1_S12_eq_sliceS z] at hz
    exact slice_three_div c heq .b0
      (fun x y hxy => by rw [← d1_S12_eq_sliceS, ← d1_S12_eq_sliceS]; exact hU12 x y hxy)
      (fun x y hxy => by rw [← d1_S23_eq_sliceG, ← d1_S23_eq_sliceG]; exact hU23 x y hxy)
      (fun w hw h1 => by
        cases honly w h1 with
        | inl h0 => rw [h0] at hw; exact Bool.noConfusion hw
        | inr h1 => rw [h1] at hw; exact Bool.noConfusion hw)
      (fun w hw h1 => by
        cases honly w h1 with
        | inl h0 => rw [h0] at hw; exact Bool.noConfusion hw
        | inr h1 => rw [h1] at hw; exact Bool.noConfusion hw)
      z hz
  have hS21_3 : ∀ z, d1_S21 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    rw [d1_S21_eq_sliceS z] at hz
    exact slice_three_div c heq .b1
      (fun x y hxy => by rw [← d1_S21_eq_sliceS, ← d1_S21_eq_sliceS]; exact hU21 x y hxy)
      (fun x y hxy => by rw [← d1_S32_eq_sliceG, ← d1_S32_eq_sliceG]; exact hU32 x y hxy)
      (fun w hw h1 => by
        cases honly w h1 with
        | inl h0 => rw [h0] at hw; exact Bool.noConfusion hw
        | inr h1 => rw [h1] at hw; exact Bool.noConfusion hw)
      (fun w hw h1 => by
        cases honly w h1 with
        | inl h0 => rw [h0] at hw; exact Bool.noConfusion hw
        | inr h1 => rw [h1] at hw; exact Bool.noConfusion hw)
      z hz
  have hS23_3 : ∀ z, d1_S23 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d1_S12 = 2 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d1_deg_S23 z) hz)
    exact three_div_transfer c heq d1_S12 hU12 hS12_3 z (Or.inr hdeg)
  have hS32_3 : ∀ z, d1_S32 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d1_S21 = 2 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d1_deg_S32 z) hz)
    exact three_div_transfer c heq d1_S21 hU21 hS21_3 z (Or.inr hdeg)
  have hS22_3 : ∀ z, d1_S22 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d1_S12 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d1_deg_S22 z) hz)
    exact three_div_transfer c heq d1_S12 hU12 hS12_3 z (Or.inl hdeg)
  have hS33_3 : ∀ z, d1_S33 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z d1_S23 = 1 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all d1_deg_S33 z) hz)
    exact three_div_transfer c heq d1_S23 hU23 hS23_3 z (Or.inl hdeg)
  have hS11_not3 : ∀ z, d1_S11 z = true → blockSize c (c z) % 3 ≠ 0 := fun z hz => by
    have hle : blockSize c (c z) ≤ 2 := by
      unfold blockSize
      rw [← d1_count_S11]
      exact countVerts_le_of_imp _ _ (fun w hcw =>
        (hU11 w z (of_decide_eq_true hcw)).trans hz)
    have hpos := blockSize_pos c z
    match hbz : blockSize c (c z) with
    | 0 => rw [hbz] at hpos; exact absurd hpos (by decide)
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      rw [hbz] at hle
      exact absurd (Nat.le_trans (Nat.le_add_left 3 n) hle) (by decide)
  unfold countThreeDivVertices
  rw [← d1_count_forced]
  exact countVerts_congr _ _ (fun z => by
    cases hfz : d1_forced z
    · -- z is one of vert000, vert100, or in d1_S11 -> blockSize is 1 or 2, not div by 3!
      have hcov := forall_verts_of_all d1_cover z
      rw [hfz] at hcov
      cases h0 : (z == vert000)
      · cases h1 : (z == vert100)
        · rw [h0, h1] at hcov
          exact decide_eq_false (hS11_not3 z hcov)
        · have heqz : z = vert100 := of_decide_eq_true (by
            cases z with | mk a b d => cases a <;> cases b <;> cases d <;>
              first | exact Bool.noConfusion h1 | rfl)
          rw [heqz, hv]; rfl
      · have heqz : z = vert000 := of_decide_eq_true (by
          cases z with | mk a b d => cases a <;> cases b <;> cases d <;>
            first | exact Bool.noConfusion h0 | rfl)
        rw [heqz, hu]; rfl
    · have hdvd : 3 ∣ blockSize c (c z) := by
        unfold d1_forced at hfz
        cases h1 : d1_S12 z
        · cases h2 : d1_S21 z
          · cases h3 : d1_S22 z
            · cases h4 : d1_S23 z
              · cases h5 : d1_S32 z
                · cases h6 : d1_S33 z
                  · rw [h1, h2, h3, h4, h5, h6] at hfz; exact Bool.noConfusion hfz
                  · exact hS33_3 z h6
                · exact hS32_3 z h5
              · exact hS23_3 z h4
            · exact hS22_3 z h3
          · exact hS21_3 z h2
        · exact hS12_3 z h1
      exact decide_eq_true (mod_three_eq_zero_of_dvd_le_64 (blockSize_le_64 c (c z)) hdvd))

/-! ## Section 8: Master Universal Obstruction & Genetic-Code Impossibility -/

theorem two_singleton_three_div_lower_bound (c : Vert → Nat)
    (heq : IsEquitable c)
    (h2 : countVerticesWithBlockSize c 1 = 2) :
    48 ≤ countThreeDivVertices c := by
  have hge2 : 2 ≤ countVerticesWithBlockSize c 1 := by rw [h2]; exact Nat.le_refl 2
  match exists_two_of_countList_ge_two (fun v => decide (blockSize c (c v) = 1)) nodup_allVerts hge2 with
  | ⟨u, v, _, _, hne, hu_b, hv_b⟩ =>
    have hu : blockSize c (c u) = 1 := of_decide_eq_true hu_b
    have hv : blockSize c (c v) = 1 := of_decide_eq_true hv_b
    let c' := transportColor u v c
    have heq' : IsEquitable c' := transport_isEquitable u v c heq
    have h2' : countVerticesWithBlockSize c' 1 = 2 := by
      rw [transport_countWithBlockSize]; exact h2
    have hu' : blockSize c' (c' vert000) = 1 := by
      change blockSize (transportColor u v c) (transportColor u v c vert000) = 1
      rw [transport_blockSize]
      unfold transportColor
      rw [← autMap_u u v, autInv_left]
      exact hu
    rw [← transport_countThreeDiv u v c]
    cases autMap_v_cases u v hne with
    | inl h1 =>
      have hv' : blockSize c' (c' vert100) = 1 := by
        change blockSize (transportColor u v c) (transportColor u v c vert100) = 1
        rw [transport_blockSize]
        unfold transportColor
        rw [← h1.2, autInv_left]
        exact hv
      have h60 := d1_exact_sixty_three_div c' heq' hu' hv' h2'
      rw [h60]; decide
    | inr hor =>
      cases hor with
      | inl h2c =>
        have hv' : blockSize c' (c' vert110) = 1 := by
          change blockSize (transportColor u v c) (transportColor u v c vert110) = 1
          rw [transport_blockSize]
          unfold transportColor
          rw [← h2c.2, autInv_left]
          exact hv
        exact d2_forty_eight_three_div c' heq' hu' hv' h2'
      | inr h3c =>
        have hv' : blockSize c' (c' vert111) = 1 := by
          change blockSize (transportColor u v c) (transportColor u v c vert111) = 1
          rw [transport_blockSize]
          unfold transportColor
          rw [← h3c.2, autInv_left]
          exact hv
        exact Nat.le_trans (by decide : 48 ≤ 54) (d3_fifty_four_three_div c' heq' hu' hv' h2')

theorem no_equitable_two_singletons_lt_48 (c : Vert → Nat)
    (h2 : countVerticesWithBlockSize c 1 = 2)
    (hlt : countThreeDivVertices c < 48) :
    ¬ IsEquitable c := by
  intro heq
  exact Nat.not_lt_of_ge (two_singleton_three_div_lower_bound c heq h2) hlt

/-! ### Exact 21-Block Multiset Formulation (6^3, 4^5, 3^2, 2^9, 1^2) -/

def allColors21 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

theorem nodup_allColors21 : NodupList allColors21 :=
  nodup_of_nodupDecBool allColors21 (by decide)

theorem mem_allColors21 (k : Fin 21) : k.val ∈ allColors21 := by
  cases k with | mk v hlt =>
  dsimp only
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
    exact (memDec_iff _ allColors21).mp rfl
  | n + 21 => exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 21 n))

def countBlocksOfSize21 (c : Vert → Fin 21) (sz : Nat) : Nat :=
  countList (fun k => decide (blockSize (fun v => (c v).val) k = sz)) allColors21

def HasGeneticCodeMultiset (c : Vert → Fin 21) : Prop :=
  countBlocksOfSize21 c 6 = 3 ∧
  countBlocksOfSize21 c 4 = 5 ∧
  countBlocksOfSize21 c 3 = 2 ∧
  countBlocksOfSize21 c 2 = 9 ∧
  countBlocksOfSize21 c 1 = 2

theorem countList_true_split {α : Type} (p : α → Bool) :
    ∀ (xs : List α), countList (fun _ => true) xs = countList p xs + countList (fun x => !p x) xs
  | [] => rfl
  | x :: xs => by
    unfold countList
    rw [countList_true_split p xs]
    cases p x
    · change 1 + (countList p xs + countList (fun x => !p x) xs) = (0 + _) + (1 + _)
      rw [Nat.zero_add, ← Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc]
    · change 1 + (countList p xs + countList (fun x => !p x) xs) = (1 + _) + (0 + _)
      rw [Nat.zero_add, Nat.add_assoc]

theorem countVerts_eq_by_colors (c : Vert → Nat) (p : Nat → Bool) (cols : List Nat)
    (hnd : NodupList cols) (hcov : ∀ v : Vert, c v ∈ cols) :
    countVerts (fun v => p (c v)) =
    sumList (fun k => match p k with | true => blockSize c k | false => 0) cols := by
  have h1 := countList_by_colors c (fun v => p (c v)) cols allVerts hnd
  have hmem : ∀ v : Vert, memNat (c v) cols = true := fun v =>
    (memNat_iff (c v) cols).mpr (hcov v)
  have hlhs : countVerts (fun v => p (c v)) =
      countList (fun v => p (c v) && memNat (c v) cols) allVerts := by
    unfold countVerts
    exact countList_congr allVerts (fun v _ => by rw [hmem v]; cases p (c v) <;> rfl)
  rw [hlhs, ← h1]
  exact sumList_congr cols (fun k _ => by
    cases hpk : p k
    · exact countList_eq_zero_of_all_false _ allVerts (fun v _ => by
        cases hcv : decide (c v = k)
        · cases p (c v) <;> rfl
        · rw [of_decide_eq_true hcv, hpk]; rfl)
    · unfold blockSize countVerts
      exact countList_congr allVerts (fun v _ => by
        cases hcv : decide (c v = k)
        · cases p (c v) <;> rfl
        · rw [of_decide_eq_true hcv, hpk]; rfl))

theorem countVerts_of_color_pred (c : Vert → Fin 21) (p : Nat → Bool) :
    countVerts (fun v => p (c v).val) =
    sumList (fun k => match p k with | true => blockSize (fun v => (c v).val) k | false => 0) allColors21 :=
  countVerts_eq_by_colors (fun v => (c v).val) p allColors21 nodup_allColors21 (fun v => mem_allColors21 (c v))

theorem sum_blockSize_eq_size_mul_count (c : Vert → Fin 21) (sz : Nat) :
    countVerticesWithBlockSize (fun v => (c v).val) sz = countBlocksOfSize21 c sz * sz := by
  unfold countVerticesWithBlockSize countBlocksOfSize21
  rw [countVerts_of_color_pred c (fun k => decide (blockSize (fun v => (c v).val) k = sz))]
  exact sumList_const_on_pred (fun k => decide (blockSize (fun v => (c v).val) k = sz))
    (fun k => blockSize (fun v => (c v).val) k) sz allColors21 (fun k _ hk => of_decide_eq_true hk)

theorem genetic_code_multiset_counts (c : Vert → Fin 21) (hm : HasGeneticCodeMultiset c) :
    countVerticesWithBlockSize (fun v => (c v).val) 1 = 2 ∧
    countThreeDivVertices (fun v => (c v).val) = 24 := by
  let cf := fun v => (c v).val
  have h1 : countVerticesWithBlockSize cf 1 = 2 := by
    rw [sum_blockSize_eq_size_mul_count c 1, hm.2.2.2.2]
  -- Every color k ∈ allColors21 has blockSize in {1, 2, 3, 4, 6}!
  -- Because countBlocksOfSize21 for {6,4,3,2,1} sums to 3+5+2+9+2 = 21 = allColors21.length!
  let isStd : Nat → Bool := fun k =>
    decide (blockSize cf k = 6) || decide (blockSize cf k = 4) ||
    decide (blockSize cf k = 3) || decide (blockSize cf k = 2) ||
    decide (blockSize cf k = 1)
  have hstd_cnt : countList isStd allColors21 = 21 := by
    have hd1 : ∀ k, k ∈ allColors21 →
        !((decide (blockSize cf k = 6) || decide (blockSize cf k = 4) ||
           decide (blockSize cf k = 3) || decide (blockSize cf k = 2)) &&
          decide (blockSize cf k = 1)) = true := fun k _ => by
      match blockSize cf k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
    have hd2 : ∀ k, k ∈ allColors21 →
        !((decide (blockSize cf k = 6) || decide (blockSize cf k = 4) ||
           decide (blockSize cf k = 3)) && decide (blockSize cf k = 2)) = true := fun k _ => by
      match blockSize cf k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
    have hd3 : ∀ k, k ∈ allColors21 →
        !((decide (blockSize cf k = 6) || decide (blockSize cf k = 4)) &&
          decide (blockSize cf k = 3)) = true := fun k _ => by
      match blockSize cf k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
    have hd4 : ∀ k, k ∈ allColors21 →
        !(decide (blockSize cf k = 6) && decide (blockSize cf k = 4)) = true := fun k _ => by
      match blockSize cf k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
    unfold isStd
    rw [countList_disjoint_or _ _ allColors21 hd1,
        countList_disjoint_or _ _ allColors21 hd2,
        countList_disjoint_or _ _ allColors21 hd3,
        countList_disjoint_or _ _ allColors21 hd4]
    exact by
      change countBlocksOfSize21 c 6 + countBlocksOfSize21 c 4 + countBlocksOfSize21 c 3 +
        countBlocksOfSize21 c 2 + countBlocksOfSize21 c 1 = 21
      rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  have hall_std : ∀ k, k ∈ allColors21 → isStd k = true := by
    have hsp := countList_true_split isStd allColors21
    have htot : countList (fun _ : Nat => true) allColors21 = 21 := rfl
    have hzero : countList (fun x => !isStd x) allColors21 = 0 := by
      rw [htot, hstd_cnt] at hsp
      have h0 : 21 + 0 = 21 + countList (fun x => !isStd x) allColors21 := hsp
      exact (nat_add_left_cancel h0).symm
    intro k hk
    have hf := countList_mem_false_of_zero (fun x => !isStd x) allColors21 hzero k hk
    cases hsk : isStd k
    · rw [hsk] at hf; exact Bool.noConfusion hf
    · rfl
  have h3div_eq : countThreeDivVertices cf =
      countVerticesWithBlockSize cf 6 + countVerticesWithBlockSize cf 3 := by
    have hdisj : ∀ v, v ∈ allVerts →
        !(decide (blockSize cf (cf v) = 6) && decide (blockSize cf (cf v) = 3)) = true :=
      fun v _ => by
        match blockSize cf (cf v) with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
    unfold countThreeDivVertices countVerticesWithBlockSize countVerts
    rw [← countList_disjoint_or _ _ allVerts hdisj]
    exact countList_congr allVerts (fun v _ => by
      have hsv := hall_std (c v).val (mem_allColors21 (c v))
      unfold isStd at hsv
      match hsz : blockSize cf (c v).val with
      | 6 => rfl
      | 4 => rfl
      | 3 => rfl
      | 2 => rfl
      | 1 => rfl
      | 0 => rw [hsz] at hsv; exact Bool.noConfusion hsv
      | 5 => rw [hsz] at hsv; exact Bool.noConfusion hsv
      | n + 7 =>
        have hne6 : n + 7 ≠ 6 := fun h => by
          have : 7 ≤ n + 7 := Nat.le_add_left 7 n
          rw [h] at this; exact absurd this (by decide)
        have hne4 : n + 7 ≠ 4 := fun h => by
          have : 7 ≤ n + 7 := Nat.le_add_left 7 n
          rw [h] at this; exact absurd this (by decide)
        have hne3 : n + 7 ≠ 3 := fun h => by
          have : 7 ≤ n + 7 := Nat.le_add_left 7 n
          rw [h] at this; exact absurd this (by decide)
        have hne2 : n + 7 ≠ 2 := fun h => by
          have : 7 ≤ n + 7 := Nat.le_add_left 7 n
          rw [h] at this; exact absurd this (by decide)
        have hne1 : n + 7 ≠ 1 := fun h => by
          have : 7 ≤ n + 7 := Nat.le_add_left 7 n
          rw [h] at this; exact absurd this (by decide)
        rw [hsz, decide_eq_false hne6, decide_eq_false hne4, decide_eq_false hne3,
            decide_eq_false hne2, decide_eq_false hne1] at hsv
        exact Bool.noConfusion hsv)
  have h24 : countThreeDivVertices cf = 24 := by
    rw [h3div_eq, sum_blockSize_eq_size_mul_count c 6, sum_blockSize_eq_size_mul_count c 3,
        hm.1, hm.2.2.1]
  exact ⟨h1, h24⟩

theorem genetic_code_multiset_no_equitable_partition (c : Vert → Fin 21)
    (hm : HasGeneticCodeMultiset c) :
    ¬ IsEquitable (fun v => (c v).val) := by
  have hcnt := genetic_code_multiset_counts c hm
  exact no_equitable_two_singletons_lt_48 (fun v => (c v).val) hcnt.1 (by rw [hcnt.2]; decide)

/-! ## Section 9: Singleton Phase-Diagram Boundaries (k=1 >= 36, k=3 Impossible, k=4 Achieves 21 Blocks) -/

/-! ### Boundary A: Exactly 1 Singleton Forces >= 36 Vertices in 3-Divisible Blocks -/

def one_N1 (x : Vert) : Bool := hammingDist x vert000 == 1
def one_N2 (x : Vert) : Bool := hammingDist x vert000 == 2
def one_N3 (x : Vert) : Bool := hammingDist x vert000 == 3
def one_forced (x : Vert) : Bool := one_N1 x || one_N2 x

theorem one_count_forced : countVerts one_forced = 36 := by decide
theorem one_deg_N2 :
    allVerts.all (fun x => !one_N2 x || (countList one_N1 (neighbors x) == 2)) = true := by decide

theorem one_singleton_pair_forces_second (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1) (p q w : Vert)
    (hpq : p ≠ q) (hwp : adj w p = true) (hwq : adj w q = true)
    (hblock : ∀ x, c x = c p ↔ x = p ∨ x = q)
    (huniq_w : ∀ x, hammingDist x vert000 = 2 → adj x p = true → adj x q = true → x = w)
    (hw2 : hammingDist w vert000 = 2) :
    blockSize c (c w) = 1 := by
  have hdeg_w : 2 ≤ degToBlock c w (c p) := by
    unfold degToBlock countVerts
    exact countList_ge_two_of_ne (fun v => adj w v && decide (c v = c p)) nodup_allVerts
      (mem_allVerts p) (mem_allVerts q) hpq
      (by rw [hwp, decide_eq_true rfl]; rfl)
      (by rw [hwq, decide_eq_true ((hblock q).mpr (Or.inr rfl))]; rfl)
  apply (blockSize_eq_one_iff c w).mpr
  intro w' hcw'
  have hw'2 : hammingDist w' vert000 = 2 :=
    (singleton_shell_invariance c heq vert000 hu w' w hcw').trans hw2
  have hdeg_w' : 2 ≤ degToBlock c w' (c p) := by
    rw [heq w' w hcw' (c p)]; exact hdeg_w
  match exists_two_of_countList_ge_two (fun v => adj w' v && decide (c v = c p)) nodup_allVerts hdeg_w' with
  | ⟨u1, u2, _, _, hu12, h1, h2⟩ =>
    have hu1_adj : adj w' u1 = true := by
      cases h : adj w' u1
      · rw [h] at h1; exact Bool.noConfusion h1
      · rfl
    have hu1_c : c u1 = c p := by
      cases h : decide (c u1 = c p)
      · rw [h] at h1; cases ha : adj w' u1 <;> (rw [ha] at h1; exact Bool.noConfusion h1)
      · exact of_decide_eq_true h
    have hu2_adj : adj w' u2 = true := by
      cases h : adj w' u2
      · rw [h] at h2; exact Bool.noConfusion h2
      · rfl
    have hu2_c : c u2 = c p := by
      cases h : decide (c u2 = c p)
      · rw [h] at h2; cases ha : adj w' u2 <;> (rw [ha] at h2; exact Bool.noConfusion h2)
      · exact of_decide_eq_true h
    cases (hblock u1).mp hu1_c with
    | inl h1p =>
      cases (hblock u2).mp hu2_c with
      | inl h2p => exact absurd (h1p.trans h2p.symm) hu12
      | inr h2q => exact huniq_w w' hw'2 (h1p ▸ hu1_adj) (h2q ▸ hu2_adj)
    | inr h1q =>
      cases (hblock u2).mp hu2_c with
      | inl h2p => exact huniq_w w' hw'2 (h2p ▸ hu2_adj) (h1q ▸ hu1_adj)
      | inr h2q => exact absurd (h1q.trans h2q.symm) hu12

theorem one_singleton_triple_forces_second (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1)
    (honly : ∀ z, blockSize c (c z) = 1 → z = vert000)
    (a b d : Base) (ha : a ≠ .b0) (hb : b ≠ .b0) (hd : d ≠ .b0)
    (hblock : ∀ x, c x = c ⟨a, .b0, .b0⟩ ↔
        x = ⟨a, .b0, .b0⟩ ∨ x = ⟨.b0, b, .b0⟩ ∨ x = ⟨.b0, .b0, d⟩) :
    False := by
  let p : Vert := ⟨a, .b0, .b0⟩
  let W : Vert → Bool := fun x =>
    one_N2 x && decide (degToBlock c x (c p) = 2)
  have hUW : IsUnionOfBlocks c W := by
    intro x y hxy
    unfold W one_N2
    rw [singleton_shell_invariance c heq vert000 hu x y hxy, heq x y hxy (c p)]
  -- Explicitly characterize W = {⟨a,b,b0⟩, ⟨a,b0,d⟩, ⟨b0,b,d⟩}!
  let W_exp : Vert → Bool := fun x =>
    decide (x = ⟨a, b, .b0⟩) || decide (x = ⟨a, .b0, d⟩) || decide (x = ⟨.b0, b, d⟩)
  have hdeg_eq : ∀ x : Vert, degToBlock c x (c p) =
      countList (fun y =>
        decide (y = ⟨a, .b0, .b0⟩) || decide (y = ⟨.b0, b, .b0⟩) || decide (y = ⟨.b0, .b0, d⟩))
        (neighbors x) := fun x => by
    rw [degToBlock_eq_neighbors]
    exact countList_congr (neighbors x) (fun y _ => by
      cases hcy : decide (c y = c p)
      · have hne : c y ≠ c p := of_decide_eq_false hcy
        have hnot : ¬(y = ⟨a, .b0, .b0⟩ ∨ y = ⟨.b0, b, .b0⟩ ∨ y = ⟨.b0, .b0, d⟩) :=
          fun h => hne ((hblock y).mpr h)
        cases h1 : decide (y = ⟨a, .b0, .b0⟩)
        · cases h2 : decide (y = ⟨.b0, b, .b0⟩)
          · cases h3 : decide (y = ⟨.b0, .b0, d⟩)
            · rfl
            · exact absurd (Or.inr (Or.inr (of_decide_eq_true h3))) hnot
          · exact absurd (Or.inr (Or.inl (of_decide_eq_true h2))) hnot
        · exact absurd (Or.inl (of_decide_eq_true h1)) hnot
      · have heqy : c y = c p := of_decide_eq_true hcy
        cases (hblock y).mp heqy with
        | inl h1 => rw [decide_eq_true h1]; rfl
        | inr hor =>
          cases hor with
          | inl h2 => rw [decide_eq_true h2]; cases decide (y = ⟨a, .b0, .b0⟩) <;> rfl
          | inr h3 => rw [decide_eq_true h3]; cases (decide (y = ⟨a, .b0, .b0⟩) || decide (y = ⟨.b0, b, .b0⟩)) <;> rfl)
  have hW_eq : ∀ x : Vert, W x = W_exp x := by
    have hchk : allVerts.all (fun x =>
        (one_N2 x && decide (countList (fun y =>
          decide (y = ⟨a, .b0, .b0⟩) || decide (y = ⟨.b0, b, .b0⟩) || decide (y = ⟨.b0, .b0, d⟩))
          (neighbors x) = 2))
        == W_exp x) = true := by
      cases a <;> cases b <;> cases d <;>
        first | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl hd | decide
    intro x
    unfold W
    rw [hdeg_eq x]
    exact bool_eq_of_beq (forall_verts_of_all hchk x)
  -- Now z = ⟨a, b, d⟩ ∈ N3 is the UNIQUE vertex in N3 with 3 neighbors in W!
  let z : Vert := ⟨a, b, d⟩
  have hW_deg_uniq : allVerts.all (fun x =>
      !one_N3 x || !decide (countList W_exp (neighbors x) = 3) || decide (x = z)) = true := by
    cases a <;> cases b <;> cases d <;>
      first | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl hd | decide
  have hz_deg3 : countList W_exp (neighbors z) = 3 := by
    cases a <;> cases b <;> cases d <;>
      first | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl hd | decide
  have hz1 : blockSize c (c z) = 1 := by
    apply (blockSize_eq_one_iff c z).mpr
    intro z' hcz'
    have hz'3 : one_N3 z' = true := by
      unfold one_N3
      have hz3 : hammingDist z vert000 = 3 := by
        cases a <;> cases b <;> cases d <;>
          first | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl hd | rfl
      rw [singleton_shell_invariance c heq vert000 hu z' z hcz', hz3]; rfl
    have hdeg_z' : countList W_exp (neighbors z') = 3 := by
      have hcg1 : degToSet z' W_exp = degToSet z' W := by
        unfold degToSet countVerts
        exact countList_congr allVerts (fun y _ => by rw [hW_eq y])
      have hcg2 : degToSet z W = degToSet z W_exp := by
        unfold degToSet countVerts
        exact countList_congr allVerts (fun y _ => by rw [hW_eq y])
      rw [← degToSet_eq_neighbors, hcg1, degToSet_eq_of_same_color c heq W hUW z' z hcz',
          hcg2, degToSet_eq_neighbors, hz_deg3]
    have hchk := forall_verts_of_all hW_deg_uniq z'
    rw [hz'3, decide_eq_true hdeg_z'] at hchk
    exact of_decide_eq_true hchk
  have hz0 := honly z hz1
  injection hz0 with h0 _ _
  exact ha h0

theorem one_singleton_n1_monochrome_axis0 (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1)
    (honly : ∀ z, blockSize c (c z) = 1 → z = vert000) :
    c ⟨.b1, .b0, .b0⟩ = c ⟨.b2, .b0, .b0⟩ ∧ c ⟨.b2, .b0, .b0⟩ = c ⟨.b3, .b0, .b0⟩ := by
  -- If axis 0 triangle is split, some vertex p = ⟨a0, b0, b0⟩ has isolated color in axis 0.
  have hiso_imp : ∀ a0 : Base, a0 ≠ .b0 →
      (∀ a : Base, a ≠ .b0 → a ≠ a0 → c ⟨a, .b0, .b0⟩ ≠ c ⟨a0, .b0, .b0⟩) → False := by
    intro a0 ha0 hiso
    let p : Vert := ⟨a0, .b0, .b0⟩
    have hp1 : hammingDist p vert000 = 1 := by
      cases a0 <;> first | exact absurd rfl ha0 | rfl
    have hdeg0 : degToBlock c p (c p) = 0 := by
      apply countList_eq_zero_of_all_false
      intro x _
      cases hcx : decide (c x = c p)
      · cases adj p x <;> rfl
      · have heqc := of_decide_eq_true hcx
        have hx1 : hammingDist x vert000 = 1 :=
          (singleton_shell_invariance c heq vert000 hu x p heqc).trans hp1
        cases hadj : adj p x
        · rfl
        · have hform : x.c1 = .b0 ∧ x.c2 = .b0 ∧ x.c0 ≠ .b0 ∧ x.c0 ≠ a0 := by
            cases a0 <;> cases x with | mk x0 x1 x2 =>
            cases x0 <;> cases x1 <;> cases x2 <;>
              first | exact absurd rfl ha0
                    | exact absurd hx1 (by decide)
                    | exact Bool.noConfusion hadj
                    | exact ⟨rfl, rfl, by decide, by decide⟩
          have hxeq : x = ⟨x.c0, .b0, .b0⟩ := by
            cases x with | mk x0 x1 x2 => dsimp at hform; rw [hform.1, hform.2.1]
          rw [hxeq] at heqc
          exact absurd heqc (hiso x.c0 hform.2.2.1 hform.2.2.2)
    have huniq_t1 : ∀ bv1 bv2 : Base, bv1 ≠ .b0 → bv2 ≠ .b0 →
        c ⟨.b0, bv1, .b0⟩ = c p → c ⟨.b0, bv2, .b0⟩ = c p → bv1 = bv2 := by
      intro bv1 bv2 hb1 hb2 h1 h2
      cases heq12 : decide (bv1 = bv2)
      · have hne := of_decide_eq_false heq12
        have hadj : adj ⟨.b0, bv1, .b0⟩ ⟨.b0, bv2, .b0⟩ = true := by
          cases bv1 <;> cases bv2 <;> first | exact absurd rfl hne | rfl
        have hpos : 0 < degToBlock c ⟨.b0, bv1, .b0⟩ (c p) :=
          countVerts_pos_of_mem (fun v => adj ⟨.b0, bv1, .b0⟩ v && decide (c v = c p)) ⟨.b0, bv2, .b0⟩
            (by rw [hadj, decide_eq_true h2]; rfl)
        rw [heq ⟨.b0, bv1, .b0⟩ p h1 (c p), hdeg0] at hpos
        exact absurd hpos (by decide)
      · exact of_decide_eq_true heq12
    have huniq_t2 : ∀ d1 d2 : Base, d1 ≠ .b0 → d2 ≠ .b0 →
        c ⟨.b0, .b0, d1⟩ = c p → c ⟨.b0, .b0, d2⟩ = c p → d1 = d2 := by
      intro d1 d2 hd1 hd2 h1 h2
      cases heq12 : decide (d1 = d2)
      · have hne := of_decide_eq_false heq12
        have hadj : adj ⟨.b0, .b0, d1⟩ ⟨.b0, .b0, d2⟩ = true := by
          cases d1 <;> cases d2 <;> first | exact absurd rfl hne | rfl
        have hpos : 0 < degToBlock c ⟨.b0, .b0, d1⟩ (c p) :=
          countVerts_pos_of_mem (fun v => adj ⟨.b0, .b0, d1⟩ v && decide (c v = c p)) ⟨.b0, .b0, d2⟩
            (by rw [hadj, decide_eq_true h2]; rfl)
        rw [heq ⟨.b0, .b0, d1⟩ p h1 (c p), hdeg0] at hpos
        exact absurd hpos (by decide)
      · exact of_decide_eq_true heq12
    -- Decide whether axis-1 triangle and/or axis-2 triangle contain a vertex of color c p
    let optB : Option Base :=
      if c ⟨.b0, .b1, .b0⟩ = c p then some .b1
      else if c ⟨.b0, .b2, .b0⟩ = c p then some .b2
      else if c ⟨.b0, .b3, .b0⟩ = c p then some .b3
      else none
    let optD : Option Base :=
      if c ⟨.b0, .b0, .b1⟩ = c p then some .b1
      else if c ⟨.b0, .b0, .b2⟩ = c p then some .b2
      else if c ⟨.b0, .b0, .b3⟩ = c p then some .b3
      else none
    have hB_spec : ∀ b : Base, b ≠ .b0 → (c ⟨.b0, b, .b0⟩ = c p ↔ optB = some b) := by
      intro b hb
      dsimp [optB]
      cases h1 : decide (c ⟨.b0, .b1, .b0⟩ = c p)
      · rw [ite_neg (of_decide_eq_false h1)]
        cases h2 : decide (c ⟨.b0, .b2, .b0⟩ = c p)
        · rw [ite_neg (of_decide_eq_false h2)]
          cases h3 : decide (c ⟨.b0, .b3, .b0⟩ = c p)
          · rw [ite_neg (of_decide_eq_false h3)]
            constructor
            · intro hcb
              cases b
              · exact absurd rfl hb
              · exact absurd hcb (of_decide_eq_false h1)
              · exact absurd hcb (of_decide_eq_false h2)
              · exact absurd hcb (of_decide_eq_false h3)
            · intro h; cases h
          · rw [ite_pos (of_decide_eq_true h3)]
            exact ⟨fun hcb => by rw [huniq_t1 b .b3 hb (by decide) hcb (of_decide_eq_true h3)],
                   fun h => by cases h; exact of_decide_eq_true h3⟩
        · rw [ite_pos (of_decide_eq_true h2)]
          exact ⟨fun hcb => by rw [huniq_t1 b .b2 hb (by decide) hcb (of_decide_eq_true h2)],
                 fun h => by cases h; exact of_decide_eq_true h2⟩
      · rw [ite_pos (of_decide_eq_true h1)]
        exact ⟨fun hcb => by rw [huniq_t1 b .b1 hb (by decide) hcb (of_decide_eq_true h1)],
               fun h => by cases h; exact of_decide_eq_true h1⟩
    have hD_spec : ∀ d : Base, d ≠ .b0 → (c ⟨.b0, .b0, d⟩ = c p ↔ optD = some d) := by
      intro d hd
      dsimp [optD]
      cases h1 : decide (c ⟨.b0, .b0, .b1⟩ = c p)
      · rw [ite_neg (of_decide_eq_false h1)]
        cases h2 : decide (c ⟨.b0, .b0, .b2⟩ = c p)
        · rw [ite_neg (of_decide_eq_false h2)]
          cases h3 : decide (c ⟨.b0, .b0, .b3⟩ = c p)
          · rw [ite_neg (of_decide_eq_false h3)]
            constructor
            · intro hcd
              cases d
              · exact absurd rfl hd
              · exact absurd hcd (of_decide_eq_false h1)
              · exact absurd hcd (of_decide_eq_false h2)
              · exact absurd hcd (of_decide_eq_false h3)
            · intro h; cases h
          · rw [ite_pos (of_decide_eq_true h3)]
            exact ⟨fun hcd => by rw [huniq_t2 d .b3 hd (by decide) hcd (of_decide_eq_true h3)],
                   fun h => by cases h; exact of_decide_eq_true h3⟩
        · rw [ite_pos (of_decide_eq_true h2)]
          exact ⟨fun hcd => by rw [huniq_t2 d .b2 hd (by decide) hcd (of_decide_eq_true h2)],
                 fun h => by cases h; exact of_decide_eq_true h2⟩
      · rw [ite_pos (of_decide_eq_true h1)]
        exact ⟨fun hcd => by rw [huniq_t2 d .b1 hd (by decide) hcd (of_decide_eq_true h1)],
               fun h => by cases h; exact of_decide_eq_true h1⟩
    have hoptB_ne : ∀ bv0 : Base, optB = some bv0 → bv0 ≠ .b0 := by
      intro bv0 hB hb
      rw [hb] at hB
      dsimp [optB] at hB
      cases h1 : decide (c ⟨.b0, .b1, .b0⟩ = c p)
      · rw [ite_neg (of_decide_eq_false h1)] at hB
        cases h2 : decide (c ⟨.b0, .b2, .b0⟩ = c p)
        · rw [ite_neg (of_decide_eq_false h2)] at hB
          cases h3 : decide (c ⟨.b0, .b3, .b0⟩ = c p)
          · rw [ite_neg (of_decide_eq_false h3)] at hB; cases hB
          · rw [ite_pos (of_decide_eq_true h3)] at hB; injection hB with h; exact Base.noConfusion h
        · rw [ite_pos (of_decide_eq_true h2)] at hB; injection hB with h; exact Base.noConfusion h
      · rw [ite_pos (of_decide_eq_true h1)] at hB; injection hB with h; exact Base.noConfusion h
    have hoptD_ne : ∀ d0 : Base, optD = some d0 → d0 ≠ .b0 := by
      intro d0 hD hd
      rw [hd] at hD
      dsimp [optD] at hD
      cases h1 : decide (c ⟨.b0, .b0, .b1⟩ = c p)
      · rw [ite_neg (of_decide_eq_false h1)] at hD
        cases h2 : decide (c ⟨.b0, .b0, .b2⟩ = c p)
        · rw [ite_neg (of_decide_eq_false h2)] at hD
          cases h3 : decide (c ⟨.b0, .b0, .b3⟩ = c p)
          · rw [ite_neg (of_decide_eq_false h3)] at hD; cases hD
          · rw [ite_pos (of_decide_eq_true h3)] at hD; injection hD with h; exact Base.noConfusion h
        · rw [ite_pos (of_decide_eq_true h2)] at hD; injection hD with h; exact Base.noConfusion h
      · rw [ite_pos (of_decide_eq_true h1)] at hD; injection hD with h; exact Base.noConfusion h
    have hclass : ∀ x : Vert, c x = c p →
        x = p ∨ (∃ b, b ≠ .b0 ∧ optB = some b ∧ x = ⟨.b0, b, .b0⟩) ∨
        (∃ d, d ≠ .b0 ∧ optD = some d ∧ x = ⟨.b0, .b0, d⟩) := by
      intro x hcx
      have hx1 : hammingDist x vert000 = 1 :=
        (singleton_shell_invariance c heq vert000 hu x p hcx).trans hp1
      cases x with | mk x0 x1 x2 =>
      cases x0 with
      | b0 =>
        cases x1 <;> cases x2 <;>
          first
          | exact absurd hx1 (by decide)
          | exact Or.inr (Or.inr ⟨_, by decide, (hD_spec _ (by decide)).mp hcx, rfl⟩)
          | exact Or.inr (Or.inl ⟨_, by decide, (hB_spec _ (by decide)).mp hcx, rfl⟩)
      | b1 =>
        cases x1 <;> cases x2 <;>
          first | exact absurd hx1 (by decide)
                | (cases hxa : decide (Base.b1 = a0)
                   · exact absurd hcx (hiso .b1 (by decide) (of_decide_eq_false hxa))
                   · exact Or.inl (by rw [of_decide_eq_true hxa]))
      | b2 =>
        cases x1 <;> cases x2 <;>
          first | exact absurd hx1 (by decide)
                | (cases hxa : decide (Base.b2 = a0)
                   · exact absurd hcx (hiso .b2 (by decide) (of_decide_eq_false hxa))
                   · exact Or.inl (by rw [of_decide_eq_true hxa]))
      | b3 =>
        cases x1 <;> cases x2 <;>
          first | exact absurd hx1 (by decide)
                | (cases hxa : decide (Base.b3 = a0)
                   · exact absurd hcx (hiso .b3 (by decide) (of_decide_eq_false hxa))
                   · exact Or.inl (by rw [of_decide_eq_true hxa]))
    match hB : optB, hD : optD with
    | none, none =>
      have hp_sing : blockSize c (c p) = 1 := by
        apply (blockSize_eq_one_iff c p).mpr
        intro x hcx
        cases hclass x hcx with
        | inl h => exact h
        | inr hor =>
          match hor with
          | Or.inl ⟨_, _, h, _⟩ => rw [hB] at h; cases h
          | Or.inr ⟨_, _, h, _⟩ => rw [hD] at h; cases h
      have hp0 := honly p hp_sing
      injection hp0 with h0 _ _
      exact ha0 h0
    | some bv0, none =>
      have hb0 : bv0 ≠ .b0 := hoptB_ne bv0 hB
      have hblk : ∀ x, c x = c p ↔ x = p ∨ x = ⟨.b0, bv0, .b0⟩ := fun x =>
        Iff.intro (fun hcx => by
          cases hclass x hcx with
          | inl h => exact Or.inl h
          | inr hor =>
            match hor with
            | Or.inl ⟨b, _, hb, hxb⟩ =>
              rw [hB] at hb; cases hb; exact Or.inr hxb
            | Or.inr ⟨_, _, hd, _⟩ =>
              rw [hD] at hd; cases hd)
         (fun hor => by
          cases hor with
          | inl h => rw [h]
          | inr h => rw [h]; exact (hB_spec bv0 hb0).mpr hB)
      have hw1 := one_singleton_pair_forces_second c heq hu p ⟨.b0, bv0, .b0⟩ ⟨a0, bv0, .b0⟩
        (by cases a0 <;> cases bv0 <;> first | exact absurd rfl ha0 | exact absurd rfl hb0 | decide)
        (by cases a0 <;> cases bv0 <;> first | exact absurd rfl ha0 | exact absurd rfl hb0 | rfl)
        (by cases a0 <;> cases bv0 <;> first | exact absurd rfl ha0 | exact absurd rfl hb0 | rfl)
        hblk
        (fun x hx2 hxp hxq => by
          have hchk : allVerts.all (fun y =>
              !(hammingDist y vert000 == 2) || !adj y ⟨a0, .b0, .b0⟩ || !adj y ⟨.b0, bv0, .b0⟩ ||
              decide (y = ⟨a0, bv0, .b0⟩)) = true := by
            cases a0 <;> cases bv0 <;> first | exact absurd rfl ha0 | exact absurd rfl hb0 | decide
          have hc := forall_verts_of_all hchk x
          have hx2b : (hammingDist x vert000 == 2) = true := by rw [hx2]; rfl
          rw [hx2b, hxp, hxq] at hc
          exact of_decide_eq_true hc)
        (by cases a0 <;> cases bv0 <;> first | exact absurd rfl ha0 | exact absurd rfl hb0 | rfl)
      have hw0 := honly ⟨a0, bv0, .b0⟩ hw1
      injection hw0 with h0 _ _
      exact ha0 h0
    | none, some d0 =>
      have hd0 : d0 ≠ .b0 := hoptD_ne d0 hD
      have hblk : ∀ x, c x = c p ↔ x = p ∨ x = ⟨.b0, .b0, d0⟩ := fun x =>
        ⟨fun hcx => by
          cases hclass x hcx with
          | inl h => exact Or.inl h
          | inr hor =>
            match hor with
            | Or.inl ⟨_, _, hb, _⟩ => rw [hB] at hb; cases hb
            | Or.inr ⟨d, _, hd, hxd⟩ =>
              rw [hD] at hd; cases hd; exact Or.inr hxd,
         fun hor => by
          cases hor with
          | inl h => rw [h]
          | inr h => rw [h]; exact (hD_spec d0 hd0).mpr hD⟩
      have hw1 := one_singleton_pair_forces_second c heq hu p ⟨.b0, .b0, d0⟩ ⟨a0, .b0, d0⟩
        (by cases a0 <;> cases d0 <;> first | exact absurd rfl ha0 | exact absurd rfl hd0 | decide)
        (by cases a0 <;> cases d0 <;> first | exact absurd rfl ha0 | exact absurd rfl hd0 | rfl)
        (by cases a0 <;> cases d0 <;> first | exact absurd rfl ha0 | exact absurd rfl hd0 | rfl)
        hblk
        (fun x hx2 hxp hxq => by
          have hchk : allVerts.all (fun y =>
              !(hammingDist y vert000 == 2) || !adj y ⟨a0, .b0, .b0⟩ || !adj y ⟨.b0, .b0, d0⟩ ||
              decide (y = ⟨a0, .b0, d0⟩)) = true := by
            cases a0 <;> cases d0 <;> first | exact absurd rfl ha0 | exact absurd rfl hd0 | decide
          have hc := forall_verts_of_all hchk x
          have hx2b : (hammingDist x vert000 == 2) = true := by rw [hx2]; rfl
          rw [hx2b, hxp, hxq] at hc
          exact of_decide_eq_true hc)
        (by cases a0 <;> cases d0 <;> first | exact absurd rfl ha0 | exact absurd rfl hd0 | rfl)
      have hw0 := honly ⟨a0, .b0, d0⟩ hw1
      injection hw0 with h0 _ _
      exact ha0 h0
    | some bv0, some d0 =>
      have hb0 : bv0 ≠ .b0 := hoptB_ne bv0 hB
      have hd0 : d0 ≠ .b0 := hoptD_ne d0 hD
      have hblk : ∀ x, c x = c p ↔ x = p ∨ x = ⟨.b0, bv0, .b0⟩ ∨ x = ⟨.b0, .b0, d0⟩ := fun x =>
        ⟨fun hcx => by
          cases hclass x hcx with
          | inl h => exact Or.inl h
          | inr hor =>
            match hor with
            | Or.inl ⟨b, _, hb, hxb⟩ => rw [hB] at hb; cases hb; exact Or.inr (Or.inl hxb)
            | Or.inr ⟨d, _, hd, hxd⟩ => rw [hD] at hd; cases hd; exact Or.inr (Or.inr hxd),
         fun hor => by
          cases hor with
          | inl h => rw [h]
          | inr hor2 =>
            cases hor2 with
            | inl h => rw [h]; exact (hB_spec bv0 hb0).mpr hB
            | inr h => rw [h]; exact (hD_spec d0 hd0).mpr hD⟩
      exact one_singleton_triple_forces_second c heq hu honly a0 bv0 d0 ha0 hb0 hd0 hblk
  -- Apply three_elem_isolated_color to the 3 vertices of axis 0!
  cases h12 : decide (c ⟨.b1, .b0, .b0⟩ = c ⟨.b2, .b0, .b0⟩)
  · cases h23 : decide (c ⟨.b2, .b0, .b0⟩ = c ⟨.b3, .b0, .b0⟩)
    · have hnot : ¬(c ⟨.b1, .b0, .b0⟩ = c ⟨.b2, .b0, .b0⟩ ∧ c ⟨.b2, .b0, .b0⟩ = c ⟨.b3, .b0, .b0⟩) :=
        fun h => of_decide_eq_false h12 h.1
      cases three_elem_isolated_color _ _ _ hnot with
      | inl hi =>
        exact False.elim (hiso_imp .b1 (by decide) (fun a ha hne => by
          cases a
          · exact absurd rfl ha
          · exact absurd rfl hne
          · exact fun h => hi.1 h.symm
          · exact fun h => hi.2 h.symm))
      | inr hor =>
        cases hor with
        | inl hi =>
          exact False.elim (hiso_imp .b2 (by decide) (fun a ha hne => by
            cases a
            · exact absurd rfl ha
            · exact fun h => hi.1 h.symm
            · exact absurd rfl hne
            · exact fun h => hi.2 h.symm))
        | inr hi =>
          exact False.elim (hiso_imp .b3 (by decide) (fun a ha hne => by
            cases a
            · exact absurd rfl ha
            · exact fun h => hi.1 h.symm
            · exact fun h => hi.2 h.symm
            · exact absurd rfl hne))
    · have e23 := of_decide_eq_true h23
      have n12 := of_decide_eq_false h12
      exact False.elim (hiso_imp .b1 (by decide) (fun a ha hne => by
        cases a
        · exact absurd rfl ha
        · exact absurd rfl hne
        · exact fun h => n12 h.symm
        · exact fun h => n12 (h.symm.trans e23.symm)))
  · cases h23 : decide (c ⟨.b2, .b0, .b0⟩ = c ⟨.b3, .b0, .b0⟩)
    · have e12 := of_decide_eq_true h12
      have n23 := of_decide_eq_false h23
      exact False.elim (hiso_imp .b3 (by decide) (fun a ha hne => by
        cases a
        · exact absurd rfl ha
        · exact fun h => n23 (e12.symm.trans h)
        · exact fun h => n23 h
        · exact absurd rfl hne))
    · exact ⟨of_decide_eq_true h12, of_decide_eq_true h23⟩

theorem one_singleton_perm_monochrome (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1)
    (honly : ∀ z, blockSize c (c z) = 1 → z = vert000) (p : AxisPerm) :
    c (applyPerm p ⟨.b1, .b0, .b0⟩) = c (applyPerm p ⟨.b2, .b0, .b0⟩) ∧
    c (applyPerm p ⟨.b2, .b0, .b0⟩) = c (applyPerm p ⟨.b3, .b0, .b0⟩) := by
  let c' : Vert → Nat := fun x => c (applyPerm p x)
  have heq' : IsEquitable c' := by
    intro u v huv k
    have hdeg : ∀ w, degToBlock c' w k = degToBlock c (applyPerm p w) k := fun w => by
      unfold degToBlock c'
      have h1 : countVerts (fun z => adj w z && decide (c (applyPerm p z) = k)) =
          countVerts (fun z => adj (applyPerm p w) (applyPerm p z) &&
            decide (c (applyPerm p z) = k)) := by
        unfold countVerts
        exact countList_congr allVerts (fun z _ => by unfold adj; rw [applyPerm_dist])
      rw [h1]
      exact countVerts_bij (applyPerm p) (applyPerm (invPerm p))
        (applyPerm_inv_left p) (applyPerm_inv_right p)
        (fun z => adj (applyPerm p w) z && decide (c z = k))
    rw [hdeg u, hdeg v]
    exact heq (applyPerm p u) (applyPerm p v) huv k
  have hbs' : ∀ k, blockSize c' k = blockSize c k := fun k =>
    countVerts_bij (applyPerm p) (applyPerm (invPerm p))
      (applyPerm_inv_left p) (applyPerm_inv_right p) (fun z => decide (c z = k))
  have hp0 : applyPerm p vert000 = vert000 := by cases p <;> rfl
  have hu' : blockSize c' (c' vert000) = 1 := by
    rw [hbs']; dsimp [c']; rw [hp0]; exact hu
  have honly' : ∀ z, blockSize c' (c' z) = 1 → z = vert000 := fun z hz => by
    rw [hbs'] at hz
    have h1 : applyPerm p z = vert000 := honly (applyPerm p z) hz
    rw [← applyPerm_inv_left p z, h1]
    cases p <;> rfl
  exact one_singleton_n1_monochrome_axis0 c' heq' hu' honly'

theorem one_singleton_at_origin_thirty_six (c : Vert → Nat) (heq : IsEquitable c)
    (hu : blockSize c (c vert000) = 1)
    (h1 : countVerticesWithBlockSize c 1 = 1) :
    36 ≤ countThreeDivVertices c := by
  have honly : ∀ z, blockSize c (c z) = 1 → z = vert000 := fun z hz =>
    countList_eq_one_unique (fun w => decide (blockSize c (c w) = 1)) nodup_allVerts h1
      (mem_allVerts z) (decide_eq_true hz) (mem_allVerts vert000) (decide_eq_true hu)
  have ht0 := one_singleton_perm_monochrome c heq hu honly .p012
  have ht1 := one_singleton_perm_monochrome c heq hu honly .p102
  have ht2 := one_singleton_perm_monochrome c heq hu honly .p210
  have hU1 : IsUnionOfBlocks c one_N1 := fun x y hxy => by
    unfold one_N1; rw [singleton_shell_invariance c heq vert000 hu x y hxy]
  -- Every block in N1(vert000) is a union of full triangles T0, T1, T2, hence size 3, 6, or 9!
  have hN1_3 : ∀ z, one_N1 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    let p0 : Vert → Bool := fun x => (x.c0 != .b0) && (x.c1 == .b0) && (x.c2 == .b0)
    let p1 : Vert → Bool := fun x => (x.c0 == .b0) && (x.c1 != .b0) && (x.c2 == .b0)
    let p2 : Vert → Bool := fun x => (x.c0 == .b0) && (x.c1 == .b0) && (x.c2 != .b0)
    have hsplit : blockSize c (c z) =
        countVerts (fun x => p0 x && decide (c x = c z)) +
        countVerts (fun x => p1 x && decide (c x = c z)) +
        countVerts (fun x => p2 x && decide (c x = c z)) := by
      have hd1 : ∀ x, x ∈ allVerts →
          !((p0 x && decide (c x = c z)) && (p1 x && decide (c x = c z))) = true := fun x _ => by
        cases x with | mk a b d =>
        cases a <;> cases b <;> cases d <;> cases decide (c ⟨_, _, _⟩ = c z) <;> rfl
      have hd2 : ∀ x, x ∈ allVerts →
          !(((p0 x && decide (c x = c z)) || (p1 x && decide (c x = c z))) &&
            (p2 x && decide (c x = c z))) = true := fun x _ => by
        cases x with | mk a b d =>
        cases a <;> cases b <;> cases d <;> cases decide (c ⟨_, _, _⟩ = c z) <;> rfl
      unfold blockSize countVerts
      rw [← countList_disjoint_or _ _ allVerts hd1, ← countList_disjoint_or _ _ allVerts hd2]
      exact countList_congr allVerts (fun x _ => by
        cases hcx : decide (c x = c z)
        · cases p0 x <;> cases p1 x <;> cases p2 x <;> rfl
        · have hx1 : one_N1 x = true := (hU1 x z (of_decide_eq_true hcx)).trans hz
          cases x with | mk a b d => cases a <;> cases b <;> cases d <;>
            first | exact Bool.noConfusion hx1 | rfl)
    have hc0 : 3 ∣ countVerts (fun x => p0 x && decide (c x = c z)) := by
      cases h : decide (c ⟨.b1, .b0, .b0⟩ = c z)
      · have hzero : countVerts (fun x => p0 x && decide (c x = c z)) = 0 := by
          unfold countVerts
          exact countList_eq_zero_of_all_false _ allVerts (fun x _ => by
            cases x with | mk a b d => cases a <;> cases b <;> cases d <;>
              first | rfl
                    | exact decide_eq_false (of_decide_eq_false h)
                    | exact decide_eq_false (fun he => of_decide_eq_false h (ht0.1.trans he))
                    | exact decide_eq_false (fun he => of_decide_eq_false h ((ht0.1.trans ht0.2).trans he)))
        rw [hzero]; exact ⟨0, rfl⟩
      · have h3 : countVerts (fun x => p0 x && decide (c x = c z)) = 3 := by
          have hcg : countVerts (fun x => p0 x && decide (c x = c z)) = countVerts p0 := by
            unfold countVerts
            exact countList_congr allVerts (fun x _ => by
              cases x with | mk a b d => cases a <;> cases b <;> cases d <;>
                first | rfl
                      | exact decide_eq_true (of_decide_eq_true h)
                      | exact decide_eq_true (ht0.1.symm.trans (of_decide_eq_true h))
                      | exact decide_eq_true ((ht0.1.trans ht0.2).symm.trans (of_decide_eq_true h)))
          rw [hcg]; decide
        rw [h3]; exact ⟨1, rfl⟩
    have hc1 : 3 ∣ countVerts (fun x => p1 x && decide (c x = c z)) := by
      cases h : decide (c ⟨.b0, .b1, .b0⟩ = c z)
      · have hzero : countVerts (fun x => p1 x && decide (c x = c z)) = 0 := by
          unfold countVerts
          exact countList_eq_zero_of_all_false _ allVerts (fun x _ => by
            cases x with | mk a b d => cases a <;> cases b <;> cases d <;>
              first | rfl
                    | exact decide_eq_false (of_decide_eq_false h)
                    | exact decide_eq_false (fun he => of_decide_eq_false h (ht1.1.trans he))
                    | exact decide_eq_false (fun he => of_decide_eq_false h ((ht1.1.trans ht1.2).trans he)))
        rw [hzero]; exact ⟨0, rfl⟩
      · have h3 : countVerts (fun x => p1 x && decide (c x = c z)) = 3 := by
          have hcg : countVerts (fun x => p1 x && decide (c x = c z)) = countVerts p1 := by
            unfold countVerts
            exact countList_congr allVerts (fun x _ => by
              cases x with | mk a b d => cases a <;> cases b <;> cases d <;>
                first | rfl
                      | exact decide_eq_true (of_decide_eq_true h)
                      | exact decide_eq_true (ht1.1.symm.trans (of_decide_eq_true h))
                      | exact decide_eq_true ((ht1.1.trans ht1.2).symm.trans (of_decide_eq_true h)))
          rw [hcg]; decide
        rw [h3]; exact ⟨1, rfl⟩
    have hc2 : 3 ∣ countVerts (fun x => p2 x && decide (c x = c z)) := by
      cases h : decide (c ⟨.b0, .b0, .b1⟩ = c z)
      · have hzero : countVerts (fun x => p2 x && decide (c x = c z)) = 0 := by
          unfold countVerts
          exact countList_eq_zero_of_all_false _ allVerts (fun x _ => by
            cases x with | mk a b d => cases a <;> cases b <;> cases d <;>
              first | rfl
                    | exact decide_eq_false (of_decide_eq_false h)
                    | exact decide_eq_false (fun he => of_decide_eq_false h (ht2.1.trans he))
                    | exact decide_eq_false (fun he => of_decide_eq_false h ((ht2.1.trans ht2.2).trans he)))
        rw [hzero]; exact ⟨0, rfl⟩
      · have h3 : countVerts (fun x => p2 x && decide (c x = c z)) = 3 := by
          have hcg : countVerts (fun x => p2 x && decide (c x = c z)) = countVerts p2 := by
            unfold countVerts
            exact countList_congr allVerts (fun x _ => by
              cases x with | mk a b d => cases a <;> cases b <;> cases d <;>
                first | rfl
                      | exact decide_eq_true (of_decide_eq_true h)
                      | exact decide_eq_true (ht2.1.symm.trans (of_decide_eq_true h))
                      | exact decide_eq_true ((ht2.1.trans ht2.2).symm.trans (of_decide_eq_true h)))
          rw [hcg]; decide
        rw [h3]; exact ⟨1, rfl⟩
    rw [hsplit]
    exact nat_dvd_add (nat_dvd_add hc0 hc1) hc2
  have hN2_3 : ∀ z, one_N2 z = true → 3 ∣ blockSize c (c z) := fun z hz => by
    have hdeg : degToSet z one_N1 = 2 := by
      rw [degToSet_eq_neighbors]
      exact Nat.eq_of_beq_eq_true (bool_of_imp (forall_verts_of_all one_deg_N2 z) hz)
    exact three_div_transfer c heq one_N1 hU1 hN1_3 z (Or.inr hdeg)
  unfold countThreeDivVertices
  rw [← one_count_forced]
  exact countVerts_le_of_imp _ _ (fun z hfz => by
    unfold one_forced at hfz
    cases h1z : one_N1 z
    · rw [h1z] at hfz
      exact decide_eq_true (mod_three_eq_zero_of_dvd_le_64 (blockSize_le_64 c (c z)) (hN2_3 z hfz))
    · exact decide_eq_true (mod_three_eq_zero_of_dvd_le_64 (blockSize_le_64 c (c z)) (hN1_3 z h1z)))

theorem one_singleton_three_div_lower_bound (c : Vert → Nat)
    (heq : IsEquitable c) (h1 : countVerticesWithBlockSize c 1 = 1) :
    36 ≤ countThreeDivVertices c := by
  match exists_mem_of_countList_pos (fun v => decide (blockSize c (c v) = 1)) (xs := allVerts)
      (by change 0 < countVerticesWithBlockSize c 1; rw [h1]; exact Nat.succ_pos 0) with
  | ⟨u, _, hu_b⟩ =>
    have hu : blockSize c (c u) = 1 := of_decide_eq_true hu_b
    let c' := transportColor u u c
    have heq' : IsEquitable c' := transport_isEquitable u u c heq
    have h1' : countVerticesWithBlockSize c' 1 = 1 := by
      rw [transport_countWithBlockSize]; exact h1
    have hu' : blockSize c' (c' vert000) = 1 := by
      change blockSize (transportColor u u c) (transportColor u u c vert000) = 1
      rw [transport_blockSize]
      unfold transportColor
      rw [← autMap_u u u, autInv_left]
      exact hu
    rw [← transport_countThreeDiv u u c]
    exact one_singleton_at_origin_thirty_six c' heq' hu' h1'

/-! ### Boundary B: Exactly 3 Singletons Is Impossible (Tri-Distance Forces >= 4 Singletons) -/

def triSig (u v w x : Vert) : Nat :=
  hammingDist x u * 16 + hammingDist x v * 4 + hammingDist x w

def baseXor (a b : Base) : Base :=
  match a, b with
  | .b0, x => x
  | x, .b0 => x
  | .b1, .b1 | .b2, .b2 | .b3, .b3 => .b0
  | .b1, .b2 | .b2, .b1 => .b3
  | .b1, .b3 | .b3, .b1 => .b2
  | .b2, .b3 | .b3, .b2 => .b1

def baseMaj (a b c : Base) : Option Base :=
  if a = b then some a
  else if a = c then some a
  else if b = c then some b
  else none

def fourthVert (u v w : Vert) : Vert :=
  let m0 := baseMaj u.c0 v.c0 w.c0
  let m1 := baseMaj u.c1 v.c1 w.c1
  let m2 := baseMaj u.c2 v.c2 w.c2
  let n3 : Nat :=
    (match m0 with | none => 1 | some _ => 0) +
    (match m1 with | none => 1 | some _ => 0) +
    (match m2 with | none => 1 | some _ => 0)
  let zXor : Vert :=
    ⟨baseXor (baseXor u.c0 v.c0) w.c0,
     baseXor (baseXor u.c1 v.c1) w.c1,
     baseXor (baseXor u.c2 v.c2) w.c2⟩
  if n3 = 0 ∨ n3 = 3 then zXor
  else
    let zB : Vert :=
      ⟨match m0 with | some m => m | none => w.c0,
       match m1 with | some m => m | none => w.c1,
       match m2 with | some m => m | none => w.c2⟩
    if zB ≠ w then zB
    else
      let zE : Vert :=
        ⟨match m0 with | some m => m | none => u.c0,
         match m1 with | some m => m | none => u.c1,
         match m2 with | some m => m | none => u.c2⟩
      if zE ≠ u then zE
      else
        let zC : Vert :=
          ⟨match m0 with | some _ => baseXor (baseXor u.c0 v.c0) w.c0 | none => u.c0,
           match m1 with | some _ => baseXor (baseXor u.c1 v.c1) w.c1 | none => u.c1,
           match m2 with | some _ => baseXor (baseXor u.c2 v.c2) w.c2 | none => u.c2⟩
        if zC ≠ u then zC else zXor

def isUniqueTriSig (u v w z : Vert) : Bool :=
  allVerts.all (fun y => !(triSig u v w y == triSig u v w z) || decide (y = z))

def fourthVertOk (vrep w : Vert) : Bool :=
  let z := fourthVert vert000 vrep w
  decide (z ≠ vert000) && decide (z ≠ vrep) && decide (z ≠ w) && isUniqueTriSig vert000 vrep w z

theorem bool_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem fourthVert_valid_d1 :
    allVerts.all (fun w => decide (w = vert000) || decide (w = vert100) || fourthVertOk vert100 w) = true := by
  decide

theorem fourthVert_valid_d2 :
    allVerts.all (fun w => decide (w = vert000) || decide (w = vert110) || fourthVertOk vert110 w) = true := by
  decide

theorem fourthVert_valid_d3 :
    allVerts.all (fun w => decide (w = vert000) || decide (w = vert111) || fourthVertOk vert111 w) = true := by
  decide

theorem no_three_singleton_equitable_partition (c : Vert → Nat) (heq : IsEquitable c) :
    countVerticesWithBlockSize c 1 ≠ 3 := by
  intro h3
  have hge3 : 3 ≤ countVerticesWithBlockSize c 1 := by rw [h3]; exact Nat.le_refl 3
  match exists_three_of_countList_ge_three (fun v => decide (blockSize c (c v) = 1)) nodup_allVerts hge3 with
  | ⟨u, v, w, _, _, _, huv, huw, hvw, hu_b, hv_b, hw_b⟩ =>
    let c' := transportColor u v c
    let w' := autMap u v w
    have heq' := transport_isEquitable u v c heq
    have h3' : countVerticesWithBlockSize c' 1 = 3 := by
      rw [transport_countWithBlockSize]; exact h3
    have hu' : blockSize c' (c' vert000) = 1 := by
      change blockSize (transportColor u v c) (transportColor u v c vert000) = 1
      rw [transport_blockSize]
      unfold transportColor
      rw [← autMap_u u v, autInv_left]
      exact of_decide_eq_true hu_b
    have hw' : blockSize c' (c' w') = 1 := by
      change blockSize (transportColor u v c) (transportColor u v c w') = 1
      rw [transport_blockSize]
      unfold transportColor w'
      rw [autInv_left]
      exact of_decide_eq_true hw_b
    have hne_uw : w' ≠ vert000 := fun he => by
      have := congrArg (autInv u v) he
      rw [autInv_left, ← autMap_u u v, autInv_left] at this
      exact huw this.symm
    have hsub : ∀ vrep : Vert, vrep ≠ vert000 → w' ≠ vrep →
        blockSize c' (c' vrep) = 1 → fourthVertOk vrep w' = true → False :=
      fun vrep hne_uv hne_vw hvrep hok => by
        let z := fourthVert vert000 vrep w'
        have ⟨h123, huniq⟩ := bool_and_split hok
        have ⟨h12, hzw_b⟩ := bool_and_split h123
        have ⟨hzu_b, hzv_b⟩ := bool_and_split h12
        have hzu : z ≠ vert000 := of_decide_eq_true hzu_b
        have hzv : z ≠ vrep := of_decide_eq_true hzv_b
        have hzw : z ≠ w' := of_decide_eq_true hzw_b
        have hz1 : blockSize c' (c' z) = 1 := by
          apply (blockSize_eq_one_iff c' z).mpr
          intro y hy
          have hsig : (triSig vert000 vrep w' y == triSig vert000 vrep w' z) = true := by
            have heq_sig : triSig vert000 vrep w' y = triSig vert000 vrep w' z := by
              unfold triSig
              rw [singleton_shell_invariance c' heq' vert000 hu' y z hy,
                  singleton_shell_invariance c' heq' vrep hvrep y z hy,
                  singleton_shell_invariance c' heq' w' hw' y z hy]
            rw [heq_sig]; exact nat_beq_refl _
          exact of_decide_eq_true (bool_of_imp (forall_verts_of_all huniq y) hsig)
        let p : Vert → Bool := fun x => decide (blockSize c' (c' x) = 1)
        have hsplit := countList_split p (fun x => decide (x = z)) allVerts
        have hpos : 1 ≤ countList (fun x => p x && decide (x = z)) allVerts :=
          countList_pos_of_mem (fun x => p x && decide (x = z)) allVerts z (mem_allVerts z)
            (by dsimp [p]; rw [decide_eq_true hz1, decide_eq_true rfl]; rfl)
        have hge3_rest : 3 ≤ countList (fun x => p x && !decide (x = z)) allVerts :=
          countList_ge_three_of_ne (fun x => p x && !decide (x = z)) nodup_allVerts
            (mem_allVerts vert000) (mem_allVerts vrep) (mem_allVerts w')
            (fun h => hne_uv h.symm) (fun h => hne_uw h.symm) (fun h => hne_vw h.symm)
            (by dsimp [p]; rw [decide_eq_true hu', decide_eq_false (fun h => hzu h.symm)]; rfl)
            (by dsimp [p]; rw [decide_eq_true hvrep, decide_eq_false (fun h => hzv h.symm)]; rfl)
            (by dsimp [p]; rw [decide_eq_true hw', decide_eq_false (fun h => hzw h.symm)]; rfl)
        have hge4 : 4 ≤ countVerticesWithBlockSize c' 1 := by
          change 4 ≤ countList p allVerts
          rw [hsplit]
          exact Nat.add_le_add hpos hge3_rest
        rw [h3'] at hge4
        exact absurd hge4 (by decide)
    cases autMap_v_cases u v huv with
    | inl h1 =>
      have hv' : blockSize c' (c' vert100) = 1 := by
        change blockSize (transportColor u v c) (transportColor u v c vert100) = 1
        rw [transport_blockSize]
        unfold transportColor
        rw [← h1.2, autInv_left]
        exact of_decide_eq_true hv_b
      have hne_vw : w' ≠ vert100 := fun he => by
        have := congrArg (autInv u v) (he.trans h1.2.symm)
        rw [autInv_left, autInv_left] at this
        exact hvw this.symm
      have hchk := forall_verts_of_all fourthVert_valid_d1 w'
      rw [decide_eq_false hne_uw, decide_eq_false hne_vw] at hchk
      exact hsub vert100 (by decide) hne_vw hv' hchk
    | inr hor =>
      cases hor with
      | inl h2c =>
        have hv' : blockSize c' (c' vert110) = 1 := by
          change blockSize (transportColor u v c) (transportColor u v c vert110) = 1
          rw [transport_blockSize]
          unfold transportColor
          rw [← h2c.2, autInv_left]
          exact of_decide_eq_true hv_b
        have hne_vw : w' ≠ vert110 := fun he => by
          have := congrArg (autInv u v) (he.trans h2c.2.symm)
          rw [autInv_left, autInv_left] at this
          exact hvw this.symm
        have hchk := forall_verts_of_all fourthVert_valid_d2 w'
        rw [decide_eq_false hne_uw, decide_eq_false hne_vw] at hchk
        exact hsub vert110 (by decide) hne_vw hv' hchk
      | inr h3c =>
        have hv' : blockSize c' (c' vert111) = 1 := by
          change blockSize (transportColor u v c) (transportColor u v c vert111) = 1
          rw [transport_blockSize]
          unfold transportColor
          rw [← h3c.2, autInv_left]
          exact of_decide_eq_true hv_b
        have hne_vw : w' ≠ vert111 := fun he => by
          have := congrArg (autInv u v) (he.trans h3c.2.symm)
          rw [autInv_left, autInv_left] at this
          exact hvw this.symm
        have hchk := forall_verts_of_all fourthVert_valid_d3 w'
        rw [decide_eq_false hne_uw, decide_eq_false hne_vw] at hchk
        exact hsub vert111 (by decide) hne_vw hv' hchk

/-! ## Section 10: Explicit Sharpness Witnesses, 21-Block Control, and Standard Genetic Code -/

theorem beq_nat_eq_decide (a b : Nat) : (a == b) = decide (a = b) := by
  cases h : (a == b)
  · symm
    exact decide_eq_false (fun he => by
      rw [he] at h
      have ht : (b == b) = true := nat_beq_refl b
      rw [ht] at h; exact Bool.noConfusion h)
  · symm; exact decide_eq_true (Nat.eq_of_beq_eq_true h)

def firstVertOfColor (c : Vert → Nat) (k : Nat) : Vert :=
  match allVerts.find? (fun v => c v == k) with
  | some v => v
  | none => vert000

def isEquitableBool (c : Vert → Nat) (colors : List Nat) : Bool :=
  allVerts.all (fun u =>
    let nu := (neighbors u).map c
    let nr := (neighbors (firstVertOfColor c (c u))).map c
    colors.all (fun k =>
      countList (fun x => x == k) nu ==
      countList (fun x => x == k) nr))

theorem isEquitable_of_bool (c : Vert → Nat) (colors : List Nat)
    (hcov : ∀ v : Vert, c v ∈ colors)
    (hb : isEquitableBool c colors = true) :
    IsEquitable c := by
  intro u v huv k
  cases hkm : memNat k colors
  · -- k does not appear in colors, so neither u nor v has any neighbors of color k
    have h0 : ∀ w : Vert, degToBlock c w k = 0 := fun w => by
      unfold degToBlock countVerts
      exact countList_eq_zero_of_all_false _ allVerts (fun z _ => by
        cases hcz : decide (c z = k)
        · cases adj w z <;> rfl
        · have hkmem : k ∈ colors := (of_decide_eq_true hcz) ▸ hcov z
          have hmt := (memNat_iff k colors).mpr hkmem
          rw [hkm] at hmt; exact Bool.noConfusion hmt)
    rw [h0 u, h0 v]
  · have hku := forall_of_list_all colors (forall_verts_of_all hb u) k ((memNat_iff k colors).mp hkm)
    have hkv := forall_of_list_all colors (forall_verts_of_all hb v) k ((memNat_iff k colors).mp hkm)
    have hrewrite : ∀ w : Vert,
        countList (fun x => x == k) ((neighbors w).map c) =
        countList (fun z => decide (c z = k)) (neighbors w) := fun w => by
      rw [countList_map]
      exact countList_congr (neighbors w) (fun z _ => beq_nat_eq_decide (c z) k)
    have hequ : countList (fun w => decide (c w = k)) (neighbors u) =
        countList (fun w => decide (c w = k)) (neighbors (firstVertOfColor c (c u))) := by
      rw [← hrewrite u, ← hrewrite (firstVertOfColor c (c u))]
      exact Nat.eq_of_beq_eq_true hku
    have heqv : countList (fun w => decide (c w = k)) (neighbors v) =
        countList (fun w => decide (c w = k)) (neighbors (firstVertOfColor c (c v))) := by
      rw [← hrewrite v, ← hrewrite (firstVertOfColor c (c v))]
      exact Nat.eq_of_beq_eq_true hkv
    rw [degToBlock_eq_neighbors, degToBlock_eq_neighbors, hequ, heqv, huv]

/-! ### Sharpness Witness 1: d = 1 (9 blocks, sizes [18,12,9,9,6,6,2,1,1], 60 vertices in 3-div blocks) -/

def witnessD1 (x : Vert) : Nat :=
  hammingDist x vert000 * 4 + hammingDist x vert100

theorem sharpness_d1_60 :
    IsEquitable witnessD1 ∧
    countVerticesWithBlockSize witnessD1 1 = 2 ∧
    countThreeDivVertices witnessD1 = 60 := by
  let cols : List Nat := [1, 4, 5, 6, 9, 10, 11, 14, 15]
  have hnd : NodupList cols := nodup_of_nodupDecBool cols (by decide)
  have hcov : ∀ v, witnessD1 v ∈ cols := by
    have h : allVerts.all (fun v => memNat (witnessD1 v) cols) = true := by decide
    exact fun v => (memNat_iff _ _).mp (forall_verts_of_all h v)
  refine ⟨isEquitable_of_bool witnessD1 cols hcov (by decide), ?_, ?_⟩
  · unfold countVerticesWithBlockSize
    rw [countVerts_eq_by_colors witnessD1 (fun k => decide (blockSize witnessD1 k = 1)) cols hnd hcov]
    decide
  · unfold countThreeDivVertices
    rw [countVerts_eq_by_colors witnessD1 (fun k => decide (blockSize witnessD1 k % 3 = 0)) cols hnd hcov]
    decide

/-! ### Sharpness Witness 2: d = 2 (12 blocks, sizes [12,12,12,6,4,4,4,3,3,2,1,1], 48 vertices in 3-div blocks) -/

def witnessD2 (x : Vert) : Nat :=
  if hammingDist x vert000 = 2 ∧ hammingDist x vert110 = 2 then
    if x.c2 = .b0 then 20 else 21
  else
    hammingDist x vert000 * 4 + hammingDist x vert110

theorem sharpness_d2_48 :
    IsEquitable witnessD2 ∧
    countVerticesWithBlockSize witnessD2 1 = 2 ∧
    countThreeDivVertices witnessD2 = 48 := by
  let cols : List Nat := [2, 5, 6, 7, 8, 9, 11, 13, 14, 15, 20, 21]
  have hnd : NodupList cols := nodup_of_nodupDecBool cols (by decide)
  have hcov : ∀ v, witnessD2 v ∈ cols := by
    have h : allVerts.all (fun v => memNat (witnessD2 v) cols) = true := by decide
    exact fun v => (memNat_iff _ _).mp (forall_verts_of_all h v)
  refine ⟨isEquitable_of_bool witnessD2 cols hcov (by decide), ?_, ?_⟩
  · unfold countVerticesWithBlockSize
    rw [countVerts_eq_by_colors witnessD2 (fun k => decide (blockSize witnessD2 k = 1)) cols hnd hcov]
    decide
  · unfold countThreeDivVertices
    rw [countVerts_eq_by_colors witnessD2 (fun k => decide (blockSize witnessD2 k % 3 = 0)) cols hnd hcov]
    decide

/-! ### Sharpness Witness 3: d = 3 (10 blocks, sizes [12,12,12,8,6,6,3,3,1,1], 54 vertices in 3-div blocks) -/

def witnessD3 (x : Vert) : Nat :=
  hammingDist x vert000 * 4 + hammingDist x vert111

theorem sharpness_d3_54 :
    IsEquitable witnessD3 ∧
    countVerticesWithBlockSize witnessD3 1 = 2 ∧
    countThreeDivVertices witnessD3 = 54 := by
  let cols : List Nat := [3, 6, 7, 9, 10, 11, 12, 13, 14, 15]
  have hnd : NodupList cols := nodup_of_nodupDecBool cols (by decide)
  have hcov : ∀ v, witnessD3 v ∈ cols := by
    have h : allVerts.all (fun v => memNat (witnessD3 v) cols) = true := by decide
    exact fun v => (memNat_iff _ _).mp (forall_verts_of_all h v)
  refine ⟨isEquitable_of_bool witnessD3 cols hcov (by decide), ?_, ?_⟩
  · unfold countVerticesWithBlockSize
    rw [countVerts_eq_by_colors witnessD3 (fun k => decide (blockSize witnessD3 k = 1)) cols hnd hcov]
    decide
  · unfold countThreeDivVertices
    rw [countVerts_eq_by_colors witnessD3 (fun k => decide (blockSize witnessD3 k % 3 = 0)) cols hnd hcov]
    decide

/-! ### Boundary C: Explicit 21-Block Equitable Partition with 4 Singletons (8^2, 4^7, 2^8, 1^4), 0 Three-Divisible Vertices -/

def witness21Blocks (x : Vert) : Fin 21 :=
  let a : Nat := match x.c0 with | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b3 => 2
  let b : Nat := match x.c1, x.c2 with
    | .b0, .b0 => 0
    | .b3, .b3 => 1
    | .b0, .b3 | .b3, .b0 => 2
    | .b1, .b1 | .b2, .b2 => 3
    | .b1, .b2 | .b2, .b1 => 4
    | .b0, .b1 | .b0, .b2 | .b1, .b0 | .b2, .b0 => 5
    | .b1, .b3 | .b2, .b3 | .b3, .b1 | .b3, .b2 => 6
  ⟨a * 7 + b, by
    cases x with | mk c0 c1 c2 =>
    cases c0 <;> cases c1 <;> cases c2 <;> decide⟩

theorem exists_21_block_equitable_4_singletons :
    IsEquitable (fun v => (witness21Blocks v).val) ∧
    countBlocksOfSize21 witness21Blocks 8 = 2 ∧
    countBlocksOfSize21 witness21Blocks 4 = 7 ∧
    countBlocksOfSize21 witness21Blocks 2 = 8 ∧
    countBlocksOfSize21 witness21Blocks 1 = 4 ∧
    countThreeDivVertices (fun v => (witness21Blocks v).val) = 0 := by
  have hcov : ∀ v, (witness21Blocks v).val ∈ allColors21 := fun v =>
    mem_allColors21 (witness21Blocks v)
  refine ⟨isEquitable_of_bool (fun v => (witness21Blocks v).val) allColors21 hcov (by decide),
          by decide, by decide, by decide, by decide, ?_⟩
  unfold countThreeDivVertices
  rw [countVerts_eq_by_colors (fun v => (witness21Blocks v).val)
        (fun k => decide (blockSize (fun v => (witness21Blocks v).val) k % 3 = 0))
        allColors21 nodup_allColors21 hcov]
  decide

/-! ### Standard Genetic Code on H(3,4) (U=b0, C=b1, A=b2, G=b3) -/

-- 21 classes: 0=Phe, 1=Leu, 2=Ile, 3=Met, 4=Val, 5=Ser, 6=Pro, 7=Thr, 8=Ala, 9=Tyr,
-- 10=Stop, 11=His, 12=Gln, 13=Asn, 14=Lys, 15=Asp, 16=Glu, 17=Cys, 18=Trp, 19=Arg, 20=Gly
def stdGeneticCode (x : Vert) : Fin 21 :=
  match x.c0, x.c1, x.c2 with
  | .b0, .b0, .b0 | .b0, .b0, .b1 => ⟨0, by decide⟩   -- UUU, UUC: Phe (2)
  | .b0, .b0, .b2 | .b0, .b0, .b3
  | .b1, .b0, .b0 | .b1, .b0, .b1
  | .b1, .b0, .b2 | .b1, .b0, .b3 => ⟨1, by decide⟩   -- UUA, UUG, CU*: Leu (6)
  | .b2, .b0, .b0 | .b2, .b0, .b1
  | .b2, .b0, .b2 => ⟨2, by decide⟩                   -- AUU, AUC, AUA: Ile (3)
  | .b2, .b0, .b3 => ⟨3, by decide⟩                   -- AUG: Met (1)
  | .b3, .b0, _   => ⟨4, by decide⟩                   -- GU*: Val (4)
  | .b0, .b1, _
  | .b2, .b3, .b0 | .b2, .b3, .b1 => ⟨5, by decide⟩   -- UC*, AGU, AGC: Ser (6)
  | .b1, .b1, _   => ⟨6, by decide⟩                   -- CC*: Pro (4)
  | .b2, .b1, _   => ⟨7, by decide⟩                   -- AC*: Thr (4)
  | .b3, .b1, _   => ⟨8, by decide⟩                   -- GC*: Ala (4)
  | .b0, .b2, .b0 | .b0, .b2, .b1 => ⟨9, by decide⟩   -- UAU, UAC: Tyr (2)
  | .b0, .b2, .b2 | .b0, .b2, .b3
  | .b0, .b3, .b2 => ⟨10, by decide⟩                  -- UAA, UAG, UGA: Stop (3)
  | .b1, .b2, .b0 | .b1, .b2, .b1 => ⟨11, by decide⟩  -- CAU, CAC: His (2)
  | .b1, .b2, .b2 | .b1, .b2, .b3 => ⟨12, by decide⟩  -- CAA, CAG: Gln (2)
  | .b2, .b2, .b0 | .b2, .b2, .b1 => ⟨13, by decide⟩  -- AAU, AAC: Asn (2)
  | .b2, .b2, .b2 | .b2, .b2, .b3 => ⟨14, by decide⟩  -- AAA, AAG: Lys (2)
  | .b3, .b2, .b0 | .b3, .b2, .b1 => ⟨15, by decide⟩  -- GAU, GAC: Asp (2)
  | .b3, .b2, .b2 | .b3, .b2, .b3 => ⟨16, by decide⟩  -- GAA, GAG: Glu (2)
  | .b0, .b3, .b0 | .b0, .b3, .b1 => ⟨17, by decide⟩  -- UGU, UGC: Cys (2)
  | .b0, .b3, .b3 => ⟨18, by decide⟩                  -- UGG: Trp (1)
  | .b1, .b3, _
  | .b2, .b3, .b2 | .b2, .b3, .b3 => ⟨19, by decide⟩  -- CG*, AGA, AGG: Arg (6)
  | .b3, .b3, _   => ⟨20, by decide⟩                  -- GG*: Gly (4)

def codonAUG : Vert := ⟨.b2, .b0, .b3⟩
def codonUGG : Vert := ⟨.b0, .b3, .b3⟩

def blockNbrColors21 (c : Vert → Fin 21) (i : Nat) : List (List Nat) :=
  (allVerts.filter (fun v => (c v).val == i)).map
    (fun v => (neighbors v).map (fun w => (c w).val))

def pairSpreadOnBlock (bnc : List (List Nat)) (j : Nat) : Nat :=
  let degs := bnc.map (fun nc => countList (fun x => x == j) nc)
  let mx := degs.foldl Nat.max 0
  let mn := degs.foldl Nat.min 9
  mx - mn

def pairSpread21 (c : Vert → Fin 21) (i j : Nat) : Nat :=
  pairSpreadOnBlock (blockNbrColors21 c i) j

def countNonEquitableBlocks21 (c : Vert → Fin 21) : Nat :=
  countList (fun i =>
    let bnc := blockNbrColors21 c i
    allColors21.any (fun j => pairSpreadOnBlock bnc j != 0)) allColors21

def countNonConstantPairs21 (c : Vert → Fin 21) : Nat :=
  sumList (fun i =>
    let bnc := blockNbrColors21 c i
    countList (fun j => pairSpreadOnBlock bnc j != 0) allColors21) allColors21

def totalL1Spread21 (c : Vert → Fin 21) : Nat :=
  sumList (fun i =>
    let bnc := blockNbrColors21 c i
    sumList (fun j => pairSpreadOnBlock bnc j) allColors21) allColors21

theorem std_genetic_code_has_multiset : HasGeneticCodeMultiset stdGeneticCode := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem std_genetic_code_singleton_dist_eq_two :
    hammingDist codonAUG codonUGG = 2 ∧
    blockSize (fun v => (stdGeneticCode v).val) (stdGeneticCode codonAUG).val = 1 ∧
    blockSize (fun v => (stdGeneticCode v).val) (stdGeneticCode codonUGG).val = 1 := by
  decide

theorem std_genetic_code_not_equitable : ¬ IsEquitable (fun v => (stdGeneticCode v).val) :=
  genetic_code_multiset_no_equitable_partition stdGeneticCode std_genetic_code_has_multiset

theorem std_genetic_code_exact_defects :
    countNonEquitableBlocks21 stdGeneticCode = 11 ∧
    countNonConstantPairs21 stdGeneticCode = 77 ∧
    totalL1Spread21 stdGeneticCode = 89 := by
  decide

end HammingH34Equitable
