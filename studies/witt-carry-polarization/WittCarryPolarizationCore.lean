/-!
# WittCarryPolarizationCore: Divided-Power Algebra and Conditional Factorial Precision Bounds

Standalone pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero external imports,
zero `sorry`, zero `native_decide`, zero custom axioms) establishing the following algebraic and conditional arithmetic statements:

1. **Exact `W_2(F_p)` Witt-Carry Block-Merge Homomorphism & Universal Upper Bounds:**
   - Pure-`Init` Euclid's lemma, modular inverses, Wilson's theorem `(p-1)! ≡ -1 (mod p)`,
     and exact prime binomial quotient identity `j! * (p-j)! * (C(p,j)/p) = (p-1)!`.
   - For every prime `p`, every commutative ring `R` of characteristic `p`, and any
     commuting square-zero generators `B_i` (`B_i^2 = 0`), disjoint block merging satisfies
     `D^{[p]}(A ++ C) = D^{[p]}(A) + D^{[p]}(C) + S_1(S(A), S(C))`, where
     `S_1(X, Y) = (X^p + Y^p - (X + Y)^p) / p` is the exact length-2 Witt addition carry.
   - Universal Laplace-expansion permanent theorem `perm_two_type_eq_fact_coeffXY` yielding
     `M_K(p, a) ≤ ⌈a / (p - 1)⌉ - 1` over every splitting ring `K` of `S_1`, plus sharp
     char-2 (`M_K(2, a) ≤ a / 2`) and char-3 (`M_K(3, 6) ≤ 1`, `M_K(3, 7) ≤ 2`,
     `M_K(3, 12) ≤ 3`, `M_K(3, 6m) ≤ 2m - 1`) witnesses.

2. **Universal Field-Independent Multilinear Polarization Lower Bounds:**
   - Steinitz dimension bound `linIndep_length_le_dim` and maximal basis extraction over
     arbitrary fields `K` (including algebraically closed `F_p_bar`).
   - Exact char-2 law: `M_K(2, a) = ⌊a / 2⌋` for every char-2 field `K` and all `a`.
   - Universal odd-char nested-basis permanent-peeling theorem: for every `p ≥ 3` and every
     field `K` with `CharP K p`, `a ≤ p * (p - 1) * M` (i.e. `M_K(p, a) ≥ ⌈a / (p*(p-1))⌉`),
     proving sharp exactness `M_K(3, 6) = 1` and `M_K(3, 7) = 2` over every char-3 field `K`.

3. **Jordan-Splitting Centralizer Non-Recoverability (`p = 2` and `p = 3`):**
   - Explicit involution conjugates `G_2 ∈ Z_{GL_4(F_2)}(D_-)` and `G_3 ∈ Z_{GL_8(F_3)}(D_-)`
     preserving `B_i'^2 = 0`, `[B_i', B_j'] = 0`, `D_-' = D_-`, and (at `p = 3`)
     `(D_-')^{[2]} = D_-^{[2]}` while breaking `(D_-')^{[p]} ≠ D_-^{[p]}`, proving NO
     set-theoretic function `f(D_-)` (or `f(D_-, D_-^{[2]})`) recovers `D_-^{[p]}`.

4. **Conditional factorial precision and length inequalities:**
   - Exact Legendre identity `(p - 1) * v_p(s!) + s_p(s) = s`, exact `p`-adic divisibility
     `p^{v_p(s!)} ∣ s! ∧ ¬ p^{v_p(s!)+1} ∣ s!`, precision floor `e ≥ 1 + v_p(s!)`, and exact
     arithmetic length inequalities under factorial non-divisibility at the Chebyshev window `s = ⌊√a⌋ + 1` and Alman's full
     band `u(a) = min a ((a + ⌊√(4a)⌋) / 2)`.
   - Honest scope boundary: arbitrary non-Taylor `F_p`-linear circuits for `H_n` remain OPEN.
-/

namespace WittCarryPolarization

private theorem ite_true_rw {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_false_rw {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private theorem dite_pos_rw {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by simp [h]

private theorem dite_neg_rw {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if hp : P then a hp else b hp) = b h := by simp [h]

/-- Pure-`Init` factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-! ## Section 1: Minimal Pure-`Init` Commutative Ring, Field, CharP, and Finite Sums -/

class CommRing (R : Type) extends Add R, Neg R, Mul R where
  zero : R
  one : R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = zero
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, one * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace CR

variable {R : Type} [CommRing R]

theorem add_zero (a : R) : a + CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem neg_add_cancel (a : R) : (-a) + a = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_neg_cancel]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CommRing.add_assoc, CommRing.add_comm a b, CommRing.add_assoc]

theorem add_right_comm (a b c : R) : (a + b) + c = (a + c) + b := by
  rw [CommRing.add_assoc, CommRing.add_comm b c, ← CommRing.add_assoc]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  simp only [← CommRing.add_assoc, neg_add_cancel, CommRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c] at h
  exact add_left_cancel h

theorem neg_unique {a b : R} (h : a + b = CommRing.zero) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, CommRing.add_neg_cancel]

theorem neg_zero : (-(CommRing.zero : R)) = CommRing.zero := by
  symm; apply neg_unique; exact CommRing.zero_add CommRing.zero

theorem neg_neg (a : R) : -(-a) = a := by
  symm; apply neg_unique; exact neg_add_cancel a

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := CommRing.add_assoc _ _ _
    _ = a + ((-a) + (b + (-b))) := by rw [add_left_comm b (-a) (-b)]
    _ = a + ((-a) + CommRing.zero) := by rw [CommRing.add_neg_cancel]
    _ = a + (-a) := by rw [add_zero]
    _ = CommRing.zero := CommRing.add_neg_cancel a

theorem neg_eq_zero {a : R} (h : (-a) = CommRing.zero) : a = CommRing.zero := by
  have h1 := congrArg (fun x => -x) h
  rw [neg_neg, neg_zero] at h1
  exact h1

theorem eq_of_add_neg_eq_zero {a b : R} (h : a + (-b) = CommRing.zero) : a = b := by
  have h1 := congrArg (fun x => x + b) h
  rw [CommRing.add_assoc, neg_add_cancel, add_zero, CommRing.zero_add] at h1
  exact h1

theorem mul_one (a : R) : a * CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = (a * c) + (b * c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

theorem mul_right_comm (a b c : R) : (a * b) * c = (a * c) * b := by
  rw [CommRing.mul_assoc, CommRing.mul_comm b c, ← CommRing.mul_assoc]

theorem mul_zero (a : R) : a * CommRing.zero = CommRing.zero := by
  have h : (a * CommRing.zero) + (a * CommRing.zero) = (a * CommRing.zero) + CommRing.zero := by
    rw [← CommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CommRing.zero * a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply neg_unique
  rw [← CommRing.left_distrib, CommRing.add_neg_cancel, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CommRing.mul_comm, mul_neg, CommRing.mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

def natCast : Nat → R
  | 0 => CommRing.zero
  | n + 1 => natCast n + CommRing.one

theorem natCast_zero : (natCast 0 : R) = CommRing.zero := rfl
theorem natCast_one : (natCast 1 : R) = CommRing.one := CommRing.zero_add CommRing.one
theorem natCast_succ (n : Nat) : (natCast (n + 1) : R) = natCast n + CommRing.one := rfl

theorem natCast_add (m n : Nat) : (natCast (m + n) : R) = natCast m + natCast n := by
  induction n with
  | zero => rw [Nat.add_zero, natCast_zero, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, natCast_succ, ih, natCast_succ, CommRing.add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : R) = natCast m * natCast n := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast_zero, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast_succ, CommRing.left_distrib, mul_one]

def pow (a : R) : Nat → R
  | 0 => CommRing.one
  | n + 1 => a * pow a n

theorem pow_zero (a : R) : pow a 0 = CommRing.one := rfl
theorem pow_succ (a : R) (n : Nat) : pow a (n + 1) = a * pow a n := rfl
theorem pow_one (a : R) : pow a 1 = a := mul_one a
theorem pow_two (a : R) : pow a 2 = a * a := by rw [pow_succ, pow_one]

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction m with
  | zero => rw [Nat.zero_add, pow_zero, CommRing.one_mul]
  | succ m ih => rw [Nat.succ_add, pow_succ, pow_succ, ih, CommRing.mul_assoc]

theorem zero_pow {n : Nat} (hn : 0 < n) : pow (CommRing.zero : R) n = CommRing.zero := by
  cases n with
  | zero => cases hn
  | succ k => rw [pow_succ, zero_mul]

/-- Head-cons finite sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => CommRing.zero
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

/-- Head-cons finite product over `Fin n`. -/
def finProd : (n : Nat) → (Fin n → R) → R
  | 0, _ => CommRing.one
  | n + 1, f => f 0 * finProd n (fun i => f i.succ)

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → R) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f i.succ) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [h 0, ih (fun i => h i.succ)]

theorem finProd_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finProd n f = finProd n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finProd]
    rw [h 0, ih (fun i => h i.succ)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (CommRing.zero : R)) = CommRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [finSum]; rw [ih, CommRing.zero_add]

theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => symm; exact CommRing.zero_add CommRing.zero
  | succ n ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    rw [CommRing.add_assoc, add_left_comm (g 0) (finSum n _) _, ← CommRing.add_assoc]

theorem finSum_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih =>
    dsimp [finSum]
    rw [CommRing.left_distrib, ih (fun i => f i.succ)]

theorem finSum_mul_right (n : Nat) (f : Fin n → R) (c : R) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [CommRing.mul_comm, finSum_mul_left]
  apply finSum_congr; intro i; exact CommRing.mul_comm c (f i)

theorem finSum_const (n : Nat) (c : R) :
    finSum n (fun _ => c) = natCast n * c := by
  induction n with
  | zero => rw [natCast_zero, zero_mul]; rfl
  | succ n ih =>
    dsimp [finSum]
    rw [ih, natCast_succ, right_distrib, CommRing.one_mul, CommRing.add_comm]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => dsimp [finSum]; symm; exact finSum_zero n
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i j => f i.succ j), ← finSum_add]

/-- Sum over `0, 1, ..., n-1` indexed by `Nat`. -/
def natSum (f : Nat → R) : Nat → R
  | 0 => CommRing.zero
  | n + 1 => natSum f n + f n

theorem natSum_congr {f g : Nat → R} {n : Nat} (h : ∀ k < n, f k = g k) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [natSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem natSum_zero (n : Nat) : natSum (fun _ => (CommRing.zero : R)) n = CommRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [natSum]; rw [ih, add_zero]

theorem natSum_add (f g : Nat → R) (n : Nat) :
    natSum (fun k => f k + g k) n = natSum f n + natSum g n := by
  induction n with
  | zero => symm; exact CommRing.zero_add CommRing.zero
  | succ n ih =>
    dsimp [natSum]; rw [ih]
    rw [CommRing.add_assoc, add_left_comm (natSum g n) (f n), ← CommRing.add_assoc]

theorem natSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    c * natSum f n = natSum (fun k => c * f k) n := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih => dsimp [natSum]; rw [CommRing.left_distrib, ih]

theorem natSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    natSum f n * c = natSum (fun k => f k * c) n := by
  rw [CommRing.mul_comm, natSum_mul_left]
  apply natSum_congr; intro k _; exact CommRing.mul_comm c (f k)

theorem natSum_succ_shift (f : Nat → R) (n : Nat) :
    natSum f (n + 1) = f 0 + natSum (fun k => f (k + 1)) n := by
  induction n with
  | zero => dsimp [natSum]; rw [CommRing.zero_add, add_zero]
  | succ n ih =>
    change natSum f (n + 1) + f (n + 1) = f 0 + (natSum (fun k => f (k + 1)) n + f (n + 1))
    rw [ih, CommRing.add_assoc]

/-- Sum over a list of elements. -/
def listSum {α : Type} (f : α → R) : List α → R
  | [] => CommRing.zero
  | x :: xs => f x + listSum f xs

theorem listSum_congr {α : Type} {f g : α → R} {L : List α} (h : ∀ x ∈ L, f x = g x) :
    listSum f L = listSum g L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    dsimp [listSum]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_zero {α : Type} (L : List α) : listSum (fun _ => (CommRing.zero : R)) L = CommRing.zero := by
  induction L with
  | nil => rfl
  | cons _ xs ih => dsimp [listSum]; rw [ih, CommRing.zero_add]

theorem listSum_add {α : Type} (f g : α → R) (L : List α) :
    listSum (fun x => f x + g x) L = listSum f L + listSum g L := by
  induction L with
  | nil => symm; exact CommRing.zero_add CommRing.zero
  | cons x xs ih =>
    dsimp [listSum]; rw [ih]
    rw [CommRing.add_assoc, add_left_comm (g x) (listSum f xs), ← CommRing.add_assoc]

theorem listSum_mul_left {α : Type} (c : R) (f : α → R) (L : List α) :
    c * listSum f L = listSum (fun x => c * f x) L := by
  induction L with
  | nil => exact mul_zero c
  | cons x xs ih => dsimp [listSum]; rw [CommRing.left_distrib, ih]

theorem listSum_mul_right {α : Type} (f : α → R) (c : R) (L : List α) :
    listSum f L * c = listSum (fun x => f x * c) L := by
  rw [CommRing.mul_comm, listSum_mul_left]
  apply listSum_congr; intro x _; exact CommRing.mul_comm c (f x)

theorem listSum_append {α : Type} (f : α → R) (A B : List α) :
    listSum f (A ++ B) = listSum f A + listSum f B := by
  induction A with
  | nil => dsimp [listSum]; symm; exact CommRing.zero_add _
  | cons x xs ih => dsimp [listSum]; rw [ih, CommRing.add_assoc]

theorem listSum_swap {α β : Type} (f : α → β → R) (A : List α) (B : List β) :
    listSum (fun a => listSum (fun b => f a b) B) A =
      listSum (fun b => listSum (fun a => f a b) A) B := by
  induction A with
  | nil => dsimp [listSum]; symm; exact listSum_zero B
  | cons x xs ih => dsimp [listSum]; rw [ih, ← listSum_add]

theorem listSum_erase_add {α : Type} [DecidableEq α] (f : α → R) {L : List α}
    {a : α} (ha : a ∈ L) :
    f a + listSum f (L.erase a) = listSum f L := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, listSum]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      have haxs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      rw [List.erase_cons, hne]
      dsimp [listSum]
      rw [add_left_comm (f a) (f x), ih haxs]

theorem listSum_single {α : Type} [DecidableEq α] (f : α → R) {L : List α}
    (hnd : L.Nodup) {a : α} (ha : a ∈ L) (h0 : ∀ x ∈ L, x ≠ a → f x = CommRing.zero) :
    listSum f L = f a := by
  rw [← listSum_erase_add f ha]
  have hz : listSum f (L.erase a) = CommRing.zero := by
    rw [listSum_congr (g := fun _ => CommRing.zero)]
    · exact listSum_zero _
    · intro x hx
      have hne : x ≠ a := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hx)
      exact h0 x (List.mem_of_mem_erase hx) hne
  rw [hz, add_zero]

/-- Binomial coefficient in `Nat`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => dsimp [choose]; rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [choose]; rw [ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_mul_fact (n k : Nat) (hk : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose_zero, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have hke : k = n := by omega
        subst hke
        rw [choose_self, Nat.sub_self]; simp [fact]
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2]; dsimp [choose]; rw [Nat.add_mul, Nat.add_mul]
        have t1 : choose n k * fact (k + 1) * fact (n - k) =
            (k + 1) * fact n := by
          calc choose n k * fact (k + 1) * fact (n - k)
              = choose n k * ((k + 1) * fact k) * fact (n - k) := rfl
            _ = (k + 1) * (choose n k * fact k * fact (n - k)) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (k + 1) * fact n := by rw [h1]
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) =
            (n - k) * fact n := by
          calc choose n (k + 1) * fact (k + 1) * fact (n - k)
              = choose n (k + 1) * fact (k + 1) *
                  ((n - k) * fact (n - (k + 1))) := by
                    conv => lhs; rw [hsub]
                    simp only [fact, ← hsub]
            _ = (n - k) * (choose n (k + 1) * fact (k + 1) *
                  fact (n - (k + 1))) := by
                    simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (n - k) * fact n := by rw [h2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

/-- Binomial theorem in any `CommRing`. -/
theorem add_pow_binomial (x y : R) (n : Nat) :
    pow (x + y) n =
      natSum (fun k => natCast (choose n k) * (pow x k * pow y (n - k))) (n + 1) := by
  induction n with
  | zero =>
    dsimp [natSum, choose, pow]
    rw [CommRing.zero_add, natCast_one, CommRing.one_mul, mul_one]
  | succ n ih =>
    rw [pow_succ, ih, right_distrib, natSum_mul_left, natSum_mul_left]
    have hx : natSum (fun k => x * (natCast (choose n k) * (pow x k * pow y (n - k)))) (n + 1) =
        natSum (fun k => natCast (choose n k) * (pow x (k + 1) * pow y (n - k))) (n + 1) := by
      apply natSum_congr; intro k _
      rw [mul_left_comm x (natCast _), ← CommRing.mul_assoc x (pow x k), ← pow_succ]
    have hy : natSum (fun k => y * (natCast (choose n k) * (pow x k * pow y (n - k)))) (n + 1) =
        natSum (fun k => natCast (choose n k) * (pow x k * pow y (n + 1 - k))) (n + 1) := by
      apply natSum_congr; intro k hk
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [mul_left_comm y (natCast _), mul_left_comm y (pow x k), ← pow_succ, ← hsub]
    rw [hx, hy]
    have hx2 : natSum (fun k => natCast (choose n k) * (pow x (k + 1) * pow y (n - k))) (n + 1) =
        natSum (fun k => if k = 0 then CommRing.zero
          else natCast (choose n (k - 1)) * (pow x k * pow y (n + 1 - k))) (n + 2) := by
      symm
      rw [natSum_succ_shift]
      dsimp
      rw [CommRing.zero_add]
      apply natSum_congr; intro k _
      rw [Nat.add_sub_add_right]
    have hy2 : natSum (fun k => natCast (choose n k) * (pow x k * pow y (n + 1 - k))) (n + 1) =
        natSum (fun k => natCast (choose n k) * (pow x k * pow y (n + 1 - k))) (n + 2) := by
      dsimp [natSum]
      rw [choose_eq_zero_of_lt (Nat.lt_succ_self n), natCast_zero, zero_mul, add_zero]
    rw [hx2, hy2, ← natSum_add]
    apply natSum_congr; intro k _
    cases k with
    | zero => simp [choose_zero, CommRing.zero_add]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [← right_distrib, ← natCast_add]; rfl

end CR

class Field (K : Type) extends CommRing K where
  inv : K → K
  zero_ne_one : (CommRing.zero : K) ≠ CommRing.one
  mul_inv_cancel : ∀ a : K, a ≠ CommRing.zero → a * inv a = CommRing.one
  inv_zero : inv CommRing.zero = CommRing.zero

namespace FLD
variable {K : Type} [Field K]

theorem inv_mul_cancel {a : K} (ha : a ≠ CommRing.zero) : Field.inv a * a = CommRing.one := by
  rw [CommRing.mul_comm, Field.mul_inv_cancel a ha]

theorem mul_eq_zero_iff {a b : K} : a * b = CommRing.zero ↔ a = CommRing.zero ∨ b = CommRing.zero := by
  constructor
  · intro h
    by_cases ha : a = CommRing.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => Field.inv a * x) h
      rw [← CommRing.mul_assoc, inv_mul_cancel ha, CommRing.one_mul, CR.mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact CR.zero_mul b
    · exact CR.mul_zero a

end FLD

/-- Characteristic `p` predicate on a commutative ring (`(p : R) = 0`). -/
class CharP (R : Type) [CommRing R] (p : Nat) where
  cast_p_eq_zero : (CR.natCast p : R) = CommRing.zero

theorem charP_cast_eq_zero_of_dvd {R : Type} [CommRing R] {p n : Nat} [CharP R p]
    (h : p ∣ n) : (CR.natCast n : R) = CommRing.zero := by
  rcases h with ⟨k, rfl⟩
  rw [CR.natCast_mul, CharP.cast_p_eq_zero, CR.zero_mul]

theorem charP_cast_fact_zero {R : Type} [CommRing R] {p k : Nat} [CharP R p]
    (hp : 0 < p) (hpk : p ≤ k) : (CR.natCast (fact k) : R) = CommRing.zero := by
  apply charP_cast_eq_zero_of_dvd (p := p)
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases heq : p = n + 1
    · subst heq; exact ⟨fact n, rfl⟩
    · rcases ih (by omega) with ⟨q, hq⟩
      exact ⟨(n + 1) * q, by
        dsimp [fact]; rw [hq]
        rw [Nat.mul_left_comm]⟩

/-! ## Section 2: Elementary Prime Arithmetic, Wilson's Theorem & Witt Carry Identities -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega

private theorem mod_add_cancel {p u v : Nat} (hp : 0 < p) (h : (u + v) % p = u % p) :
    v % p = 0 := by
  have hu : u % p < p := Nat.mod_lt u hp
  have hv : v % p < p := Nat.mod_lt v hp
  have h1 : (u % p + v % p) % p = u % p := by rw [← Nat.add_mod]; exact h
  by_cases hlt : u % p + v % p < p
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have hge : p ≤ u % p + v % p := by omega
    have hlt2 : u % p + v % p - p < p := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h1
    omega

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    dsimp [List.map]
    rw [List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hxy : x = y := hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hfy.symm
    exact hnd.1 (hxy ▸ hy)

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    dsimp [List.filter]
    cases hpx : p x
    · exact nodup_filter p hnd.2
    · rw [List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, nodup_filter p hnd.2⟩

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (L M : List α), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, M, hL, hsub => by
    rw [List.nodup_cons] at hL
    have hxM : x ∈ M := hsub x List.mem_cons_self
    have hsubxs : ∀ y ∈ xs, y ∈ M.erase x := by
      intro y hy
      exact (List.mem_erase_of_ne (fun h => hL.1 (by rw [← h]; exact hy))).mpr
        (hsub y (List.mem_cons_of_mem x hy))
    have hle := nodup_subset_length_le xs (M.erase x) hL.2 hsubxs
    have her : (M.erase x).length = M.length - 1 := List.length_erase_of_mem hxM
    have hpos : 0 < M.length := List.length_pos_of_mem hxM
    dsimp [List.length]; omega

theorem gcd_eq_one_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · exact h1
  · exfalso; apply hnd; rw [← h2]; exact Nat.gcd_dvd_right p a

theorem euclid_lemma {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := gcd_eq_one_of_prime_not_dvd hp ha
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_dvd_fact_iff {p k : Nat} (hp : IsPrime p) : p ∣ fact k ↔ p ≤ k := by
  constructor
  · intro hd
    induction k with
    | zero =>
      rcases hd with ⟨q, hq⟩
      have hp2 := hp.1; dsimp [fact] at hq
      cases q with
      | zero => simp at hq
      | succ m => rw [Nat.mul_succ] at hq; omega
    | succ n ih =>
      dsimp [fact] at hd
      rcases euclid_lemma hp hd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos n) h1
      · exact Nat.le_trans (ih h2) (Nat.le_succ n)
  · intro hle
    induction k with
    | zero => have := hp.1; omega
    | succ n ih =>
      by_cases heq : p = n + 1
      · subst heq; exact ⟨fact n, rfl⟩
      · rcases ih (by omega) with ⟨q, hq⟩
        exact ⟨(n + 1) * q, by dsimp [fact]; rw [hq, Nat.mul_left_comm]⟩

theorem prime_dvd_choose {p j : Nat} (hp : IsPrime p) (hj0 : 0 < j) (hjp : j < p) :
    p ∣ CR.choose p j := by
  have hmul := CR.choose_mul_fact p j (Nat.le_of_lt hjp)
  have hpf : p ∣ fact p := (prime_dvd_fact_iff hp).mpr (Nat.le_refl p)
  rw [← hmul] at hpf
  rcases euclid_lemma hp hpf with h1 | h2
  · rcases euclid_lemma hp h1 with h11 | h12
    · exact h11
    · exfalso; have := (prime_dvd_fact_iff hp).mp h12; omega
  · exfalso; have := (prime_dvd_fact_iff hp).mp h2; omega

/-- Exact prime binomial quotient identity: `j! * (p - j)! * (C(p,j) / p) = (p - 1)!`. -/
theorem witt_carry_coeff_identity {p j : Nat} (hp : IsPrime p) (hj0 : 0 < j) (hjp : j < p) :
    fact j * fact (p - j) * (CR.choose p j / p) = fact (p - 1) := by
  have hdiv : p ∣ CR.choose p j := prime_dvd_choose hp hj0 hjp
  have hmul := CR.choose_mul_fact p j (Nat.le_of_lt hjp)
  have hp_pos : 0 < p := prime_pos hp
  have hp_eq : p * (CR.choose p j / p) = CR.choose p j := Nat.mul_div_cancel' hdiv
  have hfact_p : fact p = p * fact (p - 1) := by
    cases p with
    | zero => omega
    | succ m => rfl
  have hboth : p * (fact j * fact (p - j) * (CR.choose p j / p)) =
      p * fact (p - 1) := by
    calc p * (fact j * fact (p - j) * (CR.choose p j / p))
        = (p * (CR.choose p j / p)) * fact j * fact (p - j) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
            rw [Nat.mul_comm (fact (p - j)) (CR.choose p j / p)]
      _ = CR.choose p j * fact j * fact (p - j) := by rw [hp_eq]
      _ = fact p := hmul
      _ = p * fact (p - 1) := hfact_p
  exact Nat.eq_of_mul_eq_mul_left hp_pos hboth

theorem exists_mod_inv_of_prime {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    ∃ b : Nat, 0 < b ∧ b < p ∧ (a * b) % p = 1 := by
  have hpos := prime_pos hp
  have hinj : ∀ x y, x < p → y < p → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hmod
    by_cases hle : x ≤ y
    · have h2 : a * y = a * x + a * (y - x) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      have hz : (a * (y - x)) % p = 0 :=
        mod_add_cancel hpos (h2 ▸ hmod.symm)
      rcases euclid_lemma hp (Nat.dvd_of_mod_eq_zero hz) with ha' | hyx
      · have := Nat.le_of_dvd ha0 ha'; omega
      · by_cases h0 : y - x = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hyx; omega
    · have hle' : y ≤ x := by omega
      have h2 : a * x = a * y + a * (x - y) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle']
      have hz : (a * (x - y)) % p = 0 :=
        mod_add_cancel hpos (h2 ▸ hmod)
      rcases euclid_lemma hp (Nat.dvd_of_mod_eq_zero hz) with ha' | hxy
      · have := Nat.le_of_dvd ha0 ha'; omega
      · by_cases h0 : x - y = 0
        · omega
        · have := Nat.le_of_dvd (by omega) hxy; omega
  let vals := (List.range p).map (fun x => (a * x) % p)
  have hnd : vals.Nodup := nodup_map_of_inj_on List.nodup_range fun x hx y hy hxy =>
    hinj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  have hsub : ∀ v ∈ vals, v ∈ List.range p := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ hpos)
  have hmem1 : 1 ∈ vals := by
    apply Classical.byContradiction; intro hnot
    have hsub' : ∀ v ∈ vals, v ∈ (List.range p).erase 1 := by
      intro v hv
      exact (List.mem_erase_of_ne (fun heq => hnot (by rw [← heq]; exact hv))).mpr (hsub v hv)
    have hlen_le := nodup_subset_length_le vals ((List.range p).erase 1) hnd hsub'
    have h1in : 1 ∈ List.range p := List.mem_range.mpr (by have := hp.1; omega)
    have hl1 : vals.length = p := by simp [vals]
    have hl2 : ((List.range p).erase 1).length = p - 1 := by
      rw [List.length_erase_of_mem h1in, List.length_range]
    omega
  rcases List.mem_map.mp hmem1 with ⟨b, hb_mem, hb_eq⟩
  have hbp : b < p := List.mem_range.mp hb_mem
  have hb0 : 0 < b := by
    apply Classical.byContradiction; intro h0
    have : b = 0 := by omega
    subst this; simp at hb_eq
  exact ⟨b, hb0, hbp, hb_eq⟩

private theorem mod_inv_unique {p a b c : Nat} (_hp : IsPrime p)
    (hb : b < p) (hc : c < p) (h1 : (a * b) % p = 1) (h2 : (a * c) % p = 1) : b = c := by
  have hba : (b * (a * c)) % p = b % p := by
    rw [Nat.mul_mod, h2, Nat.mul_one, Nat.mod_mod]
  have hca : (c * (a * b)) % p = c % p := by
    rw [Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod]
  have heq : b * (a * c) = c * (a * b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm b a, Nat.mul_assoc, Nat.mul_comm c (a * b)]
    rw [Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_assoc]
  rw [heq] at hba
  have hmod : b % p = c % p := hba.symm.trans hca
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at hmod
  exact hmod

private theorem sq_mod_one_iff {p x : Nat} (hp : IsPrime p) (hx0 : 0 < x) (hxp : x < p)
    (hsq : (x * x) % p = 1) : x = 1 ∨ x = p - 1 := by
  have hpos := prime_pos hp
  have hp2 : 2 ≤ p := hp.1
  have h1 : 1 + (x - 1) * (x + 1) = x * x := by
    cases x with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
  have hz : ((x - 1) * (x + 1)) % p = 0 := by
    apply mod_add_cancel hpos (u := 1)
    rw [h1, hsq, Nat.mod_eq_of_lt (by omega : 1 < p)]
  rcases euclid_lemma hp (Nat.dvd_of_mod_eq_zero hz) with h1 | h2
  · left
    apply Classical.byContradiction; intro hne
    have := Nat.le_of_dvd (by omega) h1; omega
  · right
    have := Nat.le_of_dvd (by omega) h2; omega

private theorem list_prod_mod_erase {p : Nat} (L : List Nat) (x : Nat) (hx : x ∈ L) :
    (x * (L.erase x).prod) % p = L.prod % p := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; simp [List.erase_cons_head]
    · have hxs : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hxy
        · exact h
      have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.prod_cons]
      have hmul : x * (y * (ys.erase x).prod) = y * (x * (ys.erase x).prod) := Nat.mul_left_comm x y _
      rw [hmul, Nat.mul_mod, ih hxs, ← Nat.mul_mod]

private theorem paired_prod_mod_one {p : Nat} (hp : IsPrime p) :
    ∀ (n : Nat) (L : List Nat), L.length = n → L.Nodup →
      (∀ x ∈ L, 1 < x ∧ x < p - 1) →
      (∀ x ∈ L, ∀ y, 0 < y → y < p → (x * y) % p = 1 → y ∈ L) →
      L.prod % p = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hnd hbounds hclosed
    cases L with
    | nil =>
      dsimp [List.prod]
      exact Nat.mod_eq_of_lt (by have := hp.1; omega)
    | cons x xs =>
      rw [List.nodup_cons] at hnd
      have hx_b := hbounds x List.mem_cons_self
      have hx0 : 0 < x := by omega
      have hxp : x < p := by omega
      rcases exists_mod_inv_of_prime hp hx0 hxp with ⟨y, hy0, hyp, hxy⟩
      have hy_ne_x : y ≠ x := by
        intro heq; subst heq
        rcases sq_mod_one_iff hp hx0 hxp hxy with h1 | h2 <;> omega
      have hy_in_L : y ∈ x :: xs := hclosed x List.mem_cons_self y hy0 hyp hxy
      have hy_in_xs : y ∈ xs := by
        rcases List.mem_cons.mp hy_in_L with h | h
        · exact absurd h hy_ne_x
        · exact h
      let L' := xs.erase y
      have hlen' : L'.length < n := by
        have hxs_len : xs.length + 1 = n := hlen
        have her : L'.length = xs.length - 1 := List.length_erase_of_mem hy_in_xs
        have hpos : 0 < xs.length := List.length_pos_of_mem hy_in_xs
        omega
      have hnd' : L'.Nodup := List.Nodup.erase y hnd.2
      have hbounds' : ∀ z ∈ L', 1 < z ∧ z < p - 1 := fun z hz =>
        hbounds z (List.mem_cons_of_mem x (List.mem_of_mem_erase hz))
      have hclosed' : ∀ z ∈ L', ∀ w, 0 < w → w < p → (z * w) % p = 1 → w ∈ L' := by
        intro z hz w hw0 hwp hzw
        have hz_xs : z ∈ xs := List.mem_of_mem_erase hz
        have hz_b := hbounds z (List.mem_cons_of_mem x hz_xs)
        have hz_ne_y : z ≠ y := by
          intro hzy; subst hzy
          exact (List.Nodup.not_mem_erase hnd.2) hz
        have hz_ne_x : z ≠ x := fun h => hnd.1 (h ▸ hz_xs)
        have hw_in : w ∈ x :: xs := hclosed z (List.mem_cons_of_mem x hz_xs) w hw0 hwp hzw
        have hw_ne_x : w ≠ x := by
          intro hwx
          have hzx : (x * z) % p = 1 := by rw [Nat.mul_comm, ← hwx]; exact hzw
          exact hz_ne_y (mod_inv_unique hp (by omega) hyp hzx hxy)
        have hw_ne_y : w ≠ y := by
          intro hwy
          have hzy : (y * z) % p = 1 := by rw [Nat.mul_comm, ← hwy]; exact hzw
          have hyx : (y * x) % p = 1 := by rw [Nat.mul_comm]; exact hxy
          exact hz_ne_x (mod_inv_unique hp (by omega) hxp hzy hyx)
        have hw_xs : w ∈ xs := by
          rcases List.mem_cons.mp hw_in with rfl | h
          · exact absurd rfl hw_ne_x
          · exact h
        exact (List.mem_erase_of_ne hw_ne_y).mpr hw_xs
      have hih : L'.prod % p = 1 := ih L'.length hlen' L' rfl hnd' hbounds' hclosed'
      have hprod_xs : xs.prod % p = (y * L'.prod) % p := (list_prod_mod_erase xs y hy_in_xs).symm
      rw [List.prod_cons]
      calc (x * xs.prod) % p
          = ((x % p) * (xs.prod % p)) % p := Nat.mul_mod _ _ _
        _ = ((x % p) * ((y * L'.prod) % p)) % p := by rw [hprod_xs]
        _ = (x * (y * L'.prod)) % p := (Nat.mul_mod _ _ _).symm
        _ = ((x * y) * L'.prod) % p := by rw [Nat.mul_assoc]
        _ = (((x * y) % p) * (L'.prod % p)) % p := Nat.mul_mod _ _ _
        _ = (1 * 1) % p := by rw [hxy, hih]
        _ = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)

private theorem range_prod_eq_fact (m : Nat) :
    ((List.range m).map (· + 1)).prod = fact m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    rw [Nat.mul_comm]; rfl

/-- **Wilson's Theorem** in pure `Init`: for every prime `p`, `p ∣ (p - 1)! + 1`. -/
theorem wilson_theorem {p : Nat} (hp : IsPrime p) : p ∣ fact (p - 1) + 1 := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨1, rfl⟩
  · have hp3 : 3 ≤ p := by have := hp.1; omega
    let mid := (List.range (p - 3)).map (· + 2)
    have hnd_mid : mid.Nodup := nodup_map_of_inj_on List.nodup_range fun a _ b _ h => by omega
    have hbounds : ∀ x ∈ mid, 1 < x ∧ x < p - 1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      have := List.mem_range.mp hk; omega
    have hclosed : ∀ x ∈ mid, ∀ y, 0 < y → y < p → (x * y) % p = 1 → y ∈ mid := by
      intro x hx y hy0 hyp hxy
      have hxb := hbounds x hx
      have hy_ne1 : y ≠ 1 := by
        intro h1; subst h1
        rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hxy; omega
      have hy_nep1 : y ≠ p - 1 := by
        intro h2; subst h2
        have hsum : x * (p - 1) + x = x * p := by
          rw [← Nat.mul_succ]; congr 1; omega
        have hmod : (x * (p - 1) + x) % p = 0 := by rw [hsum, Nat.mul_mod_left]
        have hmod2 : ((x * (p - 1)) % p + x % p) % p = 0 := by rw [← Nat.add_mod]; exact hmod
        rw [hxy, Nat.mod_eq_of_lt (by omega : x < p)] at hmod2
        rw [Nat.mod_eq_of_lt (by omega : 1 + x < p)] at hmod2
        omega
      exact List.mem_map.mpr ⟨y - 2, List.mem_range.mpr (by omega), by omega⟩
    have hmid1 : mid.prod % p = 1 :=
      paired_prod_mod_one hp mid.length mid rfl hnd_mid hbounds hclosed
    have hfact_mid : fact (p - 1) = (p - 1) * mid.prod := by
      have h1 : p - 1 = (p - 2) + 1 := by omega
      have h2 : p - 2 = (p - 3) + 1 := by omega
      rw [← range_prod_eq_fact (p - 1)]
      conv => lhs; rw [h1, List.range_succ, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, ← h1]
      rw [Nat.mul_comm]
      congr 1
      rw [h2, List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons, Nat.one_mul]
      rfl
    have hmod_fact : fact (p - 1) % p = p - 1 := by
      rw [hfact_mid, Nat.mul_mod, hmid1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod_fact, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hsum : p - 1 + 1 = p := by omega
    rw [hsum, Nat.mod_self]

theorem witt_carry_ring_unit {R : Type} [CommRing R] {p j : Nat} [CharP R p]
    (hp : IsPrime p) (hj0 : 0 < j) (hjp : j < p) :
    (CR.natCast (fact j) * CR.natCast (fact (p - j))) *
      (-(CR.natCast (CR.choose p j / p) : R)) = CommRing.one := by
  rw [CR.mul_neg, ← CR.natCast_mul, ← CR.natCast_mul, witt_carry_coeff_identity hp hj0 hjp]
  have hw : (CR.natCast (fact (p - 1) + 1) : R) = CommRing.zero :=
    charP_cast_eq_zero_of_dvd (wilson_theorem hp)
  rw [CR.natCast_add, CR.natCast_one] at hw
  exact (CR.neg_unique hw).symm

/-- Length-2 Witt addition carry polynomial `S_1(p; X, Y) = - ∑_{j=1}^{p-1} (C(p,j)/p) X^j Y^{p-j}`. -/
def wittCarry {R : Type} [CommRing R] (p : Nat) (x y : R) : R :=
  CR.natSum (fun k =>
    let j := k + 1
    (-(CR.natCast (CR.choose p j / p))) * (CR.pow x j * CR.pow y (p - j))) (p - 1)

/-- Integral Witt-carry identity in any `CommRing`: `p * S_1(p; X, Y) + (X + Y)^p = X^p + Y^p`. -/
theorem witt_carry_poly_integral {R : Type} [CommRing R] {p : Nat} (hp : IsPrime p) (x y : R) :
    (CR.natCast p * wittCarry p x y) + CR.pow (x + y) p = CR.pow x p + CR.pow y p := by
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  rw [CR.add_pow_binomial x y p]
  conv => lhs; arg 2; rw [CR.natSum_succ_shift]
  have h0 : CR.natCast (CR.choose p 0) * (CR.pow x 0 * CR.pow y (p - 0)) = CR.pow y p := by
    rw [CR.choose_zero, CR.natCast_one, CR.pow_zero, Nat.sub_zero,
        CommRing.one_mul, CommRing.one_mul]
  rw [h0]
  have hmid_split :
      CR.natSum (fun k => CR.natCast (CR.choose p (k + 1)) *
        (CR.pow x (k + 1) * CR.pow y (p - (k + 1)))) p =
      CR.natSum (fun k => CR.natCast (CR.choose p (k + 1)) *
        (CR.pow x (k + 1) * CR.pow y (p - (k + 1)))) (p - 1) + CR.pow x p := by
    conv => lhs; rw [hp1]
    dsimp [CR.natSum]
    rw [← hp1, CR.choose_self, CR.natCast_one, Nat.sub_self, CR.pow_zero,
        CR.mul_one, CommRing.one_mul]
  rw [hmid_split]
  have hcancel :
      (CR.natCast p * wittCarry p x y) +
        CR.natSum (fun k => CR.natCast (CR.choose p (k + 1)) *
          (CR.pow x (k + 1) * CR.pow y (p - (k + 1)))) (p - 1) = CommRing.zero := by
    dsimp [wittCarry]
    rw [CR.natSum_mul_left, ← CR.natSum_add]
    rw [CR.natSum_congr (g := fun _ => CommRing.zero)]
    · exact CR.natSum_zero (p - 1)
    · intro k hk
      have hdiv : p * (CR.choose p (k + 1) / p) = CR.choose p (k + 1) :=
        Nat.mul_div_cancel' (prime_dvd_choose hp (Nat.succ_pos k) (by omega))
      rw [← CommRing.mul_assoc, CR.mul_neg, ← CR.natCast_mul, hdiv, CR.neg_mul,
          CR.neg_add_cancel]
  calc (CR.natCast p * wittCarry p x y) +
         (CR.pow y p + (CR.natSum (fun k => CR.natCast (CR.choose p (k + 1)) *
           (CR.pow x (k + 1) * CR.pow y (p - (k + 1)))) (p - 1) + CR.pow x p))
      = ((CR.natCast p * wittCarry p x y) +
          CR.natSum (fun k => CR.natCast (CR.choose p (k + 1)) *
            (CR.pow x (k + 1) * CR.pow y (p - (k + 1)))) (p - 1)) +
          (CR.pow x p + CR.pow y p) := by
            rw [CR.add_left_comm (CR.pow y p), ← CommRing.add_assoc,
                CommRing.add_comm (CR.pow y p) (CR.pow x p)]
    _ = CommRing.zero + (CR.pow x p + CR.pow y p) := by rw [hcancel]
    _ = CR.pow x p + CR.pow y p := CommRing.zero_add _

/-! ## Section 3: Pillar (a) — Exact `W_2(F_p)` Witt-Carry Block-Merge Homomorphism & Upper Bounds -/

/-- Degree-1 generator sum `S(A) = ∑_{i ∈ A} B_i`. -/
def genSum {R : Type} [CommRing R] {a : Nat} (B : Fin a → R) (A : List (Fin a)) : R :=
  CR.listSum B A

/-- Divided-power elementary symmetric operator `D^{[k]}(A) = ∑_{|J|=k, J ⊆ A} ∏_{j ∈ J} B_j`. -/
def divPow {R : Type} [CommRing R] {a : Nat} (B : Fin a → R) (k : Nat) : List (Fin a) → R
  | [] => match k with | 0 => CommRing.one | _ + 1 => CommRing.zero
  | x :: xs => match k with
      | 0 => CommRing.one
      | m + 1 => (B x * divPow B m xs) + divPow B (m + 1) xs

theorem divPow_zero {R : Type} [CommRing R] {a : Nat} (B : Fin a → R) (A : List (Fin a)) :
    divPow B 0 A = CommRing.one := by cases A <;> rfl

theorem divPow_one {R : Type} [CommRing R] {a : Nat} (B : Fin a → R) (A : List (Fin a)) :
    divPow B 1 A = genSum B A := by
  induction A with
  | nil => rfl
  | cons x xs ih => dsimp [divPow, genSum, CR.listSum]; rw [divPow_zero, CR.mul_one, ih]; rfl

theorem divPow_gt_len {R : Type} [CommRing R] {a : Nat} (B : Fin a → R) :
    ∀ (k : Nat) (A : List (Fin a)), A.length < k → divPow B k A = CommRing.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _ => rfl
  | k + 1, x :: xs, h => by
    dsimp [divPow]
    rw [divPow_gt_len B k xs (by dsimp [List.length] at h; omega),
        divPow_gt_len B (k + 1) xs (by dsimp [List.length] at h; omega),
        CR.mul_zero, CommRing.zero_add]

/-- Exact Vandermonde convolution for divided powers on concatenated generator lists. -/
theorem divPow_append {R : Type} [CommRing R] {a : Nat} (B : Fin a → R) :
    ∀ (A C : List (Fin a)) (k : Nat),
      divPow B k (A ++ C) =
        CR.natSum (fun j => divPow B j A * divPow B (k - j) C) (k + 1)
  | [], C, k => by
    dsimp [List.nil_append]
    rw [CR.natSum_succ_shift]
    dsimp [divPow]
    rw [CommRing.one_mul]
    have hz : CR.natSum (fun j => CommRing.zero * divPow B (k - (j + 1)) C) k = CommRing.zero := by
      rw [CR.natSum_congr (g := fun _ => CommRing.zero)]
      · exact CR.natSum_zero k
      · intro j _; exact CR.zero_mul _
    rw [hz, CR.add_zero]
  | x :: xs, C, 0 => by
    dsimp [divPow, CR.natSum]
    rw [divPow_zero, CommRing.zero_add, CommRing.one_mul]
  | x :: xs, C, k + 1 => by
    dsimp [List.cons_append, divPow]
    rw [divPow_append B xs C k, divPow_append B xs C (k + 1), CR.natSum_mul_left]
    -- Split the second sum at j = 0 so both sums have indices j = 1..k+1
    rw [CR.natSum_succ_shift (n := k + 1)]
    rw [divPow_zero, Nat.sub_zero, CommRing.one_mul]
    -- Align the two `k + 1`-term sums
    have hshift :
        CR.natSum (fun j => B x * (divPow B j xs * divPow B (k - j) C)) (k + 1) +
        (divPow B (k + 1) C +
          CR.natSum (fun j => divPow B (j + 1) xs * divPow B (k + 1 - (j + 1)) C) (k + 1)) =
        divPow B (k + 1) C +
          CR.natSum (fun j => ((B x * divPow B j xs) + divPow B (j + 1) xs) *
            divPow B (k - j) C) (k + 1) := by
      rw [CR.add_left_comm _ (divPow B (k + 1) C), ← CR.natSum_add]
      congr 1
      apply CR.natSum_congr; intro j _
      rw [Nat.add_sub_add_right, ← CommRing.mul_assoc, ← CR.right_distrib]
    rw [hshift]
    symm
    rw [CR.natSum_succ_shift]
    dsimp only
    rw [Nat.sub_zero, CommRing.one_mul]
    congr 1
    apply CR.natSum_congr; intro j _
    rw [Nat.add_sub_add_right]

/-- Square-zero power law: for `B_i^2 = 0`, `(genSum B A)^k = k! * divPow B k A`. -/
theorem sum_pow_eq_fact_mul_divPow {R : Type} [CommRing R] {a : Nat} {B : Fin a → R}
    (hsq : ∀ i : Fin a, B i * B i = CommRing.zero) :
    ∀ (A : List (Fin a)) (k : Nat),
      CR.pow (genSum B A) k = CR.natCast (fact k) * divPow B k A
  | [], 0 => by dsimp [genSum, divPow, CR.pow, fact]; rw [CR.natCast_one, CommRing.one_mul]
  | [], k + 1 => by
    dsimp [genSum, CR.listSum, divPow]
    rw [CR.zero_pow (Nat.succ_pos k), CR.mul_zero]
  | x :: xs, 0 => by dsimp [divPow, CR.pow, fact]; rw [CR.natCast_one, CommRing.one_mul]
  | x :: xs, k + 1 => by
    have hgs : genSum B (x :: xs) = B x + genSum B xs := rfl
    rw [hgs, CR.add_pow_binomial (B x) (genSum B xs) (k + 1)]
    rw [CR.natSum_succ_shift, CR.natSum_succ_shift]
    -- All terms with j >= 2 vanish because (B x)^2 = 0!
    have hrest : CR.natSum (fun m => CR.natCast (CR.choose (k + 1) (m + 2)) *
        (CR.pow (B x) (m + 2) * CR.pow (genSum B xs) (k + 1 - (m + 2)))) k = CommRing.zero := by
      rw [CR.natSum_congr (g := fun _ => CommRing.zero)]
      · exact CR.natSum_zero k
      · intro m _
        have hpow : CR.pow (B x) (m + 2) = CommRing.zero := by
          rw [CR.pow_succ, CR.pow_succ, ← CommRing.mul_assoc, hsq x, CR.zero_mul]
        rw [hpow, CR.zero_mul, CR.mul_zero]
    rw [hrest, CR.add_zero]
    have hch1 : CR.choose (k + 1) 1 = k + 1 := by
      have aux : ∀ m, CR.choose m 1 = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => dsimp [CR.choose]; rw [CR.choose_zero, ihm, Nat.add_comm]
      exact aux (k + 1)
    rw [CR.choose_zero, CR.natCast_one, CR.pow_zero, Nat.sub_zero,
        CommRing.one_mul, CommRing.one_mul]
    rw [hch1, CR.pow_one, Nat.add_sub_cancel]
    rw [sum_pow_eq_fact_mul_divPow hsq xs (k + 1), sum_pow_eq_fact_mul_divPow hsq xs k]
    dsimp [divPow, fact]
    rw [CR.natCast_mul (k + 1) (fact k), CommRing.left_distrib]
    rw [CommRing.add_comm]
    congr 1
    rw [CR.mul_left_comm (B x) (CR.natCast (fact k)), ← CommRing.mul_assoc (CR.natCast (k + 1)),
        ← CommRing.mul_assoc]

theorem genSum_pow_prime_zero {R : Type} [CommRing R] {p a : Nat} [CharP R p]
    (hp : 0 < p) {B : Fin a → R} (hsq : ∀ i : Fin a, B i * B i = CommRing.zero) (A : List (Fin a)) :
    CR.pow (genSum B A) p = CommRing.zero := by
  rw [sum_pow_eq_fact_mul_divPow hsq A p, charP_cast_fact_zero hp (Nat.le_refl p), CR.zero_mul]

/-- **Pillar (a) Headline Theorem — Universal `W_2(F_p)` Witt-Carry Block-Merge Law:**
For every prime `p`, every `CommRing R` with `CharP R p`, and commuting square-zero generators `B`:
`D^{[p]}(A ++ C) = D^{[p]}(A) + D^{[p]}(C) + S_1(p; S(A), S(C))`. -/
theorem witt_carry_block_merge {R : Type} [CommRing R] {p a : Nat} [CharP R p]
    (hp : IsPrime p) {B : Fin a → R} (hsq : ∀ i : Fin a, B i * B i = CommRing.zero)
    (A C : List (Fin a)) :
    divPow B p (A ++ C) =
      (divPow B p A + divPow B p C) + wittCarry p (genSum B A) (genSum B C) := by
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  rw [divPow_append B A C p, CR.natSum_succ_shift]
  rw [divPow_zero, Nat.sub_zero, CommRing.one_mul]
  -- Split the remaining `p`-term sum into `1..p-1` and `j = p`
  have hsplit :
      CR.natSum (fun k => divPow B (k + 1) A * divPow B (p - (k + 1)) C) p =
      CR.natSum (fun k => divPow B (k + 1) A * divPow B (p - (k + 1)) C) (p - 1) +
        divPow B p A := by
    conv => lhs; rw [hp1]
    dsimp [CR.natSum]
    rw [← hp1, Nat.sub_self, divPow_zero, CR.mul_one]
  rw [hsplit]
  -- Rewrite each middle term `j = k + 1 ∈ [1..p-1]` via Wilson's unit identity!
  have hmid :
      CR.natSum (fun k => divPow B (k + 1) A * divPow B (p - (k + 1)) C) (p - 1) =
        wittCarry p (genSum B A) (genSum B C) := by
    dsimp [wittCarry]
    apply CR.natSum_congr; intro k hk
    let j := k + 1
    have hj0 : 0 < j := Nat.succ_pos k
    have hjp : j < p := by omega
    have hunit := witt_carry_ring_unit (R := R) hp hj0 hjp
    calc divPow B j A * divPow B (p - j) C
        = CommRing.one * (divPow B j A * divPow B (p - j) C) := (CommRing.one_mul _).symm
      _ = ((CR.natCast (fact j) * CR.natCast (fact (p - j))) *
            (-(CR.natCast (CR.choose p j / p) : R))) *
            (divPow B j A * divPow B (p - j) C) := by rw [hunit]
      _ = (-(CR.natCast (CR.choose p j / p))) *
            ((CR.natCast (fact j) * divPow B j A) *
             (CR.natCast (fact (p - j)) * divPow B (p - j) C)) := by
              rw [CommRing.mul_comm (CR.natCast (fact j) * _),
                  CommRing.mul_assoc (-_),
                  CommRing.mul_assoc (CR.natCast (fact j)),
                  CR.mul_left_comm (CR.natCast (fact (p - j))) (divPow B j A),
                  ← CommRing.mul_assoc (CR.natCast (fact j))]
      _ = (-(CR.natCast (CR.choose p j / p))) *
            (CR.pow (genSum B A) j * CR.pow (genSum B C) (p - j)) := by
              rw [← sum_pow_eq_fact_mul_divPow hsq A j,
                  ← sum_pow_eq_fact_mul_divPow hsq C (p - j)]
  rw [hmid]
  rw [CommRing.add_comm (wittCarry p _ _) (divPow B p A),
      ← CommRing.add_assoc, CommRing.add_comm (divPow B p C) (divPow B p A)]

/-- Length-2 Witt vector addition `(x_0, x_1) +_{W_2} (y_0, y_1)`. -/
def w2Add {R : Type} [CommRing R] (p : Nat) (u v : R × R) : R × R :=
  (u.1 + v.1, (u.2 + v.2) + wittCarry p u.1 v.1)

/-- **`W_2(F_p)` Block-Merge Homomorphism:** `A ↦ (S(A), D^{[p]}(A))` maps `++` to `w2Add p`. -/
theorem w2_block_homomorphism {R : Type} [CommRing R] {p a : Nat} [CharP R p]
    (hp : IsPrime p) {B : Fin a → R} (hsq : ∀ i : Fin a, B i * B i = CommRing.zero)
    (A C : List (Fin a)) :
    (genSum B (A ++ C), divPow B p (A ++ C)) =
      w2Add p (genSum B A, divPow B p A) (genSum B C, divPow B p C) := by
  dsimp [w2Add]
  have h1 : genSum B (A ++ C) = genSum B A + genSum B C := CR.listSum_append B A C
  have h2 := witt_carry_block_merge hp hsq A C
  rw [h1, h2]

/-! ### Laplace-Expansion Permanent, Multilinear Representations, and Universal Upper Bounds -/

def skipIdx {n : Nat} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < r.val then ⟨i.val, Nat.lt_trans h r.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipIdx_ne {n : Nat} (r : Fin (n + 1)) (i : Fin n) : skipIdx r i ≠ r := by
  dsimp [skipIdx]
  split
  · next h => intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · next h => intro heq; have := congrArg Fin.val heq; dsimp at this; omega

/-- Column-0 Laplace-expansion permanent over any `CommRing`. -/
def perm {R : Type} [CommRing R] : {n : Nat} → (Fin n → Fin n → R) → R
  | 0, _ => CommRing.one
  | n + 1, A =>
    CR.finSum (n + 1) fun r =>
      A r 0 * perm (fun i j => A (skipIdx r i) j.succ)

theorem perm_congr {R : Type} [CommRing R] {n : Nat} {A B : Fin n → Fin n → R}
    (h : ∀ r c, A r c = B r c) : perm A = perm B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [perm]
    apply CR.finSum_congr; intro r
    rw [h r 0]
    congr 1
    exact ih (fun i j => h (skipIdx r i) j.succ)

theorem perm_col_add {R : Type} [CommRing R] :
    ∀ {n : Nat} (k : Fin n) (A : Fin n → Fin n → R) (u v : Fin n → R),
      perm (fun r c => if c = k then u r + v r else A r c) =
      perm (fun r c => if c = k then u r else A r c) +
      perm (fun r c => if c = k then v r else A r c)
  | 0, k, _, _, _ => Fin.elim0 k
  | n + 1, k, A, u, v => by
    by_cases hk0 : k = 0
    · subst hk0
      dsimp [perm]
      rw [← CR.finSum_add]
      apply CR.finSum_congr; intro r
      have hne : ∀ j : Fin n, j.succ ≠ 0 := fun j h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hp1 : perm (fun i j => if j.succ = 0 then u (skipIdx r i) + v (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => A (skipIdx r i) j.succ) :=
        perm_congr fun i j => ite_false_rw (hne j)
      have hp2 : perm (fun i j => if j.succ = 0 then u (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => A (skipIdx r i) j.succ) :=
        perm_congr fun i j => ite_false_rw (hne j)
      have hp3 : perm (fun i j => if j.succ = 0 then v (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => A (skipIdx r i) j.succ) :=
        perm_congr fun i j => ite_false_rw (hne j)
      rw [hp1, hp2, hp3]
      exact CR.right_distrib _ _ _
    · have hkpos : 0 < k.val := by
        cases h : k.val with
        | zero => exfalso; apply hk0; exact Fin.ext h
        | succ _ => exact Nat.succ_pos _
      let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hk_eq : k'.succ = k := Fin.ext (by dsimp [k']; omega)
      have h0ne : (0 : Fin (n + 1)) ≠ k := fun h => hk0 h.symm
      dsimp [perm]
      rw [← CR.finSum_add]
      apply CR.finSum_congr; intro r
      rw [ite_false_rw h0ne, ite_false_rw h0ne, ite_false_rw h0ne]
      have hiff : ∀ j : Fin n, (j.succ = k) ↔ (j = k') := by
        intro j; rw [← hk_eq]; constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro h; rw [h]
      have hsub1 : perm (fun i j => if j.succ = k then u (skipIdx r i) + v (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => if j = k' then u (skipIdx r i) + v (skipIdx r i) else A (skipIdx r i) j.succ) :=
        perm_congr fun i j => by
          by_cases h : j = k'
          · rw [ite_true_rw ((hiff j).mpr h), ite_true_rw h]
          · rw [ite_false_rw (fun h1 => h ((hiff j).mp h1)), ite_false_rw h]
      have hsub2 : perm (fun i j => if j.succ = k then u (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => if j = k' then u (skipIdx r i) else A (skipIdx r i) j.succ) :=
        perm_congr fun i j => by
          by_cases h : j = k'
          · rw [ite_true_rw ((hiff j).mpr h), ite_true_rw h]
          · rw [ite_false_rw (fun h1 => h ((hiff j).mp h1)), ite_false_rw h]
      have hsub3 : perm (fun i j => if j.succ = k then v (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => if j = k' then v (skipIdx r i) else A (skipIdx r i) j.succ) :=
        perm_congr fun i j => by
          by_cases h : j = k'
          · rw [ite_true_rw ((hiff j).mpr h), ite_true_rw h]
          · rw [ite_false_rw (fun h1 => h ((hiff j).mp h1)), ite_false_rw h]
      rw [hsub1, hsub2, hsub3, perm_col_add k', CommRing.left_distrib]

theorem perm_col_smul {R : Type} [CommRing R] :
    ∀ {n : Nat} (k : Fin n) (A : Fin n → Fin n → R) (s : R) (u : Fin n → R),
      perm (fun r c => if c = k then s * u r else A r c) =
      s * perm (fun r c => if c = k then u r else A r c)
  | 0, k, _, _, _ => Fin.elim0 k
  | n + 1, k, A, s, u => by
    by_cases hk0 : k = 0
    · subst hk0
      dsimp [perm]
      rw [CR.finSum_mul_left]
      apply CR.finSum_congr; intro r
      have hne : ∀ j : Fin n, j.succ ≠ 0 := fun j h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hp1 : perm (fun i j => if j.succ = 0 then s * u (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => A (skipIdx r i) j.succ) :=
        perm_congr fun i j => ite_false_rw (hne j)
      have hp2 : perm (fun i j => if j.succ = 0 then u (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => A (skipIdx r i) j.succ) :=
        perm_congr fun i j => ite_false_rw (hne j)
      rw [hp1, hp2, CommRing.mul_assoc]
    · have hkpos : 0 < k.val := by
        cases h : k.val with
        | zero => exfalso; apply hk0; exact Fin.ext h
        | succ _ => exact Nat.succ_pos _
      let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hk_eq : k'.succ = k := Fin.ext (by dsimp [k']; omega)
      have h0ne : (0 : Fin (n + 1)) ≠ k := fun h => hk0 h.symm
      dsimp [perm]
      rw [CR.finSum_mul_left]
      apply CR.finSum_congr; intro r
      rw [ite_false_rw h0ne, ite_false_rw h0ne]
      have hiff : ∀ j : Fin n, (j.succ = k) ↔ (j = k') := by
        intro j; rw [← hk_eq]; constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro h; rw [h]
      have hsub1 : perm (fun i j => if j.succ = k then s * u (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => if j = k' then s * u (skipIdx r i) else A (skipIdx r i) j.succ) :=
        perm_congr fun i j => by
          by_cases h : j = k'
          · rw [ite_true_rw ((hiff j).mpr h), ite_true_rw h]
          · rw [ite_false_rw (fun h1 => h ((hiff j).mp h1)), ite_false_rw h]
      have hsub2 : perm (fun i j => if j.succ = k then u (skipIdx r i) else A (skipIdx r i) j.succ) =
          perm (fun i j => if j = k' then u (skipIdx r i) else A (skipIdx r i) j.succ) :=
        perm_congr fun i j => by
          by_cases h : j = k'
          · rw [ite_true_rw ((hiff j).mpr h), ite_true_rw h]
          · rw [ite_false_rw (fun h1 => h ((hiff j).mp h1)), ite_false_rw h]
      rw [hsub1, hsub2, perm_col_smul k', CR.mul_left_comm]

theorem perm_col_zero {R : Type} [CommRing R] {n : Nat} (k : Fin n) (A : Fin n → Fin n → R) :
    perm (fun r c => if c = k then CommRing.zero else A r c) = CommRing.zero := by
  have h := perm_col_smul k A (CommRing.zero : R) (fun _ => CommRing.zero)
  have h1 : perm (fun r c => if c = k then CommRing.zero else A r c) =
      perm (fun r c => if c = k then CommRing.zero * CommRing.zero else A r c) :=
    perm_congr fun r c => by by_cases hc : c = k <;> simp [hc, CR.zero_mul]
  rw [h1, h, CR.zero_mul]

theorem perm_col_listSum {R : Type} [CommRing R] {α : Type} {n : Nat} (k : Fin n)
    (A : Fin n → Fin n → R) (coeff : α → R) (vec : α → Fin n → R) (L : List α) :
    perm (fun r c => if c = k then CR.listSum (fun x => coeff x * vec x r) L else A r c) =
      CR.listSum (fun x => coeff x * perm (fun r c => if c = k then vec x r else A r c)) L := by
  induction L with
  | nil => exact perm_col_zero k A
  | cons x xs ih =>
    dsimp [CR.listSum]
    rw [perm_col_add k A (fun r => coeff x * vec x r), perm_col_smul k A (coeff x) (vec x), ih]

/-- Coefficient of `X^j Y^{n-j}` in `∏_{r=0}^{n-1} (α_r X + β_r Y)`. -/
def coeffXY {R : Type} [CommRing R] : (n : Nat) → (Fin n → R) → (Fin n → R) → Nat → R
  | 0, _, _, 0 => CommRing.one
  | 0, _, _, _ + 1 => CommRing.zero
  | n + 1, α, β, 0 => β 0 * coeffXY n (fun i => α i.succ) (fun i => β i.succ) 0
  | n + 1, α, β, j + 1 =>
      (α 0 * coeffXY n (fun i => α i.succ) (fun i => β i.succ) j) +
      (β 0 * coeffXY n (fun i => α i.succ) (fun i => β i.succ) (j + 1))

theorem coeffXY_succ_zero {R : Type} [CommRing R] (n : Nat) (α β : Fin (n + 1) → R) :
    coeffXY (n + 1) α β 0 = β 0 * coeffXY n (fun i => α i.succ) (fun i => β i.succ) 0 := rfl

theorem coeffXY_succ_succ {R : Type} [CommRing R] (n : Nat) (α β : Fin (n + 1) → R) (j : Nat) :
    coeffXY (n + 1) α β (j + 1) =
      (α 0 * coeffXY n (fun i => α i.succ) (fun i => β i.succ) j) +
      (β 0 * coeffXY n (fun i => α i.succ) (fun i => β i.succ) (j + 1)) := rfl

theorem coeffXY_gt {R : Type} [CommRing R] :
    ∀ (n : Nat) (α β : Fin n → R) (j : Nat), n < j → coeffXY n α β j = CommRing.zero
  | 0, _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _, _, _ + 1, _ => rfl
  | n + 1, α, β, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, α, β, j + 1, h => by
    dsimp [coeffXY]
    rw [coeffXY_gt n _ _ j (by omega), coeffXY_gt n _ _ (j + 1) (by omega),
        CR.mul_zero, CR.mul_zero, CommRing.zero_add]

theorem coeffXY_top {R : Type} [CommRing R] :
    ∀ (n : Nat) (α β : Fin n → R), coeffXY n α β n = CR.finProd n α
  | 0, _, _ => rfl
  | n + 1, α, β => by
    dsimp [coeffXY, CR.finProd]
    rw [coeffXY_top n, coeffXY_gt n _ _ (n + 1) (Nat.lt_succ_self n), CR.mul_zero, CR.add_zero]

private theorem skipIdx_zero {n : Nat} (i : Fin n) :
    skipIdx (0 : Fin (n + 1)) i = i.succ := by
  apply Fin.ext; dsimp [skipIdx, Fin.succ]

private theorem skipIdx_succ_zero {n : Nat} (r : Fin (n + 1)) :
    skipIdx r.succ 0 = 0 := by
  apply Fin.ext; dsimp [skipIdx, Fin.succ]

private theorem skipIdx_succ_succ {n : Nat} (r : Fin (n + 1)) (i : Fin n) :
    skipIdx r.succ i.succ = (skipIdx r i).succ := by
  dsimp [skipIdx, Fin.succ]
  by_cases h : i.val < r.val
  · have h' : i.val + 1 < r.val + 1 := by omega
    simp [h, h']
  · have h' : ¬ i.val + 1 < r.val + 1 := by omega
    simp [h, h']

private theorem sum_alpha_skip_coeffXY {R : Type} [CommRing R] :
    ∀ (n : Nat) (α β : Fin (n + 1) → R) (j : Nat),
      CR.finSum (n + 1) (fun r => α r * coeffXY n (fun i => α (skipIdx r i)) (fun i => β (skipIdx r i)) j) =
        CR.natCast (j + 1) * coeffXY (n + 1) α β (j + 1)
  | 0, α, β, 0 => by
    dsimp [CR.finSum, coeffXY]
    rw [CR.add_zero, CR.mul_one, CR.mul_zero, CR.add_zero, CR.natCast_one, CommRing.one_mul]
  | 0, α, β, j + 1 => by
    dsimp [CR.finSum, coeffXY]
    rw [CR.mul_zero, CR.add_zero, CR.mul_zero, CR.add_zero, CR.mul_zero]
  | n + 1, α, β, j => by
    rw [CR.finSum_succ]
    -- Head term r = 0
    have h0 : coeffXY (n + 1) (fun i => α (skipIdx 0 i))
        (fun i => β (skipIdx 0 i)) j =
        coeffXY (n + 1) (fun i => α i.succ) (fun i => β i.succ) j := by
      congr 1 <;> funext i <;> rw [skipIdx_zero]
    rw [h0]
    cases j with
    | zero =>
      have htail :
          CR.finSum (n + 1) (fun r => α r.succ * coeffXY (n + 1) (fun i => α (skipIdx r.succ i))
            (fun i => β (skipIdx r.succ i)) 0) =
          β 0 * coeffXY (n + 1) (fun i => α i.succ) (fun i => β i.succ) 1 := by
        have hstep :
            CR.finSum (n + 1) (fun r => α r.succ * coeffXY (n + 1) (fun i => α (skipIdx r.succ i))
              (fun i => β (skipIdx r.succ i)) 0) =
            β 0 *
              CR.finSum (n + 1) (fun r => α r.succ * coeffXY n (fun i => α (skipIdx r i).succ)
                (fun i => β (skipIdx r i).succ) 0) := by
          rw [CR.finSum_mul_left]
          apply CR.finSum_congr; intro r
          dsimp [coeffXY]
          rw [skipIdx_succ_zero, CR.mul_left_comm]
          congr 2; congr 1 <;> funext i <;> rw [skipIdx_succ_succ]
        rw [hstep, sum_alpha_skip_coeffXY n (fun i => α i.succ) (fun i => β i.succ) 0,
            CR.natCast_one, CommRing.one_mul]
      rw [htail, CR.natCast_one, CommRing.one_mul]; rfl
    | succ j =>
      have htail :
          CR.finSum (n + 1) (fun r => α r.succ * coeffXY (n + 1) (fun i => α (skipIdx r.succ i))
            (fun i => β (skipIdx r.succ i)) (j + 1)) =
          (α 0 * (CR.natCast (j + 1) * coeffXY (n + 1) (fun i => α i.succ) (fun i => β i.succ) (j + 1))) +
          (β 0 * (CR.natCast (j + 2) * coeffXY (n + 1) (fun i => α i.succ) (fun i => β i.succ) (j + 2))) := by
        have hsplit :
            CR.finSum (n + 1) (fun r => α r.succ * coeffXY (n + 1) (fun i => α (skipIdx r.succ i))
              (fun i => β (skipIdx r.succ i)) (j + 1)) =
            (α 0 *
              CR.finSum (n + 1) (fun r => α r.succ * coeffXY n (fun i => α (skipIdx r i).succ) (fun i => β (skipIdx r i).succ) j)) +
            (β 0 *
              CR.finSum (n + 1) (fun r => α r.succ * coeffXY n (fun i => α (skipIdx r i).succ) (fun i => β (skipIdx r i).succ) (j + 1))) := by
          rw [CR.finSum_mul_left, CR.finSum_mul_left, ← CR.finSum_add]
          apply CR.finSum_congr; intro r
          dsimp [coeffXY]
          rw [skipIdx_succ_zero, CommRing.left_distrib]
          congr 1
          · rw [CR.mul_left_comm]; congr 2; congr 1 <;> funext i <;> rw [skipIdx_succ_succ]
          · rw [CR.mul_left_comm]; congr 2; congr 1 <;> funext i <;> rw [skipIdx_succ_succ]
        rw [hsplit,
            sum_alpha_skip_coeffXY n (fun i => α i.succ) (fun i => β i.succ) j,
            sum_alpha_skip_coeffXY n (fun i => α i.succ) (fun i => β i.succ) (j + 1)]
      rw [htail, coeffXY_succ_succ (n + 1) α β (j + 1), CommRing.left_distrib, ← CommRing.add_assoc]
      congr 1
      · rw [CR.mul_left_comm (α 0) (CR.natCast (j + 1)),
            CR.natCast_succ (j + 1), CR.right_distrib, CommRing.one_mul, CommRing.add_comm]
      · rw [CR.mul_left_comm]

private theorem sum_beta_skip_coeffXY {R : Type} [CommRing R] :
    ∀ (n : Nat) (α β : Fin (n + 1) → R) (j : Nat),
      CR.finSum (n + 1) (fun r => β r * coeffXY n (fun i => α (skipIdx r i)) (fun i => β (skipIdx r i)) j) =
        CR.natCast (n + 1 - j) * coeffXY (n + 1) α β j
  | 0, α, β, 0 => by
    dsimp [CR.finSum, coeffXY]
    rw [CR.add_zero, CR.mul_one, CR.natCast_one, CommRing.one_mul]
  | 0, α, β, j + 1 => by
    dsimp [CR.finSum, coeffXY]
    have hsub : 1 - (j + 1) = 0 := by omega
    rw [hsub, CR.natCast_zero, CR.zero_mul, CR.mul_zero, CR.add_zero]
  | n + 1, α, β, j => by
    by_cases hgt : n + 2 < j
    · rw [coeffXY_gt (n + 2) α β j hgt, CR.mul_zero]
      rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
      · exact CR.finSum_zero _
      · intro r; rw [coeffXY_gt (n + 1) _ _ j (by omega), CR.mul_zero]
    · by_cases heq : j = n + 2
      · subst heq
        rw [Nat.sub_self, CR.natCast_zero, CR.zero_mul]
        rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
        · exact CR.finSum_zero _
        · intro r; rw [coeffXY_gt (n + 1) _ _ (n + 2) (Nat.lt_succ_self _), CR.mul_zero]
      · have hle : j ≤ n + 1 := by omega
        rw [CR.finSum_succ]
        have h0 : coeffXY (n + 1) (fun i => α (skipIdx 0 i))
            (fun i => β (skipIdx 0 i)) j =
            coeffXY (n + 1) (fun i => α i.succ) (fun i => β i.succ) j := by
          congr 1 <;> funext i <;> rw [skipIdx_zero]
        rw [h0]
        cases j with
        | zero =>
          have hstep :
              CR.finSum (n + 1) (fun r => β r.succ * coeffXY (n + 1) (fun i => α (skipIdx r.succ i))
                (fun i => β (skipIdx r.succ i)) 0) =
              β 0 *
                CR.finSum (n + 1) (fun r => β r.succ * coeffXY n (fun i => α (skipIdx r i).succ)
                  (fun i => β (skipIdx r i).succ) 0) := by
            rw [CR.finSum_mul_left]
            apply CR.finSum_congr; intro r
            dsimp [coeffXY]
            rw [skipIdx_succ_zero, CR.mul_left_comm]
            congr 2; congr 1 <;> funext i <;> rw [skipIdx_succ_succ]
          rw [hstep, sum_beta_skip_coeffXY n (fun i => α i.succ) (fun i => β i.succ) 0,
              coeffXY_succ_zero (n + 1) α β, Nat.sub_zero, Nat.sub_zero,
              CR.mul_left_comm (β 0) (CR.natCast (n + 1)),
              CR.natCast_succ (n + 1), CR.right_distrib, CommRing.one_mul, CommRing.add_comm]
        | succ j =>
          have hsplit :
              CR.finSum (n + 1) (fun r => β r.succ * coeffXY (n + 1) (fun i => α (skipIdx r.succ i))
                (fun i => β (skipIdx r.succ i)) (j + 1)) =
              (α 0 *
                CR.finSum (n + 1) (fun r => β r.succ * coeffXY n (fun i => α (skipIdx r i).succ) (fun i => β (skipIdx r i).succ) j)) +
              (β 0 *
                CR.finSum (n + 1) (fun r => β r.succ * coeffXY n (fun i => α (skipIdx r i).succ) (fun i => β (skipIdx r i).succ) (j + 1))) := by
            rw [CR.finSum_mul_left, CR.finSum_mul_left, ← CR.finSum_add]
            apply CR.finSum_congr; intro r
            dsimp [coeffXY]
            rw [skipIdx_succ_zero, CommRing.left_distrib]
            congr 1
            · rw [CR.mul_left_comm]; congr 2; congr 1 <;> funext i <;> rw [skipIdx_succ_succ]
            · rw [CR.mul_left_comm]; congr 2; congr 1 <;> funext i <;> rw [skipIdx_succ_succ]
          rw [hsplit,
              sum_beta_skip_coeffXY n (fun i => α i.succ) (fun i => β i.succ) j,
              sum_beta_skip_coeffXY n (fun i => α i.succ) (fun i => β i.succ) (j + 1),
              coeffXY_succ_succ (n + 1) α β j, CommRing.left_distrib,
              CR.add_left_comm (β 0 * _)]
          have hs1 : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
          have hs2 : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
          rw [hs1]
          congr 1
          · rw [CR.mul_left_comm]
          · rw [hs2, CR.natCast_succ, CR.right_distrib, CommRing.one_mul, CommRing.add_comm,
                CR.mul_left_comm (β 0) (CR.natCast _)]

def countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, mask => (if mask 0 then 1 else 0) + countTrue n (fun i => mask i.succ)

theorem countTrue_le : ∀ (n : Nat) (mask : Fin n → Bool), countTrue n mask ≤ n
  | 0, _ => Nat.zero_le 0
  | n + 1, mask => by
    dsimp [countTrue]
    have := countTrue_le n (fun i => mask i.succ)
    split <;> omega

/-- **Exact Two-Column-Type Laplace Permanent Theorem:**
For any boolean partition `mask : Fin n → Bool` with `j = countTrue n mask`,
`perm (fun r s => if mask s then α r else β r) = j! * (n - j)! * coeffXY n α β j`. -/
theorem perm_two_type_eq_fact_coeffXY {R : Type} [CommRing R] :
    ∀ (n : Nat) (mask : Fin n → Bool) (α β : Fin n → R),
      perm (fun r s => if mask s then α r else β r) =
        (CR.natCast (fact (countTrue n mask)) *
         CR.natCast (fact (n - countTrue n mask))) *
        coeffXY n α β (countTrue n mask)
  | 0, _, _, _ => by
    dsimp [perm, countTrue, coeffXY, fact]
    rw [CR.natCast_one, CommRing.one_mul, CommRing.one_mul]
  | n + 1, mask, α, β => by
    let j' := countTrue n (fun i => mask i.succ)
    have hj'_le : j' ≤ n := countTrue_le n _
    dsimp [perm, countTrue]
    cases hm0 : mask 0
    · -- mask 0 = false: countTrue = j', n + 1 - j' = (n - j') + 1
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsub : n + 1 - j' = (n - j') + 1 := by omega
      have hrw : CR.finSum (n + 1) (fun r => β r * perm (fun i s => if mask s.succ then α (skipIdx r i) else β (skipIdx r i))) =
          (CR.natCast (fact j') * CR.natCast (fact (n - j'))) *
          CR.finSum (n + 1) (fun r => β r * coeffXY n (fun i => α (skipIdx r i)) (fun i => β (skipIdx r i)) j') := by
        rw [CR.finSum_mul_left]
        apply CR.finSum_congr; intro r
        rw [perm_two_type_eq_fact_coeffXY n (fun i => mask i.succ)
            (fun i => α (skipIdx r i)) (fun i => β (skipIdx r i)),
            CR.mul_left_comm]
      rw [hrw, sum_beta_skip_coeffXY n α β j']
      rw [hsub]
      dsimp [fact]
      rw [CR.natCast_mul (n - j' + 1) (fact (n - j'))]
      rw [← CommRing.mul_assoc (CR.natCast (fact j') * _)]
      congr 1
      rw [CommRing.mul_assoc (CR.natCast (fact j')),
          CommRing.mul_comm (CR.natCast (fact (n - j'))) (CR.natCast (n - j' + 1))]
    · -- mask 0 = true: countTrue = 1 + j' = j' + 1, n + 1 - (j' + 1) = n - j'
      simp only [↓reduceIte]
      have h1j : 1 + j' = j' + 1 := Nat.add_comm 1 j'
      rw [h1j, Nat.add_sub_add_right]
      have hrw : CR.finSum (n + 1) (fun r => α r * perm (fun i s => if mask s.succ then α (skipIdx r i) else β (skipIdx r i))) =
          (CR.natCast (fact j') * CR.natCast (fact (n - j'))) *
          CR.finSum (n + 1) (fun r => α r * coeffXY n (fun i => α (skipIdx r i)) (fun i => β (skipIdx r i)) j') := by
        rw [CR.finSum_mul_left]
        apply CR.finSum_congr; intro r
        rw [perm_two_type_eq_fact_coeffXY n (fun i => mask i.succ)
            (fun i => α (skipIdx r i)) (fun i => β (skipIdx r i)),
            CR.mul_left_comm]
      rw [hrw, sum_alpha_skip_coeffXY n α β j']
      dsimp [fact]
      rw [CR.natCast_mul (j' + 1) (fact j')]
      rw [← CommRing.mul_assoc (CR.natCast (fact j') * _),
          CR.mul_right_comm (CR.natCast (fact j')) (CR.natCast (fact (n - j'))) (CR.natCast (j' + 1)),
          CommRing.mul_comm (CR.natCast (fact j')) (CR.natCast (j' + 1))]

/-- Diagonal permanent identity: `perm (fun r _ => v r) = n! * ∏ r, v r`. -/
theorem perm_const_cols {R : Type} [CommRing R] {n : Nat} (v : Fin n → R) :
    perm (fun r _ => v r) = CR.natCast (fact n) * CR.finProd n v := by
  have hct : countTrue n (fun _ => true) = n := by
    clear v
    induction n with
    | zero => rfl
    | succ n ih => dsimp [countTrue]; rw [ih]; omega
  have h := perm_two_type_eq_fact_coeffXY n (fun _ => true) v v
  rw [hct, Nat.sub_self] at h
  dsimp [fact] at h
  rw [CR.natCast_one, CR.mul_one, coeffXY_top] at h
  exact h

/-- A multilinear product representation of degree `p` on `a` variables using `M` product terms
modulo `(x_i^2)` over a commutative ring `K`: scalar coefficients and
squarefree coefficient equality only, not an arbitrary circuit model. -/
def HasMultilinearRep (K : Type) [CommRing K] (p a M : Nat) : Prop :=
  ∃ c : Fin M → Fin p → Fin a → K,
    ∀ idx : Fin p → Fin a, (∀ i j, idx i = idx j → i = j) →
      CR.finSum M (fun m => perm (fun r s => c m r (idx s))) = CommRing.one

/-- Splitting witness for the homogeneous binary Witt carry polynomial `S_1(p; X, Y)` into
`p` linear forms `∏_{r=0}^{p-1} (α_r X + β_r Y)` over `K`. -/
def SplitsWittCarry (K : Type) [CommRing K] (p : Nat) : Prop :=
  ∃ α β : Fin p → K,
    coeffXY p α β 0 = CommRing.zero ∧
    coeffXY p α β p = CommRing.zero ∧
    ∀ j : Nat, 0 < j → j < p → coeffXY p α β j = -(CR.natCast (CR.choose p j / p) : K)

theorem splitsWittCarry_char2 {K : Type} [CommRing K] [CharP K 2] : SplitsWittCarry K 2 := by
  -- S_1(2; X, Y) = -X Y = (1*X + 0*Y) * (0*X + (-1)*Y)
  refine ⟨fun r => if r.val = 0 then CommRing.one else CommRing.zero,
          fun r => if r.val = 0 then CommRing.zero else -CommRing.one, ?_, ?_, ?_⟩
  · dsimp [coeffXY]; rw [CR.zero_mul]
  · dsimp [coeffXY]; rw [CR.mul_zero, CR.zero_mul, CR.add_zero, CR.mul_zero, CR.zero_mul, CR.add_zero]
  · intro j hj0 hjp
    have hj1 : j = 1 := by omega
    subst hj1
    dsimp [coeffXY, CR.choose]
    rw [CR.mul_zero, CR.add_zero, CR.mul_one, CR.zero_mul, CR.add_zero, CommRing.one_mul, CR.natCast_one]

theorem splitsWittCarry_char3 {K : Type} [CommRing K] [CharP K 3] : SplitsWittCarry K 3 := by
  -- S_1(3; X, Y) = -(X^2 Y + X Y^2) = (-X) * Y * (X + Y)
  refine ⟨fun r => if r.val = 0 then -CommRing.one else if r.val = 1 then CommRing.zero else CommRing.one,
          fun r => if r.val = 0 then CommRing.zero else CommRing.one, ?_, ?_, ?_⟩
  · dsimp [coeffXY]; rw [CR.zero_mul]
  · dsimp [coeffXY]
    simp only [CR.mul_zero, CR.zero_mul, CR.add_zero]
  · intro j hj0 hjp
    have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl
    · dsimp [coeffXY, CR.choose]
      simp only [CR.mul_one, CR.mul_zero, CR.add_zero, CommRing.zero_add, CR.natCast_one]
    · dsimp [coeffXY, CR.choose]
      simp only [CR.mul_one, CR.mul_zero, CR.add_zero, CommRing.zero_add, CR.natCast_one]

private theorem finSum_cast_append {R : Type} [CommRing R] {m : Nat} (f : Fin (m + 1) → R) :
    CR.finSum (m + 1) f = f 0 + CR.finSum m (fun i => f i.succ) := rfl

private theorem countTrue_lt_of_bound {p a b : Nat} (idx : Fin p → Fin a)
    (hinj : ∀ i j, idx i = idx j → i = j) (_hbp : b < p) :
    countTrue p (fun s => decide ((idx s).val < b)) ≤ b := by
  -- Count elements of Fin p mapped into {0..b-1}: injective image inside range b has length <= b
  let mapped := ((List.finRange p).filter (fun s => decide ((idx s).val < b))).map (fun s => (idx s).val)
  have hct_eq : ∀ (k : Nat) (g : Fin k → Bool),
      countTrue k g = ((List.finRange k).filter g).length := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      rw [List.finRange_succ, List.filter_cons]
      dsimp [countTrue]
      cases hg0 : g 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.filter_map, List.length_map]
        exact ih (fun i => g i.succ)
      · simp only [↓reduceIte, List.length_cons, List.filter_map, List.length_map]
        rw [ih (fun i => g i.succ), Nat.add_comm]; rfl
  rw [hct_eq]
  have hlen : mapped.length = ((List.finRange p).filter (fun s => decide ((idx s).val < b))).length :=
    List.length_map _
  rw [← hlen]
  have hnd_filt : ((List.finRange p).filter (fun s => decide ((idx s).val < b))).Nodup :=
    nodup_filter _ (List.nodup_finRange p)
  have hnd_map : mapped.Nodup := nodup_map_of_inj_on hnd_filt fun x _ y _ hxy =>
    hinj x y (Fin.ext hxy)
  have hsub : ∀ v ∈ mapped, v ∈ List.range b := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
    have hlt : (idx s).val < b := of_decide_eq_true (List.mem_filter.mp hs).2
    exact List.mem_range.mpr hlt
  have hle := nodup_subset_length_le mapped (List.range b) hnd_map hsub
  rw [List.length_range] at hle
  exact hle

/-- **Universal Witt-Carry Binary-Merge Upper Bound:**
For every prime `p`, every `CharP K p` ring splitting `S_1(p; X, Y)`, and every `a ≥ 1`,
`M_K(p, a) ≤ ⌈a / (p - 1)⌉ - 1`. -/
theorem hasMultilinearRep_of_splitsWittCarry {K : Type} [CommRing K] {p : Nat} [CharP K p]
    (hp : IsPrime p) (hsplit : SplitsWittCarry K p) :
    ∀ (a : Nat), 1 ≤ a → HasMultilinearRep K p a ((a + p - 2) / (p - 1) - 1) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha1
    have hp2 : 2 ≤ p := hp.1
    by_cases hap : a < p
    · -- Base case: a <= p - 1, so (a + p - 2) / (p - 1) - 1 = 0, and no injective Fin p -> Fin a exists!
      have hm0 : (a + p - 2) / (p - 1) - 1 = 0 := by
        have hq : (a + p - 2) / (p - 1) = 1 := by
          have hpos : 0 < p - 1 := by omega
          have hge : 1 ≤ (a + p - 2) / (p - 1) :=
            (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have hlt : (a + p - 2) / (p - 1) < 2 :=
            (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          omega
        omega
      rw [hm0]
      refine ⟨fun m => Fin.elim0 m, ?_⟩
      intro idx hinj
      exfalso
      have hct := countTrue_lt_of_bound (b := a) idx hinj hap
      have hall : countTrue p (fun s => decide ((idx s).val < a)) = p := by
        have htr : (fun s : Fin p => decide ((idx s).val < a)) = fun _ => true := by
          funext s; exact decide_eq_true (idx s).isLt
        rw [htr]
        have aux : ∀ k : Nat, countTrue k (fun _ => true) = k := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => dsimp [countTrue]; rw [ihk]; omega
        exact aux p
      omega
    · -- Inductive step: a >= p. Split off block A = {0..p-2} (size p-1) and B = {p-1..a-1} (size a' = a - (p-1))!
      let a' := a - (p - 1)
      have ha'1 : 1 ≤ a' := by omega
      have ha'lt : a' < a := by omega
      rcases ih a' ha'lt ha'1 with ⟨cB, hcB⟩
      rcases hsplit with ⟨α, β, h0, hp0, hmid⟩
      let mB := (a' + p - 2) / (p - 1) - 1
      have hm_eq : (a + p - 2) / (p - 1) - 1 = mB + 1 := by
        have hadd : a + p - 2 = (a' + p - 2) + (p - 1) := by omega
        have hq : (a + p - 2) / (p - 1) = (a' + p - 2) / (p - 1) + 1 := by
          rw [hadd, Nat.add_div_right _ (by omega : 0 < p - 1)]
        have hge1 : 1 ≤ (a' + p - 2) / (p - 1) := by
          have : p - 1 ≤ a' + p - 2 := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        dsimp [mB]; omega
      rw [hm_eq]
      -- Construct mB + 1 terms: term 0 is Witt-carry S_1(S(A), S(B)), terms m.succ are cB lifted to B!
      refine ⟨fun m r i =>
        if hm0 : m.val = 0 then
          if i.val < p - 1 then α r else β r
        else
          if hi : i.val < p - 1 then CommRing.zero
          else cB ⟨m.val - 1, by omega⟩ r ⟨i.val - (p - 1), by omega⟩, ?_⟩
      intro idx hinj
      dsimp [CR.finSum]
      let mask : Fin p → Bool := fun s => decide ((idx s).val < p - 1)
      let j := countTrue p mask
      have hj_le : j ≤ p - 1 := countTrue_lt_of_bound (b := p - 1) idx hinj (by omega)
      -- Evaluate term 0 via perm_two_type_eq_fact_coeffXY!
      have ht0 : perm (fun r s => if (idx s).val < p - 1 then α r else β r) =
          if j = 0 then CommRing.zero else CommRing.one := by
        have h1 : perm (fun r s => if (idx s).val < p - 1 then α r else β r) =
            perm (fun r s => if mask s then α r else β r) :=
          perm_congr fun r s => by dsimp [mask]; by_cases h : (idx s).val < p - 1 <;> simp [h]
        rw [h1, perm_two_type_eq_fact_coeffXY p mask α β]
        by_cases hj0 : j = 0
        · rw [ite_true_rw hj0]; dsimp [j] at hj0; rw [hj0, h0, CR.mul_zero]
        · simp only [hj0, ite_false]
          rw [hmid j (by omega) (by omega)]
          exact witt_carry_ring_unit hp (by omega) (by omega)
      -- Evaluate terms 1..mB: if j = 0 (all in B), sums to 1 by hcB; if j > 0 (some in A), every term has a 0 column!
      by_cases hj0 : j = 0
      · have hallB : ∀ s : Fin p, ¬ ((idx s).val < p - 1) := by
          intro s hs
          -- If any s has mask s = true, then countTrue p mask >= 1!
          have hpos : 0 < countTrue p mask := by
            have hct_pos : ∀ (k : Nat) (g : Fin k → Bool) (s0 : Fin k), g s0 = true → 0 < countTrue k g := by
              intro k
              induction k with
              | zero => intro _ s0; exact Fin.elim0 s0
              | succ k ihk =>
                intro g s0 hs0
                dsimp [countTrue]
                by_cases h0s : s0.val = 0
                · have heq : s0 = 0 := Fin.ext h0s
                  rw [heq] at hs0; rw [hs0]; simp; omega
                · let s' : Fin k := ⟨s0.val - 1, by omega⟩
                  have hs_eq : s'.succ = s0 := Fin.ext (by dsimp [s']; omega)
                  have := ihk (fun i => g i.succ) s' (by rw [hs_eq]; exact hs0)
                  omega
            exact hct_pos p mask s (decide_eq_true hs)
          omega
        let idxB : Fin p → Fin a' := fun s => ⟨(idx s).val - (p - 1), by have := hallB s; have := (idx s).isLt; omega⟩
        have hinjB : ∀ i1 i2, idxB i1 = idxB i2 → i1 = i2 := by
          intro i1 i2 h
          apply hinj i1 i2
          have hv := congrArg Fin.val h; dsimp [idxB] at hv
          have h1 := hallB i1; have h2 := hallB i2
          exact Fin.ext (by omega)
        have htail : CR.finSum mB (fun m =>
            perm (fun r s => if h : (idx s).val < p - 1 then CommRing.zero else cB m r ⟨(idx s).val - (p - 1), by omega⟩)) = CommRing.one := by
          rw [← hcB idxB hinjB]
          apply CR.finSum_congr; intro m
          apply perm_congr; intro r s
          simp [hallB s, idxB]
        rw [ht0, ite_true_rw hj0, CommRing.zero_add, htail]
      · have hex : ∃ s0 : Fin p, (idx s0).val < p - 1 := by
          have hex_pos : ∀ (k : Nat) (g : Fin k → Bool), 0 < countTrue k g → ∃ s0 : Fin k, g s0 = true := by
            intro k
            induction k with
            | zero => intro _ h; cases h
            | succ k ihk =>
              intro g h
              dsimp [countTrue] at h
              cases hg0 : g 0
              · rw [hg0] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
                rcases ihk (fun i => g i.succ) h with ⟨s', hs'⟩
                exact ⟨s'.succ, hs'⟩
              · exact ⟨0, hg0⟩
          rcases hex_pos p mask (by omega) with ⟨s0, hs0⟩
          exact ⟨s0, of_decide_eq_true hs0⟩
        rcases hex with ⟨s0, hs0⟩
        rw [ht0, ite_false_rw hj0]
        have htail0 : CR.finSum mB (fun i =>
            perm (fun r s => if hi : (idx s).val < p - 1 then CommRing.zero else cB i r ⟨(idx s).val - (p - 1), by omega⟩)) = CommRing.zero := by
          rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
          · exact CR.finSum_zero mB
          · intro m
            calc perm (fun r s => if hi : (idx s).val < p - 1 then CommRing.zero else cB m r ⟨(idx s).val - (p - 1), by omega⟩)
                = perm (fun r s => if s = s0 then CommRing.zero else if hi : (idx s).val < p - 1 then CommRing.zero else cB m r ⟨(idx s).val - (p - 1), by omega⟩) := by
                    apply perm_congr; intro r s
                    by_cases hss : s = s0
                    · subst hss; rw [dite_pos_rw hs0, ite_true_rw rfl]
                    · rw [ite_false_rw hss]
              _ = CommRing.zero := perm_col_zero s0 _
        rw [htail0, CR.add_zero]

/-! ### Explicit Sharp Upper-Bound Witnesses for Char 2 (`M = a/2`) and Char 3 (`a=6, 7, 12, 6m`) -/

private theorem perm2_eval {R : Type} [CommRing R] (A : Fin 2 → Fin 2 → R) :
    perm A = (A 0 0 * A 1 1) + (A 1 0 * A 0 1) := by
  dsimp [perm, CR.finSum, skipIdx]
  simp only [CR.mul_one, CR.add_zero]

/-- Sharp Char-2 pairing upper bound: `M_K(2, a) ≤ a / 2` over EVERY char-2 `CommRing K`. -/
theorem hasMultilinearRep_char2_tight {K : Type} [CommRing K] [CharP K 2] :
    ∀ a : Nat, HasMultilinearRep K 2 a (a / 2) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    match a with
    | 0 =>
      refine ⟨fun m => Fin.elim0 m, fun idx _ => Fin.elim0 (idx 0)⟩
    | 1 =>
      refine ⟨fun m => Fin.elim0 m, fun idx hinj => ?_⟩
      exfalso
      have h0 : idx 0 = idx 1 :=
        Fin.ext (by have := (idx 0).isLt; have := (idx 1).isLt; omega)
      have := congrArg Fin.val (hinj 0 1 h0)
      exact Nat.zero_ne_one this
    | 2 =>
      refine ⟨fun _ r i => if r.val = i.val then CommRing.one else CommRing.zero, fun idx hinj => ?_⟩
      dsimp [CR.finSum]; rw [CR.add_zero, perm2_eval]
      have h0 := (idx 0).isLt
      have h1 := (idx 1).isLt
      have hne : (idx 0).val ≠ (idx 1).val := fun h => by
        have := congrArg Fin.val (hinj 0 1 (Fin.ext h)); exact Nat.zero_ne_one this
      have hcases : ((idx 0).val = 0 ∧ (idx 1).val = 1) ∨
                    ((idx 0).val = 1 ∧ (idx 1).val = 0) := by omega
      rcases hcases with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · dsimp; rw [e0, e1]; simp [CommRing.one_mul, CR.zero_mul, CR.add_zero]
      · dsimp; rw [e0, e1]; simp [CommRing.one_mul, CR.zero_mul, CommRing.zero_add]
    | 3 =>
      refine ⟨fun _ r i => if r.val = 0 then (if i.val < 2 then CommRing.one else CommRing.zero)
                           else (if 0 < i.val then CommRing.one else CommRing.zero), fun idx hinj => ?_⟩
      dsimp [CR.finSum]; rw [CR.add_zero, perm2_eval]
      have h0 := (idx 0).isLt
      have h1 := (idx 1).isLt
      have hne : (idx 0).val ≠ (idx 1).val := fun h => by
        have := congrArg Fin.val (hinj 0 1 (Fin.ext h)); exact Nat.zero_ne_one this
      have step3 : ∀ x y : Nat, x < 3 → y < 3 → x ≠ y →
          ((if x < 2 then (CommRing.one : K) else CommRing.zero) * (if 0 < y then CommRing.one else CommRing.zero)) +
          ((if 0 < x then CommRing.one else CommRing.zero) * (if y < 2 then CommRing.one else CommRing.zero)) = CommRing.one := by
        intro x y hx hy hxy
        have h2z : (CommRing.one : K) + CommRing.one = CommRing.zero := by
          have h := CharP.cast_p_eq_zero (R := K) (p := 2)
          dsimp [CR.natCast] at h; rw [CommRing.zero_add] at h; exact h
        rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
        rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;>
          try exact absurd rfl hxy
        all_goals
          first
          | (simp; rw [CommRing.one_mul, CR.zero_mul, CR.add_zero])
          | (simp; rw [CommRing.one_mul, CR.mul_zero, CR.add_zero])
          | (simp; rw [CR.zero_mul, CommRing.one_mul, CommRing.zero_add])
          | (simp; rw [CR.mul_zero, CommRing.one_mul, CommRing.zero_add])
      exact step3 (idx 0).val (idx 1).val h0 h1 hne
    | n + 4 =>
      rcases ih (n + 2) (by omega) with ⟨cPrev, hcPrev⟩
      have hdiv : (n + 4) / 2 = (n + 2) / 2 + 1 := by omega
      rw [hdiv]
      refine ⟨fun m r i =>
        if hm0 : m.val = 0 then
          if r.val = 0 then (if i.val < n + 3 then CommRing.one else CommRing.zero)
          else (if n + 2 ≤ i.val then CommRing.one else CommRing.zero)
        else
          if hi : i.val < n + 2 then cPrev ⟨m.val - 1, by omega⟩ r ⟨i.val, hi⟩
          else CommRing.zero, ?_⟩
      intro idx hinj
      rw [CR.finSum_succ]
      have hne : (idx 0).val ≠ (idx 1).val := fun h => by
        have := congrArg Fin.val (hinj 0 1 (Fin.ext h)); exact Nat.zero_ne_one this
      have hlt0 := (idx 0).isLt
      have hlt1 := (idx 1).isLt
      by_cases hboth : (idx 0).val < n + 2 ∧ (idx 1).val < n + 2
      · have ht0 : perm (fun r s => if r.val = 0 then (if (idx s).val < n + 3 then (CommRing.one : K) else CommRing.zero)
            else (if n + 2 ≤ (idx s).val then CommRing.one else CommRing.zero)) = CommRing.zero := by
          rw [perm2_eval]
          have h1 : ¬ (n + 2 ≤ (idx 0).val) := by omega
          have h2 : ¬ (n + 2 ≤ (idx 1).val) := by omega
          dsimp; rw [ite_false_rw h1, ite_false_rw h2, CR.mul_zero, CR.zero_mul, CR.add_zero]
        let idxP : Fin 2 → Fin (n + 2) := fun s =>
          ⟨(idx s).val, by
            rcases (by omega : s.val = 0 ∨ s.val = 1) with hs | hs
            · have : s = 0 := Fin.ext hs; rw [this]; exact hboth.1
            · have : s = 1 := Fin.ext hs; rw [this]; exact hboth.2⟩
        have hinjP : ∀ i1 i2, idxP i1 = idxP i2 → i1 = i2 := fun i1 i2 h => by
          have hv : (idx i1).val = (idx i2).val := congrArg (fun x : Fin (n + 2) => x.val) h
          exact hinj i1 i2 (Fin.ext hv)
        have hhead : perm (fun r s => if hm0 : (0 : Fin ((n + 2) / 2 + 1)).val = 0 then
            if r.val = 0 then (if (idx s).val < n + 3 then (CommRing.one : K) else CommRing.zero)
            else (if n + 2 ≤ (idx s).val then CommRing.one else CommRing.zero)
          else if hi : (idx s).val < n + 2 then cPrev ⟨(0 : Fin ((n + 2) / 2 + 1)).val - 1, by omega⟩ r ⟨(idx s).val, hi⟩ else CommRing.zero) = CommRing.zero := ht0
        rw [hhead, CommRing.zero_add]
        calc CR.finSum ((n + 2) / 2) (fun m =>
              perm (fun r s => if hi : (idx s).val < n + 2 then cPrev m r ⟨(idx s).val, hi⟩ else CommRing.zero))
            = CR.finSum ((n + 2) / 2) (fun m => perm (fun r s => cPrev m r (idxP s))) := by
                apply CR.finSum_congr; intro m
                apply perm_congr; intro r s
                have hs_lt : (idx s).val < n + 2 := (idxP s).isLt
                rw [dite_pos_rw hs_lt]
          _ = CommRing.one := hcPrev idxP hinjP
      · have ht0 : perm (fun r s => if r.val = 0 then (if (idx s).val < n + 3 then (CommRing.one : K) else CommRing.zero)
            else (if n + 2 ≤ (idx s).val then CommRing.one else CommRing.zero)) = CommRing.one := by
          rw [perm2_eval]
          rcases (by omega : (idx 0).val < n + 2 ∨ (idx 0).val = n + 2 ∨ (idx 0).val = n + 3) with c0 | c0 | c0 <;>
          rcases (by omega : (idx 1).val < n + 2 ∨ (idx 1).val = n + 2 ∨ (idx 1).val = n + 3) with c1 | c1 | c1
          · exact absurd ⟨c0, c1⟩ hboth
          · dsimp
            rw [ite_true_rw (by omega : (idx 0).val < n + 3),
                ite_true_rw (by omega : n + 2 ≤ (idx 1).val),
                ite_false_rw (by omega : ¬ (n + 2 ≤ (idx 0).val)),
                CommRing.one_mul, CR.zero_mul, CR.add_zero]
          · dsimp
            rw [ite_true_rw (by omega : (idx 0).val < n + 3),
                ite_true_rw (by omega : n + 2 ≤ (idx 1).val),
                ite_false_rw (by omega : ¬ (n + 2 ≤ (idx 0).val)),
                CommRing.one_mul, CR.zero_mul, CR.add_zero]
          · dsimp
            rw [ite_false_rw (by omega : ¬ (n + 2 ≤ (idx 1).val)),
                ite_true_rw (by omega : n + 2 ≤ (idx 0).val),
                ite_true_rw (by omega : (idx 1).val < n + 3),
                CR.mul_zero, CommRing.one_mul, CommRing.zero_add]
          · exact absurd (c0.trans c1.symm) hne
          · dsimp
            rw [ite_true_rw (by omega : (idx 0).val < n + 3),
                ite_true_rw (by omega : n + 2 ≤ (idx 1).val),
                ite_false_rw (by omega : ¬ ((idx 1).val < n + 3)),
                CommRing.one_mul, CR.mul_zero, CR.add_zero]
          · dsimp
            rw [ite_false_rw (by omega : ¬ (n + 2 ≤ (idx 1).val)),
                ite_true_rw (by omega : n + 2 ≤ (idx 0).val),
                ite_true_rw (by omega : (idx 1).val < n + 3),
                CR.mul_zero, CommRing.one_mul, CommRing.zero_add]
          · dsimp
            rw [ite_false_rw (by omega : ¬ ((idx 0).val < n + 3)),
                ite_true_rw (by omega : n + 2 ≤ (idx 0).val),
                ite_true_rw (by omega : (idx 1).val < n + 3),
                CR.zero_mul, CommRing.one_mul, CommRing.zero_add]
          · exact absurd (c0.trans c1.symm) hne
        have hex : ∃ s0 : Fin 2, ¬ ((idx s0).val < n + 2) := by
          by_cases h0 : (idx 0).val < n + 2
          · exact ⟨1, fun h1 => hboth ⟨h0, h1⟩⟩
          · exact ⟨0, h0⟩
        rcases hex with ⟨s0, hs0⟩
        have hhead : perm (fun r s => if hm0 : (0 : Fin ((n + 2) / 2 + 1)).val = 0 then
            if r.val = 0 then (if (idx s).val < n + 3 then (CommRing.one : K) else CommRing.zero)
            else (if n + 2 ≤ (idx s).val then CommRing.one else CommRing.zero)
          else if hi : (idx s).val < n + 2 then cPrev ⟨(0 : Fin ((n + 2) / 2 + 1)).val - 1, by omega⟩ r ⟨(idx s).val, hi⟩ else CommRing.zero) = CommRing.one := ht0
        rw [hhead]
        have htail0 : CR.finSum ((n + 2) / 2) (fun m =>
            perm (fun r s => if hm0 : m.succ.val = 0 then
              if r.val = 0 then (if (idx s).val < n + 3 then (CommRing.one : K) else CommRing.zero)
              else (if n + 2 ≤ (idx s).val then CommRing.one else CommRing.zero)
            else if hi : (idx s).val < n + 2 then cPrev ⟨m.succ.val - 1, by omega⟩ r ⟨(idx s).val, hi⟩ else CommRing.zero)) = CommRing.zero := by
          rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
          · exact CR.finSum_zero _
          · intro m
            have hmne : m.succ.val ≠ 0 := Nat.succ_ne_zero m.val
            have hm_eq : (⟨m.succ.val - 1, by omega⟩ : Fin ((n + 2) / 2)) = m := Fin.ext (by simp)
            calc perm (fun r s => if hm0 : m.succ.val = 0 then
                  if r.val = 0 then (if (idx s).val < n + 3 then (CommRing.one : K) else CommRing.zero)
                  else (if n + 2 ≤ (idx s).val then CommRing.one else CommRing.zero)
                else if hi : (idx s).val < n + 2 then cPrev ⟨m.succ.val - 1, by omega⟩ r ⟨(idx s).val, hi⟩ else CommRing.zero)
                = perm (fun r s => if s = s0 then CommRing.zero else if hi : (idx s).val < n + 2 then cPrev m r ⟨(idx s).val, hi⟩ else CommRing.zero) := by
                    apply perm_congr; intro r s
                    rw [dite_neg_rw hmne]
                    by_cases hss : s = s0
                    · subst hss; rw [dite_neg_rw hs0, ite_true_rw rfl]
                    · rw [ite_false_rw hss]
                      by_cases hs : (idx s).val < n + 2
                      · rw [dite_pos_rw hs, dite_pos_rw hs, hm_eq]
                      · rw [dite_neg_rw hs, dite_neg_rw hs]
              _ = CommRing.zero := perm_col_zero s0 _
        rw [htail0, CR.add_zero]

private theorem perm3_eval {R : Type} [CommRing R] (A : Fin 3 → Fin 3 → R) :
    perm A =
      (A 0 0 * ((A 1 1 * A 2 2) + (A 2 1 * A 1 2))) +
      ((A 1 0 * ((A 0 1 * A 2 2) + (A 2 1 * A 0 2))) +
       (A 2 0 * ((A 0 1 * A 1 2) + (A 1 1 * A 0 2)))) := by
  dsimp [perm, CR.finSum, skipIdx]
  simp only [CR.mul_one, CR.add_zero]

/-- Sharp Char-3 `a = 6, M = 1` witness: `2(S_2+S_3)(S_1+S_3)(S_1+S_2)` over EVERY char-3 ring `K`. -/
theorem hasMultilinearRep_char3_a6 {K : Type} [CommRing K] [CharP K 3] :
    HasMultilinearRep K 3 6 1 := by
  let c0 : Fin 3 → Fin 6 → K := fun r i =>
    if r.val = i.val / 2 then CommRing.zero else if r.val = 0 then -CommRing.one else CommRing.one
  refine ⟨fun _ => c0, ?_⟩
  intro idx hinj
  dsimp [CR.finSum]; rw [CR.add_zero, perm3_eval]
  have h2eq : (-(CommRing.one : K)) + (-(CommRing.one : K)) = CommRing.one := by
    have h3 : (CR.natCast 3 : K) = CommRing.zero := CharP.cast_p_eq_zero
    dsimp [CR.natCast] at h3; rw [CommRing.zero_add] at h3
    have hn := CR.neg_unique h3
    rw [CR.neg_add] at hn
    exact hn.symm
  let b0 := (idx 0).val / 2
  let b1 := (idx 1).val / 2
  let b2 := (idx 2).val / 2
  have hb0 : b0 < 3 := by dsimp [b0]; have := (idx 0).isLt; omega
  have hb1 : b1 < 3 := by dsimp [b1]; have := (idx 1).isLt; omega
  have hb2 : b2 < 3 := by dsimp [b2]; have := (idx 2).isLt; omega
  have hnot_all_eq : ¬ (b0 = b1 ∧ b1 = b2) := by
    rintro ⟨e01, e12⟩
    have h01 : (idx 0).val ≠ (idx 1).val := fun h => by
      have := congrArg Fin.val (hinj 0 1 (Fin.ext h)); exact Nat.zero_ne_one this
    have h02 : (idx 0).val ≠ (idx 2).val := fun h => by
      have := congrArg Fin.val (hinj 0 2 (Fin.ext h)); exact (by decide : (0 : Nat) ≠ 2) this
    have h12 : (idx 1).val ≠ (idx 2).val := fun h => by
      have := congrArg Fin.val (hinj 1 2 (Fin.ext h)); exact (by decide : (1 : Nat) ≠ 2) this
    dsimp [b0, b1, b2] at e01 e12
    omega
  have goal_eq :
      ((if 0 = b0 then CommRing.zero else -(CommRing.one : K)) *
        (((if 1 = b1 then CommRing.zero else CommRing.one) * (if 2 = b2 then CommRing.zero else CommRing.one)) +
         ((if 2 = b1 then CommRing.zero else CommRing.one) * (if 1 = b2 then CommRing.zero else CommRing.one)))) +
      (((if 1 = b0 then CommRing.zero else CommRing.one) *
        (((if 0 = b1 then CommRing.zero else -CommRing.one) * (if 2 = b2 then CommRing.zero else CommRing.one)) +
         ((if 2 = b1 then CommRing.zero else CommRing.one) * (if 0 = b2 then CommRing.zero else -CommRing.one)))) +
       ((if 2 = b0 then CommRing.zero else CommRing.one) *
        (((if 0 = b1 then CommRing.zero else -CommRing.one) * (if 1 = b2 then CommRing.zero else CommRing.one)) +
         ((if 1 = b1 then CommRing.zero else CommRing.one) * (if 0 = b2 then CommRing.zero else -CommRing.one))))) = CommRing.one := by
    have step : ∀ x y z : Nat, x < 3 → y < 3 → z < 3 → ¬ (x = y ∧ y = z) →
        ((if 0 = x then CommRing.zero else -(CommRing.one : K)) *
          (((if 1 = y then CommRing.zero else CommRing.one) * (if 2 = z then CommRing.zero else CommRing.one)) +
           ((if 2 = y then CommRing.zero else CommRing.one) * (if 1 = z then CommRing.zero else CommRing.one)))) +
        (((if 1 = x then CommRing.zero else CommRing.one) *
          (((if 0 = y then CommRing.zero else -CommRing.one) * (if 2 = z then CommRing.zero else CommRing.one)) +
           ((if 2 = y then CommRing.zero else CommRing.one) * (if 0 = z then CommRing.zero else -CommRing.one)))) +
         ((if 2 = x then CommRing.zero else CommRing.one) *
          (((if 0 = y then CommRing.zero else -CommRing.one) * (if 1 = z then CommRing.zero else CommRing.one)) +
           ((if 1 = y then CommRing.zero else CommRing.one) * (if 0 = z then CommRing.zero else -CommRing.one))))) = CommRing.one := by
      intro x y z hx hy hz hne
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;>
      rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2) with rfl | rfl | rfl <;>
        try exact absurd ⟨rfl, rfl⟩ hne
      all_goals
        simp [CR.neg_zero, CR.mul_zero, CR.mul_one,
              CommRing.zero_add, CR.add_zero, CommRing.left_distrib, CR.mul_neg, h2eq]
    exact step b0 b1 b2 hb0 hb1 hb2 hnot_all_eq
  exact goal_eq

private theorem finSum_cast_eq {R : Type} [CommRing R] {n1 n2 : Nat} (heq : n1 = n2) (g : Fin n1 → R) :
    CR.finSum n1 g = CR.finSum n2 (fun k => g ⟨k.val, heq.symm ▸ k.isLt⟩) := by
  subst heq; rfl

private theorem finSum_add_split {R : Type} [CommRing R] (M1 M2 : Nat) (f : Fin (M1 + M2) → R) :
    CR.finSum (M1 + M2) f =
      CR.finSum M1 (fun i => f ⟨i.val, by omega⟩) +
      CR.finSum M2 (fun j => f ⟨M1 + j.val, by omega⟩) := by
  induction M1 with
  | zero =>
    dsimp [CR.finSum]; rw [CommRing.zero_add, finSum_cast_eq (Nat.zero_add M2) f]
    apply CR.finSum_congr; intro j; congr 1; exact Fin.ext (by simp)
  | succ m ihm =>
    rw [finSum_cast_eq (Nat.succ_add m M2) f, CR.finSum_succ, CR.finSum_succ, CommRing.add_assoc]
    congr 1
    have hstep := ihm (fun k => f ⟨k.val + 1, by omega⟩)
    have hmatch : CR.finSum (m + M2) (fun i => f ⟨i.succ.val, by omega⟩) =
        CR.finSum (m + M2) (fun k => f ⟨k.val + 1, by omega⟩) := by
      apply CR.finSum_congr; intro i; rfl
    rw [hmatch, hstep]
    congr 1
    apply CR.finSum_congr; intro j; congr 1; exact Fin.ext (by dsimp; omega)

/-- Block-merge combinator for `HasMultilinearRep` in Char 3: merges disjoint `a1` and `a2` blocks
using ONE single Witt-carry product `S_1(3; S(A), S(B)) = (-S(A)) * S(B) * (S(A) + S(B))`. -/
theorem hasMultilinearRep_char3_merge {K : Type} [CommRing K] [CharP K 3]
    {a1 a2 M1 M2 : Nat}
    (h1 : HasMultilinearRep K 3 a1 M1) (h2 : HasMultilinearRep K 3 a2 M2) :
    HasMultilinearRep K 3 (a1 + a2) (M1 + M2 + 1) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  rcases splitsWittCarry_char3 (K := K) with ⟨α, β, h0, hp0, hmid⟩
  have hp3 : IsPrime 3 := ⟨by omega, fun d hd => by
    have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
    rcases hd with ⟨q, hq⟩
    cases d with
    | zero => simp at hq
    | succ d' =>
      cases d' with
      | zero => exact Or.inl rfl
      | succ d'' =>
        cases d'' with
        | zero => omega
        | succ d''' =>
          have : d''' = 0 := by omega
          subst this; exact Or.inr rfl⟩
  let cAll : Fin (M1 + M2 + 1) → Fin 3 → Fin (a1 + a2) → K := fun m r i =>
    if hm0 : m.val = 0 then
      if i.val < a1 then α r else β r
    else if hm1 : m.val ≤ M1 then
      if hi : i.val < a1 then c1 ⟨m.val - 1, by omega⟩ r ⟨i.val, hi⟩ else CommRing.zero
    else
      if hi : i.val < a1 then CommRing.zero else c2 ⟨m.val - 1 - M1, by omega⟩ r ⟨i.val - a1, by omega⟩
  refine ⟨cAll, ?_⟩
  intro idx hinj
  rw [CR.finSum_succ, finSum_add_split M1 M2]
  let mask : Fin 3 → Bool := fun s => decide ((idx s).val < a1)
  let j := countTrue 3 mask
  have hj_le : j ≤ 3 := countTrue_le 3 mask
  have hterm0 : perm (fun r s => cAll 0 r (idx s)) =
      if j = 0 ∨ j = 3 then CommRing.zero else CommRing.one := by
    have h1 : perm (fun r s => cAll 0 r (idx s)) =
        perm (fun r s => if mask s then α r else β r) :=
      perm_congr fun r s => by dsimp [cAll, mask]; by_cases h : (idx s).val < a1 <;> simp [h]
    rw [h1, perm_two_type_eq_fact_coeffXY 3 mask α β]
    by_cases h03 : j = 0 ∨ j = 3
    · rw [ite_true_rw h03]
      rcases h03 with hj0 | hj3
      · dsimp [j] at hj0; rw [hj0, h0, CR.mul_zero]
      · dsimp [j] at hj3; rw [hj3, hp0, CR.mul_zero]
    · rw [ite_false_rw h03]
      rw [hmid j (by omega) (by omega)]
      exact witt_carry_ring_unit hp3 (by omega) (by omega)
  have hpart1 : CR.finSum M1 (fun m => perm (fun r s => cAll (Fin.succ ⟨m.val, by omega⟩) r (idx s))) =
      if j = 3 then CommRing.one else CommRing.zero := by
    by_cases hj3 : j = 3
    · rw [ite_true_rw hj3]
      have hall1 : ∀ s : Fin 3, (idx s).val < a1 := by
        have h3 : (if (idx 0).val < a1 then 1 else 0) +
                  ((if (idx 1).val < a1 then 1 else 0) +
                   (if (idx 2).val < a1 then 1 else 0)) = 3 := by
          simpa [j, countTrue, mask] using hj3
        have b0 : (if (idx 0).val < a1 then 1 else 0) ≤ 1 := by split <;> omega
        have b1 : (if (idx 1).val < a1 then 1 else 0) ≤ 1 := by split <;> omega
        have b2 : (if (idx 2).val < a1 then 1 else 0) ≤ 1 := by split <;> omega
        intro s
        rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with hs | hs | hs
        · have : s = 0 := Fin.ext hs; rw [this]
          by_cases h : (idx 0).val < a1
          · exact h
          · rw [ite_false_rw h] at h3; omega
        · have : s = 1 := Fin.ext hs; rw [this]
          by_cases h : (idx 1).val < a1
          · exact h
          · rw [ite_false_rw h] at h3; omega
        · have : s = 2 := Fin.ext hs; rw [this]
          by_cases h : (idx 2).val < a1
          · exact h
          · rw [ite_false_rw h] at h3; omega
      let idx1 : Fin 3 → Fin a1 := fun s => ⟨(idx s).val, hall1 s⟩
      have hinj1 : ∀ u v, idx1 u = idx1 v → u = v := fun u v h => by
        have hv : (idx u).val = (idx v).val := congrArg (fun x : Fin a1 => x.val) h
        exact hinj u v (Fin.ext hv)
      rw [← hc1 idx1 hinj1]
      apply CR.finSum_congr; intro m
      apply perm_congr; intro r s
      dsimp [cAll]
      have hm1 : m.val + 1 ≤ M1 := m.isLt
      rw [dite_pos_rw hm1, dite_pos_rw (hall1 s)]
    · rw [ite_false_rw hj3]
      have hex : ∃ s0 : Fin 3, ¬ ((idx s0).val < a1) := by
        dsimp [j, countTrue, mask] at hj3
        by_cases h0 : (idx 0).val < a1
        · by_cases h1 : (idx 1).val < a1
          · by_cases h2 : (idx 2).val < a1
            · exfalso; simp [h0, h1, h2] at hj3
            · exact ⟨2, h2⟩
          · exact ⟨1, h1⟩
        · exact ⟨0, h0⟩
      rcases hex with ⟨s0, hs0⟩
      rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
      · exact CR.finSum_zero M1
      · intro m
        rw [← perm_col_zero s0 (fun r s => cAll (Fin.succ ⟨m.val, by omega⟩) r (idx s))]
        apply perm_congr; intro r s
        by_cases hss : s = s0
        · subst hss
          dsimp [cAll]
          have hm1 : m.val + 1 ≤ M1 := m.isLt
          rw [dite_pos_rw hm1, dite_neg_rw hs0, ite_true_rw rfl]
        · rw [ite_false_rw hss]
  have hpart2 : CR.finSum M2 (fun m => perm (fun r s => cAll (Fin.succ ⟨M1 + m.val, by omega⟩) r (idx s))) =
      if j = 0 then CommRing.one else CommRing.zero := by
    by_cases hj0 : j = 0
    · rw [ite_true_rw hj0]
      have hall2 : ∀ s : Fin 3, ¬ ((idx s).val < a1) := by
        have h0s : (if (idx 0).val < a1 then 1 else 0) +
                   ((if (idx 1).val < a1 then 1 else 0) +
                    (if (idx 2).val < a1 then 1 else 0)) = 0 := by
          simpa [j, countTrue, mask] using hj0
        intro s
        rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with hs | hs | hs
        · have : s = 0 := Fin.ext hs; rw [this]
          intro h; simp [h] at h0s
        · have : s = 1 := Fin.ext hs; rw [this]
          intro h; simp [h] at h0s
        · have : s = 2 := Fin.ext hs; rw [this]
          intro h; simp [h] at h0s
      let idx2 : Fin 3 → Fin a2 := fun s => ⟨(idx s).val - a1, by have := hall2 s; have := (idx s).isLt; omega⟩
      have hinj2 : ∀ u v, idx2 u = idx2 v → u = v := fun u v h => by
        apply hinj u v
        have hv : (idx u).val - a1 = (idx v).val - a1 := congrArg (fun x : Fin a2 => x.val) h
        have h1 := hall2 u; have h2 := hall2 v
        exact Fin.ext (by omega)
      rw [← hc2 idx2 hinj2]
      apply CR.finSum_congr; intro m
      apply perm_congr; intro r s
      dsimp [cAll]
      have hm1 : ¬ (M1 + m.val + 1 ≤ M1) := by omega
      rw [dite_neg_rw hm1, dite_neg_rw (hall2 s)]
      have hidx_m : (⟨M1 + m.val - M1, by omega⟩ : Fin M2) = m :=
        Fin.ext (by dsimp; omega)
      rw [hidx_m]
    · rw [ite_false_rw hj0]
      have hex : ∃ s0 : Fin 3, (idx s0).val < a1 := by
        dsimp [j, countTrue, mask] at hj0
        by_cases h0 : (idx 0).val < a1
        · exact ⟨0, h0⟩
        · by_cases h1 : (idx 1).val < a1
          · exact ⟨1, h1⟩
          · by_cases h2 : (idx 2).val < a1
            · exact ⟨2, h2⟩
            · exfalso; simp [h0, h1, h2] at hj0
      rcases hex with ⟨s0, hs0⟩
      rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
      · exact CR.finSum_zero M2
      · intro m
        rw [← perm_col_zero s0 (fun r s => cAll (Fin.succ ⟨M1 + m.val, by omega⟩) r (idx s))]
        apply perm_congr; intro r s
        by_cases hss : s = s0
        · subst hss
          dsimp [cAll]
          have hm1 : ¬ (M1 + m.val + 1 ≤ M1) := by omega
          rw [dite_neg_rw hm1, dite_pos_rw hs0, ite_true_rw rfl]
        · rw [ite_false_rw hss]
  rw [hterm0, hpart1, hpart2]
  have step : ∀ k : Nat, k ≤ 3 →
      ((if k = 0 ∨ k = 3 then (CommRing.zero : K) else CommRing.one) +
       ((if k = 3 then CommRing.one else CommRing.zero) + (if k = 0 then CommRing.one else CommRing.zero))) = CommRing.one := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [CR.add_zero, CommRing.zero_add]
  exact step j hj_le

theorem hasMultilinearRep_char3_a1_zero {K : Type} [CommRing K] : HasMultilinearRep K 3 1 0 := by
  refine ⟨fun m => Fin.elim0 m, fun idx hinj => ?_⟩
  exfalso
  have h01 : idx 0 = idx 1 :=
    Fin.ext (by have := (idx 0).isLt; have := (idx 1).isLt; omega)
  have := congrArg Fin.val (hinj 0 1 h01)
  exact Nat.zero_ne_one this

/-- Sharp Char-3 `a = 7, M = 2` witness via `a = 6 + 1` Witt-carry merge. -/
theorem hasMultilinearRep_char3_a7 {K : Type} [CommRing K] [CharP K 3] :
    HasMultilinearRep K 3 7 2 :=
  hasMultilinearRep_char3_merge (a1 := 6) (a2 := 1) (M1 := 1) (M2 := 0)
    hasMultilinearRep_char3_a6 hasMultilinearRep_char3_a1_zero

/-- Sharp Char-3 `a = 12, M = 3` witness via `a = 6 + 6` Witt-carry merge. -/
theorem hasMultilinearRep_char3_a12 {K : Type} [CommRing K] [CharP K 3] :
    HasMultilinearRep K 3 12 3 :=
  hasMultilinearRep_char3_merge (a1 := 6) (a2 := 6) (M1 := 1) (M2 := 1)
    hasMultilinearRep_char3_a6 hasMultilinearRep_char3_a6

/-- Linear Char-3 block-6 Witt-carry upper bound: `M_K(3, 6m) ≤ 2m - 1` for every `m ≥ 1`. -/
theorem hasMultilinearRep_char3_block6_ub {K : Type} [CommRing K] [CharP K 3] :
    ∀ m : Nat, 1 ≤ m → HasMultilinearRep K 3 (6 * m) (2 * m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hasMultilinearRep_char3_a6
    | succ k' =>
      have h1 := ih (by omega)
      have h2 := hasMultilinearRep_char3_a6 (K := K)
      have hm_eq : 2 * (k' + 2) - 1 = (2 * (k' + 1) - 1) + 1 + 1 := by omega
      have ha_eq : 6 * (k' + 2) = 6 * (k' + 1) + 6 := by omega
      rw [ha_eq, hm_eq]
      exact hasMultilinearRep_char3_merge h1 h2

/-! ## Section 4: Pillar (b) — Universal Field-Independent Lower Bounds (`M_K(2,a) = a/2`, `M_K(p,a) ≥ ⌈a/(p(p-1))⌉`) -/

section LinearAlgebra
variable {K : Type} [Field K]

/-- Linear independence of a list of indexed vectors in `K^d`. -/
def LinIndep {n d : Nat} (v : Fin n → Fin d → K) (S : List (Fin n)) : Prop :=
  ∀ α : Fin n → K, (∀ j : Fin d, CR.listSum (fun i => α i * v i j) S = CommRing.zero) →
    ∀ i ∈ S, α i = CommRing.zero

/-- Membership of `u : Fin d → K` in the linear span of `B`. -/
def InSpan {n d : Nat} (v : Fin n → Fin d → K) (B : List (Fin n)) (u : Fin d → K) : Prop :=
  ∃ c : Fin n → K, ∀ j : Fin d, CR.listSum (fun b => c b * v b j) B = u j

/-- **Steinitz Dimension Bound** in pure `Init`: any linearly independent list in `K^d` has length `≤ d`. -/
theorem linIndep_length_le_dim :
    ∀ {n d : Nat} (v : Fin n → Fin d → K) (S : List (Fin n)),
      S.Nodup → LinIndep v S → S.length ≤ d := by
  intro n d
  induction d with
  | zero =>
    intro v S _ hli
    cases S with
    | nil => exact Nat.zero_le 0
    | cons x xs =>
      exfalso
      have h0 := hli (fun _ => CommRing.one) (fun j => Fin.elim0 j) x List.mem_cons_self
      exact Field.zero_ne_one h0.symm
  | succ d ih =>
    intro v S hnd hli
    by_cases hall0 : ∀ i ∈ S, v i 0 = CommRing.zero
    · -- All coordinate-0 entries vanish: drop coordinate 0 directly!
      have hli' : LinIndep (fun i (j : Fin d) => v i j.succ) S := by
        intro α hsum i hi
        apply hli α _ i hi
        intro j
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0
          rw [hj]
          rw [CR.listSum_congr (g := fun _ => CommRing.zero)]
          · exact CR.listSum_zero S
          · intro x hx; rw [hall0 x hx, CR.mul_zero]
        · let j' : Fin d := ⟨j.val - 1, by omega⟩
          have hj : j'.succ = j := Fin.ext (by dsimp [j']; omega)
          rw [← hj]; exact hsum j'
      exact Nat.le_trans (ih _ S hnd hli') (Nat.le_succ d)
    · -- Pick a pivot p ∈ S with v p 0 ≠ 0 and eliminate coordinate 0!
      have hex : ∃ p ∈ S, v p 0 ≠ CommRing.zero := by
        apply Classical.byContradiction; intro hnot
        apply hall0
        intro i hi
        apply Classical.byContradiction; intro hne
        exact hnot ⟨i, hi, hne⟩
      rcases hex with ⟨p, hpS, hp0⟩
      let S' := S.erase p
      let vp0 := v p 0
      let inv_p := Field.inv vp0
      let w : Fin n → Fin d → K := fun i j =>
        v i j.succ + (-((v i 0 * inv_p) * v p j.succ))
      have hnd' : S'.Nodup := List.Nodup.erase p hnd
      have hli' : LinIndep w S' := by
        intro α hsum i hi
        have hiS : i ∈ S := List.mem_of_mem_erase hi
        have hi_ne_p : i ≠ p := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hi)
        -- Lift α on S' to β on S with β(p) = - ∑_{x ∈ S'} α(x) * (v x 0 * inv_p)
        let β : Fin n → K := fun x =>
          if x = p then -(CR.listSum (fun y => α y * (v y 0 * inv_p)) S')
          else α x
        have hβ_zero : ∀ j : Fin (d + 1), CR.listSum (fun x => β x * v x j) S = CommRing.zero := by
          intro j
          rw [← CR.listSum_erase_add (fun x => β x * v x j) hpS]
          have hβS' : CR.listSum (fun x => β x * v x j) S' = CR.listSum (fun x => α x * v x j) S' := by
            apply CR.listSum_congr; intro x hx
            have hne : x ≠ p := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hx)
            dsimp [β]; rw [ite_false_rw hne]
          rw [hβS']
          dsimp [β]; rw [ite_true_rw rfl]
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0
            rw [hj, CR.neg_mul, CR.listSum_mul_right]
            have hcancel : CR.listSum (fun y => (α y * (v y 0 * inv_p)) * vp0) S' =
                CR.listSum (fun y => α y * v y 0) S' := by
              apply CR.listSum_congr; intro y _
              rw [CommRing.mul_assoc (α y), CommRing.mul_assoc (v y _),
                  FLD.inv_mul_cancel hp0, CR.mul_one]
            rw [hcancel, CR.neg_add_cancel]
          · let j' : Fin d := ⟨j.val - 1, by omega⟩
            have hj : j'.succ = j := Fin.ext (by dsimp [j']; omega)
            rw [← hj, ← hsum j']
            dsimp [w]
            rw [CR.neg_mul, CR.listSum_mul_right]
            have hneg_sum : -(CR.listSum (fun y => (α y * (v y 0 * inv_p)) * v p j'.succ) S') =
                CR.listSum (fun y => α y * (-((v y 0 * inv_p) * v p j'.succ))) S' := by
              clear hsum hβS'
              induction S' with
              | nil => exact CR.neg_zero
              | cons y ys ihy =>
                dsimp [CR.listSum]
                rw [CR.neg_add, ihy, CR.mul_neg, CommRing.mul_assoc]
            rw [hneg_sum, CommRing.add_comm, ← CR.listSum_add]
            apply CR.listSum_congr; intro y _
            exact (CommRing.left_distrib _ _ _).symm
        have hβi := hli β hβ_zero i hiS
        dsimp [β] at hβi; rw [ite_false_rw hi_ne_p] at hβi
        exact hβi
      have hle' := ih w S' hnd' hli'
      have her : S'.length = S.length - 1 := List.length_erase_of_mem hpS
      have hpos : 0 < S.length := List.length_pos_of_mem hpS
      omega

private theorem linIndep_cons_of_not_inSpan {n d : Nat} {v : Fin n → Fin d → K}
    {B : List (Fin n)} {r : Fin n} (hli : LinIndep v B) (hnot : ¬ InSpan v B (v r)) :
    LinIndep v (r :: B) := by
  intro α hsum i hi
  by_cases hαr : α r = CommRing.zero
  · rcases List.mem_cons.mp hi with rfl | hiB
    · exact hαr
    · apply hli α _ i hiB
      intro j
      have hj := hsum j
      dsimp [CR.listSum] at hj
      rw [hαr, CR.zero_mul, CommRing.zero_add] at hj
      exact hj
  · exfalso
    apply hnot
    let inv_r := Field.inv (α r)
    refine ⟨fun b => -(inv_r * α b), fun j => ?_⟩
    have hj := hsum j
    dsimp [CR.listSum] at hj
    have hmul := congrArg (fun x => inv_r * x) hj
    rw [CommRing.left_distrib, ← CommRing.mul_assoc, FLD.inv_mul_cancel hαr,
        CommRing.one_mul, CR.mul_zero, CR.listSum_mul_left] at hmul
    have hneg : v r j = -(CR.listSum (fun b => inv_r * (α b * v b j)) B) := CR.neg_unique (by rw [CommRing.add_comm]; exact hmul)
    -- listSum (-(inv_r * α b) * v b j) B = -(listSum ((inv_r * α b) * v b j) B) = v r j
    have hneg_sum : CR.listSum (fun b => (-(inv_r * α b)) * v b j) B =
        -(CR.listSum (fun b => inv_r * (α b * v b j)) B) := by
      have aux : ∀ L : List (Fin n),
          CR.listSum (fun b => (-(inv_r * α b)) * v b j) L =
            -(CR.listSum (fun b => inv_r * (α b * v b j)) L) := by
        intro L
        induction L with
        | nil => exact CR.neg_zero.symm
        | cons b bs ihb =>
          dsimp [CR.listSum]
          rw [CR.neg_add, ihb, CR.neg_mul, CommRing.mul_assoc]
      exact aux B
    rw [hneg_sum, ← hneg]

/-- Maximal linearly independent spanning sublist `B ⊆ U` of length `≤ d`. -/
theorem exists_basis_of_subset {n d : Nat} (v : Fin n → Fin d → K) (U : List (Fin n))
    (_hnd : U.Nodup) :
    ∃ B : List (Fin n), B.Nodup ∧ (∀ b ∈ B, b ∈ U) ∧ B.length ≤ d ∧
      LinIndep v B ∧ ∀ r ∈ U, InSpan v B (v r) := by
  -- Grow B greedily up to at most d elements (induction on fuel = d - B.length)
  have grow : ∀ (fuel : Nat) (B : List (Fin n)),
      B.Nodup → (∀ b ∈ B, b ∈ U) → LinIndep v B → d - B.length ≤ fuel →
      ∃ B' : List (Fin n), B'.Nodup ∧ (∀ b ∈ B', b ∈ U) ∧ B'.length ≤ d ∧
        LinIndep v B' ∧ ∀ r ∈ U, InSpan v B' (v r) := by
    intro fuel
    induction fuel with
    | zero =>
      intro B hBnd hBsub hBli hfuel
      have hlen : B.length ≤ d := linIndep_length_le_dim v B hBnd hBli
      refine ⟨B, hBnd, hBsub, hlen, hBli, ?_⟩
      intro r hrU
      apply Classical.byContradiction; intro hnot
      have hrnotB : r ∉ B := by
        intro hrB; apply hnot
        refine ⟨fun b => if b = r then CommRing.one else CommRing.zero, fun j => ?_⟩
        rw [CR.listSum_single (R := K) (a := r) _ hBnd hrB]
        · simp [CommRing.one_mul]
        · intro x _ hne; simp [hne, CR.zero_mul]
      have hli' := linIndep_cons_of_not_inSpan hBli hnot
      have hlen' := linIndep_length_le_dim v (r :: B) (List.nodup_cons.mpr ⟨hrnotB, hBnd⟩) hli'
      dsimp [List.length] at hlen'
      omega
    | succ f ihf =>
      intro B hBnd hBsub hBli hfuel
      by_cases hall : ∀ r ∈ U, InSpan v B (v r)
      · exact ⟨B, hBnd, hBsub, linIndep_length_le_dim v B hBnd hBli, hBli, hall⟩
      · have hex : ∃ r ∈ U, ¬ InSpan v B (v r) := by
          apply Classical.byContradiction; intro hno
          apply hall; intro r hr
          apply Classical.byContradiction; intro hn; exact hno ⟨r, hr, hn⟩
        rcases hex with ⟨r, hrU, hnot⟩
        have hrnotB : r ∉ B := by
          intro hrB; apply hnot
          refine ⟨fun b => if b = r then CommRing.one else CommRing.zero, fun j => ?_⟩
          rw [CR.listSum_single (R := K) (a := r) _ hBnd hrB]
          · simp [CommRing.one_mul]
          · intro x _ hne; simp [hne, CR.zero_mul]
        have hnd' : (r :: B).Nodup := List.nodup_cons.mpr ⟨hrnotB, hBnd⟩
        have hsub' : ∀ b ∈ r :: B, b ∈ U := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hbB
          · exact hrU
          · exact hBsub b hbB
        have hli' := linIndep_cons_of_not_inSpan hBli hnot
        have hlen' := linIndep_length_le_dim v (r :: B) hnd' hli'
        dsimp [List.length] at hlen'
        exact ihf (r :: B) hnd' hsub' hli' (by dsimp [List.length]; omega)
  exact grow d [] List.nodup_nil (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (Nat.sub_zero d ▸ Nat.le_refl d)

end LinearAlgebra

/-! ### Exact Char-2 Lower Bound (`M_K(2, a) = a / 2`) -/

/-- **Pillar (b) Char-2 Lower Bound:** Over EVERY field `K` with `CharP K 2`,
`HasMultilinearRep K 2 a M → a / 2 ≤ M`. -/
theorem multilinear_lb_char2 {K : Type} [Field K] [CharP K 2] {a M : Nat}
    (hrep : HasMultilinearRep K 2 a M) : a / 2 ≤ M := by
  rcases hrep with ⟨c, hc⟩
  -- Map each variable i ∈ Fin a to its 2M-dim coefficient vector w i ∈ K^(2M)
  let w : Fin a → Fin (2 * M) → K := fun i j =>
    c ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ i
  -- Bilinear permanent form T(u, v) = ∑_m (u_{2m} v_{2m+1} + u_{2m+1} v_{2m})
  let T : (Fin (2 * M) → K) → (Fin (2 * M) → K) → K := fun u v =>
    CR.finSum M (fun m =>
      (u ⟨2 * m.val, by omega⟩ * v ⟨2 * m.val + 1, by omega⟩) +
      (u ⟨2 * m.val + 1, by omega⟩ * v ⟨2 * m.val, by omega⟩))
  have hT_self : ∀ u, T u u = CommRing.zero := by
    intro u; dsimp [T]
    rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
    · exact CR.finSum_zero M
    · intro m
      rw [CommRing.mul_comm (u ⟨2 * m.val + 1, _⟩) (u ⟨2 * m.val, _⟩)]
      have h2 : (CR.natCast 2 : K) = CommRing.zero := CharP.cast_p_eq_zero
      dsimp [CR.natCast] at h2; rw [CommRing.zero_add] at h2
      have hdup : ∀ x : K, x + x = CommRing.zero := fun x => by
        calc x + x = (CommRing.one * x) + (CommRing.one * x) := by rw [CommRing.one_mul]
          _ = (CommRing.one + CommRing.one) * x := (CR.right_distrib _ _ _).symm
          _ = CommRing.zero * x := by rw [h2]
          _ = CommRing.zero := CR.zero_mul x
      exact hdup _
  have hT_distinct : ∀ i j : Fin a, i ≠ j → T (w i) (w j) = CommRing.one := by
    intro i j hij
    let idx : Fin 2 → Fin a := fun s => if s.val = 0 then i else j
    have hinj : ∀ s1 s2, idx s1 = idx s2 → s1 = s2 := by
      intro s1 s2 h
      rcases (by omega : s1.val = 0 ∨ s1.val = 1) with e1 | e1 <;>
      rcases (by omega : s2.val = 0 ∨ s2.val = 1) with e2 | e2
      · exact Fin.ext (by omega)
      · dsimp [idx] at h; simp [e1, e2] at h; exact absurd h hij
      · dsimp [idx] at h; simp [e1, e2] at h; exact absurd h.symm hij
      · exact Fin.ext (by omega)
    rw [← hc idx hinj]
    dsimp [T, w]
    apply CR.finSum_congr; intro m
    rw [perm2_eval]
    have d0 : (2 * m.val) / 2 = m.val := by omega
    have r0 : (2 * m.val) % 2 = 0 := by omega
    have d1 : (2 * m.val + 1) / 2 = m.val := by omega
    have r1 : (2 * m.val + 1) % 2 = 1 := by omega
    dsimp [idx]
    simp only [d0, r0, d1, r1]
    rfl
  have hT_listSum : ∀ (u : Fin (2 * M) → K) (α : Fin a → K) (L : List (Fin a)),
      T u (fun j => CR.listSum (fun i => α i * w i j) L) =
        CR.listSum (fun i => α i * T u (w i)) L := by
    intro u α L
    dsimp [T]
    induction L with
    | nil =>
      dsimp [CR.listSum]
      rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
      · exact CR.finSum_zero M
      · intro m; rw [CR.mul_zero, CR.mul_zero, CR.add_zero]
    | cons x xs ih =>
      dsimp [CR.listSum]
      rw [← ih, CR.finSum_mul_left, ← CR.finSum_add]
      apply CR.finSum_congr; intro m
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib,
          CR.mul_left_comm (u _) (α x), CR.mul_left_comm (u _) (α x)]
      rw [CommRing.add_assoc, CR.add_left_comm (u _ * CR.listSum _ _) (α x * _), ← CommRing.add_assoc]
  -- Consider the list S of the first 2 * (a / 2) indices in Fin a: prove LinIndep w S!
  let k := a / 2
  let S : List (Fin a) := (List.finRange (2 * k)).map (fun t => ⟨t.val, by omega⟩)
  have hS_nd : S.Nodup := nodup_map_of_inj_on (List.nodup_finRange _) fun x _ y _ h => by
    have hv : x.val = y.val := congrArg (fun z : Fin a => z.val) h; exact Fin.ext hv
  have hS_len : S.length = 2 * k := by simp [S]
  have hS_li : LinIndep w S := by
    intro α hsum
    let tot := CR.listSum α S
    -- For every j ∈ S, T(w j, ∑ α_i w_i) = 0 => Σ - α_j = 0 => α_j = Σ!
    have hα_eq : ∀ j ∈ S, α j = tot := by
      intro j hjS
      have h0 : T (w j) (fun col => CR.listSum (fun i => α i * w i col) S) = CommRing.zero := by
        have hz : (fun col => CR.listSum (fun i => α i * w i col) S) = fun _ => CommRing.zero := funext hsum
        rw [hz]
        dsimp [T]
        rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
        · exact CR.finSum_zero M
        · intro m; rw [CR.mul_zero, CR.mul_zero, CR.add_zero]
      rw [hT_listSum, ← CR.listSum_erase_add (fun i => α i * T (w j) (w i)) hjS,
          hT_self, CR.mul_zero, CommRing.zero_add] at h0
      have her : CR.listSum (fun i => α i * T (w j) (w i)) (S.erase j) = CR.listSum α (S.erase j) := by
        apply CR.listSum_congr; intro i hi
        have hne : j ≠ i := fun h => (List.Nodup.not_mem_erase hS_nd) (h ▸ hi)
        rw [hT_distinct j i hne, CR.mul_one]
      rw [her] at h0
      have hadd := CR.listSum_erase_add α hjS
      rw [h0, CR.add_zero] at hadd
      exact hadd
    -- Summing α_j = Σ over all 2k elements of S gives Σ = (2k : K) * Σ = 0!
    have htot0 : tot = CommRing.zero := by
      have h1 : tot = CR.listSum (fun _ => tot) S := by
        dsimp [tot]; exact CR.listSum_congr hα_eq
      have hconst : ∀ (L : List (Fin a)), CR.listSum (fun _ => tot) L = CR.natCast L.length * tot := by
        intro L
        induction L with
        | nil => dsimp [CR.listSum, List.length]; rw [CR.natCast_zero, CR.zero_mul]
        | cons _ xs ihx =>
          dsimp [CR.listSum, List.length]
          rw [ihx, CR.natCast_succ, CR.right_distrib, CommRing.one_mul, CommRing.add_comm]
      rw [hconst, hS_len, CR.natCast_mul 2 k, CharP.cast_p_eq_zero, CR.zero_mul, CR.zero_mul] at h1
      exact h1
    intro j hjS
    rw [hα_eq j hjS, htot0]
  have hle := linIndep_length_le_dim w S hS_nd hS_li
  rw [hS_len] at hle
  omega

/-- **Exact Char-2 Polarization Rank Theorem:** `M_K(2, a) = ⌊a / 2⌋` over EVERY char-2 field `K`. -/
theorem exact_multilinear_rank_char2 {K : Type} [Field K] [CharP K 2] (a : Nat) :
    HasMultilinearRep K 2 a (a / 2) ∧ ∀ M < a / 2, ¬ HasMultilinearRep K 2 a M :=
  ⟨hasMultilinearRep_char2_tight a, fun _ hlt hrep => by
    have := multilinear_lb_char2 hrep; omega⟩

/-! ### Universal Odd-Char (`p ≥ 3`) Field-Independent Nested-Basis Permanent-Peeling Lower Bound -/

private theorem finRange_take_nodup {n : Nat} {L : List (Fin n)} (hnd : L.Nodup) (k : Nat) :
    (L.take k).Nodup := by
  induction L generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => exact List.nodup_nil
    | succ k =>
      rw [List.nodup_cons] at hnd
      dsimp [List.take]
      rw [List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_of_mem_take h), ih hnd.2 k⟩

private theorem nodup_get_inj {α : Type} :
    ∀ {L : List α}, L.Nodup → ∀ i j : Fin L.length, L.get i = L.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hnd, i, j, heq => by
    rw [List.nodup_cons] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso; apply hnd.1
        have hx : x = xs.get j' := heq
        rw [hx]; exact List.get_mem xs j'
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso; apply hnd.1
        have hx : xs.get i' = x := heq
        rw [← hx]; exact List.get_mem xs i'
      | succ j' =>
        exact congrArg Fin.succ (nodup_get_inj hnd.2 i' j' heq)

private theorem peel_disjoint_bases {K : Type} [Field K] {a d : Nat}
    (w : Fin a → Fin d → K) :
    ∀ (t : Nat) (U : List (Fin a)), U.Nodup →
      ∃ (Bs : Fin t → List (Fin a)) (R : List (Fin a)),
        R.Nodup ∧
        (∀ x ∈ R, x ∈ U) ∧
        (∀ s : Fin t, (Bs s).Nodup ∧ (Bs s).length ≤ d ∧ LinIndep w (Bs s) ∧
          (∀ b ∈ Bs s, b ∈ U) ∧ (∀ r ∈ R, InSpan w (Bs s) (w r))) ∧
        (∀ s : Fin t, ∀ b ∈ Bs s, b ∉ R) ∧
        (∀ s1 s2 : Fin t, s1 ≠ s2 → ∀ b1 ∈ Bs s1, b1 ∉ Bs s2) ∧
        U.length ≤ t * d + R.length := by
  intro t
  induction t with
  | zero =>
    intro U hU
    refine ⟨fun s => Fin.elim0 s, U, hU, fun _ h => h,
            fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s, by omega⟩
  | succ t iht =>
    intro U hU
    rcases exists_basis_of_subset w U hU with ⟨B0, hB0_nd, hB0_sub, hB0_len, hB0_li, hB0_span⟩
    let U1 := U.filter (fun x => decide (x ∉ B0))
    have hU1_nd : U1.Nodup := nodup_filter _ hU
    have hU1_len : U.length ≤ B0.length + U1.length := by
      -- Every x ∈ U is either in B0 or in U1!
      have aux : ∀ (L : List (Fin a)), L.Nodup → (∀ x ∈ L, x ∈ B0 ∨ x ∈ U1) →
          L.length ≤ B0.length + U1.length := by
        intro L hL hmem
        have hsub : ∀ x ∈ L, x ∈ B0 ++ U1 := fun x hx =>
          List.mem_append.mpr (hmem x hx)
        have := nodup_subset_length_le L (B0 ++ U1) hL hsub
        rw [List.length_append] at this
        exact this
      apply aux U hU
      intro x hxU
      by_cases hxB : x ∈ B0
      · exact Or.inl hxB
      · right; exact List.mem_filter.mpr ⟨hxU, decide_eq_true hxB⟩
    rcases iht U1 hU1_nd with ⟨Bs', R, hR_nd, hR_subU1, hBs', hdisjR', hdisjB', hlen'⟩
    have hU1_subU : ∀ x ∈ U1, x ∈ U := fun x hx => (List.mem_filter.mp hx).1
    have hU1_notB0 : ∀ x ∈ U1, x ∉ B0 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    let Bs : Fin (t + 1) → List (Fin a) := fun s =>
      if h : s.val = 0 then B0 else Bs' ⟨s.val - 1, by omega⟩
    refine ⟨Bs, R, hR_nd, fun x hx => hU1_subU x (hR_subU1 x hx), ?_, ?_, ?_, ?_⟩
    · intro s
      by_cases hs0 : s.val = 0
      · dsimp [Bs]; rw [dite_pos_rw hs0]
        exact ⟨hB0_nd, hB0_len, hB0_li, hB0_sub, fun r hr => hB0_span r (hU1_subU r (hR_subU1 r hr))⟩
      · dsimp [Bs]; rw [dite_neg_rw hs0]
        rcases hBs' ⟨s.val - 1, by omega⟩ with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, fun b hb => hU1_subU b (h4 b hb), h5⟩
    · intro s b hb hr
      by_cases hs0 : s.val = 0
      · dsimp [Bs] at hb; rw [dite_pos_rw hs0] at hb
        exact hU1_notB0 b (hR_subU1 b hr) hb
      · dsimp [Bs] at hb; rw [dite_neg_rw hs0] at hb
        exact hdisjR' ⟨s.val - 1, by omega⟩ b hb hr
    · intro s1 s2 hne b1 hb1 hb2
      by_cases h10 : s1.val = 0
      · by_cases h20 : s2.val = 0
        · exact hne (Fin.ext (by omega))
        · dsimp [Bs] at hb1 hb2; rw [dite_pos_rw h10] at hb1; rw [dite_neg_rw h20] at hb2
          have hb2U1 := (hBs' ⟨s2.val - 1, by omega⟩).2.2.2.1 b1 hb2
          exact hU1_notB0 b1 hb2U1 hb1
      · by_cases h20 : s2.val = 0
        · dsimp [Bs] at hb1 hb2; rw [dite_neg_rw h10] at hb1; rw [dite_pos_rw h20] at hb2
          have hb1U1 := (hBs' ⟨s1.val - 1, by omega⟩).2.2.2.1 b1 hb1
          exact hU1_notB0 b1 hb1U1 hb2
        · dsimp [Bs] at hb1 hb2; rw [dite_neg_rw h10] at hb1; rw [dite_neg_rw h20] at hb2
          have hne' : (⟨s1.val - 1, by omega⟩ : Fin t) ≠ ⟨s2.val - 1, by omega⟩ := by
            intro h; apply hne; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          exact hdisjB' _ _ hne' b1 hb1 hb2
    · have : (t + 1) * d = d + t * d := by rw [Nat.succ_mul, Nat.add_comm]
      omega

/-- **Pillar (b) Headline Theorem — Universal Field-Independent Odd-Char Lower Bound:**
For every `p ≥ 3`, every field `K` with `CharP K p` (including algebraically closed `F_p_bar`),
and every `a ≥ p`: `HasMultilinearRep K p a M → a ≤ p * (p - 1) * M`. -/
theorem multilinear_lb_odd_char {K : Type} [Field K] {p a M : Nat} [CharP K p]
    (hp3 : 3 ≤ p) (hap : p ≤ a) (hrep : HasMultilinearRep K p a M) :
    a ≤ p * (p - 1) * M := by
  rcases hrep with ⟨c, hc⟩
  -- First rule out M = 0 (since a >= p gives an injective Fin p -> Fin a where finSum 0 = 0 ≠ 1)
  have hMpos : 1 ≤ M := by
    apply Classical.byContradiction; intro h0
    have hM0 : M = 0 := by omega
    subst hM0
    let idx0 : Fin p → Fin a := fun s => ⟨s.val, Nat.lt_of_lt_of_le s.isLt hap⟩
    have hinj0 : ∀ i j, idx0 i = idx0 j → i = j := fun i j h => by have hv : i.val = j.val := congrArg (fun z : Fin a => z.val) h; exact Fin.ext hv
    have h := hc idx0 hinj0
    dsimp [CR.finSum] at h
    exact Field.zero_ne_one h
  -- Embed each variable i ∈ Fin a as w i ∈ K^(p*M)
  let d := p * M
  have hd_ge_p : p ≤ d := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * M := Nat.mul_le_mul_left p hMpos
  let w : Fin a → Fin d → K := fun i col =>
    c ⟨col.val / p, by have := col.isLt; dsimp [d] at this; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact this)⟩
      ⟨col.val % p, Nat.mod_lt _ (by omega)⟩ i
  -- p-linear permanent form T(U) = ∑_{m < M} perm((r, s) ↦ U s (m*p + r))
  let T : (Fin p → Fin d → K) → K := fun U =>
    CR.finSum M (fun m => perm (fun r s => U s ⟨m.val * p + r.val, by
      have hm := m.isLt; have hr := r.isLt
      have : m.val * p + p = (m.val + 1) * p := by rw [Nat.succ_mul]
      have : (m.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p hm
      dsimp [d]; rw [Nat.mul_comm p M]; omega⟩))
  have hT_inj : ∀ idx : Fin p → Fin a, (∀ i j, idx i = idx j → i = j) →
      T (fun s => w (idx s)) = CommRing.one := by
    intro idx hinj
    rw [← hc idx hinj]
    dsimp [T, w]
    apply CR.finSum_congr; intro m
    apply perm_congr; intro r s
    have hdiv : (m.val * p + r.val) / p = m.val := by
      have hr := r.isLt
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : (m.val * p + r.val) % p = r.val := by
      have hr := r.isLt
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    congr 1 <;> exact Fin.ext (by assumption)
  have hT_diag : ∀ u : Fin d → K, T (fun _ => u) = CommRing.zero := by
    intro u; dsimp [T]
    rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
    · exact CR.finSum_zero M
    · intro m
      rw [perm_const_cols, charP_cast_fact_zero (by omega) (Nat.le_refl p), CR.zero_mul]
  have hT_listSum_col : ∀ (k : Fin p) (U : Fin p → Fin d → K)
      (coeff : Fin a → K) (L : List (Fin a)),
      T (fun s col => if s = k then CR.listSum (fun x => coeff x * w x col) L else U s col) =
        CR.listSum (fun x => coeff x * T (fun s => if s = k then w x else U s)) L := by
    intro k U coeff L
    dsimp [T]
    have h1 : ∀ m : Fin M,
        perm (fun r s => (if s = k then CR.listSum (fun x => coeff x * w x ⟨m.val * p + r.val, by
            have hm := m.isLt; have hr := r.isLt
            have : (m.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p hm
            dsimp [d]; rw [Nat.mul_comm p M, Nat.succ_mul] at *; omega⟩) L else U s ⟨m.val * p + r.val, by
            have hm := m.isLt; have hr := r.isLt
            have : (m.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p hm
            dsimp [d]; rw [Nat.mul_comm p M, Nat.succ_mul] at *; omega⟩)) =
        CR.listSum (fun x => coeff x * perm (fun r s =>
            (if s = k then w x else U s) ⟨m.val * p + r.val, by
              have hm := m.isLt; have hr := r.isLt
              have : (m.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p hm
              dsimp [d]; rw [Nat.mul_comm p M, Nat.succ_mul] at *; omega⟩)) L := by
      intro m
      rw [perm_col_listSum k
          (fun r s => U s ⟨m.val * p + r.val, by
            have hm := m.isLt; have hr := r.isLt
            have : (m.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p hm
            dsimp [d]; rw [Nat.mul_comm p M, Nat.succ_mul] at *; omega⟩)
          coeff
          (fun x r => w x ⟨m.val * p + r.val, by
            have hm := m.isLt; have hr := r.isLt
            have : (m.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p hm
            dsimp [d]; rw [Nat.mul_comm p M, Nat.succ_mul] at *; omega⟩) L]
      apply CR.listSum_congr; intro x _
      congr 1; apply perm_congr; intro r s
      by_cases hs : s = k <;> simp [hs]
    rw [CR.finSum_congr h1]
    clear h1
    -- Swap finSum M and listSum L
    induction L with
    | nil => exact CR.finSum_zero M
    | cons x xs ih =>
      dsimp [CR.listSum]
      rw [CR.finSum_add, ih, CR.finSum_mul_left]
  -- Proof by contradiction: suppose a ≥ p*(p-1)*M + 1 = (p-1)*d + 1!
  apply Classical.byContradiction; intro hgt
  have ha_ge : (p - 1) * d + 1 ≤ a := by
    have : p * (p - 1) * M = (p - 1) * d := by
      dsimp [d]; rw [Nat.mul_assoc, Nat.mul_comm (p - 1) M, ← Nat.mul_assoc, Nat.mul_comm (p * M) (p - 1)]
    omega
  -- Peel (p - 2) pairwise disjoint bases B_0, ..., B_{p-3} from Fin a, leaving remainder R!
  rcases peel_disjoint_bases w (p - 2) (List.finRange a) (List.nodup_finRange a) with
    ⟨Bs, R, hR_nd, _, hBs, hdisjR, hdisjB, hlen_bound⟩
  rw [List.length_finRange] at hlen_bound
  have hR_ge : d + 1 ≤ R.length := by
    have hmul : (p - 1) * d = (p - 2) * d + d := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, Nat.succ_mul]
    omega
  have hR_ge_p : p ≤ R.length := by omega
  -- Step 1: For every s < p-2 and every r ∈ R, if w r = ∑_{b ∈ Bs s} coeff b • w b, then ∑ coeff b = 1!
  have hcoeff_sum_one : ∀ (s : Fin (p - 2)) (r : Fin a) (coeff : Fin a → K),
      r ∈ R → (∀ col, CR.listSum (fun b => coeff b * w b col) (Bs s) = w r col) →
      CR.listSum coeff (Bs s) = CommRing.one := by
    intro s r coeff hrR hspan
    -- Pick p - 1 distinct spectators from R.erase r (which has length >= p - 1)
    let R' := R.erase r
    have hR'_nd : R'.Nodup := List.Nodup.erase r hR_nd
    have hR'_len : p - 1 ≤ R'.length := by
      rw [List.length_erase_of_mem hrR]; omega
    let spec : Fin (p - 1) → Fin a := fun i => R'.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt hR'_len⟩
    have hspec_in_R' : ∀ i : Fin (p - 1), spec i ∈ R' := fun i => List.get_mem _ _
    have hspec_ne_r : ∀ i : Fin (p - 1), spec i ≠ r := fun i h =>
      (List.Nodup.not_mem_erase hR_nd) (h ▸ hspec_in_R' i)
    have hspec_inj : ∀ i1 i2 : Fin (p - 1), spec i1 = spec i2 → i1 = i2 := by
      intro i1 i2 h
      have hget := nodup_get_inj hR'_nd _ _ h
      have hv : i1.val = i2.val := congrArg (fun z : Fin R'.length => z.val) hget
      exact Fin.ext hv
    let kLast : Fin p := ⟨p - 1, by omega⟩
    let idx_r : Fin p → Fin a := fun t => if h : t.val < p - 1 then spec ⟨t.val, h⟩ else r
    have hidx_r_inj : ∀ t1 t2, idx_r t1 = idx_r t2 → t1 = t2 := by
      intro t1 t2 h
      by_cases h1 : t1.val < p - 1 <;> by_cases h2 : t2.val < p - 1
      · dsimp [idx_r] at h; rw [dite_pos_rw h1, dite_pos_rw h2] at h
        have := congrArg Fin.val (hspec_inj _ _ h); exact Fin.ext this
      · dsimp [idx_r] at h; rw [dite_pos_rw h1, dite_neg_rw h2] at h
        exact absurd h (hspec_ne_r _)
      · dsimp [idx_r] at h; rw [dite_neg_rw h1, dite_pos_rw h2] at h
        exact absurd h.symm (hspec_ne_r _)
      · exact Fin.ext (by omega)
    have h1 := hT_inj idx_r hidx_r_inj
    have hsubst : (fun t => w (idx_r t)) =
        (fun t col => if t = kLast then CR.listSum (fun b => coeff b * w b col) (Bs s) else w (idx_r t) col) := by
      funext t col
      by_cases htk : t = kLast
      · subst htk; simp only [ite_true]
        have hnot : ¬ (kLast.val < p - 1) := by dsimp [kLast]; omega
        dsimp [idx_r]; rw [dite_neg_rw hnot]; exact (hspan col).symm
      · simp [htk]
    rw [hsubst, hT_listSum_col kLast (fun t => w (idx_r t)) coeff (Bs s)] at h1
    have hterms : CR.listSum (fun b => coeff b * T (fun t => if t = kLast then w b else w (idx_r t))) (Bs s) =
        CR.listSum coeff (Bs s) := by
      apply CR.listSum_congr; intro b hb
      let idx_b : Fin p → Fin a := fun t => if t = kLast then b else idx_r t
      have hidx_b_inj : ∀ t1 t2, idx_b t1 = idx_b t2 → t1 = t2 := by
        intro t1 t2 h
        by_cases e1 : t1 = kLast <;> by_cases e2 : t2 = kLast
        · rw [e1, e2]
        · dsimp [idx_b] at h; rw [ite_true_rw e1, ite_false_rw e2] at h
          have h2lt : t2.val < p - 1 := by
            have := t2.isLt; have : t2.val ≠ p - 1 := fun heq => e2 (Fin.ext heq); omega
          dsimp [idx_r] at h; rw [dite_pos_rw h2lt] at h
          have hmemR : b ∈ R := h ▸ List.mem_of_mem_erase (hspec_in_R' _)
          exact absurd hmemR (hdisjR s b hb)
        · dsimp [idx_b] at h; rw [ite_false_rw e1, ite_true_rw e2] at h
          have h1lt : t1.val < p - 1 := by
            have := t1.isLt; have : t1.val ≠ p - 1 := fun heq => e1 (Fin.ext heq); omega
          dsimp [idx_r] at h; rw [dite_pos_rw h1lt] at h
          have hmemR : b ∈ R := h.symm ▸ List.mem_of_mem_erase (hspec_in_R' _)
          exact absurd hmemR (hdisjR s b hb)
        · dsimp [idx_b] at h; rw [ite_false_rw e1, ite_false_rw e2] at h
          exact hidx_r_inj t1 t2 h
      have hTb : T (fun t => if t = kLast then w b else w (idx_r t)) = CommRing.one := by
        have hfn : (fun t => if t = kLast then w b else w (idx_r t)) = (fun t => w (idx_b t)) := by
          funext t; dsimp [idx_b]; by_cases ht : t = kLast <;> simp [ht]
        rw [hfn]; exact hT_inj idx_b hidx_b_inj
      rw [hTb, CR.mul_one]
    rw [hterms] at h1
    exact h1
  -- Step 2: For every distinct r, u ∈ R, T(w_r, w_r, ..., w_r, w_u) = 1!
  -- Proved by induction on m ≤ p - 2: after replacing slots 1..m via B_0..B_{m-1}, T = 1.
  have hT_almost_diag : ∀ (r u : Fin a), r ∈ R → u ∈ R → r ≠ u →
      T (fun s => if s.val = p - 1 then w u else w r) = CommRing.one := by
    intro r u hrR huR hru
    -- Induct downwards on m = 0..p-2: replace slots 1..m by arbitrary elements b_t ∈ Bs t
    have step : ∀ (m : Nat) (hm : m ≤ p - 2) (picks : (t : Fin (p - 2)) → t.val < m → Fin a),
        (∀ (t : Fin (p - 2)) (ht : t.val < m), picks t ht ∈ Bs t) →
        T (fun s =>
          if h0 : s.val = 0 then w r
          else if hs : s.val < m + 1 then w (picks ⟨s.val - 1, by omega⟩ (by dsimp; omega))
          else if s.val = p - 1 then w u
          else w r) = CommRing.one := by
      intro m hm picks hpicks
      have rev : ∀ (fuel m : Nat) (hm : m ≤ p - 2), p - 2 - m = fuel →
          ∀ (picks : (t : Fin (p - 2)) → t.val < m → Fin a),
            (∀ (t : Fin (p - 2)) (ht : t.val < m), picks t ht ∈ Bs t) →
            T (fun s =>
              if h0 : s.val = 0 then w r
              else if hs : s.val < m + 1 then w (picks ⟨s.val - 1, by omega⟩ (by dsimp; omega))
              else if s.val = p - 1 then w u
              else w r) = CommRing.one := by
        intro fuel
        induction fuel with
        | zero =>
          intro m hm hfuel picks hpicks
          have hm_eq : m = p - 2 := by omega
          let idx_all : Fin p → Fin a := fun s =>
            if h0 : s.val = 0 then r
            else if hs : s.val < m + 1 then picks ⟨s.val - 1, by omega⟩ (by dsimp; omega)
            else u
          have hfn : (fun s : Fin p =>
              if h0 : s.val = 0 then w r
              else if hs : s.val < m + 1 then w (picks ⟨s.val - 1, by omega⟩ (by dsimp; omega))
              else if s.val = p - 1 then w u
              else w r) = fun s => w (idx_all s) := by
            funext s
            by_cases h0 : s.val = 0
            · dsimp [idx_all]; rw [dite_pos_rw h0, dite_pos_rw h0]
            · by_cases hlt : s.val < m + 1
              · dsimp [idx_all]; rw [dite_neg_rw h0, dite_neg_rw h0, dite_pos_rw hlt, dite_pos_rw hlt]
              · have hp1 : s.val = p - 1 := by have := s.isLt; omega
                dsimp [idx_all]; rw [dite_neg_rw h0, dite_neg_rw h0, dite_neg_rw hlt, dite_neg_rw hlt, ite_true_rw hp1]
          rw [hfn]
          apply hT_inj idx_all
          intro s1 s2 heq
          by_cases h10 : s1.val = 0 <;> by_cases h20 : s2.val = 0
          · exact Fin.ext (by omega)
          · dsimp [idx_all] at heq; rw [dite_pos_rw h10, dite_neg_rw h20] at heq
            by_cases h2m : s2.val < m + 1
            · rw [dite_pos_rw h2m] at heq
              exact absurd (by rw [← heq]; exact hrR) (hdisjR _ _ (hpicks _ _))
            · rw [dite_neg_rw h2m] at heq; exact absurd heq hru
          · dsimp [idx_all] at heq; rw [dite_neg_rw h10, dite_pos_rw h20] at heq
            by_cases h1m : s1.val < m + 1
            · rw [dite_pos_rw h1m] at heq
              exact absurd (by rw [heq]; exact hrR) (hdisjR _ _ (hpicks _ _))
            · rw [dite_neg_rw h1m] at heq; exact absurd heq.symm hru
          · dsimp [idx_all] at heq; rw [dite_neg_rw h10, dite_neg_rw h20] at heq
            by_cases h1m : s1.val < m + 1 <;> by_cases h2m : s2.val < m + 1
            · rw [dite_pos_rw h1m, dite_pos_rw h2m] at heq
              by_cases hsame : s1.val = s2.val
              · exact Fin.ext hsame
              · exfalso
                have hne_t : (⟨s1.val - 1, by omega⟩ : Fin (p - 2)) ≠ ⟨s2.val - 1, by omega⟩ :=
                  fun h => hsame (by have := congrArg (fun z : Fin (p - 2) => z.val) h; dsimp at this; omega)
                exact hdisjB _ _ hne_t _ (hpicks _ _) (by rw [heq]; exact hpicks _ _)
            · rw [dite_pos_rw h1m, dite_neg_rw h2m] at heq
              exact absurd (by rw [heq]; exact huR) (hdisjR _ _ (hpicks _ _))
            · rw [dite_neg_rw h1m, dite_pos_rw h2m] at heq
              exact absurd (by rw [← heq]; exact huR) (hdisjR _ _ (hpicks _ _))
            · exact Fin.ext (by have := s1.isLt; have := s2.isLt; omega)
        | succ f ihf =>
          intro m hm hfuel picks hpicks
          let tm : Fin (p - 2) := ⟨m, by omega⟩
          let kSlot : Fin p := ⟨m + 1, by omega⟩
          rcases (hBs tm).2.2.2.2 r hrR with ⟨coeff, hspan⟩
          have hsum1 := hcoeff_sum_one tm r coeff hrR hspan
          let Ubase : Fin p → Fin d → K := fun s =>
            if h0 : s.val = 0 then w r
            else if hs : s.val < m + 1 then w (picks ⟨s.val - 1, by omega⟩ (by dsimp; omega))
            else if s.val = p - 1 then w u
            else w r
          have hrepl : Ubase = fun s col =>
              if s = kSlot then CR.listSum (fun b => coeff b * w b col) (Bs tm) else Ubase s col := by
            funext s col
            by_cases hsk : s = kSlot
            · subst hsk; rw [ite_true_rw rfl]
              have hlt : ¬ (kSlot.val < m + 1) := by dsimp [kSlot]; omega
              have hp1 : kSlot.val ≠ p - 1 := by dsimp [kSlot]; omega
              dsimp [Ubase]; rw [dite_neg_rw hlt, ite_false_rw hp1]; exact (hspan col).symm
            · rw [ite_false_rw hsk]
          change T Ubase = CommRing.one
          rw [hrepl, hT_listSum_col kSlot Ubase coeff (Bs tm)]
          have hterms : CR.listSum (fun b => coeff b * T (fun s => if s = kSlot then w b else Ubase s)) (Bs tm) =
              CR.listSum coeff (Bs tm) := by
            apply CR.listSum_congr; intro b hb
            let picks' : (t : Fin (p - 2)) → t.val < m + 1 → Fin a := fun t ht =>
              if htm : t.val < m then picks t htm else b
            have hpicks' : ∀ (t : Fin (p - 2)) (ht : t.val < m + 1), picks' t ht ∈ Bs t := by
              intro t ht
              by_cases htm : t.val < m
              · dsimp [picks']; rw [dite_pos_rw htm]; exact hpicks t htm
              · dsimp [picks']; rw [dite_neg_rw htm]
                have hteq : t = tm := Fin.ext (by dsimp [tm]; omega)
                rw [hteq]; exact hb
            have hT1 := ihf (m + 1) (by omega) (by omega) picks' hpicks'
            have hmatch : (fun s => if s = kSlot then w b else Ubase s) =
                (fun s =>
                  if h0 : s.val = 0 then w r
                  else if hs : s.val < m + 1 + 1 then w (picks' ⟨s.val - 1, by omega⟩ (by dsimp; omega))
                  else if s.val = p - 1 then w u
                  else w r) := by
              funext s
              by_cases hsk : s = kSlot
              · subst hsk
                have h0 : kSlot.val ≠ 0 := by dsimp [kSlot]; omega
                have hlt : kSlot.val < m + 1 + 1 := by dsimp [kSlot]; omega
                have hnot : ¬ (kSlot.val - 1 < m) := by dsimp [kSlot]; omega
                rw [ite_true_rw rfl, dite_neg_rw h0, dite_pos_rw hlt]
                dsimp [picks']; rw [dite_neg_rw hnot]
              · rw [ite_false_rw hsk]
                by_cases h0 : s.val = 0
                · dsimp [Ubase]; rw [dite_pos_rw h0, dite_pos_rw h0]
                · by_cases hlt1 : s.val < m + 1
                  · have hlt2 : s.val < m + 1 + 1 := by omega
                    have htm : s.val - 1 < m := by omega
                    dsimp [Ubase]; rw [dite_neg_rw h0, dite_neg_rw h0, dite_pos_rw hlt1, dite_pos_rw hlt2]
                    dsimp [picks']; rw [dite_pos_rw htm]
                  · have hnot2 : ¬ (s.val < m + 1 + 1) := by
                      have : s.val ≠ m + 1 := fun h => hsk (Fin.ext h)
                      omega
                    dsimp [Ubase]; rw [dite_neg_rw h0, dite_neg_rw h0, dite_neg_rw hlt1, dite_neg_rw hnot2]
            rw [hmatch, hT1, CR.mul_one]
          rw [hterms, hsum1]
      exact rev (p - 2 - m) m hm rfl picks hpicks
    have h0 := step 0 (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ h => absurd h (Nat.not_lt_zero _))
    rw [← h0]
    congr 1; funext s
    by_cases hs0 : s.val = 0
    · have hne : s.val ≠ p - 1 := by omega
      rw [ite_false_rw hne, dite_pos_rw hs0]
    · have hnot : ¬ (s.val < 0 + 1) := by omega
      rw [dite_neg_rw hs0, dite_neg_rw hnot]
  -- Step 3: Prove LinIndep w R!
  have hR_li : LinIndep w R := by
    intro α hsum
    -- First show ∑_{r ∈ R} α r = 0 by expanding each w r in basis Bs 0!
    let t0 : Fin (p - 2) := ⟨0, by omega⟩
    let cOf : Fin a → Fin a → K := fun r =>
      if hr : r ∈ R then Classical.choose ((hBs t0).2.2.2.2 r hr) else fun _ => CommRing.zero
    have hcOf_span : ∀ r ∈ R, ∀ col, CR.listSum (fun b => cOf r b * w b col) (Bs t0) = w r col := by
      intro r hr col
      dsimp [cOf]; rw [dite_pos_rw hr]
      exact Classical.choose_spec ((hBs t0).2.2.2.2 r hr) col
    have hcOf_sum1 : ∀ r ∈ R, CR.listSum (cOf r) (Bs t0) = CommRing.one := fun r hr =>
      hcoeff_sum_one t0 r (cOf r) hr (hcOf_span r hr)
    have hB0_comb : ∀ col, CR.listSum (fun b => (CR.listSum (fun r => α r * cOf r b) R) * w b col) (Bs t0) = CommRing.zero := by
      intro col
      calc CR.listSum (fun b => (CR.listSum (fun r => α r * cOf r b) R) * w b col) (Bs t0)
          = CR.listSum (fun b => CR.listSum (fun r => (α r * cOf r b) * w b col) R) (Bs t0) := by
              apply CR.listSum_congr; intro b _; exact CR.listSum_mul_right _ _ _
        _ = CR.listSum (fun r => CR.listSum (fun b => (α r * cOf r b) * w b col) (Bs t0)) R :=
              CR.listSum_swap _ _ _
        _ = CR.listSum (fun r => α r * CR.listSum (fun b => cOf r b * w b col) (Bs t0)) R := by
              apply CR.listSum_congr; intro r _
              rw [CR.listSum_mul_left]
              apply CR.listSum_congr; intro b _; exact CommRing.mul_assoc _ _ _
        _ = CR.listSum (fun r => α r * w r col) R := by
              apply CR.listSum_congr; intro r hr; rw [hcOf_span r hr col]
        _ = CommRing.zero := hsum col
    have hα_sum0 : CR.listSum α R = CommRing.zero := by
      have h0 := (hBs t0).2.2.1 (fun b => CR.listSum (fun r => α r * cOf r b) R) hB0_comb
      calc CR.listSum α R
          = CR.listSum (fun r => α r * CR.listSum (cOf r) (Bs t0)) R := by
              apply CR.listSum_congr; intro r hr; rw [hcOf_sum1 r hr, CR.mul_one]
        _ = CR.listSum (fun r => CR.listSum (fun b => α r * cOf r b) (Bs t0)) R := by
              apply CR.listSum_congr; intro r _; exact CR.listSum_mul_left _ _ _
        _ = CR.listSum (fun b => CR.listSum (fun r => α r * cOf r b) R) (Bs t0) :=
              CR.listSum_swap _ _ _
        _ = CR.listSum (fun _ => CommRing.zero) (Bs t0) := CR.listSum_congr h0
        _ = CommRing.zero := CR.listSum_zero _
    -- Now for any j ∈ R, apply T(w_j, ..., w_j, -) to ∑_{r ∈ R} α_r w_r = 0!
    intro j hjR
    let kLast : Fin p := ⟨p - 1, by omega⟩
    have hzero_col : T (fun s col => if s = kLast then CR.listSum (fun r => α r * w r col) R else w j col) = CommRing.zero := by
      have h1 : (fun s col => if s = kLast then CR.listSum (fun r => α r * w r col) R else w j col) =
          (fun s col => if s = kLast then CommRing.zero else w j col) := by
        funext s col; by_cases hs : s = kLast <;> simp [hs, hsum col]
      rw [h1]
      dsimp [T]
      rw [CR.finSum_congr (g := fun _ => CommRing.zero)]
      · exact CR.finSum_zero M
      · intro m
        exact perm_col_zero kLast (fun r _ => w j ⟨m.val * p + r.val, by
          have hm := m.isLt; have hr := r.isLt
          have : (m.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p hm
          dsimp [d]; rw [Nat.mul_comm p M, Nat.succ_mul] at *; omega⟩)
    rw [hT_listSum_col kLast (fun _ => w j) α R] at hzero_col
    rw [← CR.listSum_erase_add (fun r => α r * T (fun s => if s = kLast then w r else w j)) hjR] at hzero_col
    -- At r = j: T(w_j, ..., w_j) = 0 (char p!); at r ≠ j in R: T(w_j, ..., w_j, w_r) = 1!
    have hj_term : T (fun s => if s = kLast then w j else w j) = CommRing.zero := by
      have : (fun s : Fin p => if s = kLast then w j else w j) = fun _ => w j := by
        funext s; simp
      rw [this]; exact hT_diag (w j)
    rw [hj_term, CR.mul_zero, CommRing.zero_add] at hzero_col
    have her_sum : CR.listSum (fun r => α r * T (fun s => if s = kLast then w r else w j)) (R.erase j) =
        CR.listSum α (R.erase j) := by
      apply CR.listSum_congr; intro r hr
      have hrR : r ∈ R := List.mem_of_mem_erase hr
      have hjr : j ≠ r := fun h => (List.Nodup.not_mem_erase hR_nd) (h ▸ hr)
      have hfn : (fun s : Fin p => if s = kLast then w r else w j) =
          (fun s : Fin p => if s.val = p - 1 then w r else w j) := by
        funext s
        by_cases hs : s = kLast
        · subst hs; simp [kLast]
        · have hne : s.val ≠ p - 1 := fun h => hs (Fin.ext h)
          simp [hs, hne]
      rw [hfn, hT_almost_diag j r hjR hrR hjr, CR.mul_one]
    rw [her_sum] at hzero_col
    have hsplit_α := CR.listSum_erase_add α hjR
    rw [hzero_col, CR.add_zero, hα_sum0] at hsplit_α
    exact hsplit_α
  -- Step 4: Steinitz dimension bound gives R.length ≤ d, contradicting d + 1 ≤ R.length!
  have hle := linIndep_length_le_dim w R hR_nd hR_li
  omega

/-- Ceiling form of the universal odd-char lower bound: `⌈a / (p*(p-1))⌉ ≤ M`. -/
theorem multilinear_lb_odd_char_ceil {K : Type} [Field K] {p a M : Nat} [CharP K p]
    (hp3 : 3 ≤ p) (hap : p ≤ a) (hrep : HasMultilinearRep K p a M) :
    (a + p * (p - 1) - 1) / (p * (p - 1)) ≤ M := by
  have hle := multilinear_lb_odd_char hp3 hap hrep
  have hpos : 0 < p * (p - 1) := by
    have h1 : 0 < p := by omega
    have h2 : 0 < p - 1 := by omega
    exact Nat.mul_pos h1 h2
  exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by omega)

/-- **Exact Sharpness at `p = 3, a = 6`:** `M_K(3, 6) = 1` over EVERY char-3 field `K`. -/
theorem exact_multilinear_rank_char3_a6 {K : Type} [Field K] [CharP K 3] :
    HasMultilinearRep K 3 6 1 ∧ ∀ M < 1, ¬ HasMultilinearRep K 3 6 M :=
  ⟨hasMultilinearRep_char3_a6, fun M hlt hrep => by
    have := multilinear_lb_odd_char (p := 3) (by omega) (by omega) hrep; omega⟩

/-- **Exact Sharpness at `p = 3, a = 7`:** `M_K(3, 7) = 2` over EVERY char-3 field `K`. -/
theorem exact_multilinear_rank_char3_a7 {K : Type} [Field K] [CharP K 3] :
    HasMultilinearRep K 3 7 2 ∧ ∀ M < 2, ¬ HasMultilinearRep K 3 7 M :=
  ⟨hasMultilinearRep_char3_a7, fun M hlt hrep => by
    have := multilinear_lb_odd_char (p := 3) (by omega) (by omega) hrep; omega⟩

/-- **Exact Linear Scaling `Θ(a)` in Char 3:** for all `m ≥ 1`, `m ≤ M_K(3, 6m) ≤ 2m - 1`. -/
theorem multilinear_rank_theta_char3 {K : Type} [Field K] [CharP K 3] {m : Nat} (hm : 1 ≤ m) :
    HasMultilinearRep K 3 (6 * m) (2 * m - 1) ∧ ∀ M < m, ¬ HasMultilinearRep K 3 (6 * m) M :=
  ⟨hasMultilinearRep_char3_block6_ub m hm, fun M hlt hrep => by
    have := multilinear_lb_odd_char (p := 3) (by omega) (by omega) hrep; omega⟩

/-! ## Section 5: Pillar (c) — Jordan-Splitting Centralizer Non-Recoverability (`p = 2` and `p = 3`) -/

/-- Matrix over `Z / p Z` represented as `Fin n → Fin n → Nat` (normalized mod `p`). -/
abbrev Mat (n : Nat) := Fin n → Fin n → Nat

def matZero (n : Nat) : Mat n := fun _ _ => 0
def matId (n : Nat) : Mat n := fun r c => if r = c then 1 else 0

def matAddMod {n : Nat} (p : Nat) (A B : Mat n) : Mat n :=
  fun r c => (A r c + B r c) % p

private def natFinSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + natFinSum n (fun i => f i.succ)

def matMulMod {n : Nat} (p : Nat) (A B : Mat n) : Mat n :=
  fun r c => natFinSum n (fun k => A r k * B k c) % p

/-- Downward Boolean-cube deletion generator `B_i` on `2^a` states (clears bit `i`: `1 → 0`). -/
def delMat (a : Nat) (i : Fin a) : Mat (2 ^ a) :=
  fun r c => if ((c.val >>> i.val) &&& 1) = 1 && r.val = (c.val ^^^ (1 <<< i.val)) then 1 else 0

def matEq {n : Nat} (A B : Mat n) : Prop := ∀ r c : Fin n, A r c = B r c

instance {n : Nat} (A B : Mat n) : Decidable (matEq A B) :=
  inferInstanceAs (Decidable (∀ r c : Fin n, A r c = B r c))

/-! ### Explicit `p = 2, a = 2` (`4 × 4` over `F_2`) Involution Centralizer Witness -/

def B2_0 : Mat 4 := delMat 2 ⟨0, by omega⟩
def B2_1 : Mat 4 := delMat 2 ⟨1, by omega⟩
def D2_sum : Mat 4 := matAddMod 2 B2_0 B2_1
def D2_div2 : Mat 4 := matMulMod 2 B2_0 B2_1

def G2 : Mat 4 := fun r c =>
  match r.val, c.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | 2, 0 => 1 | 2, 3 => 1
  | 3, 1 => 1 | 3, 2 => 1
  | _, _ => 0

def B2'_0 : Mat 4 := matMulMod 2 (matMulMod 2 G2 B2_0) G2
def B2'_1 : Mat 4 := matMulMod 2 (matMulMod 2 G2 B2_1) G2
def D2'_sum : Mat 4 := matAddMod 2 B2'_0 B2'_1
def D2'_div2 : Mat 4 := matMulMod 2 B2'_0 B2'_1

/-- **Pillar (c) `p = 2` Centralizer Witness:**
`G_2 ∈ Z_{GL_4(F_2)}(D_-)` is an involution whose conjugated square-zero commuting generators
`B_0', B_1'` preserve `D_-' = D_-` identically while changing `(D_-')^{[2]} ≠ D_-^{[2]}` at `(0, 3)`. -/
theorem jordan_centralizer_witness_p2 :
    matEq (matMulMod 2 G2 G2) (matId 4) ∧
    matEq (matMulMod 2 G2 D2_sum) (matMulMod 2 D2_sum G2) ∧
    matEq (matMulMod 2 D2_sum D2_sum) (matZero 4) ∧
    matEq (matMulMod 2 B2'_0 B2'_0) (matZero 4) ∧
    matEq (matMulMod 2 B2'_1 B2'_1) (matZero 4) ∧
    matEq (matMulMod 2 B2'_0 B2'_1) (matMulMod 2 B2'_1 B2'_0) ∧
    matEq D2'_sum D2_sum ∧
    D2_div2 ⟨0, by omega⟩ ⟨3, by omega⟩ = 1 ∧
    D2'_div2 ⟨0, by omega⟩ ⟨3, by omega⟩ = 0 := by
  decide

/-- **No Set-Theoretic Function Recovers `D_-^{[2]}` from `D_-` over `F_2`:** -/
theorem no_function_recovers_divpow_p2 :
    ∀ f : Mat 4 → Mat 4, ¬ (f D2_sum = D2_div2 ∧ f D2'_sum = D2'_div2) := by
  intro f ⟨h1, h2⟩
  have hw := jordan_centralizer_witness_p2
  have heq_D : D2'_sum = D2_sum := funext fun r => funext fun c => hw.2.2.2.2.2.2.1 r c
  rw [heq_D, h1] at h2
  have h03 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨3, by omega⟩
  rw [hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2] at h03
  exact Nat.one_ne_zero h03

/-! ### Explicit `p = 3, a = 3` (`8 × 8` over `F_3`) Involution Centralizer Witness -/

def B3_0 : Mat 8 := delMat 3 ⟨0, by omega⟩
def B3_1 : Mat 8 := delMat 3 ⟨1, by omega⟩
def B3_2 : Mat 8 := delMat 3 ⟨2, by omega⟩
def D3_sum : Mat 8 := matAddMod 3 (matAddMod 3 B3_0 B3_1) B3_2
def D3_div2 : Mat 8 :=
  matAddMod 3 (matAddMod 3 (matMulMod 3 B3_0 B3_1) (matMulMod 3 B3_0 B3_2)) (matMulMod 3 B3_1 B3_2)
def D3_div3 : Mat 8 := matMulMod 3 (matMulMod 3 B3_0 B3_1) B3_2

def G3 : Mat 8 := fun r c =>
  match r.val, c.val with
  | 0, 1 => 1
  | 1, 0 => 1
  | 2, 0 => 1 | 2, 2 => 2 | 2, 3 => 2 | 2, 4 => 1 | 2, 5 => 2
  | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 2 | 3, 4 => 2 | 3, 5 => 1
  | 4, 0 => 1 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 2 | 4, 5 => 2
  | 5, 1 => 2 | 5, 2 => 2 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 2
  | 6, 1 => 2 | 6, 2 => 2 | 6, 4 => 2 | 6, 7 => 1
  | 7, 3 => 1 | 7, 5 => 1 | 7, 6 => 1
  | _, _ => 0

def B3'_0 : Mat 8 := matMulMod 3 (matMulMod 3 G3 B3_0) G3
def B3'_1 : Mat 8 := matMulMod 3 (matMulMod 3 G3 B3_1) G3
def B3'_2 : Mat 8 := matMulMod 3 (matMulMod 3 G3 B3_2) G3
def D3'_sum : Mat 8 := matAddMod 3 (matAddMod 3 B3'_0 B3'_1) B3'_2
def D3'_div2 : Mat 8 :=
  matAddMod 3 (matAddMod 3 (matMulMod 3 B3'_0 B3'_1) (matMulMod 3 B3'_0 B3'_2)) (matMulMod 3 B3'_1 B3'_2)
def D3'_div3 : Mat 8 := matMulMod 3 (matMulMod 3 B3'_0 B3'_1) B3'_2

theorem jordan_centralizer_p3_involution :
    matEq (matMulMod 3 G3 G3) (matId 8) ∧
    matEq (matMulMod 3 G3 D3_sum) (matMulMod 3 D3_sum G3) ∧
    matEq (matMulMod 3 (matMulMod 3 D3_sum D3_sum) D3_sum) (matZero 8) := by
  decide

theorem jordan_centralizer_p3_sqzero_comm :
    matEq (matMulMod 3 B3'_0 B3'_0) (matZero 8) ∧
    matEq (matMulMod 3 B3'_1 B3'_1) (matZero 8) ∧
    matEq (matMulMod 3 B3'_2 B3'_2) (matZero 8) ∧
    matEq (matMulMod 3 B3'_0 B3'_1) (matMulMod 3 B3'_1 B3'_0) ∧
    matEq (matMulMod 3 B3'_0 B3'_2) (matMulMod 3 B3'_2 B3'_0) ∧
    matEq (matMulMod 3 B3'_1 B3'_2) (matMulMod 3 B3'_2 B3'_1) := by
  decide

/-- **Pillar (c) `p = 3` Centralizer Witness:**
`G_3 ∈ Z_{GL_8(F_3)}(D_-)` preserves BOTH `D_-' = D_-` AND `(D_-')^{[2]} = D_-^{[2]}` identically,
while changing `(D_-')^{[3]} ≠ D_-^{[3]}` (`1` vs `0` at `(0, 7)`). -/
theorem jordan_centralizer_witness_p3 :
    matEq D3'_sum D3_sum ∧
    matEq D3'_div2 D3_div2 ∧
    D3_div3 ⟨0, by omega⟩ ⟨7, by omega⟩ = 1 ∧
    D3'_div3 ⟨0, by omega⟩ ⟨7, by omega⟩ = 0 := by
  decide

/-- **No Set-Theoretic Function Recovers `D_-^{[3]}` from `(D_-, D_-^{[2]})` over `F_3`:** -/
theorem no_function_recovers_divpow_p3 :
    ∀ f : Mat 8 → Mat 8 → Mat 8,
      ¬ (f D3_sum D3_div2 = D3_div3 ∧ f D3'_sum D3'_div2 = D3'_div3) := by
  intro f ⟨h1, h2⟩
  have hw := jordan_centralizer_witness_p3
  have heq1 : D3'_sum = D3_sum := funext fun r => funext fun c => hw.1 r c
  have heq2 : D3'_div2 = D3_div2 := funext fun r => funext fun c => hw.2.1 r c
  rw [heq1, heq2, h1] at h2
  have h07 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨7, by omega⟩
  rw [hw.2.2.1, hw.2.2.2] at h07
  exact Nat.one_ne_zero h07

/-! ## Section 6: Conditional factorial precision and length inequalities -/

/-- Exact Legendre `p`-adic valuation `v_p(s!) = ∑_{h≥1} ⌊s / p^h⌋` for `p ≥ 2`. -/
def vpFact (p : Nat) : Nat → Nat
  | s =>
    if h : 2 ≤ p ∧ p ≤ s then
      let _ := h
      s / p + vpFact p (s / p)
    else 0
termination_by s => s
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt h.1) h.2) h.1

/-- Exact base-`p` digit sum `s_p(s)` for `p ≥ 2`. -/
def digitSum (p : Nat) : Nat → Nat
  | s =>
    if h : 2 ≤ p ∧ 0 < s then
      let _ := h
      s % p + digitSum p (s / p)
    else 0
termination_by s => s
decreasing_by
  exact Nat.div_lt_self h.2 h.1

/-- **Legendre's Exact Identity:** `(p - 1) * v_p(s!) + s_p(s) = s` for every `p ≥ 2` and `s : Nat`. -/
theorem legendre_exact_identity {p : Nat} (hp : 2 ≤ p) :
    ∀ s : Nat, (p - 1) * vpFact p s + digitSum p s = s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      have h1 : vpFact p 0 = 0 := by unfold vpFact; rw [dite_neg_rw (by omega)]
      have h2 : digitSum p 0 = 0 := by unfold digitSum; rw [dite_neg_rw (by omega)]
      rw [h1, h2, Nat.mul_zero]
    · by_cases hps : p ≤ s
      · have hlt : s / p < s := Nat.div_lt_self (by omega) (by omega)
        have hih := ih (s / p) hlt
        have hv : vpFact p s = s / p + vpFact p (s / p) := by
          conv => lhs; unfold vpFact
          rw [dite_pos_rw ⟨hp, hps⟩]
        have hd : digitSum p s = s % p + digitSum p (s / p) := by
          conv => lhs; unfold digitSum
          rw [dite_pos_rw ⟨hp, by omega⟩]
        rw [hv, hd]
        have hdiv := Nat.div_add_mod s p
        have hmul : (p - 1) * (s / p) + s / p = p * (s / p) := by
          calc (p - 1) * (s / p) + s / p
              = (p - 1) * (s / p) + 1 * (s / p) := by rw [Nat.one_mul]
            _ = ((p - 1) + 1) * (s / p) := (Nat.add_mul _ _ _).symm
            _ = p * (s / p) := by congr 1; omega
        rw [Nat.mul_add]
        omega
      · have hv : vpFact p s = 0 := by
          conv => lhs; unfold vpFact
          rw [dite_neg_rw (fun h => hps h.2)]
        have hd : digitSum p s = s % p + digitSum p (s / p) := by
          conv => lhs; unfold digitSum
          rw [dite_pos_rw ⟨hp, by omega⟩]
        have hdiv0 : s / p = 0 := Nat.div_eq_of_lt (by omega)
        have hmod : s % p = s := Nat.mod_eq_of_lt (by omega)
        have hd0 : digitSum p 0 = 0 := by unfold digitSum; rw [dite_neg_rw (by omega)]
        rw [hv, hd, hdiv0, hmod, hd0]; omega

/-- Simple lower bound `s / p ≤ v_p(s!)` for all `p ≥ 2` and `s : Nat`. -/
theorem vpFact_ge_div_p {p : Nat} (hp : 2 ≤ p) (s : Nat) : s / p ≤ vpFact p s := by
  by_cases hps : p ≤ s
  · unfold vpFact; simp [hp, hps]
  · have h0 : s / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]; exact Nat.zero_le _

/-- Exact `p`-adic valuation of `n > 0` (`p^{v_p(n)} ∣ n ∧ ¬ p^{v_p(n)+1} ∣ n`). -/
private def vpNat (p : Nat) : Nat → Nat
  | n =>
    if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then
      1 + vpNat p (n / p)
    else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

private theorem vpNat_spec {p : Nat} (hp : IsPrime p) :
    ∀ n : Nat, 0 < n → p ^ vpNat p n ∣ n ∧ ¬ p ^ (vpNat p n + 1) ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hp2 : 2 ≤ p := hp.1
    by_cases hd : p ∣ n
    · have hlt : n / p < n := Nat.div_lt_self hn hp2
      have hpos : 0 < n / p := by
        rcases hd with ⟨q, hq⟩
        have hqpos : 0 < q := by cases q with | zero => simp at hq; omega | succ _ => exact Nat.succ_pos _
        rw [hq, Nat.mul_div_cancel_left q (by omega)]
        exact hqpos
      have hih := ih (n / p) hlt hpos
      have hstep : vpNat p n = 1 + vpNat p (n / p) := by
        conv => lhs; unfold vpNat
        rw [dite_pos_rw ⟨hp2, hn, hd⟩]
      rw [hstep]
      have hne : p * (n / p) = n := Nat.mul_div_cancel' hd
      let v := vpNat p (n / p)
      change p ^ (1 + v) ∣ n ∧ ¬ p ^ (1 + v + 1) ∣ n
      have hih1 : p ^ v ∣ n / p := hih.1
      have hih2 : ¬ p ^ (v + 1) ∣ n / p := hih.2
      constructor
      · rcases hih1 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        calc n = p * (n / p) := hne.symm
          _ = p * (p ^ v * q) := by rw [hq]
          _ = p ^ (1 + v) * q := by
              rw [Nat.add_comm 1 v, Nat.pow_succ, Nat.mul_comm (p ^ v) p, Nat.mul_assoc]
      · intro hbad
        apply hih2
        rcases hbad with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hpow : p ^ (1 + v + 1) = p * p ^ (v + 1) := by
          rw [Nat.add_comm 1 v, Nat.pow_succ p (v + 1), Nat.mul_comm _ p]
        have hq' : p * (n / p) = p * (p ^ (v + 1) * q) := by
          calc p * (n / p) = n := hne
            _ = p ^ (1 + v + 1) * q := hq
            _ = (p * p ^ (v + 1)) * q := by rw [hpow]
            _ = p * (p ^ (v + 1) * q) := Nat.mul_assoc _ _ _
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hq'
    · have h0 : vpNat p n = 0 := by unfold vpNat; simp [hp2, hn, hd]
      rw [h0, Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      exact ⟨Nat.one_dvd n, hd⟩

private theorem vpNat_mul {p : Nat} (hp : IsPrime p) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    vpNat p (a * b) = vpNat p a + vpNat p b := by
  let va := vpNat p a
  let vb := vpNat p b
  have hsa : p ^ va ∣ a ∧ ¬ p ^ (va + 1) ∣ a := vpNat_spec hp a ha
  have hsb : p ^ vb ∣ b ∧ ¬ p ^ (vb + 1) ∣ b := vpNat_spec hp b hb
  have hsab := vpNat_spec hp (a * b) (Nat.mul_pos ha hb)
  rcases hsa.1 with ⟨qa, hqa⟩
  rcases hsb.1 with ⟨qb, hqb⟩
  have hnot_qa : ¬ p ∣ qa := by
    intro h; rcases h with ⟨r, rfl⟩
    apply hsa.2; refine ⟨r, ?_⟩
    calc a = p ^ va * (p * r) := hqa
      _ = p ^ (va + 1) * r := by rw [Nat.pow_succ, Nat.mul_assoc]
  have hnot_qb : ¬ p ∣ qb := by
    intro h; rcases h with ⟨r, rfl⟩
    apply hsb.2; refine ⟨r, ?_⟩
    calc b = p ^ vb * (p * r) := hqb
      _ = p ^ (vb + 1) * r := by rw [Nat.pow_succ, Nat.mul_assoc]
  have hprod : a * b = p ^ (va + vb) * (qa * qb) := by
    calc a * b = (p ^ va * qa) * (p ^ vb * qb) := by rw [← hqa, ← hqb]
      _ = (p ^ va * p ^ vb) * (qa * qb) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm qa, ← Nat.mul_assoc]
      _ = p ^ (va + vb) * (qa * qb) := by rw [Nat.pow_add]
  have hdvd : p ^ (va + vb) ∣ a * b := ⟨qa * qb, hprod⟩
  have hnot : ¬ p ^ (va + vb + 1) ∣ a * b := by
    intro h
    rcases h with ⟨r, hr⟩
    have hr' : p ^ (va + vb) * (qa * qb) = p ^ (va + vb) * (p * r) := by
      calc p ^ (va + vb) * (qa * qb) = a * b := hprod.symm
        _ = p ^ (va + vb + 1) * r := hr
        _ = (p ^ (va + vb) * p) * r := by rw [Nat.pow_succ]
        _ = p ^ (va + vb) * (p * r) := Nat.mul_assoc _ _ _
    have hppos : 0 < p ^ (va + vb) := Nat.pow_pos (prime_pos hp)
    have hqeq : qa * qb = p * r := Nat.eq_of_mul_eq_mul_left hppos hr'
    rcases euclid_lemma hp ⟨r, hqeq⟩ with h1 | h2
    · exact hnot_qa h1
    · exact hnot_qb h2
  -- Now compare vpNat p (a * b) with vpNat p a + vpNat p b by trichotomy!
  have hpow_le : ∀ {x y : Nat}, x < y → p ^ y ∣ a * b → p ^ (x + 1) ∣ a * b := by
    intro x y hxy hy
    have hsub : y = (x + 1) + (y - (x + 1)) := by omega
    rw [hsub, Nat.pow_add] at hy
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hy
  apply Classical.byContradiction; intro hne
  rcases (by omega : vpNat p (a * b) < vpNat p a + vpNat p b ∨ vpNat p a + vpNat p b < vpNat p (a * b)) with hlt | hgt
  · exact hsab.2 (hpow_le hlt hdvd)
  · exact hnot (hpow_le hgt hsab.1)

private theorem vpFact_succ_eq {p : Nat} (hp : IsPrime p) (s : Nat) :
    vpFact p (s + 1) = vpFact p s + vpNat p (s + 1) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have hp2 : 2 ≤ p := hp.1
    by_cases hd : p ∣ s + 1
    · -- s + 1 = p * q with q ≥ 1; (s+1)/p = q, s/p = q - 1!
      rcases hd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by cases q with | zero => simp at hq | succ _ => omega
      have hps : p ≤ s + 1 := by
        have : p * 1 ≤ p * q := Nat.mul_le_mul_left p hq1
        omega
      have hdiv1 : (s + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      have hdiv0 : s / p = q - 1 := by
        have h1 : s = p * (q - 1) + (p - 1) := by
          cases q with
          | zero => omega
          | succ k => rw [Nat.mul_succ] at hq; simp only [Nat.add_sub_cancel]; omega
        rw [h1, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : p - 1 < p), Nat.add_zero]
      have hd_s1 : p ∣ s + 1 := ⟨q, hq⟩
      have hvp_s1 : vpNat p (s + 1) = 1 + vpNat p q := by
        conv => lhs; unfold vpNat
        rw [dite_pos_rw ⟨hp2, Nat.succ_pos s, hd_s1⟩, hdiv1]
      have hvpF_s1 : vpFact p (s + 1) = q + vpFact p q := by
        conv => lhs; unfold vpFact
        simp [hp2, hps, hdiv1]
      rw [hvpF_s1, hvp_s1]
      by_cases hqeq1 : q = 1
      · subst hqeq1
        have hs_lt : s < p := by omega
        have hvpF_s : vpFact p s = 0 := by unfold vpFact; simp [hp2, show ¬ (p ≤ s) by omega]
        have hvpF_1 : vpFact p 1 = 0 := by unfold vpFact; simp [hp2, show ¬ (p ≤ 1) by omega]
        have hvpN_1 : vpNat p 1 = 0 := by
          unfold vpNat; simp [hp2, show ¬ (p ∣ 1) by intro h; have := Nat.le_of_dvd (by omega) h; omega]
        rw [hvpF_s, hvpF_1, hvpN_1]
      · have hq2 : 2 ≤ q := by omega
        have hps0 : p ≤ s := by
          have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
          omega
        have hvpF_s : vpFact p s = (q - 1) + vpFact p (q - 1) := by
          conv => lhs; unfold vpFact
          simp [hp2, hps0, hdiv0]
        have hqlt : q - 1 < s := by
          have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
          omega
        have hih := ih (q - 1) hqlt
        have hqsub : (q - 1) + 1 = q := by omega
        rw [hqsub] at hih
        rw [hvpF_s, hih]
        omega
    · -- p ∤ s + 1: (s+1)/p = s/p and vpNat p (s+1) = 0!
      have hvp0 : vpNat p (s + 1) = 0 := by unfold vpNat; simp [hp2, hd]
      rw [hvp0, Nat.add_zero]
      have hdiv_eq : (s + 1) / p = s / p := by
        have hmod : s % p < p - 1 := by
          have hm := Nat.mod_lt s (by omega : 0 < p)
          apply Classical.byContradiction; intro hge
          have hmeq : s % p = p - 1 := by omega
          apply hd
          refine ⟨s / p + 1, ?_⟩
          have hd0 := Nat.div_add_mod s p
          rw [Nat.mul_succ]; omega
        have h1 : s + 1 = p * (s / p) + (s % p + 1) := by
          have := Nat.div_add_mod s p; omega
        rw [h1, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : s % p + 1 < p), Nat.add_zero]
      by_cases hps : p ≤ s
      · have hps1 : p ≤ s + 1 := by omega
        conv => lhs; unfold vpFact
        conv => rhs; unfold vpFact
        simp [hp2, hps, hps1, hdiv_eq]
      · have hps1 : ¬ (p ≤ s + 1) := by
          intro hle
          have heq : s + 1 = p := by omega
          exact hd ⟨1, by omega⟩
        conv => lhs; unfold vpFact
        conv => rhs; unfold vpFact
        simp [hp2, hps, hps1]

private theorem vpNat_fact_eq_vpFact {p : Nat} (hp : IsPrime p) :
    ∀ s : Nat, vpNat p (fact s) = vpFact p s := by
  intro s
  induction s with
  | zero =>
    have hp2 : 2 ≤ p := hp.1
    have hnd : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have h1 : vpNat p 1 = 0 := by unfold vpNat; rw [dite_neg_rw (fun h => hnd h.2.2)]
    have h2 : vpFact p 0 = 0 := by unfold vpFact; rw [dite_neg_rw (by omega)]
    dsimp [fact]; rw [h1, h2]
  | succ s ih =>
    have hpos_f : 0 < fact s := fact_pos s
    dsimp [fact]
    rw [vpNat_mul hp (Nat.succ_pos s) hpos_f, ih, vpFact_succ_eq hp s, Nat.add_comm]

/-- **Exact `p`-Adic Valuation of `s!`:** for every prime `p` and `s : Nat`,
`p^{v_p(s!)} ∣ s!` and `¬ p^{v_p(s!) + 1} ∣ s!`. -/
theorem vpFact_exact_valuation {p : Nat} (hp : IsPrime p) (s : Nat) :
    p ^ vpFact p s ∣ fact s ∧ ¬ p ^ (vpFact p s + 1) ∣ fact s := by
  rw [← vpNat_fact_eq_vpFact hp s]
  exact vpNat_spec hp (fact s) (fact_pos s)

/-- **Witt-Lift Precision Floor:** Any `W_e(F_p) ≅ Z / p^e Z` lift where `s! ≢ 0 (mod p^e)`
(an explicit hypothesis, not established for arbitrary algorithms) must satisfy `1 + v_p(s!) ≤ e`. -/
theorem witt_lift_precision_lb {p s e : Nat} (hp : IsPrime p) (hsurv : ¬ p ^ e ∣ fact s) :
    1 + vpFact p s ≤ e := by
  apply Classical.byContradiction; intro hlt
  have hle : e ≤ vpFact p s := by omega
  apply hsurv
  have hdvd := (vpFact_exact_valuation hp s).1
  have hsub : vpFact p s = e + (vpFact p s - e) := by omega
  rw [hsub, Nat.pow_add] at hdvd
  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hdvd

/-- **Conditional factorial length inequality (Legendre form):**
For every prime `p`, step count `s`, and Witt length `e` surviving degree `s` (`¬ p^e ∣ s!`):
`(p - 1) * s * e + s * s_p(s) ≥ s^2 + s * (p - 1)`. -/
theorem witt_length_conservation_exact {p s e : Nat} (hp : IsPrime p)
    (hsurv : ¬ p ^ e ∣ fact s) :
    s * s + s * (p - 1) ≤ (p - 1) * (s * e) + s * digitSum p s := by
  have hp2 : 2 ≤ p := hp.1
  have he : 1 + vpFact p s ≤ e := witt_lift_precision_lb hp hsurv
  have hleg := legendre_exact_identity hp2 s
  have h1 : (p - 1) * (1 + vpFact p s) + digitSum p s = s + (p - 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : (p - 1) * (1 + vpFact p s) ≤ (p - 1) * e := Nat.mul_le_mul_left (p - 1) he
  have h3 : s + (p - 1) ≤ (p - 1) * e + digitSum p s := by omega
  have h4 := Nat.mul_le_mul_left s h3
  rw [Nat.mul_add, Nat.mul_add] at h4
  have hrw : s * ((p - 1) * e) = (p - 1) * (s * e) := by
    rw [← Nat.mul_assoc, Nat.mul_comm s (p - 1), Nat.mul_assoc]
  rw [hrw] at h4
  exact h4

/-- **Conditional Chebyshev-window factorial length inequalities:**
At Chebyshev window `s = ⌊√a⌋ + 1` (so `s^2 > a`), ANY Witt length `e` surviving `s!` forces
both the arithmetic lower bound `a < p * (s * e)` and the Legendre bound
`a + s * (p - 1) < (p - 1) * (s * e) + s * s_p(s)`.
No circuit cost is modeled or proved. -/
theorem witt_length_conservation_chebyshev {p a e : Nat} (hp : IsPrime p)
    (hsurv : ¬ p ^ e ∣ fact (Nat.sqrt a + 1)) :
    a < p * ((Nat.sqrt a + 1) * e) ∧
    a + (Nat.sqrt a + 1) * (p - 1) <
      (p - 1) * ((Nat.sqrt a + 1) * e) + (Nat.sqrt a + 1) * digitSum p (Nat.sqrt a + 1) := by
  let s := Nat.sqrt a + 1
  have hp2 : 2 ≤ p := hp.1
  have hsq : a < s * s := Nat.lt_succ_sqrt a
  have he : 1 + vpFact p s ≤ e := witt_lift_precision_lb hp hsurv
  have hdiv : s / p ≤ vpFact p s := vpFact_ge_div_p hp2 s
  have hpe : s < p * e := by
    have h1 : p * (1 + s / p) ≤ p * e := Nat.mul_le_mul_left p (by omega)
    have h2 : p * (1 + s / p) = p + p * (s / p) := by rw [Nat.mul_add, Nat.mul_one]
    have hdm := Nat.div_add_mod s p
    have hml := Nat.mod_lt s (by omega : 0 < p)
    omega
  have hsharp := witt_length_conservation_exact hp hsurv
  constructor
  · have hmul : s * s < s * (p * e) := Nat.mul_lt_mul_of_pos_left hpe (Nat.succ_pos _)
    have hrw : s * (p * e) = p * (s * e) := by rw [← Nat.mul_assoc, Nat.mul_comm s p, Nat.mul_assoc]
    rw [hrw] at hmul
    exact Nat.lt_trans hsq hmul
  · dsimp [s] at hsq; omega

/-- Alman's exact band cutoff `uBand a = min a ((a + ⌊√(4a)⌋) / 2)` (matching `math0#667`). -/
def uBand (a : Nat) : Nat :=
  min a ((a + Nat.sqrt (4 * a)) / 2)

/-- **Conditional full-band factorial length inequality:**
At Alman's full band `u = uBand a`, `2 * u ≥ a` for all `a`, so any Witt length `e` surviving `u!`
forces `a^2 + 4 u (p - 1) ≤ 4 (p - 1) (u * e) + 4 u s_p(u)`. -/
theorem witt_length_conservation_full_band {p a e : Nat} (hp : IsPrime p)
    (hsurv : ¬ p ^ e ∣ fact (uBand a)) :
    a * a + 4 * uBand a * (p - 1) ≤
      4 * (p - 1) * (uBand a * e) + 4 * uBand a * digitSum p (uBand a) := by
  have h2u : a ≤ 2 * uBand a := by
    dsimp [uBand]
    by_cases h0 : a = 0
    · subst h0; simp
    · have hsq : 1 ≤ Nat.sqrt (4 * a) := by
        apply Classical.byContradiction; intro h0
        have hz : Nat.sqrt (4 * a) = 0 := by omega
        have hlt := Nat.lt_succ_sqrt (4 * a)
        rw [hz] at hlt; omega
      have hge : a ≤ 2 * ((a + Nat.sqrt (4 * a)) / 2) := by omega
      have hge2 : a ≤ 2 * a := by omega
      by_cases hmin : a ≤ (a + Nat.sqrt (4 * a)) / 2
      · rw [Nat.min_eq_left hmin]; exact hge2
      · rw [Nat.min_eq_right (by omega)]; exact hge
  have ha2 : a * a ≤ 4 * (uBand a * uBand a) := by
    have h1 : a * a ≤ (2 * uBand a) * (2 * uBand a) := Nat.mul_le_mul h2u h2u
    have h2 : (2 * uBand a) * (2 * uBand a) = 4 * (uBand a * uBand a) := by
      calc (2 * uBand a) * (2 * uBand a)
          = 2 * (uBand a * (2 * uBand a)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (uBand a * uBand a)) := by rw [Nat.mul_left_comm (uBand a) 2]
        _ = (2 * 2) * (uBand a * uBand a) := (Nat.mul_assoc 2 2 _).symm
        _ = 4 * (uBand a * uBand a) := rfl
    omega
  have hbase := witt_length_conservation_exact hp hsurv
  have h4 := Nat.mul_le_mul_left 4 hbase
  rw [Nat.mul_add, Nat.mul_add] at h4
  have r1 : 4 * (uBand a * (p - 1)) = 4 * uBand a * (p - 1) := (Nat.mul_assoc _ _ _).symm
  have r2 : 4 * ((p - 1) * (uBand a * e)) = 4 * (p - 1) * (uBand a * e) := (Nat.mul_assoc _ _ _).symm
  have r3 : 4 * (uBand a * digitSum p (uBand a)) = 4 * uBand a * digitSum p (uBand a) := (Nat.mul_assoc _ _ _).symm
  rw [r1, r2, r3] at h4
  omega

end WittCarryPolarization
