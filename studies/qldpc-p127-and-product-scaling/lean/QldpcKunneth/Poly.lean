import QldpcKunneth.Algebra

/-!
# Polynomials over the field with two elements

A nonzero polynomial has leading coefficient one, so it is a binary numeral read from the constant
term upwards. This gives every polynomial exactly one representation, and arithmetic evaluates in
the kernel.
-/

namespace QldpcKunneth

/-- A nonzero polynomial: `one` is `1`, `b0 p` is `t p` and `b1 p` is `1 + t p`. -/
inductive Pos : Type
  | one : Pos
  | b0 : Pos → Pos
  | b1 : Pos → Pos
  deriving DecidableEq

/-- A polynomial in `t` with coefficients in the field with two elements. -/
inductive Poly : Type
  | zero : Poly
  | pos : Pos → Poly
  deriving DecidableEq

namespace Poly

instance : Zero Poly := ⟨zero⟩
instance : One Poly := ⟨pos Pos.one⟩

/-- `cons b p` is `b + t p`. -/
def cons : Bool → Poly → Poly
  | false, zero => zero
  | true, zero => pos Pos.one
  | false, pos p => pos (Pos.b0 p)
  | true, pos p => pos (Pos.b1 p)

/-- The number of coefficients up to the leading one. It is zero for the zero polynomial. -/
def size : Poly → Nat
  | zero => 0
  | pos p => go p
where
  /-- The size of a nonzero polynomial. -/
  go : Pos → Nat
  | Pos.one => 1
  | Pos.b0 p => go p + 1
  | Pos.b1 p => go p + 1

/-- The degree. The zero polynomial is given degree zero. -/
def deg (p : Poly) : Nat := p.size - 1

/-- The coefficient of `t ^ n`. -/
def coeff : Poly → Nat → Bool
  | zero, _ => false
  | pos p, n => go p n
where
  /-- The coefficients of a nonzero polynomial. -/
  go : Pos → Nat → Bool
  | Pos.one, 0 => true
  | Pos.one, _ + 1 => false
  | Pos.b0 _, 0 => false
  | Pos.b0 p, n + 1 => go p n
  | Pos.b1 _, 0 => true
  | Pos.b1 p, n + 1 => go p n

/-- Induction on the constant term. -/
theorem cons_induction {P : Poly → Prop} (h0 : P 0) (h : ∀ b p, P p → P (cons b p)) : ∀ p, P p
  | zero => h0
  | pos p => go p
where
  /-- The nonzero case. -/
  go : ∀ p, P (pos p)
  | Pos.one => h true zero h0
  | Pos.b0 p => h false (pos p) (go p)
  | Pos.b1 p => h true (pos p) (go p)

theorem coeff_zero (n : Nat) : coeff 0 n = false := rfl

theorem coeff_cons_zero : ∀ (b : Bool) (p : Poly), coeff (cons b p) 0 = b
  | false, zero => rfl
  | true, zero => rfl
  | false, pos _ => rfl
  | true, pos _ => rfl

theorem coeff_cons_succ : ∀ (b : Bool) (p : Poly) (n : Nat), coeff (cons b p) (n + 1) = coeff p n
  | false, zero, _ => rfl
  | true, zero, _ => rfl
  | false, pos _, _ => rfl
  | true, pos _, _ => rfl

/-- Two polynomials with the same coefficients are equal. -/
theorem ext {p q : Poly} (h : ∀ n, coeff p n = coeff q n) : p = q := by
  have exists_true : ∀ p : Pos, ∃ n, coeff (pos p) n = true := by
    intro p
    induction p with
    | one => exact ⟨0, rfl⟩
    | b0 p ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, h⟩
    | b1 p _ => exact ⟨0, rfl⟩
  have key : ∀ p q : Pos, (∀ n, coeff (pos p) n = coeff (pos q) n) → p = q := by
    intro p
    induction p with
    | one =>
      intro q h
      cases q with
      | one => rfl
      | b0 q => exact nomatch h 0
      | b1 q =>
        obtain ⟨n, hn⟩ := exists_true q
        exact nomatch (h (n + 1)).trans hn
    | b0 p ih =>
      intro q h
      cases q with
      | one => exact nomatch h 0
      | b0 q => rw [ih q fun n => h (n + 1)]
      | b1 q => exact nomatch h 0
    | b1 p ih =>
      intro q h
      cases q with
      | one =>
        obtain ⟨n, hn⟩ := exists_true p
        exact nomatch (h (n + 1)).symm.trans hn
      | b0 q => exact nomatch h 0
      | b1 q => rw [ih q fun n => h (n + 1)]
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | pos q => obtain ⟨n, hn⟩ := exists_true q; exact nomatch (h n).trans hn
  | pos p =>
    cases q with
    | zero => obtain ⟨n, hn⟩ := exists_true p; exact nomatch (h n).symm.trans hn
    | pos q => rw [key p q h]

/-! ## Addition -/

/-- The sum of two nonzero polynomials. -/
def addPos : Pos → Pos → Poly
  | Pos.one, Pos.one => zero
  | Pos.one, Pos.b0 q => pos (Pos.b1 q)
  | Pos.one, Pos.b1 q => pos (Pos.b0 q)
  | Pos.b0 p, Pos.one => pos (Pos.b1 p)
  | Pos.b0 p, Pos.b0 q => cons false (addPos p q)
  | Pos.b0 p, Pos.b1 q => cons true (addPos p q)
  | Pos.b1 p, Pos.one => pos (Pos.b0 p)
  | Pos.b1 p, Pos.b0 q => cons true (addPos p q)
  | Pos.b1 p, Pos.b1 q => cons false (addPos p q)

/-- The sum of two polynomials. -/
protected def add : Poly → Poly → Poly
  | zero, q => q
  | p, zero => p
  | pos p, pos q => addPos p q

instance : Add Poly := ⟨Poly.add⟩

theorem coeff_add : ∀ (p q : Poly) (n : Nat), coeff (p + q) n = coeff p n + coeff q n
  | zero, q, n => (QldpcKunneth.zero_add (coeff q n)).symm
  | pos p, zero, n => (QldpcKunneth.add_zero (coeff (pos p) n)).symm
  | pos p, pos q, n => go p q n
where
  /-- The case of two nonzero polynomials. -/
  go : ∀ (p q : Pos) (n : Nat), coeff (addPos p q) n = coeff (pos p) n + coeff (pos q) n
  | Pos.one, Pos.one, 0 => rfl
  | Pos.one, Pos.one, _ + 1 => rfl
  | Pos.one, Pos.b0 _, 0 => rfl
  | Pos.one, Pos.b0 q, n + 1 => (QldpcKunneth.zero_add (coeff (pos q) n)).symm
  | Pos.one, Pos.b1 _, 0 => rfl
  | Pos.one, Pos.b1 q, n + 1 => (QldpcKunneth.zero_add (coeff (pos q) n)).symm
  | Pos.b0 _, Pos.one, 0 => rfl
  | Pos.b0 p, Pos.one, n + 1 => (QldpcKunneth.add_zero (coeff (pos p) n)).symm
  | Pos.b1 _, Pos.one, 0 => rfl
  | Pos.b1 p, Pos.one, n + 1 => (QldpcKunneth.add_zero (coeff (pos p) n)).symm
  | Pos.b0 _, Pos.b0 _, 0 => coeff_cons_zero _ _
  | Pos.b0 p, Pos.b0 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)
  | Pos.b0 _, Pos.b1 _, 0 => coeff_cons_zero _ _
  | Pos.b0 p, Pos.b1 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)
  | Pos.b1 _, Pos.b0 _, 0 => coeff_cons_zero _ _
  | Pos.b1 p, Pos.b0 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)
  | Pos.b1 _, Pos.b1 _, 0 => coeff_cons_zero _ _
  | Pos.b1 p, Pos.b1 q, n + 1 => (coeff_cons_succ _ _ _).trans (go p q n)

instance : AddMon Poly where
  add_assoc a b c := ext fun n => by simp only [coeff_add, QldpcKunneth.add_assoc]
  add_comm a b := ext fun n => by simp only [coeff_add, QldpcKunneth.add_comm]
  zero_add _ := rfl

instance : Char2 Poly := ⟨fun a => ext fun n => by rw [coeff_add, Char2.add_self]; rfl⟩

theorem cons_add (a b : Bool) (p q : Poly) : cons a p + cons b q = cons (a + b) (p + q) :=
  ext fun n => by
    rw [coeff_add]
    cases n with
    | zero => rw [coeff_cons_zero, coeff_cons_zero, coeff_cons_zero]
    | succ n => rw [coeff_cons_succ, coeff_cons_succ, coeff_cons_succ, coeff_add]

theorem cons_false_zero : cons false 0 = 0 := rfl

theorem cons_split (b : Bool) (p : Poly) : cons b p = cons b 0 + cons false p := by
  rw [cons_add, QldpcKunneth.zero_add]
  cases b <;> rfl

/-! ## Multiplication -/

/-- Multiplication by a constant. -/
def smul : Bool → Poly → Poly
  | false, _ => 0
  | true, p => p

theorem smul_add (b : Bool) (p q : Poly) : smul b (p + q) = smul b p + smul b q := by
  cases b
  · exact (QldpcKunneth.zero_add 0).symm
  · rfl

theorem add_smul (a b : Bool) (p : Poly) : smul (a + b) p = smul a p + smul b p := by
  cases a
  · cases b <;> rfl
  · cases b
    · exact (QldpcKunneth.add_zero _).symm
    · exact (Char2.add_self _).symm

theorem smul_zero (b : Bool) : smul b 0 = 0 := by cases b <;> rfl

/-- The product of a nonzero polynomial and a polynomial. -/
def mulPos : Pos → Poly → Poly
  | Pos.one, q => q
  | Pos.b0 p, q => cons false (mulPos p q)
  | Pos.b1 p, q => q + cons false (mulPos p q)

/-- The product of two polynomials. -/
protected def mul : Poly → Poly → Poly
  | zero, _ => zero
  | pos p, q => mulPos p q

instance : Mul Poly := ⟨Poly.mul⟩

theorem zero_mul' (q : Poly) : (0 : Poly) * q = 0 := rfl

theorem cons_mul : ∀ (b : Bool) (p q : Poly), cons b p * q = smul b q + cons false (p * q)
  | false, zero, _ => rfl
  | true, zero, q => (QldpcKunneth.add_zero q).symm
  | false, pos _, _ => rfl
  | true, pos _, _ => rfl

theorem mul_zero' (p : Poly) : p * 0 = 0 := by
  induction p using cons_induction with
  | h0 => rfl
  | h b p ih => rw [cons_mul, ih, smul_zero]; rfl

theorem mul_add' (p q r : Poly) : p * (q + r) = p * q + p * r := by
  induction p using cons_induction with
  | h0 => rfl
  | h b p ih =>
    have e : cons false (p * q + p * r) = cons false (p * q) + cons false (p * r) := by
      rw [cons_add]; rfl
    rw [cons_mul, cons_mul, cons_mul, ih, smul_add, e, add_swap]

theorem mul_cons (p : Poly) (b : Bool) (q : Poly) :
    p * cons b q = smul b p + cons false (p * q) := by
  induction p using cons_induction with
  | h0 => rw [smul_zero]; rfl
  | h a p ih =>
    have e1 : smul a (cons b q) = cons (a && b) 0 + cons false (smul a q) := by
      cases a
      · rfl
      · exact cons_split b q
    have e2 : smul b (cons a p) = cons (a && b) 0 + cons false (smul b p) := by
      cases b
      · cases a <;> rfl
      · cases a
        · rfl
        · exact cons_split true p
    have e3 : ∀ x y : Poly, cons false (x + y) = cons false x + cons false y := fun x y => by
      rw [cons_add]; rfl
    rw [cons_mul, cons_mul, ih, e1, e2, e3, e3, QldpcKunneth.add_assoc, QldpcKunneth.add_assoc,
      QldpcKunneth.add_left_comm (cons false (smul a q))]

theorem mul_comm' (p q : Poly) : p * q = q * p := by
  induction p using cons_induction with
  | h0 => rw [mul_zero']; rfl
  | h b p ih => rw [cons_mul, mul_cons, ih]

theorem add_mul' (p q r : Poly) : (p + q) * r = p * r + q * r := by
  rw [mul_comm', mul_add', mul_comm' r p, mul_comm' r q]

theorem smul_mul (b : Bool) (p q : Poly) : smul b p * q = smul b (p * q) := by cases b <;> rfl

theorem shift_mul (p q : Poly) : cons false p * q = cons false (p * q) := by
  rw [cons_mul]; rfl

theorem mul_assoc' (p q r : Poly) : p * q * r = p * (q * r) := by
  induction p using cons_induction with
  | h0 => rfl
  | h b p ih => rw [cons_mul, cons_mul, add_mul', smul_mul, shift_mul, ih]

/-- Polynomials form a commutative ring. The involution on them is the identity. -/
instance : StarCommRing Poly where
  neg := id
  add_neg := Char2.add_self
  mul_assoc := mul_assoc'
  mul_comm := mul_comm'
  one_mul _ := rfl
  mul_add := mul_add'
  star := id
  star_star _ := rfl
  star_add _ _ := rfl
  star_mul _ _ := rfl

/-! ## Size and degree -/

theorem size_cons : ∀ (b : Bool) (p : Poly), cons b p ≠ 0 → size (cons b p) = size p + 1
  | false, zero, h => absurd rfl h
  | true, zero, _ => rfl
  | false, pos _, _ => rfl
  | true, pos _, _ => rfl

theorem size_cons_le (b : Bool) (p : Poly) : size (cons b p) ≤ size p + 1 := by
  by_cases h : cons b p = 0
  · rw [h]; exact Nat.zero_le _
  · rw [size_cons b p h]; exact Nat.le_refl _

theorem size_eq_zero : ∀ {p : Poly}, size p = 0 → p = 0
  | zero, _ => rfl
  | pos Pos.one, h => nomatch h
  | pos (Pos.b0 _), h => nomatch h
  | pos (Pos.b1 _), h => nomatch h

theorem cons_eq_zero {b : Bool} {p : Poly} (h : cons b p = 0) : b = false ∧ p = 0 :=
  match b, p, h with
  | false, zero, _ => ⟨rfl, rfl⟩

theorem size_pos {p : Poly} (h : p ≠ 0) : 0 < size p :=
  Nat.pos_of_ne_zero fun h0 => h (size_eq_zero h0)

theorem size_eq_deg_add_one {p : Poly} (h : p ≠ 0) : size p = deg p + 1 :=
  (Nat.succ_pred_eq_of_pos (size_pos h)).symm

/-- The size bounds the support, and it is the least such bound. -/
theorem size_le_iff (p : Poly) : ∀ n, size p ≤ n ↔ ∀ m, n ≤ m → coeff p m = false := by
  induction p using cons_induction with
  | h0 => exact fun n => ⟨fun _ _ _ => rfl, fun _ => Nat.zero_le _⟩
  | h b p ih =>
    intro n
    by_cases h0 : cons b p = 0
    · rw [h0]; exact ⟨fun _ _ _ => rfl, fun _ => Nat.zero_le _⟩
    · rw [size_cons b p h0]
      cases n with
      | zero =>
        refine ⟨fun h => absurd h (Nat.not_succ_le_zero _), fun h => absurd (ext fun m => ?_) h0⟩
        exact h m (Nat.zero_le m)
      | succ n =>
        rw [Nat.succ_le_succ_iff, ih n]
        constructor
        · intro h m hm
          cases m with
          | zero => exact absurd hm (Nat.not_succ_le_zero _)
          | succ m => rw [coeff_cons_succ]; exact h m (Nat.le_of_succ_le_succ hm)
        · intro h m hm
          rw [← coeff_cons_succ b p m]; exact h (m + 1) (Nat.succ_le_succ hm)

theorem coeff_of_size_le {p : Poly} {n : Nat} (h : size p ≤ n) : coeff p n = false :=
  (size_le_iff p n).mp h n (Nat.le_refl n)

theorem size_add_le {p q : Poly} {n : Nat} (hp : size p ≤ n) (hq : size q ≤ n) :
    size (p + q) ≤ n := (size_le_iff _ n).mpr fun m hm => by
  rw [coeff_add, (size_le_iff p n).mp hp m hm, (size_le_iff q n).mp hq m hm]; rfl

/-- The leading coefficient is one. -/
theorem coeff_deg (p : Poly) : p ≠ 0 → coeff p (deg p) = true := by
  intro h
  cases hc : coeff p (deg p) with
  | true => rfl
  | false =>
    have hs := size_eq_deg_add_one h
    have : size p ≤ deg p := (size_le_iff p _).mpr fun m hm => by
      rcases Nat.eq_or_lt_of_le hm with e | hlt
      · rw [← e, hc]
      · exact (size_le_iff p (size p)).mp (Nat.le_refl _) m (by rw [hs]; exact hlt)
    rw [hs] at this
    exact absurd this (Nat.not_succ_le_self _)

/-- Polynomials of the same size have a smaller sum. -/
theorem size_add_lt {p q : Poly} {n : Nat} (hp : size p = n + 1) (hq : size q = n + 1) :
    size (p + q) ≤ n := by
  have lead : ∀ {r : Poly}, size r = n + 1 → coeff r n = true := fun {r} hr => by
    have h0 : r ≠ 0 := fun e => by rw [e] at hr; exact nomatch hr
    have hd : deg r = n := by rw [deg, hr]; rfl
    rw [← hd]; exact coeff_deg r h0
  refine (size_le_iff _ n).mpr fun m hm => ?_
  rw [coeff_add]
  rcases Nat.eq_or_lt_of_le hm with e | hlt
  · rw [← e, lead hp, lead hq]; rfl
  · rw [(size_le_iff p _).mp (Nat.le_of_eq hp) m hlt, (size_le_iff q _).mp (Nat.le_of_eq hq) m hlt]
    rfl

theorem size_add_eq {p q : Poly} (h : size q < size p) : size (p + q) = size p := by
  refine Nat.le_antisymm (size_add_le (Nat.le_refl _) (Nat.le_of_lt h)) ?_
  refine Nat.le_of_not_lt fun hlt => ?_
  cases hp : size p with
  | zero => rw [hp] at h; exact Nat.not_lt_zero _ h
  | succ n =>
    rw [hp] at h hlt
    have := size_add_le (Nat.le_of_lt_succ hlt) (Nat.le_of_lt_succ h)
    rw [add_self_right, hp] at this
    exact Nat.not_succ_le_self _ this

theorem size_mul_aux (q : Poly) (hq : q ≠ 0) : ∀ p : Pos,
    pos p * q ≠ 0 ∧ size (pos p * q) + 1 = size (pos p) + size q
  | Pos.one => ⟨hq, Nat.add_comm _ _⟩
  | Pos.b0 p => by
    obtain ⟨h0, h⟩ := size_mul_aux q hq p
    have e : pos (Pos.b0 p) * q = cons false (pos p * q) := cons_mul false (pos p) q
    have hn : cons false (pos p * q) ≠ 0 := fun h => h0 (cons_eq_zero h).2
    rw [e]
    refine ⟨hn, ?_⟩
    rw [size_cons _ _ hn, h]
    exact (Nat.add_right_comm (size (pos p)) 1 (size q)).symm
  | Pos.b1 p => by
    obtain ⟨h0, h⟩ := size_mul_aux q hq p
    have e : pos (Pos.b1 p) * q = cons false (pos p * q) + q :=
      (cons_mul true (pos p) q).trans (QldpcKunneth.add_comm _ _)
    have hn : cons false (pos p * q) ≠ 0 := fun h => h0 (cons_eq_zero h).2
    have hlt : size q < size (cons false (pos p * q)) := by
      rw [size_cons _ _ hn, h, Nat.add_comm]
      exact Nat.lt_add_of_pos_right (size_pos (p := pos p) fun e => nomatch e)
    have hs : size (cons false (pos p * q) + q) = size (pos p * q) + 1 := by
      rw [size_add_eq hlt, size_cons _ _ hn]
    rw [e]
    refine ⟨fun e0 => ?_, ?_⟩
    · rw [e0] at hs; exact nomatch hs
    · rw [hs, h]
      exact (Nat.add_right_comm (size (pos p)) 1 (size q)).symm

theorem mul_ne_zero {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 :=
  match p, hp with
  | zero, hp => absurd rfl hp
  | pos p, _ => (size_mul_aux q hq p).1

/-- Degrees add under multiplication. -/
theorem deg_mul {p q : Poly} (hp : p ≠ 0) (hq : q ≠ 0) : deg (p * q) = deg p + deg q := by
  have h : size (p * q) + 1 = size p + size q := match p, hp with
    | zero, hp => absurd rfl hp
    | pos p, _ => (size_mul_aux q hq p).2
  rw [size_eq_deg_add_one hp, size_eq_deg_add_one hq, size_eq_deg_add_one (mul_ne_zero hp hq),
    Nat.add_add_add_comm] at h
  exact Nat.add_right_cancel (m := 2) h

theorem mul_left_cancel {a b c : Poly} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  by_cases hbc : b + c = 0
  · exact eq_of_add_eq_zero hbc
  · refine absurd ?_ (mul_ne_zero ha hbc)
    rw [mul_add, h, Char2.add_self]

/-! ## Powers of the variable -/

/-- The monomial `t ^ n`. -/
def X : Nat → Poly
  | 0 => 1
  | n + 1 => cons false (X n)

theorem X_mul (n : Nat) (p : Poly) : X (n + 1) * p = cons false (X n * p) := shift_mul _ _

theorem X_add (m n : Nat) : X (m + n) = X m * X n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.add_right_comm, X, ih, X_mul]

theorem size_X : ∀ n, size (X n) = n + 1
  | 0 => rfl
  | n + 1 => by
    rw [X, size_cons, size_X n]
    exact fun h => by have := size_X n; rw [(cons_eq_zero h).2] at this; exact nomatch this

theorem X_ne_zero (n : Nat) : X n ≠ 0 := fun h => by
  have := size_X n; rw [h] at this; exact nomatch this

theorem deg_X (n : Nat) : deg (X n) = n := by rw [deg, size_X]; rfl

theorem coeff_X : ∀ n m, coeff (X n) m = decide (n = m)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => coeff_cons_zero _ _
  | n + 1, m + 1 => by
    rw [X, coeff_cons_succ, coeff_X n m]
    exact decide_eq_decide.mpr Nat.succ_inj.symm

/-- The modulus `t ^ L - 1`, which is `t ^ L + 1` over this field. -/
def modulus (L : Nat) : Poly := X L + 1

theorem size_modulus {L : Nat} (hL : 0 < L) : size (modulus L) = L + 1 := by
  rw [modulus, size_add_eq, size_X]
  rw [size_X]; exact Nat.succ_lt_succ hL

theorem modulus_ne_zero {L : Nat} (hL : 0 < L) : modulus L ≠ 0 := fun h => by
  have := size_modulus hL; rw [h] at this; exact nomatch this

theorem deg_modulus {L : Nat} (hL : 0 < L) : deg (modulus L) = L := by
  rw [deg, size_modulus hL]; rfl

end Poly

end QldpcKunneth
