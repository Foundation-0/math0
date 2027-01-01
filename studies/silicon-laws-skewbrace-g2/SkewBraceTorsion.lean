import Init

/-
Left skew braces, the Guarnieri-Vendramin Yang-Baxter solution, and finite
witnesses: trivial braces on cyclic groups are involutive, while the trivial
braces on S₃, D₄, and Q₈ and the mixed braces (S₃,ℤ₆), (D₄,ℤ₈), (Q₈,ℤ₈) are
non-abelian and non-involutive.
-/

namespace SkewBraceTorsion

/-! ## Exhaustive finite checks -/

def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  Fin.foldr n (fun i acc => p i && acc) true

theorem allFin_eq_true_iff {n : Nat} (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
      constructor
      · intro _ i
        exact Fin.elim0 i
      · intro _
        simp [allFin, Fin.foldr_zero]
  | succ n ih =>
      unfold allFin
      rw [Fin.foldr_succ, Bool.and_eq_true_iff]
      have ih' := ih (fun i => p i.succ)
      constructor
      · intro h i
        rcases h with ⟨h0, hrest⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0
        · exact (ih'.mp hrest) j
      · intro h
        exact ⟨h 0, ih'.mpr (fun j => h j.succ)⟩

def allTriples (n : Nat) (p : Fin n → Fin n → Fin n → Bool) : Bool :=
  allFin n fun a => allFin n fun b => allFin n fun c => p a b c

theorem allTriples_spec {n : Nat} (p : Fin n → Fin n → Fin n → Bool)
    (h : allTriples n p = true) (a b c : Fin n) : p a b c = true := by
  have ha := (allFin_eq_true_iff (fun a => allFin n fun b => allFin n fun c => p a b c)).mp h a
  have hb := (allFin_eq_true_iff (fun b => allFin n fun c => p a b c)).mp ha b
  exact (allFin_eq_true_iff (fun c => p a b c)).mp hb c

def agree {n : Nat} (f g : Fin n → Int) : Bool :=
  allFin n fun i => decide (f i = g i)

theorem agree_pointwise {n : Nat} {f g : Fin n → Int} (h : agree f g = true) :
    ∀ i, f i = g i := by
  intro i
  exact of_decide_eq_true ((allFin_eq_true_iff _).mp h i)

theorem agree_ext {n : Nat} {f g : Fin n → Int} (h : agree f g = true) : f = g :=
  funext (agree_pointwise h)

/-! ## Groups -/

structure GOps (α : Type) where
  mul : α → α → α
  one : α
  inv : α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

namespace GOps

variable {α : Type} (G : GOps α)

theorem mul_inv (a : α) : G.mul a (G.inv a) = G.one := by
  have hInv : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.inv_mul (G.inv a)
  calc
    G.mul a (G.inv a)
        = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by
          conv => lhs; rw [← hInv]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) :=
          G.mul_assoc _ _ _
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by
          conv => lhs; rw [← G.mul_assoc (G.inv a) a (G.inv a)]
    _ = G.mul (G.inv (G.inv a)) (G.mul G.one (G.inv a)) := by
          conv => lhs; rw [G.inv_mul a]
    _ = G.mul (G.inv (G.inv a)) (G.inv a) := by
          conv => lhs; rw [G.one_mul (G.inv a)]
    _ = G.one := hInv

theorem right_cancel {a b c : α} (h : G.mul b a = G.mul c a) : b = c := by
  have h1 : G.mul (G.mul b a) (G.inv a) = G.mul (G.mul c a) (G.inv a) := by rw [h]
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem left_cancel {a b c : α} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) (G.mul a c) := by rw [h]
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

theorem inv_inv (a : α) : G.inv (G.inv a) = a :=
  G.right_cancel (a := G.inv a) (by rw [G.inv_mul (G.inv a), G.mul_inv a])

theorem inv_one : G.inv G.one = G.one :=
  G.right_cancel (a := G.one) (by rw [G.inv_mul, G.one_mul])

theorem inv_mul_mul (a b : α) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply G.right_cancel (a := G.mul a b)
  symm
  calc
    G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)
        = G.mul (G.inv b) (G.mul (G.inv a) (G.mul a b)) := G.mul_assoc _ _ _
    _ = G.mul (G.inv b) (G.mul (G.mul (G.inv a) a) b) := by
          conv => lhs; rw [← G.mul_assoc (G.inv a) a b]
    _ = G.mul (G.inv b) (G.mul G.one b) := by
          conv => lhs; rw [G.inv_mul a]
    _ = G.mul (G.inv b) b := by
          conv => lhs; rw [G.one_mul b]
    _ = G.one := G.inv_mul b
    _ = G.mul (G.inv (G.mul a b)) (G.mul a b) := (G.inv_mul _).symm

theorem neg_zero_add : G.mul (G.inv G.one) G.one = G.one := G.inv_mul G.one

end GOps

/-! ## Cyclic groups -/

def cycMul (n : Nat) [NeZero n] (a b : Fin n) : Fin n :=
  Fin.ofNat n (a.val + b.val)

def cycInv (n : Nat) [NeZero n] (a : Fin n) : Fin n :=
  Fin.ofNat n (n - a.val)

def cycOne (n : Nat) [NeZero n] : Fin n :=
  Fin.ofNat n 0

theorem cycMul_assoc (n : Nat) [NeZero n] (a b c : Fin n) :
    cycMul n (cycMul n a b) c = cycMul n a (cycMul n b c) := by
  apply Fin.ext
  show ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem cycOne_mul (n : Nat) [NeZero n] (a : Fin n) : cycMul n (cycOne n) a = a := by
  apply Fin.ext
  show (0 + a.val) % n = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

theorem cycMul_one (n : Nat) [NeZero n] (a : Fin n) : cycMul n a (cycOne n) = a := by
  apply Fin.ext
  show (a.val + 0) % n = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

theorem cycInv_mul (n : Nat) [NeZero n] (a : Fin n) : cycMul n (cycInv n a) a = cycOne n := by
  apply Fin.ext
  show ((n - a.val) % n + a.val) % n = 0
  have hn : 0 < n := Nat.pos_of_neZero n
  have ha : a.val ≤ n := Nat.le_of_lt a.isLt
  cases Nat.eq_zero_or_pos a.val with
  | inl hz =>
      simp [hz, Nat.sub_zero, Nat.mod_self]
  | inr hp =>
      have hlt : n - a.val < n := Nat.sub_lt_of_pos_le hp ha
      rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel ha, Nat.mod_self]

def cycGroup (n : Nat) [NeZero n] : GOps (Fin n) where
  mul := cycMul n
  one := cycOne n
  inv := cycInv n
  mul_assoc := cycMul_assoc n
  one_mul := cycOne_mul n
  mul_one := cycMul_one n
  inv_mul := cycInv_mul n

theorem cycMul_comm (n : Nat) [NeZero n] (a b : Fin n) : cycMul n a b = cycMul n b a := by
  apply Fin.ext
  show (a.val + b.val) % n = (b.val + a.val) % n
  rw [Nat.add_comm]

/-! ## Skew braces -/

structure SkewBrace (α : Type) where
  addG : GOps α
  mulG : GOps α
  dist : ∀ a b c,
    mulG.mul a (addG.mul b c) =
      addG.mul (addG.mul (mulG.mul a b) (addG.inv a)) (mulG.mul a c)

namespace SkewBrace

variable {α : Type} (B : SkewBrace α)

def add (x y : α) : α := B.addG.mul x y
def neg (x : α) : α := B.addG.inv x
def zero : α := B.addG.one
def mul (x y : α) : α := B.mulG.mul x y
def inv (x : α) : α := B.mulG.inv x
def one : α := B.mulG.one

theorem add_assoc (a b c : α) : B.add (B.add a b) c = B.add a (B.add b c) :=
  B.addG.mul_assoc a b c

theorem zero_add (a : α) : B.add B.zero a = a := B.addG.one_mul a
theorem add_zero (a : α) : B.add a B.zero = a := B.addG.mul_one a
theorem neg_add (a : α) : B.add (B.neg a) a = B.zero := B.addG.inv_mul a
theorem add_neg (a : α) : B.add a (B.neg a) = B.zero := B.addG.mul_inv a
theorem add_left_cancel {a b c : α} (h : B.add a b = B.add a c) : b = c := B.addG.left_cancel h
theorem add_right_cancel {a b c : α} (h : B.add b a = B.add c a) : b = c := B.addG.right_cancel h
theorem neg_neg (a : α) : B.neg (B.neg a) = a := B.addG.inv_inv a
theorem neg_zero : B.neg B.zero = B.zero := B.addG.inv_one

theorem mul_assoc (a b c : α) : B.mul (B.mul a b) c = B.mul a (B.mul b c) :=
  B.mulG.mul_assoc a b c

theorem one_mul (a : α) : B.mul B.one a = a := B.mulG.one_mul a
theorem mul_one (a : α) : B.mul a B.one = a := B.mulG.mul_one a
theorem inv_mul (a : α) : B.mul (B.inv a) a = B.one := B.mulG.inv_mul a
theorem mul_inv (a : α) : B.mul a (B.inv a) = B.one := B.mulG.mul_inv a
theorem mul_left_cancel {a b c : α} (h : B.mul a b = B.mul a c) : b = c := B.mulG.left_cancel h
theorem mul_right_cancel {a b c : α} (h : B.mul b a = B.mul c a) : b = c := B.mulG.right_cancel h

theorem inv_mul_mul (a b : α) : B.inv (B.mul a b) = B.mul (B.inv b) (B.inv a) :=
  B.mulG.inv_mul_mul a b

theorem neg_add_eq (a b : α) : B.neg (B.add a b) = B.add (B.neg b) (B.neg a) :=
  B.addG.inv_mul_mul a b

theorem dist_assoc (a b c : α) :
    B.mul a (B.add b c) = B.add (B.add (B.mul a b) (B.neg a)) (B.mul a c) :=
  B.dist a b c

theorem mul_zero (a : α) : B.mul a B.zero = a := by
  have hdist : B.mul a (B.add B.zero B.zero) =
      B.add (B.add (B.mul a B.zero) (B.neg a)) (B.mul a B.zero) := B.dist a B.zero B.zero
  rw [B.add_zero] at hdist
  let x := B.mul a B.zero
  have hxeq : x = B.add (B.add x (B.neg a)) x := hdist
  have h0 : B.zero = B.add (B.neg a) x := by
    apply B.add_left_cancel (a := x)
    calc
      B.add x B.zero = x := B.add_zero x
      _ = B.add (B.add x (B.neg a)) x := hxeq
      _ = B.add x (B.add (B.neg a) x) := by rw [← B.add_assoc x (B.neg a) x]
  have hxa : a = x := by
    calc
      a = B.add a B.zero := (B.add_zero a).symm
      _ = B.add a (B.add (B.neg a) x) := by rw [h0]
      _ = B.add (B.add a (B.neg a)) x := by rw [← B.add_assoc a (B.neg a) x]
      _ = B.add B.zero x := by rw [B.add_neg a]
      _ = x := B.zero_add x
  exact hxa.symm

/-- The additive and circle identities are the same element. -/
theorem zero_eq_one : B.zero = B.one :=
  B.mul_left_cancel (a := B.one) (by rw [B.mul_zero B.one, B.mul_one B.one])

/-- `λ_a(b) = -a + (a ∘ b)`. -/
def lam (a b : α) : α := B.add (B.neg a) (B.mul a b)

theorem mul_eq_add_lam (a b : α) : B.mul a b = B.add a (B.lam a b) := by
  unfold lam
  calc
    B.mul a b = B.add B.zero (B.mul a b) := (B.zero_add _).symm
    _ = B.add (B.add a (B.neg a)) (B.mul a b) := by rw [← B.add_neg a]
    _ = B.add a (B.add (B.neg a) (B.mul a b)) := by rw [B.add_assoc]

theorem lam_zero_right (a : α) : B.lam a B.zero = B.zero := by
  unfold lam
  rw [B.mul_zero a, B.neg_add a]

theorem lam_add (a b c : α) :
    B.lam a (B.add b c) = B.add (B.lam a b) (B.lam a c) := by
  unfold lam
  rw [B.dist_assoc]
  calc
    B.add (B.neg a) (B.add (B.add (B.mul a b) (B.neg a)) (B.mul a c))
        = B.add (B.add (B.neg a) (B.add (B.mul a b) (B.neg a))) (B.mul a c) := by
          rw [← B.add_assoc (B.neg a) (B.add (B.mul a b) (B.neg a)) (B.mul a c)]
    _ = B.add (B.add (B.add (B.neg a) (B.mul a b)) (B.neg a)) (B.mul a c) := by
          rw [← B.add_assoc (B.neg a) (B.mul a b) (B.neg a)]
    _ = B.add (B.add (B.neg a) (B.mul a b)) (B.add (B.neg a) (B.mul a c)) := by
          rw [B.add_assoc (B.add (B.neg a) (B.mul a b)) (B.neg a) (B.mul a c)]

theorem lam_neg (a b : α) : B.lam a (B.neg b) = B.neg (B.lam a b) := by
  apply B.add_right_cancel (a := B.lam a b)
  calc
    B.add (B.lam a (B.neg b)) (B.lam a b)
        = B.lam a (B.add (B.neg b) b) := (B.lam_add a (B.neg b) b).symm
    _ = B.lam a B.zero := by rw [B.neg_add b]
    _ = B.zero := B.lam_zero_right a
    _ = B.add (B.neg (B.lam a b)) (B.lam a b) := (B.neg_add (B.lam a b)).symm

theorem lam_comp (a b c : α) : B.lam (B.mul a b) c = B.lam a (B.lam b c) := by
  apply B.add_left_cancel (a := B.mul a b)
  calc
    B.add (B.mul a b) (B.lam (B.mul a b) c)
        = B.mul (B.mul a b) c := (B.mul_eq_add_lam (B.mul a b) c).symm
    _ = B.mul a (B.mul b c) := B.mul_assoc a b c
    _ = B.mul a (B.add b (B.lam b c)) := by rw [B.mul_eq_add_lam b c]
    _ = B.add (B.add (B.mul a b) (B.neg a)) (B.mul a (B.lam b c)) := B.dist_assoc a b _
    _ = B.add (B.add (B.mul a b) (B.neg a)) (B.add a (B.lam a (B.lam b c))) := by
          rw [B.mul_eq_add_lam a (B.lam b c)]
    _ = B.add (B.mul a b) (B.add (B.neg a) (B.add a (B.lam a (B.lam b c)))) := by
          rw [← B.add_assoc (B.mul a b) (B.neg a) (B.add a (B.lam a (B.lam b c)))]
    _ = B.add (B.mul a b) (B.add (B.add (B.neg a) a) (B.lam a (B.lam b c))) := by
          rw [← B.add_assoc (B.neg a) a (B.lam a (B.lam b c))]
    _ = B.add (B.mul a b) (B.add B.zero (B.lam a (B.lam b c))) := by rw [B.neg_add a]
    _ = B.add (B.mul a b) (B.lam a (B.lam b c)) := by rw [B.zero_add]

/-- `λ` sends the circle identity to the identity automorphism. -/
theorem lam_one (b : α) : B.lam B.one b = b := by
  have h0 : B.lam B.zero b = b := by
    unfold lam
    rw [B.neg_zero, B.zero_add, B.zero_eq_one, B.one_mul]
  rw [← B.zero_eq_one]
  exact h0

theorem lam_left_inv (a b : α) : B.lam a (B.lam (B.inv a) b) = b := by
  rw [← B.lam_comp a (B.inv a), B.mul_inv, B.lam_one]

theorem lam_right_inv (a b : α) : B.lam (B.inv a) (B.lam a b) = b := by
  rw [← B.lam_comp (B.inv a) a, B.inv_mul, B.lam_one]

theorem lam_surjective (a : α) (z : α) : ∃ y, B.lam a y = z :=
  ⟨B.lam (B.inv a) z, B.lam_left_inv a z⟩

/-- First and second components of the set-theoretic solution. -/
def r1 (x y : α) : α := B.lam x y

def r2 (x y : α) : α := B.mul (B.inv (B.lam x y)) (B.mul x y)

def r (x y : α) : α × α := (B.r1 x y, B.r2 x y)

theorem r2_section (x y : α) : B.mul (B.lam x y) (B.r2 x y) = B.mul x y := by
  unfold r2
  rw [← B.mul_assoc (B.lam x y) (B.inv (B.lam x y)) (B.mul x y), B.mul_inv, B.one_mul]

theorem r_square_fst (x y : α) :
    (B.r (B.r x y).1 (B.r x y).2).1 =
      B.add (B.neg (B.lam x y)) (B.add x (B.lam x y)) := by
  show B.lam (B.lam x y) (B.r2 x y) = B.add (B.neg (B.lam x y)) (B.add x (B.lam x y))
  rw [show B.lam (B.lam x y) (B.r2 x y) =
      B.add (B.neg (B.lam x y)) (B.mul (B.lam x y) (B.r2 x y)) from rfl]
  rw [B.r2_section x y, B.mul_eq_add_lam x y]

theorem r_square_snd (x y : α) :
    (B.r (B.r x y).1 (B.r x y).2).2 =
      B.mul (B.inv (B.lam (B.lam x y) (B.r2 x y))) (B.mul x y) := by
  show B.r2 (B.lam x y) (B.r2 x y) =
    B.mul (B.inv (B.lam (B.lam x y) (B.r2 x y))) (B.mul x y)
  rw [show B.r2 (B.lam x y) (B.r2 x y) =
      B.mul (B.inv (B.lam (B.lam x y) (B.r2 x y))) (B.mul (B.lam x y) (B.r2 x y)) from rfl]
  rw [B.r2_section x y]

theorem defect_comm (x z : α) :
    B.add (B.neg z) (B.add x z) = x ↔ B.add x z = B.add z x := by
  constructor
  · intro h
    have h1 : B.add z (B.add (B.neg z) (B.add x z)) = B.add z x := by
      rw [h]
    rw [← B.add_assoc z (B.neg z) (B.add x z), B.add_neg z, B.zero_add] at h1
    exact h1
  · intro h
    rw [h, ← B.add_assoc (B.neg z) z x, B.neg_add z, B.zero_add]

def additiveAbelian : Prop := ∀ a b : α, B.add a b = B.add b a

def involutive : Prop := ∀ x y : α, B.r (B.r x y).1 (B.r x y).2 = (x, y)

def commutator (a b : α) : α :=
  B.add (B.add (B.add a b) (B.neg a)) (B.neg b)

theorem commutator_eq_zero_iff (a b : α) :
    B.commutator a b = B.zero ↔ B.add a b = B.add b a := by
  constructor
  · intro h
    have hc : B.add (B.add a b) (B.neg a) = b := by
      apply B.add_right_cancel (a := B.neg b)
      show B.commutator a b = B.add b (B.neg b)
      rw [h, ← B.add_neg b]
    calc
      B.add a b = B.add (B.add (B.add a b) (B.neg a)) a := by
        conv => rhs; rw [B.add_assoc (B.add a b) (B.neg a) a, B.neg_add a, B.add_zero]
      _ = B.add b a := by rw [hc]
  · intro h
    show B.add (B.add (B.add a b) (B.neg a)) (B.neg b) = B.zero
    rw [h, B.add_assoc b a (B.neg a), B.add_neg a, B.add_zero, B.add_neg b]

/-- Involutivity of `r` is exactly vanishing of additive commutators. -/
theorem involutive_iff_additiveAbelian : B.involutive ↔ B.additiveAbelian := by
  constructor
  · intro hInv a z
    let y0 := B.lam (B.inv a) z
    have hz : B.lam a y0 = z := B.lam_left_inv a z
    have hin : B.r (B.r a y0).1 (B.r a y0).2 = (a, y0) := hInv a y0
    have hfst : B.add (B.neg (B.lam a y0)) (B.add a (B.lam a y0)) = a := by
      have hproj : (B.r (B.r a y0).1 (B.r a y0).2).1 = a := by rw [hin]
      rw [B.r_square_fst a y0] at hproj
      exact hproj
    rw [hz] at hfst
    exact (B.defect_comm a z).mp hfst
  · intro hab x y
    have hfst : (B.r (B.r x y).1 (B.r x y).2).1 = x := by
      rw [B.r_square_fst, (B.defect_comm x (B.lam x y)).mpr (hab x (B.lam x y))]
    have hlam : B.lam (B.lam x y) (B.r2 x y) = x := by
      calc
        B.lam (B.lam x y) (B.r2 x y) = (B.r (B.r x y).1 (B.r x y).2).1 := rfl
        _ = x := hfst
    have hsec : (B.r (B.r x y).1 (B.r x y).2).2 = y := by
      rw [B.r_square_snd, hlam, ← B.mul_assoc (B.inv x) x y, B.inv_mul, B.one_mul]
    calc
      B.r (B.r x y).1 (B.r x y).2
          = ((B.r (B.r x y).1 (B.r x y).2).1, (B.r (B.r x y).1 (B.r x y).2).2) :=
            (Prod.eta _).symm
      _ = (x, y) := by rw [hfst, hsec]

theorem involutive_iff_commutators_vanish :
    B.involutive ↔ ∀ a b : α, B.commutator a b = B.zero := by
  rw [B.involutive_iff_additiveAbelian]
  constructor
  · intro hab a b
    exact (B.commutator_eq_zero_iff a b).mpr (hab a b)
  · intro h a b
    exact (B.commutator_eq_zero_iff a b).mp (h a b)

/-- Left-hand side of the braid equation on a triple. -/
def braidLeft (x y z : α) : α × α × α :=
  let p := B.r x y
  let q := B.r p.2 z
  let s := B.r p.1 q.1
  (s.1, s.2, q.2)

/-- Right-hand side of the braid equation on a triple. -/
def braidRight (x y z : α) : α × α × α :=
  let p := B.r y z
  let q := B.r x p.1
  let s := B.r q.2 p.2
  (q.1, s.1, s.2)

theorem braidLeft_components (x y z : α) :
    B.braidLeft x y z =
      (B.lam (B.lam x y) (B.lam (B.r2 x y) z),
       B.r2 (B.lam x y) (B.lam (B.r2 x y) z),
       B.r2 (B.r2 x y) z) := by
  rfl

theorem braidRight_components (x y z : α) :
    B.braidRight x y z =
      (B.lam x (B.lam y z),
       B.lam (B.r2 x (B.lam y z)) (B.r2 y z),
       B.r2 (B.r2 x (B.lam y z)) (B.r2 y z)) := by
  rfl

/-- The skew-brace map satisfies the set-theoretic Yang-Baxter equation. -/
theorem yang_baxter (x y z : α) : B.braidLeft x y z = B.braidRight x y z := by
  let alpha := B.lam x y
  let beta := B.r2 x y
  let gamma := B.lam y z
  let delta := B.r2 y z
  let eps := B.lam x gamma
  let zeta := B.r2 x gamma
  let eta := B.lam beta z
  have hmul_ab : B.mul alpha beta = B.mul x y := B.r2_section x y
  have h1 : B.lam alpha eta = eps := by
    calc
      B.lam alpha eta = B.lam alpha (B.lam beta z) := rfl
      _ = B.lam (B.mul alpha beta) z := (B.lam_comp alpha beta z).symm
      _ = B.lam (B.mul x y) z := by rw [hmul_ab]
      _ = B.lam x (B.lam y z) := B.lam_comp x y z
      _ = eps := rfl
  have hconj : B.lam gamma delta = B.add (B.neg gamma) (B.add y gamma) := by
    show B.add (B.neg gamma) (B.mul gamma delta) = B.add (B.neg gamma) (B.add y gamma)
    rw [B.r2_section y z, B.mul_eq_add_lam y z]
  have htransport : B.lam (B.mul x gamma) delta = B.add (B.neg eps) (B.add alpha eps) := by
    calc
      B.lam (B.mul x gamma) delta = B.lam x (B.lam gamma delta) := B.lam_comp x gamma delta
      _ = B.lam x (B.add (B.neg gamma) (B.add y gamma)) := by rw [hconj]
      _ = B.add (B.lam x (B.neg gamma)) (B.lam x (B.add y gamma)) :=
          B.lam_add x (B.neg gamma) (B.add y gamma)
      _ = B.add (B.lam x (B.neg gamma)) (B.add (B.lam x y) (B.lam x gamma)) := by
            rw [B.lam_add x y gamma]
      _ = B.add (B.neg (B.lam x gamma)) (B.add alpha eps) := by
            rw [B.lam_neg x gamma]
  have hpref : B.mul alpha eta = B.mul eps (B.lam zeta delta) := by
    calc
      B.mul alpha eta = B.add alpha (B.lam alpha eta) := B.mul_eq_add_lam alpha eta
      _ = B.add alpha eps := by rw [h1]
      _ = B.add eps (B.add (B.neg eps) (B.add alpha eps)) := by
            conv => rhs; rw [← B.add_assoc eps (B.neg eps) (B.add alpha eps), B.add_neg eps, B.zero_add]
      _ = B.add eps (B.lam (B.mul x gamma) delta) := by rw [htransport]
      _ = B.add eps (B.lam (B.mul eps zeta) delta) := by rw [B.r2_section x gamma]
      _ = B.add eps (B.lam eps (B.lam zeta delta)) := by rw [B.lam_comp eps zeta delta]
      _ = B.mul eps (B.lam zeta delta) := (B.mul_eq_add_lam eps (B.lam zeta delta)).symm
  have h2 : B.r2 alpha eta = B.lam zeta delta := by
    calc
      B.r2 alpha eta = B.mul (B.inv (B.lam alpha eta)) (B.mul alpha eta) := by
        unfold r2; rfl
      _ = B.mul (B.inv eps) (B.mul eps (B.lam zeta delta)) := by rw [h1, hpref]
      _ = B.lam zeta delta := by
        rw [← B.mul_assoc (B.inv eps) eps (B.lam zeta delta), B.inv_mul, B.one_mul]
  have hL : B.mul (B.mul alpha eta) (B.r2 beta z) = B.mul x (B.mul y z) := by
    calc
      B.mul (B.mul alpha eta) (B.r2 beta z)
          = B.mul alpha (B.mul eta (B.r2 beta z)) := by rw [B.mul_assoc]
      _ = B.mul alpha (B.mul beta z) := by rw [B.r2_section beta z]
      _ = B.mul (B.mul alpha beta) z := by rw [← B.mul_assoc alpha beta z]
      _ = B.mul (B.mul x y) z := by rw [hmul_ab]
      _ = B.mul x (B.mul y z) := B.mul_assoc x y z
  have hR : B.mul (B.mul eps (B.lam zeta delta)) (B.r2 zeta delta) =
      B.mul x (B.mul y z) := by
    calc
      B.mul (B.mul eps (B.lam zeta delta)) (B.r2 zeta delta)
          = B.mul eps (B.mul (B.lam zeta delta) (B.r2 zeta delta)) := by rw [B.mul_assoc]
      _ = B.mul eps (B.mul zeta delta) := by rw [B.r2_section zeta delta]
      _ = B.mul (B.mul eps zeta) delta := by rw [← B.mul_assoc eps zeta delta]
      _ = B.mul (B.mul x gamma) delta := by rw [B.r2_section x gamma]
      _ = B.mul x (B.mul gamma delta) := by rw [B.mul_assoc]
      _ = B.mul x (B.mul y z) := by rw [B.r2_section y z]
  have h3 : B.r2 beta z = B.r2 zeta delta := by
    have hEq := hL.trans hR.symm
    rw [hpref] at hEq
    exact B.mul_left_cancel hEq
  calc
    B.braidLeft x y z
        = (B.lam alpha eta, B.r2 alpha eta, B.r2 beta z) := by
          rfl
    _ = (eps, B.lam zeta delta, B.r2 zeta delta) := by rw [h1, h2, h3]
    _ = B.braidRight x y z := by rfl

/-- `λ_x` preserves the circle product up to the second Yang-Baxter component. -/
theorem lam_on_circle (x y z : α) :
    B.lam x (B.mul y z) = B.mul (B.lam x y) (B.lam (B.r2 x y) z) := by
  calc
    B.lam x (B.mul y z)
        = B.lam x (B.add y (B.lam y z)) := by
          conv => lhs; rw [B.mul_eq_add_lam y z]
    _ = B.add (B.lam x y) (B.lam x (B.lam y z)) := B.lam_add x y (B.lam y z)
    _ = B.add (B.lam x y) (B.lam (B.mul x y) z) := by
          conv => lhs; rw [← B.lam_comp x y z]
    _ = B.add (B.lam x y) (B.lam (B.mul (B.lam x y) (B.r2 x y)) z) := by
          conv => lhs; rw [← B.r2_section x y]
    _ = B.add (B.lam x y) (B.lam (B.lam x y) (B.lam (B.r2 x y) z)) := by
          conv => lhs; rw [B.lam_comp (B.lam x y) (B.r2 x y) z]
    _ = B.mul (B.lam x y) (B.lam (B.r2 x y) z) :=
          (B.mul_eq_add_lam (B.lam x y) (B.lam (B.r2 x y) z)).symm

/-- `a ↦ r₂(a, ·)` reverses circle multiplication. -/
theorem r2_anti (x y z : α) :
    B.r2 x (B.mul y z) = B.r2 (B.r2 x y) z := by
  calc
    B.r2 x (B.mul y z)
        = B.mul (B.inv (B.lam x (B.mul y z))) (B.mul x (B.mul y z)) := rfl
    _ = B.mul (B.inv (B.mul (B.lam x y) (B.lam (B.r2 x y) z))) (B.mul x (B.mul y z)) := by
          conv => lhs; rw [B.lam_on_circle x y z]
    _ = B.mul (B.mul (B.inv (B.lam (B.r2 x y) z)) (B.inv (B.lam x y)))
          (B.mul x (B.mul y z)) := by
          conv => lhs; rw [B.inv_mul_mul (B.lam x y) (B.lam (B.r2 x y) z)]
    _ = B.mul (B.mul (B.inv (B.lam (B.r2 x y) z)) (B.inv (B.lam x y)))
          (B.mul (B.mul x y) z) := by
          conv => lhs; rw [← B.mul_assoc x y z]
    _ = B.mul (B.mul (B.inv (B.lam (B.r2 x y) z)) (B.inv (B.lam x y)))
          (B.mul (B.mul (B.lam x y) (B.r2 x y)) z) := by
          conv => lhs; rw [← B.r2_section x y]
    _ = B.mul (B.inv (B.lam (B.r2 x y) z))
          (B.mul (B.inv (B.lam x y)) (B.mul (B.mul (B.lam x y) (B.r2 x y)) z)) :=
          B.mul_assoc _ _ _
    _ = B.mul (B.inv (B.lam (B.r2 x y) z))
          (B.mul (B.mul (B.inv (B.lam x y)) (B.mul (B.lam x y) (B.r2 x y))) z) := by
          conv => lhs; rw [← B.mul_assoc (B.inv (B.lam x y)) (B.mul (B.lam x y) (B.r2 x y)) z]
    _ = B.mul (B.inv (B.lam (B.r2 x y) z))
          (B.mul (B.mul (B.mul (B.inv (B.lam x y)) (B.lam x y)) (B.r2 x y)) z) := by
          conv => lhs; rw [← B.mul_assoc (B.inv (B.lam x y)) (B.lam x y) (B.r2 x y)]
    _ = B.mul (B.inv (B.lam (B.r2 x y) z))
          (B.mul (B.mul B.one (B.r2 x y)) z) := by
          conv => lhs; rw [B.inv_mul (B.lam x y)]
    _ = B.mul (B.inv (B.lam (B.r2 x y) z)) (B.mul (B.r2 x y) z) := by
          conv => lhs; rw [B.one_mul (B.r2 x y)]
    _ = B.r2 (B.r2 x y) z := rfl

theorem r2_one (x : α) : B.r2 x B.one = x := by
  have hlam : B.lam x B.one = B.one := by
    calc
      B.lam x B.one = B.lam x B.zero := by rw [← B.zero_eq_one]
      _ = B.zero := B.lam_zero_right x
      _ = B.one := B.zero_eq_one
  calc
    B.r2 x B.one = B.mul (B.inv (B.lam x B.one)) (B.mul x B.one) := rfl
    _ = B.mul (B.inv B.one) (B.mul x B.one) := by conv => lhs; rw [hlam]
    _ = B.mul (B.inv B.one) x := by conv => lhs; rw [B.mul_one x]
    _ = B.mul B.one x := congrArg (fun t => B.mul t x) B.mulG.inv_one
    _ = x := B.one_mul x

theorem r2_right_inverse (x y : α) : B.r2 (B.r2 x y) (B.inv y) = x := by
  calc
    B.r2 (B.r2 x y) (B.inv y) = B.r2 x (B.mul y (B.inv y)) := (B.r2_anti x y (B.inv y)).symm
    _ = B.r2 x B.one := by conv => lhs; rw [B.mul_inv y]
    _ = x := B.r2_one x

theorem r2_left_inverse (x y : α) : B.r2 (B.r2 x (B.inv y)) y = x := by
  calc
    B.r2 (B.r2 x (B.inv y)) y = B.r2 x (B.mul (B.inv y) y) := (B.r2_anti x (B.inv y) y).symm
    _ = B.r2 x B.one := by conv => lhs; rw [B.inv_mul y]
    _ = x := B.r2_one x

/-- Two-sided inverse of the Guarnieri-Vendramin map. -/
def rInv (u v : α) : α × α :=
  (B.add (B.mul u v) (B.neg u),
   B.mul (B.inv (B.add (B.mul u v) (B.neg u))) (B.mul u v))

theorem r_left_inv (x y : α) : B.rInv (B.r x y).1 (B.r x y).2 = (x, y) := by
  have hx : B.add (B.mul (B.lam x y) (B.r2 x y)) (B.neg (B.lam x y)) = x := by
    calc
      B.add (B.mul (B.lam x y) (B.r2 x y)) (B.neg (B.lam x y))
          = B.add (B.mul x y) (B.neg (B.lam x y)) := by
            conv => lhs; rw [B.r2_section x y]
      _ = B.add (B.add x (B.lam x y)) (B.neg (B.lam x y)) := by
            conv => lhs; rw [B.mul_eq_add_lam x y]
      _ = B.add x (B.add (B.lam x y) (B.neg (B.lam x y))) := by
            conv => lhs; rw [B.add_assoc x (B.lam x y) (B.neg (B.lam x y))]
      _ = B.add x B.zero := by conv => lhs; rw [B.add_neg (B.lam x y)]
      _ = x := B.add_zero x
  have hy : B.mul (B.inv x) (B.mul (B.lam x y) (B.r2 x y)) = y := by
    calc
      B.mul (B.inv x) (B.mul (B.lam x y) (B.r2 x y))
          = B.mul (B.inv x) (B.mul x y) := by conv => lhs; rw [B.r2_section x y]
      _ = B.mul (B.mul (B.inv x) x) y := by
            conv => lhs; rw [← B.mul_assoc (B.inv x) x y]
      _ = B.mul B.one y := by conv => lhs; rw [B.inv_mul x]
      _ = y := B.one_mul y
  calc
    B.rInv (B.r x y).1 (B.r x y).2
        = (B.add (B.mul (B.lam x y) (B.r2 x y)) (B.neg (B.lam x y)),
           B.mul (B.inv (B.add (B.mul (B.lam x y) (B.r2 x y)) (B.neg (B.lam x y))))
             (B.mul (B.lam x y) (B.r2 x y))) := rfl
    _ = (x, B.mul (B.inv x) (B.mul (B.lam x y) (B.r2 x y))) := by rw [hx]
    _ = (x, y) := by rw [hy]

theorem r_right_inv (u v : α) : B.r (B.rInv u v).1 (B.rInv u v).2 = (u, v) := by
  let x := B.add (B.mul u v) (B.neg u)
  have hy : B.mul x (B.mul (B.inv x) (B.mul u v)) = B.mul u v := by
    calc
      B.mul x (B.mul (B.inv x) (B.mul u v))
          = B.mul (B.mul x (B.inv x)) (B.mul u v) := by
            conv => lhs; rw [← B.mul_assoc x (B.inv x) (B.mul u v)]
      _ = B.mul B.one (B.mul u v) := by conv => lhs; rw [B.mul_inv x]
      _ = B.mul u v := B.one_mul _
  have hlam : B.lam x (B.mul (B.inv x) (B.mul u v)) = u := by
    calc
      B.lam x (B.mul (B.inv x) (B.mul u v))
          = B.add (B.neg x) (B.mul x (B.mul (B.inv x) (B.mul u v))) := rfl
      _ = B.add (B.neg x) (B.mul u v) := by conv => lhs; rw [hy]
      _ = B.add (B.neg (B.add (B.mul u v) (B.neg u))) (B.mul u v) := rfl
      _ = B.add (B.add (B.neg (B.neg u)) (B.neg (B.mul u v))) (B.mul u v) := by
            conv => lhs; rw [B.neg_add_eq (B.mul u v) (B.neg u)]
      _ = B.add (B.add u (B.neg (B.mul u v))) (B.mul u v) := by
            conv => lhs; rw [B.neg_neg u]
      _ = B.add u (B.add (B.neg (B.mul u v)) (B.mul u v)) := by
            conv => lhs; rw [B.add_assoc u (B.neg (B.mul u v)) (B.mul u v)]
      _ = B.add u B.zero := by conv => lhs; rw [B.neg_add (B.mul u v)]
      _ = u := B.add_zero u
  have hr2 : B.r2 x (B.mul (B.inv x) (B.mul u v)) = v := by
    calc
      B.r2 x (B.mul (B.inv x) (B.mul u v))
          = B.mul (B.inv (B.lam x (B.mul (B.inv x) (B.mul u v))))
              (B.mul x (B.mul (B.inv x) (B.mul u v))) := rfl
      _ = B.mul (B.inv u) (B.mul u v) := by conv => lhs; rw [hlam, hy]
      _ = B.mul (B.mul (B.inv u) u) v := by
            conv => lhs; rw [← B.mul_assoc (B.inv u) u v]
      _ = B.mul B.one v := by conv => lhs; rw [B.inv_mul u]
      _ = v := B.one_mul v
  calc
    B.r (B.rInv u v).1 (B.rInv u v).2 = (B.lam x (B.mul (B.inv x) (B.mul u v)),
        B.r2 x (B.mul (B.inv x) (B.mul u v))) := rfl
    _ = (u, v) := by rw [hlam, hr2]

/-- `λ_a` is an additive automorphism, with inverse `λ_{a⁻¹}`. -/
theorem lambda_add_auto (a : α) :
    (∀ b c, B.lam a (B.add b c) = B.add (B.lam a b) (B.lam a c)) ∧
    (∀ b, B.lam a (B.lam (B.inv a) b) = b) ∧
    (∀ b, B.lam (B.inv a) (B.lam a b) = b) :=
  ⟨fun b c => B.lam_add a b c, fun b => B.lam_left_inv a b, fun b => B.lam_right_inv a b⟩

/-- Left non-degeneracy is bijectivity of `λ_a`; right non-degeneracy is bijectivity of `a ↦ r₂(a,b)`. -/
def isYbeNondegenerate : Prop :=
    (∀ a b, B.lam a (B.lam (B.inv a) b) = b) ∧
    (∀ a b, B.lam (B.inv a) (B.lam a b) = b) ∧
    (∀ b a, B.r2 (B.r2 a (B.inv b)) b = a) ∧
    (∀ b a, B.r2 (B.r2 a b) (B.inv b) = a) ∧
    (∀ u v, B.r (B.rInv u v).1 (B.rInv u v).2 = (u, v)) ∧
    (∀ x y, B.rInv (B.r x y).1 (B.r x y).2 = (x, y))

theorem ybe_nondegenerate : B.isYbeNondegenerate :=
  ⟨fun a b => B.lam_left_inv a b, fun a b => B.lam_right_inv a b,
   fun b a => B.r2_left_inverse a b, fun b a => B.r2_right_inverse a b,
   fun u v => B.r_right_inv u v, fun x y => B.r_left_inv x y⟩

theorem exists_noninvolutive_of_add_ne (x z : α) (h : B.add x z ≠ B.add z x) :
    ∃ y, B.r (B.r x y).1 (B.r x y).2 ≠ (x, y) := by
  let y0 := B.lam (B.inv x) z
  have hz : B.lam x y0 = z := B.lam_left_inv x z
  refine ⟨y0, ?_⟩
  intro heq
  have hfst : (B.r (B.r x y0).1 (B.r x y0).2).1 = x := by rw [heq]
  rw [B.r_square_fst x y0, hz] at hfst
  exact h ((B.defect_comm x z).mp hfst)

theorem not_involutive_of_add_ne (x z : α) (h : B.add x z ≠ B.add z x) : ¬ B.involutive := by
  intro hInv
  match B.exists_noninvolutive_of_add_ne x z h with
  | ⟨y, hy⟩ => exact hy (hInv x y)

end SkewBrace

/-! ## Trivial skew brace on an arbitrary group -/

theorem trivial_dist {α : Type} (G : GOps α) (a b c : α) :
    G.mul a (G.mul b c) =
      G.mul (G.mul (G.mul a b) (G.inv a)) (G.mul a c) := by
  symm
  calc
    G.mul (G.mul (G.mul a b) (G.inv a)) (G.mul a c)
        = G.mul (G.mul a b) (G.mul (G.inv a) (G.mul a c)) := G.mul_assoc _ _ _
    _ = G.mul (G.mul a b) (G.mul (G.mul (G.inv a) a) c) := by
          conv => lhs; rw [← G.mul_assoc (G.inv a) a c]
    _ = G.mul (G.mul a b) (G.mul G.one c) := by
          conv => lhs; rw [G.inv_mul a]
    _ = G.mul (G.mul a b) c := by
          conv => lhs; rw [G.one_mul c]
    _ = G.mul a (G.mul b c) := G.mul_assoc a b c

def trivialBrace {α : Type} (G : GOps α) : SkewBrace α where
  addG := G
  mulG := G
  dist := trivial_dist G

theorem trivial_lam_id {α : Type} (G : GOps α) (a b : α) :
    (trivialBrace G).lam a b = b := by
  rw [show (trivialBrace G).lam a b = G.mul (G.inv a) (G.mul a b) from rfl]
  rw [← G.mul_assoc (G.inv a) a b, G.inv_mul a, G.one_mul b]

/-! ## Finite non-abelian groups and mixed braces -/

instance : NeZero (6 : Nat) where
  out := by decide

instance : NeZero (8 : Nat) where
  out := by decide


theorem certTriples {n : Nat} (p : Fin n → Fin n → Fin n → Prop)
    [∀ a b c, Decidable (p a b c)]
    (h : allTriples n (fun a b c => decide (p a b c)) = true)
    (a b c : Fin n) : p a b c :=
  of_decide_eq_true (allTriples_spec (fun a b c => decide (p a b c)) h a b c)

theorem certFin {n : Nat} (p : Fin n → Prop) [∀ a, Decidable (p a)]
    (h : allFin n (fun a => decide (p a)) = true) (a : Fin n) : p a :=
  of_decide_eq_true ((allFin_eq_true_iff (fun a => decide (p a))).mp h a)

def s3Mul (a b : Fin 6) : Fin 6 :=
  let s1 := a.val / 3
  let k1 := a.val % 3
  let s2 := b.val / 3
  let k2 := b.val % 3
  let s := if s1 = 0 then s2 else 1 - s2
  let k := if s2 = 0 then (k1 + k2) % 3 else (k2 + 3 - k1) % 3
  Fin.ofNat 6 (s * 3 + k)

def s3Inv (a : Fin 6) : Fin 6 :=
  let s := a.val / 3
  let k := a.val % 3
  if s = 0 then Fin.ofNat 6 ((3 - k) % 3) else a

theorem s3_assoc_ok :
    allTriples 6 (fun a b c => decide (s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c))) = true := by
  decide

theorem s3_one_mul_ok : allFin 6 (fun a => decide (s3Mul 0 a = a)) = true := by decide

theorem s3_mul_one_ok : allFin 6 (fun a => decide (s3Mul a 0 = a)) = true := by decide

theorem s3_inv_mul_ok : allFin 6 (fun a => decide (s3Mul (s3Inv a) a = 0)) = true := by decide

theorem s3_assoc (a b c : Fin 6) : s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) :=
  certTriples _ s3_assoc_ok a b c

theorem s3_one_mul (a : Fin 6) : s3Mul 0 a = a := certFin _ s3_one_mul_ok a

theorem s3_mul_one (a : Fin 6) : s3Mul a 0 = a := certFin _ s3_mul_one_ok a

theorem s3_inv_mul (a : Fin 6) : s3Mul (s3Inv a) a = 0 := certFin _ s3_inv_mul_ok a

def s3Group : GOps (Fin 6) where
  mul := s3Mul
  one := 0
  inv := s3Inv
  mul_assoc := s3_assoc
  one_mul := s3_one_mul
  mul_one := s3_mul_one
  inv_mul := s3_inv_mul

def d4Mul (a b : Fin 8) : Fin 8 :=
  let s1 := a.val / 4
  let k1 := a.val % 4
  let s2 := b.val / 4
  let k2 := b.val % 4
  let s := if s1 = 0 then s2 else 1 - s2
  let k := if s2 = 0 then (k1 + k2) % 4 else (k2 + 4 - k1) % 4
  Fin.ofNat 8 (s * 4 + k)

def d4Inv (a : Fin 8) : Fin 8 :=
  let s := a.val / 4
  let k := a.val % 4
  if s = 0 then Fin.ofNat 8 ((4 - k) % 4) else a

theorem d4_assoc_ok :
    allTriples 8 (fun a b c => decide (d4Mul (d4Mul a b) c = d4Mul a (d4Mul b c))) = true := by
  decide

theorem d4_one_mul_ok : allFin 8 (fun a => decide (d4Mul 0 a = a)) = true := by decide

theorem d4_mul_one_ok : allFin 8 (fun a => decide (d4Mul a 0 = a)) = true := by decide

theorem d4_inv_mul_ok : allFin 8 (fun a => decide (d4Mul (d4Inv a) a = 0)) = true := by decide

theorem d4_assoc (a b c : Fin 8) : d4Mul (d4Mul a b) c = d4Mul a (d4Mul b c) :=
  certTriples _ d4_assoc_ok a b c

theorem d4_one_mul (a : Fin 8) : d4Mul 0 a = a := certFin _ d4_one_mul_ok a

theorem d4_mul_one (a : Fin 8) : d4Mul a 0 = a := certFin _ d4_mul_one_ok a

theorem d4_inv_mul (a : Fin 8) : d4Mul (d4Inv a) a = 0 := certFin _ d4_inv_mul_ok a

def d4Group : GOps (Fin 8) where
  mul := d4Mul
  one := 0
  inv := d4Inv
  mul_assoc := d4_assoc
  one_mul := d4_one_mul
  mul_one := d4_mul_one
  inv_mul := d4_inv_mul

/-- Packed quaternion product `sc * 4 + ic` on the imaginary units. -/
def q8Core (ia ib : Nat) : Nat :=
  match ia, ib with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 3 | 1, 3 => 6
  | 2, 0 => 2 | 2, 1 => 7 | 2, 2 => 4 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 5 | _, _ => 4

def q8Mul (a b : Fin 8) : Fin 8 :=
  let sa := a.val / 4
  let ia := a.val % 4
  let sb := b.val / 4
  let ib := b.val % 4
  let core := q8Core ia ib
  let sc := core / 4
  let ic := core % 4
  Fin.ofNat 8 (((sa + sb + sc) % 2) * 4 + ic)

def q8Inv (a : Fin 8) : Fin 8 :=
  let s := a.val / 4
  let i := a.val % 4
  if i = 0 then a else Fin.ofNat 8 ((1 - s) * 4 + i)

theorem q8_assoc_ok :
    allTriples 8 (fun a b c => decide (q8Mul (q8Mul a b) c = q8Mul a (q8Mul b c))) = true := by
  decide

theorem q8_one_mul_ok : allFin 8 (fun a => decide (q8Mul 0 a = a)) = true := by decide

theorem q8_mul_one_ok : allFin 8 (fun a => decide (q8Mul a 0 = a)) = true := by decide

theorem q8_inv_mul_ok : allFin 8 (fun a => decide (q8Mul (q8Inv a) a = 0)) = true := by decide

theorem q8_assoc (a b c : Fin 8) : q8Mul (q8Mul a b) c = q8Mul a (q8Mul b c) :=
  certTriples _ q8_assoc_ok a b c

theorem q8_one_mul (a : Fin 8) : q8Mul 0 a = a := certFin _ q8_one_mul_ok a

theorem q8_mul_one (a : Fin 8) : q8Mul a 0 = a := certFin _ q8_mul_one_ok a

theorem q8_inv_mul (a : Fin 8) : q8Mul (q8Inv a) a = 0 := certFin _ q8_inv_mul_ok a

def q8Group : GOps (Fin 8) where
  mul := q8Mul
  one := 0
  inv := q8Inv
  mul_assoc := q8_assoc
  one_mul := q8_one_mul
  mul_one := q8_mul_one
  inv_mul := q8_inv_mul

def s3Brace : SkewBrace (Fin 6) := trivialBrace s3Group
def d4Brace : SkewBrace (Fin 8) := trivialBrace d4Group
def q8Brace : SkewBrace (Fin 8) := trivialBrace q8Group
def z6Brace : SkewBrace (Fin 6) := trivialBrace (cycGroup 6)
def z8Brace : SkewBrace (Fin 8) := trivialBrace (cycGroup 8)

theorem s3_noncomm : s3Mul (1 : Fin 6) 3 ≠ s3Mul 3 1 := by decide
theorem d4_noncomm : d4Mul (1 : Fin 8) 4 ≠ d4Mul 4 1 := by decide
theorem q8_noncomm : q8Mul (1 : Fin 8) 2 ≠ q8Mul 2 1 := by decide

theorem s3_brace_nonabelian : ∃ x y : Fin 6, s3Brace.add x y ≠ s3Brace.add y x :=
  ⟨1, 3, by change s3Mul 1 3 ≠ s3Mul 3 1; exact s3_noncomm⟩

theorem d4_brace_nonabelian : ∃ x y : Fin 8, d4Brace.add x y ≠ d4Brace.add y x :=
  ⟨1, 4, by change d4Mul 1 4 ≠ d4Mul 4 1; exact d4_noncomm⟩

theorem q8_brace_nonabelian : ∃ x y : Fin 8, q8Brace.add x y ≠ q8Brace.add y x :=
  ⟨1, 2, by change q8Mul 1 2 ≠ q8Mul 2 1; exact q8_noncomm⟩

theorem s3_lambda_auto :
    (∀ b c, s3Brace.lam (1 : Fin 6) (s3Brace.add b c) =
        s3Brace.add (s3Brace.lam 1 b) (s3Brace.lam 1 c)) ∧
    (∀ b, s3Brace.lam 1 (s3Brace.lam (s3Brace.inv 1) b) = b) ∧
    (∀ b, s3Brace.lam (s3Brace.inv 1) (s3Brace.lam 1 b) = b) :=
  s3Brace.lambda_add_auto 1

theorem d4_lambda_auto :
    (∀ b c, d4Brace.lam (1 : Fin 8) (d4Brace.add b c) =
        d4Brace.add (d4Brace.lam 1 b) (d4Brace.lam 1 c)) ∧
    (∀ b, d4Brace.lam 1 (d4Brace.lam (d4Brace.inv 1) b) = b) ∧
    (∀ b, d4Brace.lam (d4Brace.inv 1) (d4Brace.lam 1 b) = b) :=
  d4Brace.lambda_add_auto 1

theorem q8_lambda_auto :
    (∀ b c, q8Brace.lam (1 : Fin 8) (q8Brace.add b c) =
        q8Brace.add (q8Brace.lam 1 b) (q8Brace.lam 1 c)) ∧
    (∀ b, q8Brace.lam 1 (q8Brace.lam (q8Brace.inv 1) b) = b) ∧
    (∀ b, q8Brace.lam (q8Brace.inv 1) (q8Brace.lam 1 b) = b) :=
  q8Brace.lambda_add_auto 1

theorem s3_ybe (x y z : Fin 6) : s3Brace.braidLeft x y z = s3Brace.braidRight x y z :=
  s3Brace.yang_baxter x y z

theorem d4_ybe (x y z : Fin 8) : d4Brace.braidLeft x y z = d4Brace.braidRight x y z :=
  d4Brace.yang_baxter x y z

theorem q8_ybe (x y z : Fin 8) : q8Brace.braidLeft x y z = q8Brace.braidRight x y z :=
  q8Brace.yang_baxter x y z

theorem s3_nondegenerate : s3Brace.isYbeNondegenerate := s3Brace.ybe_nondegenerate
theorem d4_nondegenerate : d4Brace.isYbeNondegenerate := d4Brace.ybe_nondegenerate
theorem q8_nondegenerate : q8Brace.isYbeNondegenerate := q8Brace.ybe_nondegenerate

theorem s3_not_involutive : ¬ s3Brace.involutive :=
  s3Brace.not_involutive_of_add_ne 1 3 (by change s3Mul 1 3 ≠ s3Mul 3 1; exact s3_noncomm)

theorem d4_not_involutive : ¬ d4Brace.involutive :=
  d4Brace.not_involutive_of_add_ne 1 4 (by change d4Mul 1 4 ≠ d4Mul 4 1; exact d4_noncomm)

theorem q8_not_involutive : ¬ q8Brace.involutive :=
  q8Brace.not_involutive_of_add_ne 1 2 (by change q8Mul 1 2 ≠ q8Mul 2 1; exact q8_noncomm)

theorem s3_commutator_order3 :
    s3Brace.commutator (1 : Fin 6) 3 = 2 ∧ s3Mul 2 2 = 1 ∧ s3Mul 1 2 = 0 := by
  decide

theorem d4_commutator_order2 :
    d4Brace.commutator (1 : Fin 8) 4 = 2 ∧ d4Mul 2 2 = 0 ∧ (2 : Fin 8) ≠ 0 := by
  decide

theorem q8_commutator_order2 :
    q8Brace.commutator (1 : Fin 8) 2 = 4 ∧ q8Mul 4 4 = 0 ∧ (4 : Fin 8) ≠ 0 := by
  decide

theorem z6_additive_abelian : z6Brace.additiveAbelian := fun a b => cycMul_comm 6 a b

theorem z8_additive_abelian : z8Brace.additiveAbelian := fun a b => cycMul_comm 8 a b

theorem z6_involutive : z6Brace.involutive :=
  z6Brace.involutive_iff_additiveAbelian.mpr z6_additive_abelian

theorem z8_involutive : z8Brace.involutive :=
  z8Brace.involutive_iff_additiveAbelian.mpr z8_additive_abelian

theorem z6_commutator_zero (a b : Fin 6) : z6Brace.commutator a b = z6Brace.zero :=
  (z6Brace.commutator_eq_zero_iff a b).mpr (z6_additive_abelian a b)

theorem z8_commutator_zero (a b : Fin 8) : z8Brace.commutator a b = z8Brace.zero :=
  (z8Brace.commutator_eq_zero_iff a b).mpr (z8_additive_abelian a b)

theorem z6_lambda_id (a b : Fin 6) : z6Brace.lam a b = b := trivial_lam_id (cycGroup 6) a b

theorem z8_lambda_id (a b : Fin 8) : z8Brace.lam a b = b := trivial_lam_id (cycGroup 8) a b

def transportMul {n : Nat} [NeZero n] (phi iphi : Fin n → Fin n) (a b : Fin n) : Fin n :=
  phi (cycMul n (iphi a) (iphi b))

def transportInv {n : Nat} [NeZero n] (phi iphi : Fin n → Fin n) (a : Fin n) : Fin n :=
  phi (cycInv n (iphi a))

def transportGroup (n : Nat) [NeZero n] (phi iphi : Fin n → Fin n)
    (hφ : ∀ a, phi (iphi a) = a) (hι : ∀ a, iphi (phi a) = a) : GOps (Fin n) where
  mul := transportMul phi iphi
  one := phi (cycOne n)
  inv := transportInv phi iphi
  mul_assoc := by
    intro a b c
    rw [show transportMul phi iphi (transportMul phi iphi a b) c =
          phi (cycMul n (iphi (transportMul phi iphi a b)) (iphi c)) from rfl]
    rw [show transportMul phi iphi a b = phi (cycMul n (iphi a) (iphi b)) from rfl]
    rw [hι (cycMul n (iphi a) (iphi b))]
    rw [show transportMul phi iphi a (transportMul phi iphi b c) =
          phi (cycMul n (iphi a) (iphi (transportMul phi iphi b c))) from rfl]
    rw [show transportMul phi iphi b c = phi (cycMul n (iphi b) (iphi c)) from rfl]
    rw [hι (cycMul n (iphi b) (iphi c))]
    exact congrArg phi (cycMul_assoc n (iphi a) (iphi b) (iphi c))
  one_mul := by
    intro a
    rw [show transportMul phi iphi (phi (cycOne n)) a =
          phi (cycMul n (iphi (phi (cycOne n))) (iphi a)) from rfl]
    rw [hι (cycOne n), cycOne_mul n (iphi a)]
    exact hφ a
  mul_one := by
    intro a
    rw [show transportMul phi iphi a (phi (cycOne n)) =
          phi (cycMul n (iphi a) (iphi (phi (cycOne n)))) from rfl]
    rw [hι (cycOne n), cycMul_one n (iphi a)]
    exact hφ a
  inv_mul := by
    intro a
    rw [show transportMul phi iphi (transportInv phi iphi a) a =
          phi (cycMul n (iphi (transportInv phi iphi a)) (iphi a)) from rfl]
    rw [show transportInv phi iphi a = phi (cycInv n (iphi a)) from rfl]
    rw [hι (cycInv n (iphi a)), cycInv_mul n (iphi a)]

def s3Phi (a : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (match a.val with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 2 | _ => 5)

def s3Iphi (a : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (match a.val with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | _ => 5)

def d4Phi (a : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (match a.val with
    | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 6 | 6 => 3 | _ => 7)

def d4Iphi (a : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (match a.val with
    | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 1 | 5 => 3 | 6 => 5 | _ => 7)

theorem s3_phi_left_ok : allFin 6 (fun a => decide (s3Phi (s3Iphi a) = a)) = true := by decide
theorem s3_phi_right_ok : allFin 6 (fun a => decide (s3Iphi (s3Phi a) = a)) = true := by decide
theorem d4_phi_left_ok : allFin 8 (fun a => decide (d4Phi (d4Iphi a) = a)) = true := by decide
theorem d4_phi_right_ok : allFin 8 (fun a => decide (d4Iphi (d4Phi a) = a)) = true := by decide

theorem s3_phi_left (a : Fin 6) : s3Phi (s3Iphi a) = a := certFin _ s3_phi_left_ok a
theorem s3_phi_right (a : Fin 6) : s3Iphi (s3Phi a) = a := certFin _ s3_phi_right_ok a
theorem d4_phi_left (a : Fin 8) : d4Phi (d4Iphi a) = a := certFin _ d4_phi_left_ok a
theorem d4_phi_right (a : Fin 8) : d4Iphi (d4Phi a) = a := certFin _ d4_phi_right_ok a

def s3CircGroup : GOps (Fin 6) := transportGroup 6 s3Phi s3Iphi s3_phi_left s3_phi_right
def d4CircGroup : GOps (Fin 8) := transportGroup 8 d4Phi d4Iphi d4_phi_left d4_phi_right

theorem skewS3Z6_dist_ok :
    allTriples 6 (fun a b c => decide (
      s3CircGroup.mul a (s3Group.mul b c) =
        s3Group.mul (s3Group.mul (s3CircGroup.mul a b) (s3Group.inv a)) (s3CircGroup.mul a c))) =
      true := by decide

theorem skewD4Z8_dist_ok :
    allTriples 8 (fun a b c => decide (
      d4CircGroup.mul a (d4Group.mul b c) =
        d4Group.mul (d4Group.mul (d4CircGroup.mul a b) (d4Group.inv a)) (d4CircGroup.mul a c))) =
      true := by decide

theorem skewQ8Z8_dist_ok :
    allTriples 8 (fun a b c => decide (
      cycMul 8 a (q8Mul b c) =
        q8Mul (q8Mul (cycMul 8 a b) (q8Inv a)) (cycMul 8 a c))) = true := by decide

def skewS3Z6 : SkewBrace (Fin 6) where
  addG := s3Group
  mulG := s3CircGroup
  dist := certTriples _ skewS3Z6_dist_ok

def skewD4Z8 : SkewBrace (Fin 8) where
  addG := d4Group
  mulG := d4CircGroup
  dist := certTriples _ skewD4Z8_dist_ok

def skewQ8Z8 : SkewBrace (Fin 8) where
  addG := q8Group
  mulG := cycGroup 8
  dist := certTriples _ skewQ8Z8_dist_ok

theorem skewS3Z6_nonabelian : ∃ x y : Fin 6, skewS3Z6.add x y ≠ skewS3Z6.add y x :=
  ⟨1, 3, by change s3Mul 1 3 ≠ s3Mul 3 1; exact s3_noncomm⟩

theorem skewD4Z8_nonabelian : ∃ x y : Fin 8, skewD4Z8.add x y ≠ skewD4Z8.add y x :=
  ⟨1, 4, by change d4Mul 1 4 ≠ d4Mul 4 1; exact d4_noncomm⟩

theorem skewQ8Z8_nonabelian : ∃ x y : Fin 8, skewQ8Z8.add x y ≠ skewQ8Z8.add y x :=
  ⟨1, 2, by change q8Mul 1 2 ≠ q8Mul 2 1; exact q8_noncomm⟩

theorem skewS3Z6_ybe (x y z : Fin 6) :
    skewS3Z6.braidLeft x y z = skewS3Z6.braidRight x y z := skewS3Z6.yang_baxter x y z

theorem skewD4Z8_ybe (x y z : Fin 8) :
    skewD4Z8.braidLeft x y z = skewD4Z8.braidRight x y z := skewD4Z8.yang_baxter x y z

theorem skewQ8Z8_ybe (x y z : Fin 8) :
    skewQ8Z8.braidLeft x y z = skewQ8Z8.braidRight x y z := skewQ8Z8.yang_baxter x y z

theorem skewS3Z6_not_involutive : ¬ skewS3Z6.involutive :=
  skewS3Z6.not_involutive_of_add_ne 1 3 (by change s3Mul 1 3 ≠ s3Mul 3 1; exact s3_noncomm)

theorem skewD4Z8_not_involutive : ¬ skewD4Z8.involutive :=
  skewD4Z8.not_involutive_of_add_ne 1 4 (by change d4Mul 1 4 ≠ d4Mul 4 1; exact d4_noncomm)

theorem skewQ8Z8_not_involutive : ¬ skewQ8Z8.involutive :=
  skewQ8Z8.not_involutive_of_add_ne 1 2 (by change q8Mul 1 2 ≠ q8Mul 2 1; exact q8_noncomm)

theorem skewS3Z6_lambda_moves : skewS3Z6.lam (1 : Fin 6) 3 = 5 := by decide
theorem skewD4Z8_lambda_moves : skewD4Z8.lam (1 : Fin 8) 4 = 6 := by decide
theorem skewQ8Z8_lambda_moves : skewQ8Z8.lam (1 : Fin 8) 1 = 7 := by decide

theorem skewS3Z6_ops_differ : skewS3Z6.add (1 : Fin 6) 3 ≠ skewS3Z6.mul 1 3 := by decide
theorem skewD4Z8_ops_differ : skewD4Z8.add (1 : Fin 8) 4 ≠ skewD4Z8.mul 1 4 := by decide
theorem skewQ8Z8_ops_differ : skewQ8Z8.add (1 : Fin 8) 1 ≠ skewQ8Z8.mul 1 1 := by decide

/-- Abelian additive group forces `r² = id`; a non-commuting pair forces a non-involutive pair. -/
theorem involutivity_dichotomy :
    (∀ {α : Type} (B : SkewBrace α), B.additiveAbelian → B.involutive) ∧
    (∀ {α : Type} (B : SkewBrace α), (∃ x z, B.add x z ≠ B.add z x) → ¬ B.involutive) ∧
    z6Brace.involutive ∧ z8Brace.involutive ∧
    ¬ s3Brace.involutive ∧ ¬ d4Brace.involutive ∧ ¬ q8Brace.involutive ∧
    ¬ skewS3Z6.involutive ∧ ¬ skewD4Z8.involutive ∧ ¬ skewQ8Z8.involutive :=
  ⟨fun {α} (B : SkewBrace α) h => B.involutive_iff_additiveAbelian.mpr h,
   fun {α} (B : SkewBrace α) h =>
     Exists.elim h (fun x h' => Exists.elim h' (fun z hxz => B.not_involutive_of_add_ne x z hxz)),
   z6_involutive, z8_involutive,
   s3_not_involutive, d4_not_involutive, q8_not_involutive,
   skewS3Z6_not_involutive, skewD4Z8_not_involutive, skewQ8Z8_not_involutive⟩

end SkewBraceTorsion

