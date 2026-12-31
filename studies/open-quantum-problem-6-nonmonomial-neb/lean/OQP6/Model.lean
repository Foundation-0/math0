import OQP6.CompRing

/-!
# A concrete model `K = ℚ(i)(ω)(ζ₅)` of the hypotheses

`K` is `ℚ(ζ₆₀)` presented as a tower. It is a commutative ring with involution whose Hermitian
forms are anisotropic: `Tr(x * conj x)` is a sum of squares of rationals.
-/

set_option linter.unusedSectionVars false

namespace OQP6
open Lean.Grind

/-- A commutative ring with involution and a `ℚ`-valued "trace" `τ` with
`τ (x * conj x) ≥ 0`, and `= 0` only for `x = 0`. -/
class Tower (R : Type) extends CommRing R where
  cj : R → R
  cj_cj : ∀ a, cj (cj a) = a
  cj_add : ∀ a b, cj (a + b) = cj a + cj b
  cj_mul : ∀ a b, cj (a * b) = cj a * cj b
  τ : R → Rat
  τ_add : ∀ a b, τ (a + b) = τ a + τ b
  τ_nonneg : ∀ a, 0 ≤ τ (a * cj a)
  τ_eq_zero : ∀ a, τ (a * cj a) = 0 → a = 0
  one_ne : (1 : R) ≠ 0

namespace Tower
variable {R : Type} [Tower R]

theorem τ_zero : τ (0 : R) = 0 := by
  have h := τ_add (0 : R) 0
  rw [Semiring.add_zero] at h
  grind
theorem τ_neg (a : R) : τ (-a) = - τ a := by
  have h := τ_add (-a) a
  rw [Ring.neg_add_cancel, τ_zero] at h
  grind
theorem τ_sub (a b : R) : τ (a - b) = τ a - τ b := by
  rw [Ring.sub_eq_add_neg, τ_add, τ_neg]; grind
theorem cj_zero : cj (0 : R) = 0 := by
  have h := cj_add (0 : R) 0
  rw [Semiring.add_zero] at h
  grind
theorem cj_neg (a : R) : cj (-a) = - cj a := by
  have h := cj_add (-a) a
  rw [Ring.neg_add_cancel, cj_zero] at h
  grind
theorem cj_sub (a b : R) : cj (a - b) = cj a - cj b := by
  rw [Ring.sub_eq_add_neg, cj_add, cj_neg]; grind
theorem cj_one : cj (1 : R) = 1 := by
  have h : cj (cj (1 : R) * 1) = cj (cj 1) * cj 1 := cj_mul _ _
  rw [Semiring.mul_one, cj_cj, Semiring.one_mul] at h
  exact h.symm

/-- Every `Tower` ring satisfies the axioms `PDStarRing`. -/
instance : PDStarRing R where
  conj := cj
  conj_conj := cj_cj
  conj_add := cj_add
  conj_mul := cj_mul
  one_ne_zero := one_ne
  definite := by
    have key : ∀ l : List R, 0 ≤ τ (l.foldr (fun a s => a * cj a + s) 0) ∧
        (τ (l.foldr (fun a s => a * cj a + s) 0) = 0 → ∀ a ∈ l, a = 0) := by
      intro l
      induction l with
      | nil => simp [τ_zero]
      | cons a l ih =>
        simp only [List.foldr_cons, τ_add]
        have h1 := τ_nonneg a
        have h2 := ih.1
        refine ⟨by grind, fun h b hb => ?_⟩
        have ha : τ (a * cj a) = 0 := by grind
        have hl : τ (l.foldr (fun a s => a * cj a + s) 0) = 0 := by grind
        rcases List.mem_cons.mp hb with e | hb
        · rw [e]; exact τ_eq_zero a ha
        · exact ih.2 hl b hb
    intro l h
    exact (key l).2 (by rw [h, τ_zero])

end Tower

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind

instance : Tower Rat where
  cj a := a
  cj_cj _ := rfl
  cj_add _ _ := rfl
  cj_mul _ _ := rfl
  τ a := a
  τ_add _ _ := rfl
  τ_nonneg := rat_sq_nonneg
  τ_eq_zero a h := by grind
  one_ne := by decide

open Tower

/-- Adjoin `i` with `i² = -1`, `conj i = -i`. -/
@[ext] structure AdjI (R : Type) where
  a : R
  b : R
deriving DecidableEq

namespace AdjI
variable {R : Type} [Tower R]
instance : Add (AdjI R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (AdjI R) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul (AdjI R) := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
theorem add_def (x y : AdjI R) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem neg_def (x : AdjI R) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem mul_def (x y : AdjI R) :
    x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl

instance : CommRing (AdjI R) := mkCommRing (AdjI R) ⟨0, 0⟩ ⟨1, 0⟩
  (by intro a; ext <;> simp only [add_def] <;> grind)
  (by intro a b; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def] <;> grind)
  (by intro a b; ext <;> simp only [mul_def] <;> grind)
  (by intro a; ext <;> simp only [mul_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def, add_def] <;> grind)
  (by intro a; ext <;> simp only [neg_def, add_def] <;> grind)

theorem zero_def : (0 : AdjI R) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : AdjI R) = ⟨1, 0⟩ := by
  show (⟨0 + 1, 0 + 0⟩ : AdjI R) = _
  congr 1 <;> grind

theorem norm (x : AdjI R) : (x * ⟨cj x.a, -cj x.b⟩ : AdjI R) =
    ⟨x.a * cj x.a + x.b * cj x.b, x.b * cj x.a - x.a * cj x.b⟩ := by
  simp only [mul_def]; congr 1 <;> grind

instance : Tower (AdjI R) where
  cj x := ⟨cj x.a, -cj x.b⟩
  cj_cj x := by ext <;> simp only [cj_neg, cj_cj] <;> grind
  cj_add x y := by ext <;> simp only [add_def, cj_add] <;> grind
  cj_mul x y := by ext <;> simp only [mul_def, cj_add, cj_sub, cj_mul] <;> grind
  τ x := τ x.a
  τ_add x y := τ_add _ _
  τ_nonneg x := by
    rw [norm, τ_add]
    have h1 := τ_nonneg x.a
    have h2 := τ_nonneg x.b
    grind
  τ_eq_zero x h := by
    rw [norm, τ_add] at h
    have h1 := τ_nonneg x.a
    have h2 := τ_nonneg x.b
    ext
    · exact τ_eq_zero _ (by grind)
    · exact τ_eq_zero _ (by grind)
  one_ne h := by
    rw [one_def, zero_def] at h
    exact one_ne (congrArg AdjI.a h)
end AdjI

/-- Adjoin a primitive cube root of unity `ω`, `ω² = -1-ω`, `conj ω = ω²`. -/
@[ext] structure AdjW (R : Type) where
  a : R
  b : R
deriving DecidableEq

namespace AdjW
variable {R : Type} [Tower R]
instance : Add (AdjW R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (AdjW R) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul (AdjW R) :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
theorem add_def (x y : AdjW R) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem neg_def (x : AdjW R) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem mul_def (x y : AdjW R) :
    x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩ := rfl

instance : CommRing (AdjW R) := mkCommRing (AdjW R) ⟨0, 0⟩ ⟨1, 0⟩
  (by intro a; ext <;> simp only [add_def] <;> grind)
  (by intro a b; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def] <;> grind)
  (by intro a b; ext <;> simp only [mul_def] <;> grind)
  (by intro a; ext <;> simp only [mul_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def, add_def] <;> grind)
  (by intro a; ext <;> simp only [neg_def, add_def] <;> grind)

theorem zero_def : (0 : AdjW R) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : AdjW R) = ⟨1, 0⟩ := by
  show (⟨0 + 1, 0 + 0⟩ : AdjW R) = _
  congr 1 <;> grind

/-- `2 Re`-type trace: `τ(a + bω) = 2 τ a - τ b`; `τ(x x̄) = τ|a|² + τ|b|² + τ|a-b|²`. -/
theorem norm (x : AdjW R) :
    τ (x * ⟨cj x.a - cj x.b, -cj x.b⟩ : AdjW R).a + τ (x * ⟨cj x.a - cj x.b, -cj x.b⟩ : AdjW R).a -
      τ (x * ⟨cj x.a - cj x.b, -cj x.b⟩ : AdjW R).b =
    τ (x.a * cj x.a) + τ (x.b * cj x.b) + τ ((x.a - x.b) * cj (x.a - x.b)) := by
  simp only [mul_def, cj_sub]
  rw [← τ_add, ← τ_sub, ← τ_add, ← τ_add]
  congr 1; grind

instance : Tower (AdjW R) where
  cj x := ⟨cj x.a - cj x.b, -cj x.b⟩
  cj_cj x := by ext <;> simp only [cj_neg, cj_sub, cj_cj] <;> grind
  cj_add x y := by ext <;> simp only [add_def, cj_add] <;> grind
  cj_mul x y := by ext <;> simp only [mul_def, cj_add, cj_sub, cj_mul] <;> grind
  τ x := τ x.a + τ x.a - τ x.b
  τ_add x y := by simp only [add_def, τ_add]; grind
  τ_nonneg x := by
    rw [norm]
    have h1 := τ_nonneg x.a
    have h2 := τ_nonneg x.b
    have h3 := τ_nonneg (x.a - x.b)
    grind
  τ_eq_zero x h := by
    rw [norm] at h
    have h1 := τ_nonneg x.a
    have h2 := τ_nonneg x.b
    have h3 := τ_nonneg (x.a - x.b)
    ext
    · exact τ_eq_zero _ (by grind)
    · exact τ_eq_zero _ (by grind)
  one_ne h := by
    rw [one_def, zero_def] at h
    exact one_ne (congrArg AdjW.a h)
end AdjW

/-- Adjoin a primitive fifth root of unity `ζ`, `ζ⁴ = -1-ζ-ζ²-ζ³`, `conj ζ = ζ⁴`. -/
@[ext] structure AdjZ (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq

namespace AdjZ
variable {R : Type} [Tower R]
instance : Add (AdjZ R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg (AdjZ R) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Mul (AdjZ R) := ⟨fun x y =>
  ⟨x.a * y.a + x.c * y.d + x.d * y.c - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.b + x.b * y.a + x.d * y.d - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.c + x.b * y.b + x.c * y.a - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a - (x.b * y.d + x.c * y.c + x.d * y.b)⟩⟩
theorem add_def (x y : AdjZ R) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
theorem neg_def (x : AdjZ R) : -x = ⟨-x.a, -x.b, -x.c, -x.d⟩ := rfl
theorem mul_def (x y : AdjZ R) : x * y =
  ⟨x.a * y.a + x.c * y.d + x.d * y.c - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.b + x.b * y.a + x.d * y.d - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.c + x.b * y.b + x.c * y.a - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a - (x.b * y.d + x.c * y.c + x.d * y.b)⟩ := rfl

instance : CommRing (AdjZ R) := mkCommRing (AdjZ R) ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩
  (by intro a; ext <;> simp only [add_def] <;> grind)
  (by intro a b; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def] <;> grind)
  (by intro a b; ext <;> simp only [mul_def] <;> grind)
  (by intro a; ext <;> simp only [mul_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def, add_def] <;> grind)
  (by intro a; ext <;> simp only [neg_def, add_def] <;> grind)

theorem zero_def : (0 : AdjZ R) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : AdjZ R) = ⟨1, 0, 0, 0⟩ := by
  show (⟨0 + 1, 0 + 0, 0 + 0, 0 + 0⟩ : AdjZ R) = _
  congr 1 <;> grind

/-- The conjugate `a + b ζ⁴ + c ζ³ + d ζ²`. -/
def bar (x : AdjZ R) : AdjZ R :=
  ⟨cj x.a - cj x.b, -cj x.b, cj x.d - cj x.b, cj x.c - cj x.b⟩

/-- `τ(a+bζ+cζ²+dζ³) = 4τa - τb - τc - τd` is the trace form. -/
def t (x : AdjZ R) : Rat := τ x.a + τ x.a + τ x.a + τ x.a - τ x.b - τ x.c - τ x.d

theorem norm (x : AdjZ R) : t (x * bar x) =
    τ (x.a * cj x.a) + τ (x.b * cj x.b) + τ (x.c * cj x.c) + τ (x.d * cj x.d) +
    τ ((x.a - x.b) * cj (x.a - x.b)) + τ ((x.a - x.c) * cj (x.a - x.c)) +
    τ ((x.a - x.d) * cj (x.a - x.d)) + τ ((x.b - x.c) * cj (x.b - x.c)) +
    τ ((x.b - x.d) * cj (x.b - x.d)) + τ ((x.c - x.d) * cj (x.c - x.d)) := by
  simp only [t, bar, mul_def, cj_sub]
  simp only [← τ_add, ← τ_sub]
  congr 1; grind

instance : Tower (AdjZ R) where
  cj := bar
  cj_cj x := by ext <;> simp only [bar, cj_neg, cj_sub, cj_cj] <;> grind
  cj_add x y := by ext <;> simp only [bar, add_def, cj_add] <;> grind
  cj_mul x y := by ext <;> simp only [bar, mul_def, cj_add, cj_sub, cj_mul] <;> grind
  τ := t
  τ_add x y := by simp only [t, add_def, τ_add]; grind
  τ_nonneg x := by
    rw [norm]
    have h1 := τ_nonneg x.a
    have h2 := τ_nonneg x.b
    have h3 := τ_nonneg x.c
    have h4 := τ_nonneg x.d
    have h5 := τ_nonneg (x.a - x.b)
    have h6 := τ_nonneg (x.a - x.c)
    have h7 := τ_nonneg (x.a - x.d)
    have h8 := τ_nonneg (x.b - x.c)
    have h9 := τ_nonneg (x.b - x.d)
    have h10 := τ_nonneg (x.c - x.d)
    grind
  τ_eq_zero x h := by
    rw [norm] at h
    have h1 := τ_nonneg x.a
    have h2 := τ_nonneg x.b
    have h3 := τ_nonneg x.c
    have h4 := τ_nonneg x.d
    have h5 := τ_nonneg (x.a - x.b)
    have h6 := τ_nonneg (x.a - x.c)
    have h7 := τ_nonneg (x.a - x.d)
    have h8 := τ_nonneg (x.b - x.c)
    have h9 := τ_nonneg (x.b - x.d)
    have h10 := τ_nonneg (x.c - x.d)
    ext
    · exact τ_eq_zero _ (by grind)
    · exact τ_eq_zero _ (by grind)
    · exact τ_eq_zero _ (by grind)
    · exact τ_eq_zero _ (by grind)
  one_ne h := by
    rw [one_def, zero_def] at h
    exact one_ne (congrArg AdjZ.a h)
end AdjZ

/-- `K = ℚ(i)(ω)(ζ₅)`. -/
abbrev K := AdjZ (AdjW (AdjI Rat))

end OQP6
