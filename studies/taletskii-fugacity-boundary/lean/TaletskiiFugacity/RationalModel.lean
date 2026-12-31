import TaletskiiFugacity.Main

/-!
# A model of the axioms

The rationals, built as a quotient of integer pairs, form an `OrderedField` without
`Classical.choice`. So the axioms are consistent, and the main theorems have
concrete instances.
-/

namespace Taletskii

open CommRing OrderedField

attribute [local instance] intCommRing

/-- Integer fractions with positive denominator. -/
structure Frac where
  num : Int
  den : Int
  pos : 0 < den

theorem int_cancel {a b c : Int} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hc) h

instance fracSetoid : Setoid Frac where
  r x y := x.num * y.den = y.num * x.den
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {x y z} h k => by
      refine int_cancel y.pos ?_
      have e1 : y.den * (x.num * z.den) = x.num * y.den * z.den := by
        ring_in [x.num, y.den, z.den]
      have e2 : y.num * x.den * z.den = y.num * z.den * x.den := by
        ring_in [y.num, x.den, z.den]
      have e3 : z.num * y.den * x.den = y.den * (z.num * x.den) := by
        ring_in [z.num, y.den, x.den]
      rw [e1, h, e2, k, e3] }

/-- The rational numbers. -/
def Rational : Type := Quotient fracSetoid

namespace Rational

def mk (x : Frac) : Rational := Quotient.mk _ x

def fadd (x y : Frac) : Frac := ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.pos y.pos⟩
def fmul (x y : Frac) : Frac := ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.pos y.pos⟩
def fneg (x : Frac) : Frac := ⟨-x.num, x.den, x.pos⟩
def finv (x : Frac) : Frac :=
  if h : 0 < x.num then ⟨x.den, x.num, h⟩
  else if h' : x.num < 0 then ⟨-x.den, -x.num, by omega⟩ else ⟨0, 1, by decide⟩
def fle (x y : Frac) : Prop := x.num * y.den ≤ y.num * x.den

theorem fadd_congr (x y x' y' : Frac) (h : x ≈ x') (k : y ≈ y') : fadd x y ≈ fadd x' y' := by
  have h : x.num * x'.den = x'.num * x.den := h
  have k : y.num * y'.den = y'.num * y.den := k
  show (x.num * y.den + y.num * x.den) * (x'.den * y'.den)
    = (x'.num * y'.den + y'.num * x'.den) * (x.den * y.den)
  have e1 : (x.num * y.den + y.num * x.den) * (x'.den * y'.den) =
      x.num * x'.den * (y.den * y'.den) + y.num * y'.den * (x.den * x'.den) := by
    ring_in [x.num, y.den, y.num, x.den, x'.den, y'.den]
  rw [e1, h, k]
  ring_in [x'.num, y.den, y'.num, x.den, x'.den, y'.den]

theorem fmul_congr (x y x' y' : Frac) (h : x ≈ x') (k : y ≈ y') : fmul x y ≈ fmul x' y' := by
  have h : x.num * x'.den = x'.num * x.den := h
  have k : y.num * y'.den = y'.num * y.den := k
  show x.num * y.num * (x'.den * y'.den) = x'.num * y'.num * (x.den * y.den)
  have e1 : x.num * y.num * (x'.den * y'.den) = x.num * x'.den * (y.num * y'.den) := by
    ring_in [x.num, y.num, x'.den, y'.den]
  rw [e1, h, k]
  ring_in [x'.num, y.den, y'.num, x.den]

theorem fneg_congr (x x' : Frac) (h : x ≈ x') : fneg x ≈ fneg x' := by
  have h : x.num * x'.den = x'.num * x.den := h
  show -x.num * x'.den = -x'.num * x.den
  rw [Int.neg_mul, Int.neg_mul, h]

theorem num_pos_congr {x x' : Frac} (h : x.num * x'.den = x'.num * x.den) (hx : 0 < x.num) :
    0 < x'.num := by
  have h1 := Int.mul_pos hx x'.pos
  rw [h] at h1
  exact Int.pos_of_mul_pos_left h1 x.pos

theorem num_neg_congr {x x' : Frac} (h : x.num * x'.den = x'.num * x.den) (hx : x.num < 0) :
    x'.num < 0 := by
  have h1 := Int.mul_neg_of_neg_of_pos hx x'.pos
  rw [h] at h1
  exact Int.neg_of_mul_neg_left h1 x.pos

theorem finv_congr (x x' : Frac) (h : x ≈ x') : finv x ≈ finv x' := by
  have h : x.num * x'.den = x'.num * x.den := h
  show (finv x).num * (finv x').den = (finv x').num * (finv x).den
  unfold finv
  by_cases h1 : 0 < x.num
  · rw [dite_eq_left h1, dite_eq_left (num_pos_congr h h1)]
    show x.den * x'.num = x'.den * x.num
    rw [Int.mul_comm x.den, ← h, Int.mul_comm]
  · have h1' : ¬ 0 < x'.num := fun q => h1 (num_pos_congr h.symm q)
    rw [dite_eq_right h1, dite_eq_right h1']
    by_cases h2 : x.num < 0
    · rw [dite_eq_left h2, dite_eq_left (num_neg_congr h h2)]
      show -x.den * -x'.num = -x'.den * -x.num
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm x.den, ← h, Int.mul_comm]
    · rw [dite_eq_right h2, dite_eq_right fun q => h2 (num_neg_congr h.symm q)]

theorem finv_mul (x : Frac) (h : x.num ≠ 0) : fmul x (finv x) ≈ ⟨1, 1, by decide⟩ := by
  show (fmul x (finv x)).num * 1 = 1 * (fmul x (finv x)).den
  unfold finv
  by_cases h1 : 0 < x.num
  · rw [dite_eq_left h1]
    show x.num * x.den * 1 = 1 * (x.den * x.num); ring_in [x.num, x.den]
  · rw [dite_eq_right h1, dite_eq_left (show x.num < 0 by omega)]
    show x.num * -x.den * 1 = 1 * (x.den * -x.num); ring_in [x.num, x.den]

theorem fle_mono {x y x' y' : Frac} (h : x ≈ x') (k : y ≈ y') (q : fle x y) : fle x' y' := by
  have h : x.num * x'.den = x'.num * x.den := h
  have k : y.num * y'.den = y'.num * y.den := k
  have q : x.num * y.den ≤ y.num * x.den := q
  have h1 := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt (Int.mul_pos x'.pos y'.pos))
  have e1 : x'.den * y'.den * (x.num * y.den) = x.num * x'.den * (y.den * y'.den) := by
    ring_in [x'.den, y'.den, x.num, y.den]
  have e2 : x'.den * y'.den * (y.num * x.den) = y.num * y'.den * (x.den * x'.den) := by
    ring_in [x'.den, y'.den, y.num, x.den]
  have e3 : x'.num * x.den * (y.den * y'.den) = x.den * y.den * (x'.num * y'.den) := by
    ring_in [x'.num, y'.den, x.den, y.den]
  have e4 : y'.num * y.den * (x.den * x'.den) = x.den * y.den * (y'.num * x'.den) := by
    ring_in [y'.num, x'.den, x.den, y.den]
  rw [e1, e2, h, k, e3, e4] at h1
  exact Int.le_of_mul_le_mul_left h1 (Int.mul_pos x.pos y.pos)

theorem fle_congr (x y x' y' : Frac) (h : x ≈ x') (k : y ≈ y') : fle x y = fle x' y' :=
  propext ⟨fle_mono h k, fle_mono (Setoid.symm h) (Setoid.symm k)⟩

def le (a b : Rational) : Prop := Quotient.lift₂ fle fle_congr a b

instance instZero : Zero Rational := ⟨mk ⟨0, 1, by decide⟩⟩
instance instOne : One Rational := ⟨mk ⟨1, 1, by decide⟩⟩
instance instAdd : Add Rational :=
  ⟨Quotient.lift₂ (fun x y => mk (fadd x y)) fun _ _ _ _ h k => Quotient.sound (fadd_congr _ _ _ _ h k)⟩
instance instMul : Mul Rational :=
  ⟨Quotient.lift₂ (fun x y => mk (fmul x y)) fun _ _ _ _ h k => Quotient.sound (fmul_congr _ _ _ _ h k)⟩
instance instNeg : Neg Rational :=
  ⟨Quotient.lift (fun x => mk (fneg x)) fun _ _ h => Quotient.sound (fneg_congr _ _ h)⟩
instance instInv : Inv Rational :=
  ⟨Quotient.lift (fun x => mk (finv x)) fun _ _ h => Quotient.sound (finv_congr _ _ h)⟩
instance instLE : LE Rational := ⟨le⟩
instance instLT : LT Rational := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

theorem mk_eq {x y : Frac} (h : x.num * y.den = y.num * x.den) : mk x = mk y := Quotient.sound h
theorem mk_le {x y : Frac} : mk x ≤ mk y ↔ x.num * y.den ≤ y.num * x.den := Iff.rfl

/-- The rationals are a model of `OrderedField`. -/
instance instOrderedField : OrderedField Rational where
  add_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    refine mk_eq (x := fadd (fadd x y) z) (y := fadd x (fadd y z)) ?_
    simp only [fadd]
    ring_in [x.num, x.den, y.num, y.den, z.num, z.den]
  add_comm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    refine mk_eq (x := fadd x y) (y := fadd y x) ?_
    simp only [fadd]
    ring_in [x.num, x.den, y.num, y.den]
  add_zero a := by
    induction a using Quotient.ind
    rename_i x
    refine mk_eq (x := fadd x ⟨0, 1, by decide⟩) (y := x) ?_
    simp only [fadd]
    ring_in [x.num, x.den]
  add_neg a := by
    induction a using Quotient.ind
    rename_i x
    refine mk_eq (x := fadd x (fneg x)) (y := ⟨0, 1, by decide⟩) ?_
    simp only [fadd, fneg]
    ring_in [x.num, x.den]
  mul_assoc a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    refine mk_eq (x := fmul (fmul x y) z) (y := fmul x (fmul y z)) ?_
    simp only [fmul]
    ring_in [x.num, x.den, y.num, y.den, z.num, z.den]
  mul_comm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    refine mk_eq (x := fmul x y) (y := fmul y x) ?_
    simp only [fmul]
    ring_in [x.num, x.den, y.num, y.den]
  mul_one a := by
    induction a using Quotient.ind
    rename_i x
    refine mk_eq (x := fmul x ⟨1, 1, by decide⟩) (y := x) ?_
    simp only [fmul]
    ring_in [x.num, x.den]
  mul_add a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    refine mk_eq (x := fmul x (fadd y z)) (y := fadd (fmul x y) (fmul x z)) ?_
    simp only [fmul, fadd]
    ring_in [x.num, x.den, y.num, y.den, z.num, z.den]
  zero_ne_one h := by
    have h1 : mk ⟨1, 1, by decide⟩ ≤ mk ⟨0, 1, by decide⟩ := by
      show (1 : Rational) ≤ 0
      rw [← h]
      exact mk_le.2 (Int.le_refl _)
    exact absurd (mk_le.1 h1) (by decide)
  mul_inv_cancel a := by
    induction a using Quotient.ind
    rename_i x
    intro h
    refine Quotient.sound (finv_mul x fun h0 => h ?_)
    refine mk_eq (x := x) (y := ⟨0, 1, by decide⟩) ?_
    show x.num * 1 = 0 * x.den
    omega
  le_refl a := by
    induction a using Quotient.ind
    exact mk_le.2 (Int.le_refl _)
  le_trans a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    intro h k
    have h1 := Int.mul_le_mul_of_nonneg_left (mk_le.1 h) (Int.le_of_lt z.pos)
    have k1 := Int.mul_le_mul_of_nonneg_left (mk_le.1 k) (Int.le_of_lt x.pos)
    refine mk_le.2 (Int.le_of_mul_le_mul_left (a := y.den) ?_ y.pos)
    have e1 : z.den * (x.num * y.den) = y.den * (x.num * z.den) := by
      ring_in [x.num, y.den, z.den]
    have e2 : z.den * (y.num * x.den) = x.den * (y.num * z.den) := by
      ring_in [y.num, x.den, z.den]
    have e3 : x.den * (z.num * y.den) = y.den * (z.num * x.den) := by
      ring_in [z.num, x.den, y.den]
    rw [e1, e2] at h1
    rw [e3] at k1
    exact Int.le_trans h1 k1
  le_antisymm a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    exact fun h k => mk_eq (Int.le_antisymm (mk_le.1 h) (mk_le.1 k))
  le_total a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    exact Int.le_total (x.num * y.den) (y.num * x.den)
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left a b c := by
    induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
    rename_i x y z
    intro h
    have h1 := Int.mul_le_mul_of_nonneg_left (mk_le.1 h) (Int.le_of_lt (Int.mul_pos z.pos z.pos))
    show (fadd z x).num * (fadd z y).den ≤ (fadd z y).num * (fadd z x).den
    have e1 : (fadd z x).num * (fadd z y).den =
        z.num * z.den * x.den * y.den + z.den * z.den * (x.num * y.den) := by
      simp only [fadd]; ring_in [x.num, x.den, y.num, y.den, z.num, z.den]
    have e2 : (fadd z y).num * (fadd z x).den =
        z.num * z.den * x.den * y.den + z.den * z.den * (y.num * x.den) := by
      simp only [fadd]; ring_in [x.num, x.den, y.num, y.den, z.num, z.den]
    rw [e1, e2]
    exact Int.add_le_add_left h1 _
  mul_nonneg a b := by
    induction a using Quotient.ind; induction b using Quotient.ind
    rename_i x y
    intro h k
    have h1 : 0 * x.den ≤ x.num * 1 := mk_le.1 h
    have k1 : 0 * y.den ≤ y.num * 1 := mk_le.1 k
    show 0 * (x.den * y.den) ≤ x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at *
    exact Int.mul_nonneg h1 k1

end Rational

/-- A concrete base in `ℚ`: `t = 61/50` is universal at unit weight. -/
theorem rational_unit_base (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4) :
    DemandAdmissPoly G r (1 : Rational) * Rational.mk ⟨61, 50, by decide⟩ ^ negCapSum G r ≤
      Rational.mk ⟨61, 50, by decide⟩ ^ posCapSum G r * IndepPolyFull G 1 := by
  refine (unit_exchange_interval_iff ?_).2 ⟨?_, ?_⟩ n G r
  · exact ⟨Rational.mk_le.2 (by decide), fun h => absurd (Rational.mk_le.1 h) (by decide)⟩
  · exact Rational.mk_le.2 (by decide +kernel)
  · exact Rational.mk_le.2 (by decide +kernel)

/-- A concrete fugacity in `ℚ` on the square-root branch: `lam = 11/14`, `t = 6/5`. -/
theorem rational_sqrt_instance (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4)
    (h : posCapSum G r ≤ negCapSum G r) :
    DemandAdmissPoly G r (Rational.mk ⟨11, 14, by decide⟩) ≤
      IndepPolyFull G (Rational.mk ⟨11, 14, by decide⟩) := by
  refine (fugacity_phase_boundary_iff (t := Rational.mk ⟨6, 5, by decide⟩) ?_ ?_
    (Or.inr ⟨?_, ?_⟩)).2 ?_ n G r h
  · exact ⟨Rational.mk_le.2 (by decide), fun h => absurd (Rational.mk_le.1 h) (by decide)⟩
  · exact ⟨Rational.mk_le.2 (by decide), fun h => absurd (Rational.mk_le.1 h) (by decide)⟩
  · exact Rational.mk_eq (by decide +kernel)
  · exact Rational.mk_le.2 (by decide +kernel)
  · exact Rational.mk_le.2 (by decide +kernel)

end Taletskii
