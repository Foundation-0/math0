import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# `D₄`-invariant `3 × 3` stencils

A stencil is a weight table on `Fin 3 × Fin 3`; position `(i, j)` stands for the lattice offset
`(i - 1, j - 1) ∈ {-1, 0, 1}²`. It acts on fields over `R × R`, where `R` is any commutative ring
(`ℤ` for the infinite lattice, `ZMod N` for the periodic one).

`D₄` is Mathlib's `DihedralGroup 4`, acting on offsets by the quarter turn `(x, y) ↦ (-y, x)` and the
axis reflection `(x, y) ↦ (-x, y)`.
-/

namespace LaplacianPrecession

/-- Positions in a `3 × 3` stencil. -/
abbrev Pos := Fin 3 × Fin 3

/-- Weight tables. -/
abbrev Stencil := Pos → ℝ

/-! ### The group action -/

/-- The quarter turn `(x, y) ↦ (-y, x)` on positions. -/
def rotPos : Equiv.Perm Pos where
  toFun d := (d.2.rev, d.1)
  invFun d := (d.2, d.1.rev)
  left_inv d := by simp
  right_inv d := by simp

/-- The axis reflection `(x, y) ↦ (-x, y)` on positions. -/
def reflPos : Equiv.Perm Pos where
  toFun d := (d.1.rev, d.2)
  invFun d := (d.1.rev, d.2)
  left_inv d := by simp
  right_inv d := by simp

/-- The action of `D₄` on the nine positions. -/
def d4Pos : DihedralGroup 4 →* Equiv.Perm Pos where
  toFun
    | .r i => rotPos ^ i.val
    | .sr i => reflPos * rotPos ^ i.val
  map_one' := by decide
  map_mul' := by decide

theorem d4Pos_injective : Function.Injective d4Pos := by decide

section Lattice

variable {R : Type*} [CommRing R]

/-- The lattice offset of a position. -/
def offset (R : Type*) [CommRing R] (d : Pos) : R × R := ((d.1.val : R) - 1, (d.2.val : R) - 1)

/-- The quarter turn on lattice points. -/
def rotPt (p : R × R) : R × R := (-p.2, p.1)

/-- The axis reflection on lattice points. -/
def reflPt (p : R × R) : R × R := (-p.1, p.2)

/-- The action of `D₄` on lattice points. -/
def d4Pt : DihedralGroup 4 → R × R → R × R
  | .r i => rotPt^[i.val]
  | .sr i => reflPt ∘ rotPt^[i.val]

theorem d4Pt_one (p : R × R) : d4Pt 1 p = p := by
  rw [DihedralGroup.one_def]; rfl

theorem d4Pt_mul (g h : DihedralGroup 4) (p : R × R) : d4Pt (g * h) p = d4Pt g (d4Pt h p) := by
  have ha : ∀ i j : ZMod 4, (i + j).val = (i.val + j.val) % 4 := by decide
  have hs : ∀ i j : ZMod 4, (j - i).val = (j.val + 3 * i.val) % 4 := by decide
  rcases g with i | i <;> rcases h with j | j <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, d4Pt, ha, hs] <;>
    fin_cases i <;> fin_cases j <;>
    simp [rotPt, reflPt, ZMod.val, Function.iterate_succ]

theorem d4Pt_add (g : DihedralGroup 4) (p q : R × R) : d4Pt g (p + q) = d4Pt g p + d4Pt g q := by
  have hr : ∀ (n : ℕ) (p q : R × R), rotPt^[n] (p + q) = rotPt^[n] p + rotPt^[n] q := by
    intro n
    induction n with
    | zero => intro p q; rfl
    | succ n ih =>
      intro p q
      have : rotPt (p + q) = rotPt p + rotPt q := by
        ext <;> simp [rotPt, add_comm]
      simp [Function.iterate_succ, this, ih]
  rcases g with i | i
  · exact hr _ p q
  · change reflPt _ = reflPt _ + reflPt _
    rw [hr]
    ext <;> simp [reflPt, add_comm]

theorem offset_rotPos (d : Pos) : offset R (rotPos d) = rotPt (offset R d) := by
  obtain ⟨i, j⟩ := d
  fin_cases i <;> fin_cases j <;> simp [offset, rotPos, rotPt, Fin.rev] <;> norm_num

theorem offset_reflPos (d : Pos) : offset R (reflPos d) = reflPt (offset R d) := by
  obtain ⟨i, j⟩ := d
  fin_cases i <;> fin_cases j <;> simp [offset, reflPos, reflPt, Fin.rev] <;> norm_num

/-- The two actions agree through `offset`. -/
theorem offset_d4Pos (g : DihedralGroup 4) (d : Pos) :
    offset R (d4Pos g d) = d4Pt g (offset R d) := by
  have hr : ∀ (n : ℕ) (d : Pos), offset R ((rotPos ^ n) d) = rotPt^[n] (offset R d) := by
    intro n d
    rw [← Equiv.Perm.iterate_eq_pow]
    exact (Function.Semiconj.iterate_right (f := offset R) (ga := rotPos) (gb := rotPt)
      offset_rotPos n) d
  rcases g with i | i
  · exact hr _ d
  · change offset R (reflPos ((rotPos ^ i.val) d)) = reflPt _
    rw [offset_reflPos, hr]

theorem offset_int_injective : Function.Injective (offset ℤ) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  simp only [offset, Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- The finite-difference operator of a stencil, on fields with values in a real vector space. -/
def stencilOp {A : Type*} [AddCommMonoid A] [Module ℝ A] (W : Stencil) (u : R × R → A)
    (x : R × R) : A :=
  ∑ d, W d • u (x + offset R d)

end Lattice

/-! ### Classification -/

/-- Invariance of a weight table under all eight elements of `D₄`. -/
def D4Invariant (W : Stencil) : Prop := ∀ g d, W (d4Pos g d) = W d

/-- Centre weight `c`, edge weight `wo`, corner weight `wd`. -/
def stencil (c wo wd : ℝ) : Stencil := fun d =>
  if d = (1, 1) then c else if d.1 = 1 ∨ d.2 = 1 then wo else wd

/-- The nine entries of `stencil c wo wd`. -/
theorem stencil_eq (c wo wd : ℝ) (W : Stencil) :
    W = stencil c wo wd ↔
      W (1, 1) = c ∧
      (W (0, 1) = wo ∧ W (2, 1) = wo ∧ W (1, 0) = wo ∧ W (1, 2) = wo) ∧
      (W (0, 0) = wd ∧ W (0, 2) = wd ∧ W (2, 0) = wd ∧ W (2, 2) = wd) := by
  constructor
  · rintro rfl
    simp [stencil]
  · rintro ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8, h9⟩
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [stencil, *]

/-- Invariance under the two generators is enough. -/
theorem d4Invariant_iff_generators (W : Stencil) :
    D4Invariant W ↔ (∀ d, W (rotPos d) = W d) ∧ ∀ d, W (reflPos d) = W d := by
  constructor
  · intro h
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have := h (.r 1) d
      rwa [show d4Pos (.r 1) = rotPos by decide] at this
    · have := h (.sr 0) d
      rwa [show d4Pos (.sr 0) = reflPos by decide] at this
  · rintro ⟨h1, h2⟩ g d
    have hr : ∀ (n : ℕ) (d : Pos), W ((rotPos ^ n) d) = W d := by
      intro n
      induction n with
      | zero => intro d; rfl
      | succ n ih => intro d; rw [pow_succ, Equiv.Perm.mul_apply, ih, h1]
    rcases g with i | i
    · exact hr _ d
    · exact (h2 _).trans (hr _ d)

theorem stencil_invariant (c wo wd : ℝ) : D4Invariant (stencil c wo wd) := by
  rw [d4Invariant_iff_generators]
  constructor <;> rintro ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [stencil, rotPos, reflPos, Fin.rev]

/-- **Classification.** A `3 × 3` weight table is `D₄`-invariant iff it is given by a centre, an edge
and a corner weight, and these three numbers are unique. -/
theorem d4_stencil_classification (W : Stencil) :
    D4Invariant W ↔ ∃! p : ℝ × ℝ × ℝ, W = stencil p.1 p.2.1 p.2.2 := by
  constructor
  · intro h
    have h1 := (d4Invariant_iff_generators W).1 h
    refine ⟨(W (1, 1), W (0, 1), W (0, 0)), ?_, ?_⟩
    · have a1 : W (1, 0) = W (0, 1) := h1.1 (0, 1)
      have a2 : W (2, 1) = W (1, 0) := h1.1 (1, 0)
      have a3 : W (1, 2) = W (2, 1) := h1.1 (2, 1)
      have b1 : W (2, 0) = W (0, 0) := h1.1 (0, 0)
      have b2 : W (2, 2) = W (2, 0) := h1.1 (2, 0)
      have b3 : W (0, 2) = W (2, 2) := h1.1 (2, 2)
      refine (stencil_eq _ _ _ W).2 ⟨rfl, ⟨rfl, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩ <;> simp only [*]
    · rintro ⟨c, wo, wd⟩ hW
      obtain ⟨h1, h2, h3⟩ := (stencil_eq _ _ _ W).1 hW
      simp only [h1, h2.1, h3.1]
  · rintro ⟨p, hp, -⟩
    rw [hp]
    exact stencil_invariant _ _ _

/-- The space of `D₄`-invariant weight tables. -/
def d4Invariants : Submodule ℝ Stencil where
  carrier := {W | D4Invariant W}
  add_mem' ha hb g d := by simp only [Pi.add_apply, ha g d, hb g d]
  zero_mem' _ _ := rfl
  smul_mem' a W h g d := by simp only [Pi.smul_apply, h g d]

/-- Invariant weight tables are parametrised linearly by the three weights. -/
def d4InvariantsEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] d4Invariants where
  toFun p := ⟨stencil (p 0) (p 1) (p 2), stencil_invariant _ _ _⟩
  map_add' p q := by
    ext d
    simp only [stencil, Pi.add_apply, Submodule.coe_add]
    split_ifs <;> rfl
  map_smul' a p := by
    ext d
    simp only [stencil, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl
  invFun W := ![W.1 (1, 1), W.1 (0, 1), W.1 (0, 0)]
  left_inv p := by
    ext i
    fin_cases i <;> simp [stencil]
  right_inv W := by
    obtain ⟨p, hp, -⟩ := (d4_stencil_classification W.1).1 W.2
    ext d
    simp only [hp]
    simp [stencil]

/-- The invariant weight tables form a space of dimension exactly three. -/
theorem finrank_d4Invariants : Module.finrank ℝ d4Invariants = 3 := by
  rw [← d4InvariantsEquiv.finrank_eq, Module.finrank_fin_fun]

/-- **Equivariance of the operator.** The finite-difference operator commutes with the action of `D₄`
on fields over `ℤ²` iff its weight table is invariant. -/
theorem stencilOp_equivariant_iff (W : Stencil) :
    (∀ (g : DihedralGroup 4) (u : ℤ × ℤ → ℝ),
      stencilOp W (u ∘ d4Pt g) = stencilOp W u ∘ d4Pt g) ↔ D4Invariant W := by
  constructor
  · intro h g d
    have := congrFun (h g (fun p => if p = offset ℤ (d4Pos g d) then 1 else 0)) 0
    have h0 : d4Pt g (0 : ℤ × ℤ) = 0 := by
      have := d4Pt_add g (0 : ℤ × ℤ) 0
      simpa using this
    simp only [stencilOp, Function.comp_apply, zero_add, h0, ← offset_d4Pos,
      offset_int_injective.eq_iff, (d4Pos g).injective.eq_iff, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this.symm
  · intro h g u
    funext x
    simp only [stencilOp, Function.comp_apply, d4Pt_add, ← offset_d4Pos]
    exact Fintype.sum_equiv (d4Pos g) _ _ fun d => by rw [h g d]

/-! ### Annihilation of constants -/

section Constants

variable {R : Type*} [CommRing R]

/-- **Constant fields.** The operator with weights `(c, wo, wd)` kills constant fields iff
`c + 4 wo + 4 wd = 0`. -/
theorem d4_zero_sum_stencil (c wo wd : ℝ) :
    (∀ (a : ℝ) (x : R × R), stencilOp (stencil c wo wd) (fun _ => a) x = 0) ↔
      c + 4 * wo + 4 * wd = 0 := by
  have key : ∀ (a : ℝ) (x : R × R),
      stencilOp (stencil c wo wd) (fun _ => a) x = (c + 4 * wo + 4 * wd) * a := by
    intro a x
    simp [stencilOp, stencil, Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  constructor
  · intro h
    simpa [key] using h 1 0
  · intro h a x
    rw [key, h, zero_mul]

end Constants

/-- The zero-sum stencil with edge weight `wo` and corner weight `wd`. -/
def lap (wo wd : ℝ) : Stencil := stencil (-4 * wo - 4 * wd) wo wd

/-- The invariant weight tables that kill constants. -/
def d4ZeroSum : Submodule ℝ Stencil where
  carrier := {W | D4Invariant W ∧ ∑ d, W d = 0}
  add_mem' ha hb := ⟨d4Invariants.add_mem ha.1 hb.1, by
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨d4Invariants.zero_mem, by simp⟩
  smul_mem' a W h := ⟨d4Invariants.smul_mem a h.1, by
    simp only [Pi.smul_apply, ← Finset.smul_sum, h.2, smul_zero]⟩

theorem sum_stencil (c wo wd : ℝ) : ∑ d, stencil c wo wd d = c + 4 * wo + 4 * wd := by
  simp [stencil, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

theorem lap_mem (wo wd : ℝ) : lap wo wd ∈ d4ZeroSum :=
  ⟨stencil_invariant _ _ _, by rw [lap, sum_stencil]; ring⟩

/-- Invariant tables that kill constants are parametrised linearly by `(wo, wd)`. -/
def d4ZeroSumEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] d4ZeroSum where
  toFun p := ⟨lap (p 0) (p 1), lap_mem _ _⟩
  map_add' p q := by
    ext d
    simp only [lap, stencil, Pi.add_apply, Submodule.coe_add]
    split_ifs <;> ring
  map_smul' a p := by
    ext d
    simp only [lap, stencil, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun W := ![W.1 (0, 1), W.1 (0, 0)]
  left_inv p := by
    ext i
    fin_cases i <;> simp [lap, stencil]
  right_inv W := by
    obtain ⟨p, hp, -⟩ := (d4_stencil_classification W.1).1 W.2.1
    have hs := W.2.2
    rw [hp, sum_stencil] at hs
    have hc : p.1 = -4 * p.2.1 - 4 * p.2.2 := by linarith
    ext d
    simp only [hp]
    simp [lap, stencil, hc]

/-- Killing constants leaves a two-dimensional space. -/
theorem finrank_d4ZeroSum : Module.finrank ℝ d4ZeroSum = 2 := by
  rw [← d4ZeroSumEquiv.finrank_eq, Module.finrank_fin_fun]

/-- **Normal form.** If `wo + 2 wd ≠ 0`, the stencil is an overall scale times a member of the
one-parameter normalised family `wo' + 2 wd' = 1`, in exactly one way. -/
theorem zero_sum_normal_form {wo wd : ℝ} (h : wo + 2 * wd ≠ 0) :
    ∃! p : ℝ × ℝ, lap wo wd = p.1 • lap (1 - 2 * p.2) p.2 := by
  have entries : ∀ g w : ℝ, lap wo wd = g • lap (1 - 2 * w) w ↔
      wo = g * (1 - 2 * w) ∧ wd = g * w := by
    intro g w
    constructor
    · intro e
      have e1 := congrFun e (0, 1)
      have e2 := congrFun e (0, 0)
      simpa [lap, stencil] using And.intro e1 e2
    · rintro ⟨rfl, rfl⟩
      funext d
      simp only [lap, stencil, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
  refine ⟨(wo + 2 * wd, wd / (wo + 2 * wd)), ?_, ?_⟩
  · refine (entries _ _).2 ⟨?_, ?_⟩
    · field_simp
      ring
    · exact (mul_div_cancel₀ _ h).symm
  · rintro ⟨g, w⟩ hg
    obtain ⟨h1, h2⟩ := (entries g w).1 hg
    have hgv : g = wo + 2 * wd := by rw [h1, h2]; ring
    refine Prod.ext hgv ((eq_div_iff h).2 ?_)
    rw [← hgv, h2, mul_comm]

end LaplacianPrecession
