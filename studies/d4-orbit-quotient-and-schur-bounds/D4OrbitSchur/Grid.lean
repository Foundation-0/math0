import Mathlib

/-!
# The dihedral group `D₄` acting on the `8 × 8` grid

Explicit action, fixed-point counts of all eight elements, Burnside count, and the
partition into exactly ten orbits (four of size `4`, six of size `8`).
-/

namespace D4OrbitSchur

open MulAction DihedralGroup

/-- The dihedral group of order `8`. -/
abbrev D4 := DihedralGroup 4

/-- The `64` cells of the board. -/
abbrev Grid := Fin 8 × Fin 8

/-- Quarter turn `(i, j) ↦ (j, 7 - i)`. -/
def quarter (p : Grid) : Grid := (p.2, p.1.rev)

/-- Axis mirror `(i, j) ↦ (i, 7 - j)`. -/
def mirror (p : Grid) : Grid := (p.1, p.2.rev)

/-- `r k` is the `k`-fold quarter turn, `sr k` is that followed by the mirror. -/
def gridAct : D4 → Grid → Grid
  | r k, p => quarter^[k.val] p
  | sr k, p => mirror (quarter^[k.val] p)

instance : MulAction D4 Grid where
  smul := gridAct
  one_smul := by
    change ∀ p, gridAct 1 p = p
    decide +kernel
  mul_smul := by
    change ∀ g h p, gridAct (g * h) p = gridAct g (gridAct h p)
    decide +kernel

/-- Closed coordinate form of all eight symmetries. -/
theorem grid_action_formulas (i j : Fin 8) :
    (r 0 : D4) • (i, j) = (i, j) ∧ (r 1 : D4) • (i, j) = (j, i.rev) ∧
    (r 2 : D4) • (i, j) = (i.rev, j.rev) ∧ (r 3 : D4) • (i, j) = (j.rev, i) ∧
    (sr 0 : D4) • (i, j) = (i, j.rev) ∧ (sr 1 : D4) • (i, j) = (j, i) ∧
    (sr 2 : D4) • (i, j) = (i.rev, j) ∧ (sr 3 : D4) • (i, j) = (j.rev, i.rev) := by
  revert i j
  decide +kernel

/-- The action is faithful: only the identity fixes every cell. -/
theorem grid_action_faithful (g : D4) (h : ∀ p : Grid, g • p = p) : g = 1 := by
  revert g
  decide +kernel

/-- Exact number of fixed cells of each group element. -/
def fixCount : D4 → ℕ
  | r k => if k = 0 then 64 else 0
  | sr k => if k = 1 ∨ k = 3 then 8 else 0

theorem card_filter_fixed (g : D4) :
    (Finset.univ.filter fun p : Grid => g • p = p).card = fixCount g := by
  revert g
  decide +kernel

theorem card_fixedBy (g : D4) : Fintype.card (fixedBy Grid g) = fixCount g := by
  rw [← card_filter_fixed, Fintype.card_subtype]
  rfl

/-- The eight fixed-point counts `64, 0, 0, 0, 0, 0, 8, 8`. -/
theorem fixed_point_counts :
    Fintype.card (fixedBy Grid (r 0 : D4)) = 64 ∧ Fintype.card (fixedBy Grid (r 1 : D4)) = 0 ∧
    Fintype.card (fixedBy Grid (r 2 : D4)) = 0 ∧ Fintype.card (fixedBy Grid (r 3 : D4)) = 0 ∧
    Fintype.card (fixedBy Grid (sr 0 : D4)) = 0 ∧ Fintype.card (fixedBy Grid (sr 2 : D4)) = 0 ∧
    Fintype.card (fixedBy Grid (sr 1 : D4)) = 8 ∧ Fintype.card (fixedBy Grid (sr 3 : D4)) = 8 := by
  simp only [card_fixedBy]
  decide

theorem sum_fixed_points : ∑ g : D4, Fintype.card (fixedBy Grid g) = 80 := by
  simp only [card_fixedBy]
  decide

/-! ### The ten orbits -/

/-- Orbit label: fold the cell into the triangle `0 ≤ lo ≤ hi ≤ 3`. Labels `0..3` are the
diagonal cells `(a, a)`; labels `4..9` are `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`. -/
def orbitIdx (p : Grid) : Fin 10 :=
  let a := min p.1.val p.1.rev.val
  let b := min p.2.val p.2.rev.val
  match min a b, max a b with
  | 0, 0 => 0 | 1, 1 => 1 | 2, 2 => 2 | 3, 3 => 3
  | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 6 | 1, 2 => 7 | 1, 3 => 8 | _, _ => 9

/-- Canonical representative of each orbit. -/
def orbitRep : Fin 10 → Grid :=
  ![(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Exact orbit sizes. -/
def orbitSize : Fin 10 → ℕ := ![4, 4, 4, 4, 8, 8, 8, 8, 8, 8]

theorem orbitIdx_smul (g : D4) (p : Grid) : orbitIdx (g • p) = orbitIdx p := by
  revert g p
  decide +kernel

theorem orbitIdx_rep (k : Fin 10) : orbitIdx (orbitRep k) = k := by
  revert k
  decide +kernel

theorem exists_smul_rep (p : Grid) : ∃ g : D4, g • orbitRep (orbitIdx p) = p := by
  revert p
  decide +kernel

/-- `orbitIdx` separates exactly the `D₄`-orbits. -/
theorem orbitIdx_eq_iff (p q : Grid) : orbitIdx p = orbitIdx q ↔ ∃ g : D4, g • q = p := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_smul_rep p
    obtain ⟨k, hk⟩ := exists_smul_rep q
    refine ⟨g * k⁻¹, ?_⟩
    rw [mul_smul, ← hg, h]
    congr 1
    rw [inv_smul_eq_iff, hk]
  · rintro ⟨g, rfl⟩
    exact orbitIdx_smul g q

/-- The orbit quotient is in explicit bijection with `Fin 10`. -/
def orbitEquiv : Quotient (orbitRel D4 Grid) ≃ Fin 10 where
  toFun := Quotient.lift orbitIdx fun p q h => (orbitIdx_eq_iff p q).2 (orbitRel_apply.1 h)
  invFun k := Quotient.mk _ (orbitRep k)
  left_inv := by
    rintro ⟨p⟩
    exact Quotient.sound (orbitRel_apply.2 ((orbitIdx_eq_iff _ _).1 (orbitIdx_rep _)))
  right_inv k := orbitIdx_rep k

/-- **Exactly ten orbits.** -/
theorem card_orbit_quotient : Nat.card (Quotient (orbitRel D4 Grid)) = 10 := by
  rw [Nat.card_congr orbitEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Size of every orbit fibre. -/
theorem card_orbit_fibre (k : Fin 10) :
    (Finset.univ.filter fun p : Grid => orbitIdx p = k).card = orbitSize k := by
  revert k
  decide +kernel

/-- Size of the orbit through every canonical representative. -/
theorem card_orbit (k : Fin 10) : Nat.card (orbit D4 (orbitRep k)) = orbitSize k := by
  rw [← card_orbit_fibre, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  rw [mem_orbit_iff, ← orbitIdx_eq_iff, orbitIdx_rep]

/-- Four orbits of size `4`, six of size `8`, and `4 · 4 + 6 · 8 = 64`. -/
theorem orbit_size_census :
    (Finset.univ.filter fun k => orbitSize k = 4).card = 4 ∧
    (Finset.univ.filter fun k => orbitSize k = 8).card = 6 ∧
    ∑ k, orbitSize k = 64 ∧ 4 * 4 + 6 * 8 = Fintype.card Grid := by
  decide +kernel

/-- **Burnside count**, using Mathlib's orbit-counting lemma (independent of `orbitIdx`). -/
theorem burnside_count :
    (∑ g : D4, (Fintype.card (fixedBy Grid g) : ℚ)) / 8 = 10 ∧
    (64 + 0 + 0 + 0 + 0 + 0 + 8 + 8 : ℚ) / 8 = 10 ∧
    ∑ g : D4, Fintype.card (fixedBy Grid g) =
      Nat.card (Quotient (orbitRel D4 Grid)) * Fintype.card D4 := by
  classical
  refine ⟨?_, by norm_num, ?_⟩
  · rw [← Nat.cast_sum, sum_fixed_points]
    norm_num
  · let _ : Fintype (Quotient (orbitRel D4 Grid)) := Fintype.ofEquiv _ orbitEquiv.symm
    rw [Nat.card_eq_fintype_card]
    exact sum_card_fixedBy_eq_card_orbits_mul_card_group D4 Grid

end D4OrbitSchur
