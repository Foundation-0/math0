/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import FormalConjectures.Millennium.BSD

/-!
# Two statements of weak BSD over ℚ

math0 pins google-deepmind/formal-conjectures at commit `c77fdd4`. At that commit the weak Birch
and Swinnerton-Dyer conjecture over ℚ is `BSD.weak_birch_swinnerton_dyer_conjecture_rat`, of type
`BSD.Weak ℚ`: *every* meromorphic continuation of the L-series has order equal to the free rank
at `s = 1`, for a curve whose group of points is assumed finitely generated.

Upstream later restated the conjecture as `WeierstrassCurve.Affine.Rat.weakBSD`: *some*
meromorphic continuation exists and its order at `s = 1` is `Module.finrank ℤ E.Point`. That is
the statement in the comparator challenge of OpenAI Math result 386, and the one the bsd-further
project is shortening the proof of. `ExistsForm` below repeats it word for word.

This file proves, with no assumption about either project:

* `weak_rat_of_existsForm`: the later statement implies the pinned one;
* `existsForm_of_weak_rat`: the pinned one implies the later one, given a meromorphic
  continuation (the Hasse–Weil conjecture over ℚ) and finite generation (Mordell–Weil over ℚ).

So a checked proof of the later statement would settle the statement math0 pins. This file does
not contain such a proof and does not import one. `ExistsForm` is a hypothesis here.

Both statements read `E.LSeries` from Mathlib. This file is checked against Mathlib `v4.33.1`,
and bsd-further against Mathlib `d13f23b`. The README beside this file records how the two
definitions were compared.
-/

open HasseWeil

namespace Math0.WeakBSDBridge

universe u

/-- A finitely generated torsion-free abelian group needs exactly `finrank ℤ` generators. -/
theorem rank_eq_finrank_of_torsionFree (Q : Type*) [AddCommGroup Q] [AddGroup.FG Q]
    [IsAddTorsionFree Q] : AddGroup.rank Q = Module.finrank ℤ Q := by
  classical
  have : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  apply le_antisymm
  · -- A basis generates.
    let b := Module.finBasis ℤ Q
    have hcl : AddSubgroup.closure ((Finset.univ.image b : Finset Q) : Set Q) = ⊤ := by
      rw [← Submodule.span_int_eq_addSubgroupClosure, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, b.span_eq]
      rfl
    exact (AddGroup.rank_le hcl).trans (Finset.card_image_le.trans (by simp))
  · -- A generating set spans.
    obtain ⟨S, hS, hcl⟩ := AddGroup.rank_spec Q
    have hspan : Submodule.span ℤ (S : Set Q) = ⊤ := by
      apply Submodule.toAddSubgroup_injective
      rw [Submodule.span_int_eq_addSubgroupClosure, hcl]
      rfl
    have h := finrank_span_finset_le_card (R := ℤ) S
    rw [Set.finrank, hspan, finrank_top] at h
    exact hS ▸ h

/-- A surjection of abelian groups with torsion kernel preserves `finrank ℤ`. -/
theorem finrank_eq_of_surjective_of_torsion_ker {G Q : Type u} [AddCommGroup G] [AddCommGroup Q]
    (f : G →+ Q) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) :
    Module.finrank ℤ G = Module.finrank ℤ Q := by
  let g : G →ₗ[ℤ] Q := f.toIntLinearMap
  have h := LinearMap.rank_range_add_rank_ker g
  have hr : Module.rank ℤ (LinearMap.range g) = Module.rank ℤ Q := rank_range_of_surjective g hf
  have hk : Module.rank ℤ (LinearMap.ker g) = 0 := by
    rw [rank_eq_zero_iff]
    rintro ⟨x, hx⟩
    obtain ⟨n, hn, hnx⟩ := hker x hx
    exact ⟨n, hn, Subtype.ext hnx⟩
  rw [hr, hk, add_zero] at h
  exact (congrArg Cardinal.toNat h).symm

/-- For a finitely generated abelian group, Mathlib's `AddCommGroup.freeRank` (the least number
of generators of the quotient by torsion) is `Module.finrank ℤ`. The pinned statement uses the
first and the later statement the second. -/
theorem freeRank_eq_finrank (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    AddCommGroup.freeRank G = Module.finrank ℤ G := by
  rw [AddCommGroup.freeRank, rank_eq_finrank_of_torsionFree]
  symm
  refine finrank_eq_of_surjective_of_torsion_ker (QuotientAddGroup.mk' _)
    (QuotientAddGroup.mk'_surjective _) fun x hx => ?_
  obtain ⟨n, hn, hnx⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp ((QuotientAddGroup.eq_zero_iff x).mp hx)
  exact ⟨n, by exact_mod_cast hn.ne', by rw [natCast_zsmul, hnx]⟩

/-- Weak BSD over ℚ as upstream states it after the pin, and as the comparator challenge of
OpenAI Math result 386 states it (`WeierstrassCurve.Affine.Rat.weakBSD`): for every elliptic
curve over ℚ, the L-series has a meromorphic continuation whose order at `s = 1` is the
Mordell–Weil rank. -/
def ExistsForm : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- The later statement implies the pinned one. Two meromorphic continuations agree near every
point (`HasMeromorphicContinuation.unique`, upstream), so they have the same order at `s = 1`. -/
theorem weak_rat_of_existsForm (h : ExistsForm) : BSD.Weak ℚ := by
  intro E _ _ L hL
  obtain ⟨L', hL', hord⟩ := h E.toAffine
  rw [meromorphicOrderAt_congr (hL.unique hL' 1), hord, freeRank_eq_finrank]

/-- The later statement contains the Hasse–Weil conjecture over ℚ in its meromorphic form. -/
theorem exists_hasMeromorphicContinuation_of_existsForm (h : ExistsForm)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃ L, HasMeromorphicContinuation E L :=
  (h E.toAffine).imp fun _ hL => hL.1

/-- The pinned statement implies the later one, given the two facts the pinned statement takes
for granted: a meromorphic continuation exists, and the group of points is finitely generated. -/
theorem existsForm_of_weak_rat (h : BSD.Weak ℚ)
    (hasseWeil : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L, HasMeromorphicContinuation E L)
    (mordellWeil : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], AddGroup.FG E.Point) :
    ExistsForm := by
  intro E _
  have := mordellWeil E
  obtain ⟨L, hL⟩ := hasseWeil E
  exact ⟨L, hL, by rw [h E L hL, freeRank_eq_finrank]⟩

/- ## Checks

The first check fails unless `weak_rat_of_existsForm` has exactly the type
`ExistsForm → (type of the pinned upstream theorem)`. The second fails if any theorem above uses
an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The pattern follows
`checks/Proof.lean` in bsd-further. -/

open Lean in
run_cmd do
  let ours ← getConstInfo ``weak_rat_of_existsForm
  let theirs ← getConstInfo ``BSD.weak_birch_swinnerton_dyer_conjecture_rat
  let expected := Expr.forallE `h (mkConst ``ExistsForm) theirs.type .default
  unless ours.type == expected do
    throwError "weak_rat_of_existsForm does not conclude the pinned statement:\n{ours.type}"
  for n in [``weak_rat_of_existsForm, ``existsForm_of_weak_rat, ``freeRank_eq_finrank,
      ``exists_hasMeromorphicContinuation_of_existsForm] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"
  logInfo "weak BSD bridge: statement and axiom checks passed"

end Math0.WeakBSDBridge
