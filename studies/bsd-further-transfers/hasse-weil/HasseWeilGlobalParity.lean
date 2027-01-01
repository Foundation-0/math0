/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import HasseWeilFE
import HasseWeilParity
import HasseWeilZeros
import HasseWeilRealAxis

/-! # Global parity over ℚ from weak BSD

We compare the weak BSD witness with the entire continuation chosen in
`HasseWeilZeros` on punctured neighbourhoods. This transfers the order at 1
even if the two functions take different values there. The functional equation
then determines the parity of the rank.
-/

namespace Math0.HasseWeilGlobalParity

open Filter Topology Math0.HasseWeilParity Math0.HasseWeilRealAxis

export Math0.HasseWeilZeros (L level sign)

/-- Weak BSD over ℚ, with the meromorphic continuation and its order given together. -/
def WeakBSDEndpoint (E : WeierstrassCurve ℚ) : Prop :=
  ∃ F : ℂ → ℂ, Meromorphic F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) ∧
    meromorphicOrderAt F 1 = Module.finrank ℤ E.toAffine.Point

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (hbsd : WeakBSDEndpoint E)
include hbsd

/-- The difference vanishes near 2, hence on a punctured neighbourhood of 1. -/
theorem meromorphicOrderAt_L_one :
    meromorphicOrderAt (L E) 1 = Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨F, hF, hseries, horder⟩ := hbsd
  obtain ⟨_, _, _, ha, _, he, _⟩ := HasseWeilZeros.continuation E
  have hm : MeromorphicOn (L E - F) Set.univ :=
    fun z _ => (ha z).meromorphicAt.sub (hF z)
  have h2 : meromorphicOrderAt (L E - F) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((Complex.isOpen_re_gt (3 / 2)).mem_nhds (x := (2 : ℂ)) (by norm_num))] with z hz
    exact sub_eq_zero.mpr ((he z hz).trans (hseries z hz).symm)
  have h1 := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 2) (Set.mem_univ 1) h2
  have hg : L E =ᶠ[𝓝[≠] 1] F :=
    (meromorphicOrderAt_eq_top_iff.mp h1).mono fun _ h => sub_eq_zero.mp h
  exact (meromorphicOrderAt_congr hg).trans horder

/-- The analytic order at the center is finite and equals the rank. -/
theorem analyticOrderAt_L_one :
    analyticOrderAt (L E) 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
  have h := meromorphicOrderAt_L_one E hbsd
  obtain ⟨_, _, _, ha, _⟩ := HasseWeilZeros.continuation E
  rw [(ha 1).meromorphicOrderAt_eq] at h
  exact ENat.map_natCast_injective (α := ℤ) h

theorem rank_eq_analyticOrderNatAt_L_one :
    Module.finrank ℤ E.toAffine.Point = analyticOrderNatAt (L E) 1 := by
  rw [analyticOrderNatAt, analyticOrderAt_L_one E hbsd, ENat.toNat_natCast]

/-- The parity of the Mordell–Weil rank gives the sign of the functional equation. -/
theorem global_parity_conjecture :
    (-1 : ℂ) ^ Module.finrank ℤ E.toAffine.Point = sign E := by
  obtain ⟨hN, _, _, ha, _, _, hfe⟩ := HasseWeilZeros.continuation E
  rw [rank_eq_analyticOrderNatAt_L_one E hbsd]
  exact analyticOrder_parity (Nat.zero_lt_one.trans hN) (ha 1)
    (by rw [analyticOrderAt_L_one E hbsd]; exact ENat.natCast_ne_top _) hfe

theorem even_rank_iff_sign_eq_one :
    Even (Module.finrank ℤ E.toAffine.Point) ↔ sign E = 1 := by
  rw [← global_parity_conjecture E hbsd]
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).symm

theorem odd_rank_iff_sign_eq_neg_one :
    Odd (Module.finrank ℤ E.toAffine.Point) ↔ sign E = -1 := by
  rw [← global_parity_conjecture E hbsd]
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).symm

theorem rank_pos_of_sign_eq_neg_one :
    sign E = -1 → 1 ≤ Module.finrank ℤ E.toAffine.Point :=
  fun h => ((odd_rank_iff_sign_eq_neg_one E hbsd).mpr h).pos

theorem central_nonvanishing_iff_rank_zero :
    L E 1 ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0 := by
  obtain ⟨_, _, _, ha, _⟩ := HasseWeilZeros.continuation E
  rw [← (ha 1).analyticOrderAt_eq_zero, analyticOrderAt_L_one E hbsd, Nat.cast_eq_zero]

/-- A finite group is torsion, so positive rank already implies infinitely many points. -/
theorem infinite_points_of_sign_eq_neg_one :
    sign E = -1 → Infinite E.toAffine.Point := by
  intro h
  refine ⟨fun _ => ?_⟩
  exact (Nat.ne_of_gt (rank_pos_of_sign_eq_neg_one E hbsd h))
    (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite).finrank_eq_zero

theorem two_le_rank_of_central_zero_and_sign_one :
    L E 1 = 0 → sign E = 1 → 2 ≤ Module.finrank ℤ E.toAffine.Point := by
  intro hz hw
  have hn := mt (central_nonvanishing_iff_rank_zero E hbsd).mpr (not_not.mpr hz)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((even_rank_iff_sign_eq_one E hbsd).mpr hw).two_dvd

theorem rank_one_of_simple_central_zero :
    L E 1 = 0 → deriv (L E) 1 ≠ 0 →
      Module.finrank ℤ E.toAffine.Point = 1 ∧ sign E = -1 := by
  intro hz hd
  obtain ⟨_, _, _, ha, _⟩ := HasseWeilZeros.continuation E
  have hr : Module.finrank ℤ E.toAffine.Point = 1 := by
    rw [rank_eq_analyticOrderNatAt_L_one E hbsd, analyticOrderNatAt,
      (ha 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd, ENat.toNat_one]
  exact ⟨hr, by rw [← global_parity_conjecture E hbsd, hr, pow_one]⟩

theorem deriv_L_zero_determines_rank_parity :
    (Even (Module.finrank ℤ E.toAffine.Point) ↔ 0 < (deriv (L E) 0).re) ∧
    (Odd (Module.finrank ℤ E.toAffine.Point) ↔ (deriv (L E) 0).re < 0) ∧
    ((deriv (L E) 0).re < 0 → Infinite E.toAffine.Point) := by
  rw [even_rank_iff_sign_eq_one E hbsd, odd_rank_iff_sign_eq_neg_one E hbsd]
  have hneg := sign_eq_neg_one_iff_deriv_L_zero_neg E
  exact ⟨sign_eq_one_iff_deriv_L_zero_pos E, hneg,
    fun h => infinite_points_of_sign_eq_neg_one E hbsd (hneg.mpr h)⟩

/-- When the cardinal rank equals the natural rank, rank zero makes every
rational point torsion. The torsion subgroup over ℚ is finite. -/
theorem central_nonvanishing_iff_finite_points_of_rank_eq
    (hrank : Module.rank ℤ E.toAffine.Point = (Module.finrank ℤ E.toAffine.Point : Cardinal)) :
    L E 1 ≠ 0 ↔ Finite E.toAffine.Point := by
  rw [central_nonvanishing_iff_rank_zero E hbsd]
  constructor
  · intro h
    have hz : Module.rank ℤ E.toAffine.Point = 0 := by rw [hrank, h, Nat.cast_zero]
    have ht := isAddTorsion_iff_isTorsion_int.mpr (Module.rank_eq_zero_iff_isTorsion.mp hz)
    let := WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)
    exact Finite.of_surjective (fun P : AddCommGroup.torsion E.toAffine.Point => P.val)
      (fun P => ⟨⟨P, ht P⟩, rfl⟩)
  · intro _
    exact (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite).finrank_eq_zero

/-- Finite generation ensures that passing to the natural rank loses no information. -/
theorem central_nonvanishing_iff_finite_points [Module.Finite ℤ E.toAffine.Point] :
    L E 1 ≠ 0 ↔ Finite E.toAffine.Point :=
  central_nonvanishing_iff_finite_points_of_rank_eq E hbsd (Module.finrank_eq_rank ℤ _).symm

end Math0.HasseWeilGlobalParity
