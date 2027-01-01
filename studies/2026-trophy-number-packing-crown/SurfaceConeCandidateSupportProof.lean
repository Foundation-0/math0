import Mathlib

/- uncompiled_source -/

namespace OAI.SmallCM
open PowerSeries

section
variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem strip_initial {f : PowerSeries R} (hf : f ≠ 0) :
    ∃ (b : PowerSeries R) (d : ℕ), constantCoeff b ≠ 0 ∧ f = b * X ^ d := by
  have some_coeff : ∃ i, coeff i f ≠ 0 := by
    by_contra! h
    exact hf (PowerSeries.ext fun i => by simp [h])
  obtain ⟨i, hi⟩ := some_coeff
  induction i generalizing f with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply] at hi
    exact ⟨f, 0, hi, by simp⟩
  | succ i ih =>
    by_cases h : constantCoeff f = 0
    · obtain ⟨g, rfl⟩ := X_dvd_iff.mpr h
      have eq : coeff (i+1) (X * g) = coeff i g := by
        simpa only [pow_one] using coeff_X_pow_mul g 1 i
      rw [eq] at hi
      obtain ⟨b, d, hb, hg⟩ := ih (f := g) (by intro e; simp [e] at hf) hi
      exact ⟨b, d+1, hb, by rw [hg, pow_succ]; ac_rfl⟩
    · exact ⟨f, 0, h, by simp⟩

variable [IsNoetherianRing R] [IsIntegrallyClosed R]
local notation "K" => FractionRing R
local notation "j" => algebraMap R (FractionRing R)
local notation "ι" => PowerSeries.map (algebraMap R (FractionRing R))

omit [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] in
private theorem remove_shift (g : PowerSeries K) (n : ℕ) (h : g * X ^ n ∈ (ι).range) :
    g ∈ (ι).range := by
  obtain ⟨a, ha⟩ := h
  refine ⟨PowerSeries.mk fun i => coeff (i+n) a, PowerSeries.ext fun i => ?_⟩
  rw [coeff_map, coeff_mk, ← coeff_map, ha, coeff_mul_X_pow]

private theorem descend_const (g : PowerSeries K) (a : PowerSeries R) (ha : a ≠ 0)
    (h : ∀ n : ℕ, ι a * g ^ n ∈ (ι).range) : ∃ c, j c = constantCoeff g := by
  obtain ⟨b, d, hb, eq⟩ := strip_initial ha
  have hc : IsAlmostIntegral R (constantCoeff g) := by
    refine ⟨constantCoeff b, mem_nonZeroDivisors_iff_ne_zero.mpr hb, fun n => ?_⟩
    have aux : ι b * g ^ n ∈ (ι).range := by
      apply remove_shift _ d
      have e := h n
      rw [eq, map_mul, map_pow, map_X] at e
      rw [mul_right_comm]
      exact e
    obtain ⟨u, eu⟩ := aux
    refine ⟨coeff 0 u, ?_⟩
    rw [← coeff_map, eu, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
        Algebra.smul_def, ← coeff_zero_eq_constantCoeff_apply (ι b), coeff_map,
        coeff_zero_eq_constantCoeff_apply]
  exact IsIntegrallyClosed.isIntegral_iff.mp hc.isIntegral

private theorem descend_coeff (g : PowerSeries K) (a : PowerSeries R) (ha : a ≠ 0)
    (h : ∀ n : ℕ, ι a * g ^ n ∈ (ι).range) (i : ℕ) : coeff i g ∈ (j).range := by
  induction i generalizing g with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply]
    exact descend_const g a ha h
  | succ i ih =>
    obtain ⟨c,hc⟩ := descend_const g a ha h
    have hd : constantCoeff (g - ι (C c)) = 0 := by
      rw [map_sub, map_C, constantCoeff_C, hc, sub_self]
    obtain ⟨w, hw⟩ := X_dvd_iff.mpr hd
    have hu (n m : ℕ) : ι a * (g - ι (C c)) ^ n * g ^ m ∈ (ι).range := by
      induction n generalizing m with
      | zero => simpa using h m
      | succ n hn =>
        have h1 := (ι).range.sub_mem (hn (m+1))
          ((ι).range.mul_mem (hn m) (show ι (C c) ∈ (ι).range from ⟨_,rfl⟩))
        rw [pow_succ]
        rw [pow_succ] at h1
        convert h1 using 1
        ring
    have hv (n : ℕ) : ι a * w ^ n ∈ (ι).range := by
      apply remove_shift _ n
      have hh := hu n 0
      rw [hw, mul_pow, pow_zero, mul_one] at hh
      rw [mul_assoc, mul_comm (w ^ n)]
      exact hh
    have he := congrArg (coeff (i+1)) hw
    rw [map_sub, map_C, coeff_C, ite_eq_right (Nat.succ_ne_zero i), sub_zero] at he
    rw [he, show coeff (i+1) (X * w) = coeff i w by
      simpa only [pow_one] using coeff_X_pow_mul w 1 i]
    exact ih w hv

end

theorem ps_normal (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] : IsIntegrallyClosed (PowerSeries R) := by
  let F := FractionRing R
  let p := PowerSeries.map (algebraMap R F)
  let q := algebraMap (PowerSeries F) (FractionRing (PowerSeries F))
  have hp : Function.Injective p := PowerSeries.map_injective _ (IsFractionRing.injective R F)
  have hq : Function.Injective q := IsFractionRing.injective _ _
  have hpq : Function.Injective (q.comp p) := hq.comp hp
  let t : FractionRing (PowerSeries R) →+* FractionRing (PowerSeries F) := IsFractionRing.lift hpq
  have ht (u : PowerSeries R) : t (algebraMap _ _ u) = q (p u) :=
    IsFractionRing.lift_algebraMap hpq u
  apply (isIntegrallyClosed_iff (FractionRing (PowerSeries R))).mpr
  intro x hx
  obtain ⟨a, ha, h⟩ := hx.isAlmostIntegral
  have hne := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have hpow (n : ℕ) : ∃ b, q (p b) = q (p a) * t x ^ n := by
    obtain ⟨b,hb⟩ := h n
    rw [Algebra.smul_def] at hb
    exact ⟨b, by rw [← ht, hb, map_mul, ht, map_pow]⟩
  have hi : IsAlmostIntegral (PowerSeries F) (t x) := by
    refine ⟨p a, mem_nonZeroDivisors_iff_ne_zero.mpr (fun e => hne (hp (e.trans (map_zero p).symm))), ?_⟩
    intro n
    obtain ⟨b,hb⟩ := hpow n
    rw [Algebra.smul_def]
    exact ⟨p b, hb⟩
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi.isIntegral
  have hm (n : ℕ) : p a * g ^ n ∈ p.range := by
    obtain ⟨b,hb⟩ := hpow n
    refine ⟨b, hq ?_⟩
    rw [hb, map_mul, map_pow]
    exact congrArg (fun z => q (p a) * z ^ n) hg.symm
  choose f hf using fun i => RingHom.mem_range.mp (descend_coeff g a hne hm i)
  have hfg : p (PowerSeries.mk f) = g := by
    apply PowerSeries.ext
    intro n
    dsimp only [p]
    rw [coeff_map, coeff_mk]
    exact hf n
  exact ⟨PowerSeries.mk f, t.injective (by rw [ht, hfg]; exact hg)⟩

end OAI.SmallCM

namespace OAI.SmallCM

open PowerSeries IsLocalRing

theorem ps_dim (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  have hX : (X : PowerSeries R) ∈ maximalIdeal (PowerSeries R) := by
    change ¬ IsUnit (X : PowerSeries R)
    simp [isUnit_iff_constantCoeff]
  have hker : Ideal.span {(X : PowerSeries R)} = RingHom.ker (constantCoeff (R := R)) := by
    ext f
    rw [Ideal.mem_span_singleton, X_dvd_iff, RingHom.mem_ker]
  have e := (Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective (constantCoeff_surj (R := R)))
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero X_ne_zero) hX, e.ringKrullDim]

theorem ps_three_dim :
    ringKrullDim (PowerSeries (PowerSeries (PowerSeries ℂ))) = 3 := by
  rw [ps_dim, ps_dim, ps_dim, ringKrullDim_eq_zero_of_field]
  norm_num

private theorem ps_residue_step (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (h : ∀ f : R, ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ R z - f)) :
    ∀ f : PowerSeries R, ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ (PowerSeries R) z - f) := by
  intro f
  obtain ⟨z,hz⟩ := h (constantCoeff f)
  refine ⟨z, ?_⟩
  rw [isUnit_iff_constantCoeff, map_sub, PowerSeries.algebraMap_apply, constantCoeff_C]
  exact hz

theorem ps_three_residue :
    Function.Bijective (algebraMap ℂ
      (ResidueField (PowerSeries (PowerSeries (PowerSeries ℂ))))) := by
  refine ⟨(algebraMap ℂ _).injective, ?_⟩
  intro y
  obtain ⟨f, rfl⟩ := residue_surjective y
  have h : ∀ f : ℂ, ∃ z : ℂ, ¬ IsUnit (algebraMap ℂ ℂ z - f) := by
    intro f
    exact ⟨f, by simp⟩
  obtain ⟨z, hz⟩ := ps_residue_step _ (ps_residue_step _ (ps_residue_step _ h)) f
  refine ⟨z, ?_⟩
  change residue _ (algebraMap ℂ (PowerSeries (PowerSeries (PowerSeries ℂ))) z) = residue _ f
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact hz

end OAI.SmallCM

namespace OAI.SmallCM
noncomputable section

private theorem reducePower {R S : Type} [CommRing R] [CommRing S]
    (I : Ideal S) (j : PowerSeries R →+* S)
    (hX : j PowerSeries.X ∈ I)
    (hc : ∀ x : R, ¬ IsUnit x → j (PowerSeries.C x) ∈ I)
    (f : PowerSeries R) (hf : ¬ IsUnit f) : j f ∈ I := by
  have h0 : ¬ IsUnit (PowerSeries.constantCoeff f) :=
    fun h => hf (MvPowerSeries.isUnit_iff_constantCoeff.mpr h)
  have hd : PowerSeries.X ∣ f - PowerSeries.C (PowerSeries.constantCoeff f) := by
    rw [PowerSeries.X_dvd_iff]
    simp
  obtain ⟨g, hg⟩ := hd
  have h := congrArg j hg
  rw [map_sub, map_mul] at h
  have hm := I.mul_mem_right (j g) hX
  rw [← h] at hm
  simpa using I.add_mem hm (hc _ h0)

private def liftPower {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    PowerSeries R ≃+* PowerSeries S :=
  RingEquiv.ofRingHom (PowerSeries.map e.toRingHom) (PowerSeries.map e.symm.toRingHom)
    (by
      apply RingHom.ext
      intro f
      apply PowerSeries.ext
      intro n
      simp [PowerSeries.coeff_map])
    (by
      apply RingHom.ext
      intro f
      apply PowerSeries.ext
      intro n
      simp [PowerSeries.coeff_map])

theorem tripleComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries (PowerSeries (PowerSeries ℂ))))
      (PowerSeries (PowerSeries (PowerSeries ℂ))) := by
  let E := (MvPowerSeries.optionEquivLeft Unit ℂ).toRingEquiv
  let e : MvPowerSeries (Option (Option Unit)) ℂ ≃+* PowerSeries (PowerSeries (PowerSeries ℂ)) :=
    (MvPowerSeries.optionEquivLeft (Option Unit) ℂ).toRingEquiv.trans (liftPower E)
  let v : Option (Option Unit) → MvPowerSeries (Option (Option Unit)) ℂ := MvPowerSeries.X
  let I := Ideal.span (Set.range v)
  let J := I.map e
  have a : e (v none) = PowerSeries.X := by
    change PowerSeries.map E.toRingHom
      (MvPowerSeries.optionEquivLeft (Option Unit) ℂ (MvPowerSeries.X none)) = _
    rw [MvPowerSeries.optionEquivLeft_X_none, PowerSeries.map_X]
  have b : e (v (some none)) = PowerSeries.C PowerSeries.X := by
    change PowerSeries.map E.toRingHom
      (MvPowerSeries.optionEquivLeft (Option Unit) ℂ (MvPowerSeries.X (some none))) = _
    rw [MvPowerSeries.optionEquivLeft_X_some, PowerSeries.map_C]
    exact congrArg PowerSeries.C MvPowerSeries.optionEquivLeft_X_none
  have c : e (v (some (some ()))) = PowerSeries.C (PowerSeries.C PowerSeries.X) := by
    change PowerSeries.map E.toRingHom
      (MvPowerSeries.optionEquivLeft (Option Unit) ℂ (MvPowerSeries.X (some (some ())))) = _
    rw [MvPowerSeries.optionEquivLeft_X_some, PowerSeries.map_C]
    exact congrArg PowerSeries.C (MvPowerSeries.optionEquivLeft_X_some ())
  have hv (i : Option (Option Unit)) : e (v i) ∈ J :=
    Ideal.mem_map_of_mem e (Ideal.subset_span (Set.mem_range_self i))
  have he : J = IsLocalRing.maximalIdeal _ := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ¬ IsUnit (e (v i))
      rcases i with _ | (_ | ⟨⟩) <;>
        simp [a, b, c, PowerSeries.isUnit_iff_constantCoeff]
    · intro f hf
      have hx := hv none
      have hy := hv (some none)
      have hz := hv (some (some ()))
      rw [a] at hx
      rw [b] at hy
      rw [c] at hz
      refine reducePower J (RingHom.id _) hx ?_ f hf
      intro g hg
      refine reducePower J PowerSeries.C hy ?_ g hg
      intro h hh
      refine reducePower J (PowerSeries.C.comp PowerSeries.C) hz ?_ h hh
      intro x hne
      have hzero : x = 0 := by_contra fun hn => hne (isUnit_iff_ne_zero.mpr hn)
      simp [hzero]
  rw [← he]
  exact (IsAdicComplete.congr_ringEquiv I e).mpr MvPowerSeries.instIsAdicCompleteSpanRangeXOfFinite

end
end OAI.SmallCM


namespace OAI
namespace SmallCM

theorem candidate_ring_properties :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsIntegrallyClosed R) (_ : IsLocalRing R) (_ : Algebra ℂ R),
      IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧
      ringKrullDim R = 3 ∧
      Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField R)) := by
  have : IsIntegrallyClosed (PowerSeries (PowerSeries (PowerSeries ℂ))) :=
    ps_normal (PowerSeries (PowerSeries ℂ))
  exact ⟨PowerSeries (PowerSeries (PowerSeries ℂ)), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    tripleComplete, ps_three_dim, ps_three_residue⟩

end SmallCM
end OAI
