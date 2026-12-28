import FactoringTrustExt.Characterization

/-!
# Coupled: growth that moves the record and the context together

The baseline moves the record and holds the context fixed. Here growth acts
on pairs `(record, context)`. The verifier still sees only a commitment to
the record and a certificate.

* `coupled_iff_push`: coupled verification is verification along the pushed
  growth on records, at every stratum and every commitment function.
* `coupled_characterization`: the three-axis form, with the coupled
  monotonicity `MonoC` in place of the frozen one.
* `frozen_suffices_iff`: the exact condition under which frozen monotonicity
  is already enough.
* `coupled_obstruction`: two records and two contexts where all three frozen
  conditions hold and coupled verification fails, with a proof that no
  smaller system does this.
-/

namespace FactoringTrustExt

universe u

variable {R X K : Type} {S : Stratum.{u}}

/-- Truth persists along coupled steps. -/
def MonoC (G : Growth (R × X)) (φ : R → X → Prop) : Prop :=
  ∀ w ξ v ζ, φ w ξ → G.grow (w, ξ) (v, ζ) → φ v ζ

/-- Coupled soundness: acceptance at `w` forces the claim after every coupled
    step out of `w`, whatever context the step starts from. -/
def Scheme.CoupledSound {eK : S.Enc K} {κ : R → K} {φ : R → X → Prop}
    (s : Scheme S eK κ φ) (G : Growth (R × X)) : Prop :=
  ∀ w c, s.V (κ w) c → ∀ ξ v ζ, G.grow (w, ξ) (v, ζ) → φ v ζ

/-- Some scheme for `φ` is sound along the coupled growth. -/
def CoupledVerifiable (S : Stratum.{u}) (eK : S.Enc K) (κ : R → K) (G : Growth (R × X))
    (φ : R → X → Prop) : Prop :=
  ∃ s : Scheme S eK κ φ, s.CoupledSound G

/-- The growth pushed forward to records: some context lets the step happen. -/
def push (G : Growth (R × X)) : Growth R :=
  ⟨fun w v => w = v ∨ ∃ ξ ζ, G.grow (w, ξ) (v, ζ), fun _ => Or.inl rfl⟩

/-- The coupled steps that keep the context. -/
def frozen (G : Growth (R × X)) : Growth (R × X) :=
  ⟨fun p q => G.grow p q ∧ p.2 = q.2, fun p => ⟨G.refl p, rfl⟩⟩

/-- The coupled steps that move the context, with the identity steps. -/
def moving (G : Growth (R × X)) : Growth (R × X) :=
  ⟨fun p q => p = q ∨ (G.grow p q ∧ p.2 ≠ q.2), fun _ => Or.inl rfl⟩

/-! ## Reduction to the pushed growth -/

theorem CoupledVerifiable.determined {eK : S.Enc K} {κ : R → K} {G : Growth (R × X)}
    {φ : R → X → Prop} (h : CoupledVerifiable S eK κ G φ) : Determined φ := by
  obtain ⟨s, hs⟩ := h
  have hA : ∀ w ξ, φ w ξ ↔ ∃ c, s.V (κ w) c := fun w ξ =>
    ⟨s.complete w ξ, fun ⟨c, hc⟩ => hs w c hc ξ w ξ (G.refl _)⟩
  exact fun w ξ ζ => (hA w ξ).trans (hA w ζ).symm

theorem CoupledVerifiable.monoC {eK : S.Enc K} {κ : R → K} {G : Growth (R × X)}
    {φ : R → X → Prop} (h : CoupledVerifiable S eK κ G φ) : MonoC G φ := by
  obtain ⟨s, hs⟩ := h
  intro w ξ v ζ hφ hg
  obtain ⟨c, hc⟩ := s.complete w ξ hφ
  exact hs w c hc ξ v ζ hg

/-- **Quotient factorization.** Coupled verification is verification along
    the pushed growth. No closure, no cohesion and no condition on `κ`. -/
theorem coupled_iff_push (eK : S.Enc K) (κ : R → K) (G : Growth (R × X))
    (φ : R → X → Prop) :
    CoupledVerifiable S eK κ G φ ↔ Verifiable S eK κ (push G).grow φ := by
  constructor
  · intro h
    have hd := h.determined
    obtain ⟨s, hs⟩ := h
    refine ⟨s, fun w c hc v ξ hg => ?_⟩
    rcases hg with rfl | ⟨ζ, ζ', hg⟩
    · exact hs w c hc ξ w ξ (G.refl _)
    · exact (hd v ζ' ξ).mp (hs w c hc ζ v ζ' hg)
  · rintro ⟨s, hs⟩
    exact ⟨s, fun w c hc ξ v ζ hg => hs w c hc v ζ (Or.inr ⟨ξ, ζ, hg⟩)⟩

/-- On determined claims the coupled condition is monotonicity along the
    pushed growth. -/
theorem monoC_iff_push {G : Growth (R × X)} {φ : R → X → Prop} (hd : Determined φ) :
    MonoC G φ ↔ Monotone (push G) φ := by
  constructor
  · rintro h w v ξ hφ (rfl | ⟨ζ, ζ', hg⟩)
    · exact hφ
    · exact (hd v ζ' ξ).mp (h w ζ v ζ' ((hd w ξ ζ).mp hφ) hg)
  · intro h w ξ v ζ hφ hg
    exact (hd v ξ ζ).mp (h w v ξ hφ (Or.inr ⟨ξ, ζ, hg⟩))

/-- **Coupled characterization, record form.** -/
theorem coupled_iff_certifiable (hS : S.Closed) {G : Growth (R × X)} {eR : S.Enc R}
    {eK : S.Enc K} (κ : R → K) (hκ : S.Fn eR eK κ)
    (hEq : S.Dec (S.prod eK eK) (fun p => p.1 = p.2)) (hcoh : Cohesive (push G) κ)
    (φ : R → X → Prop) :
    CoupledVerifiable S eK κ G φ ↔ Certifiable S eR φ ∧ MonoC G φ := by
  rw [coupled_iff_push, verifiable_iff hS κ hκ hEq hcoh]
  constructor
  · rintro ⟨hc, hm⟩
    exact ⟨hc, (monoC_iff_push hc.determined).mpr hm⟩
  · rintro ⟨hc, hm⟩
    exact ⟨hc, (monoC_iff_push hc.determined).mp hm⟩

/-- **Coupled characterization.** Coupled enduring verification is
    `D ∩ C ∩ M`, with `M` read along the coupled growth. -/
theorem coupled_characterization (hS : S.Closed) {G : Growth (R × X)} {eR : S.Enc R}
    {eK : S.Enc K} (eX : S.Enc X) (κ : R → K) (hκ : S.Fn eR eK κ)
    (hEq : S.Dec (S.prod eK eK) (fun p => p.1 = p.2)) (hcoh : Cohesive (push G) κ)
    (φ : R → X → Prop) :
    CoupledVerifiable S eK κ G φ ↔
      Determined φ ∧ CertifiableGiven S eR eX φ ∧ MonoC G φ := by
  rw [coupled_iff_certifiable hS κ hκ hEq hcoh, certifiable_iff_split hS eX, and_assoc]

/-- **Cohesion along the pushed growth is exact at the oracle.** Every claim
    that is determined and coupled monotone verifies over `κ` exactly when
    `κ` is cohesive along the pushed growth. -/
theorem coupled_cohesion_exact [Nonempty X] (G : Growth (R × X)) (κ : R → K) :
    (∀ φ : R → X → Prop, Determined φ → MonoC G φ →
        CoupledVerifiable oracle.{u} PUnit.unit κ G φ) ↔ Cohesive (push G) κ := by
  constructor
  · intro h w v e
    obtain ⟨ξ⟩ := ‹Nonempty X›
    have hd : Determined (fun u (_ : X) => (push G).Star w u) := fun _ _ _ => Iff.rfl
    obtain ⟨s, hs⟩ := h _ hd ((monoC_iff_push hd).mpr fun _ _ _ hu hg => hu.tail hg)
    obtain ⟨c, hc⟩ := s.complete w ξ (.refl w)
    exact hs v c (e ▸ hc) ξ v ξ (G.refl _)
  · intro hcoh φ hd hm
    exact (coupled_iff_certifiable (eR := PUnit.unit) oracle_closed κ trivial trivial hcoh
      φ).mpr ⟨(oracle_certifiable_iff φ).mpr hd, hm⟩

/-! ## When frozen monotonicity is enough -/

/-- Coupled monotonicity is monotonicity along the frozen steps together with
    monotonicity along the moving steps. -/
theorem monoC_split (G : Growth (R × X)) (φ : R → X → Prop) :
    MonoC G φ ↔ MonoC (frozen G) φ ∧ MonoC (moving G) φ := by
  constructor
  · intro h
    refine ⟨fun w ξ v ζ hφ hg => h w ξ v ζ hφ hg.1, ?_⟩
    rintro w ξ v ζ hφ (e | hg)
    · cases e
      exact hφ
    · exact h w ξ v ζ hφ hg.1
  · rintro ⟨hf, hm⟩ w ξ v ζ hφ hg
    rcases Classical.em (ξ = ζ) with e | e
    · exact hf w ξ v ζ hφ ⟨hg, e⟩
    · exact hm w ξ v ζ hφ (Or.inr ⟨hg, e⟩)

/-- **The exact compatibility condition.** Frozen monotonicity implies
    coupled monotonicity on every determined claim exactly when each pushed
    step is a chain of pushed frozen steps. -/
theorem frozen_suffices_iff [Nonempty X] (G : Growth (R × X)) :
    (∀ φ : R → X → Prop, Determined φ → MonoC (frozen G) φ → MonoC G φ) ↔
      ∀ w v, (push G).grow w v → (push (frozen G)).Star w v := by
  constructor
  · intro h w v hg
    obtain ⟨ξ⟩ := ‹Nonempty X›
    have hd : Determined (fun u (_ : X) => (push (frozen G)).Star w u) :=
      fun _ _ _ => Iff.rfl
    have hm := h _ hd ((monoC_iff_push hd).mpr fun _ _ _ hu hg => hu.tail hg)
    exact (monoC_iff_push hd).mp hm w v ξ (.refl w) hg
  · intro h φ hd hf
    refine (monoC_iff_push hd).mpr fun w v ξ hφ hg => ?_
    exact ((monoC_iff_push hd).mp hf).star w v ξ hφ (h w v hg)

/-! ## The obstruction -/

/-- Two records, two contexts, one step besides the identity steps, and that
    step moves both coordinates. -/
def jump : Growth (Bool × Bool) :=
  ⟨fun p q => p = q ∨ (p = (false, false) ∧ q = (true, true)), fun _ => Or.inl rfl⟩

/-- The claim that the record is still `false`. -/
def unmoved : Bool → Bool → Prop := fun w _ => w = false

/-- **The coupled obstruction.** The claim is determined, certifiable at
    every stratum that can test the record, and monotone along every frozen
    step. It verifies for good while the context is frozen, and it has no
    coupled scheme at any stratum over any commitment function. -/
theorem coupled_obstruction :
    Determined unmoved ∧
    (∀ (S : Stratum.{u}) (eR : S.Enc Bool) (eU : S.Enc Unit),
      S.Dec (S.prod eR eU) (fun p => p.1 = false) → Certifiable S eR unmoved) ∧
    MonoC (frozen jump) unmoved ∧
    CoupledVerifiable oracle.{u} PUnit.unit (id : Bool → Bool) (frozen jump) unmoved ∧
    ∀ (S : Stratum.{u}) (K : Type) (eK : S.Enc K) (κ : Bool → K),
      ¬ CoupledVerifiable S eK κ jump unmoved := by
  have hd : Determined unmoved := fun _ _ _ => Iff.rfl
  have hf : MonoC (frozen jump) unmoved := by
    rintro w ξ v ζ hφ ⟨e | ⟨e1, e2⟩, h⟩
    · cases e
      exact hφ
    · cases e1
      cases e2
      exact absurd h (by simp)
  refine ⟨hd, fun S eR eU h => ⟨Unit, eU, fun w _ => w = false, h, fun _ _ =>
    ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩, hf, ?_, fun S K eK κ h => ?_⟩
  · exact (coupled_iff_certifiable (eR := PUnit.unit) oracle_closed id trivial trivial
      (cohesive_of_injective _ fun _ _ e => e) _).mpr ⟨(oracle_certifiable_iff _).mpr hd, hf⟩
  · exact Bool.noConfusion (h.monoC false false true true rfl (Or.inr ⟨rfl, rfl⟩))

/-- **The obstruction is minimal.** With one record, or with one context,
    frozen monotonicity of a determined claim is coupled monotonicity. -/
theorem coupled_obstruction_minimal (G : Growth (R × X)) {φ : R → X → Prop}
    (hsmall : (∀ w v : R, w = v) ∨ (∀ ξ ζ : X, ξ = ζ)) (hd : Determined φ)
    (hf : MonoC (frozen G) φ) : MonoC G φ := by
  intro w ξ v ζ hφ hg
  rcases hsmall with h | h
  · cases h w v
    exact (hd w ξ ζ).mp hφ
  · exact hf w ξ v ζ hφ ⟨hg, h ξ ζ⟩

/-- **The coupled verdict is not a function of the frozen profile.** Two
    claims agree on `D`, `C` and frozen `M` and get different coupled
    verdicts. -/
theorem no_frozen_factorization :
    ¬ ∃ F : Prop → Prop → Prop → Prop, ∀ φ : Bool → Bool → Prop,
      CoupledVerifiable oracle.{u} PUnit.unit (id : Bool → Bool) jump φ ↔
        F (Determined φ) (CertifiableGiven oracle.{u} PUnit.unit PUnit.unit φ)
          (MonoC (frozen jump) φ) := by
  rintro ⟨F, hF⟩
  obtain ⟨hd, -, hf, -, hno⟩ := coupled_obstruction.{u}
  have key : ∀ φ : Bool → Bool → Prop,
      CoupledVerifiable oracle.{u} PUnit.unit (id : Bool → Bool) jump φ ↔
        Determined φ ∧ MonoC jump φ := fun φ =>
    (coupled_iff_certifiable (eR := PUnit.unit) oracle_closed id trivial trivial
      (cohesive_of_injective _ fun _ _ e => e) φ).trans
      (and_congr (oracle_certifiable_iff φ) Iff.rfl)
  have hc : ∀ φ : Bool → Bool → Prop,
      CertifiableGiven oracle.{u} PUnit.unit PUnit.unit φ := fun φ =>
    (oracle_certifiable_iff _).mpr (recorded_determined φ)
  let top : Bool → Bool → Prop := fun _ _ => True
  have ht : F True True True := by
    have := (hF top).mp ((key top).mpr ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => trivial⟩)
    have e1 : Determined top = True := eq_true fun _ _ _ => Iff.rfl
    have e2 : MonoC (frozen jump) top = True := eq_true fun _ _ _ _ _ _ => trivial
    rwa [e1, e2, eq_true (hc top)] at this
  refine hno oracle Bool PUnit.unit id ((hF unmoved).mpr ?_)
  rwa [eq_true hd, eq_true hf, eq_true (hc unmoved)]

/-- **Off the determined claims the two coupled readings separate, in both
    directions.** So `MonoC` cannot be replaced by monotonicity along the
    pushed growth when `D` fails. -/
theorem monoC_push_separate :
    (∃ (G : Growth (Bool × Bool)) (φ : Bool → Bool → Prop),
      ¬ Determined φ ∧ MonoC G φ ∧ ¬ Monotone (push G) φ) ∧
    (∃ (G : Growth (Bool × Bool)) (φ : Bool → Bool → Prop),
      ¬ Determined φ ∧ ¬ MonoC G φ ∧ Monotone (push G) φ) := by
  refine ⟨⟨⟨fun p q => p = q ∨ (p = (false, false) ∧ q = (true, false)), fun _ => Or.inl rfl⟩,
    fun w ξ => ¬ (w = true ∧ ξ = true), ?_, ?_, ?_⟩,
    ⟨⟨fun p q => p = q ∨ (p = (false, true) ∧ q = (true, false)), fun _ => Or.inl rfl⟩,
      fun _ ξ => ξ = true, ?_, ?_, ?_⟩⟩
  · intro h
    exact (h true false true).mp (by simp) ⟨rfl, rfl⟩
  · rintro w ξ v ζ hφ (e | ⟨-, e⟩)
    · cases e
      exact hφ
    · cases e
      simp
  · intro h
    exact h false true true (by simp) (Or.inr ⟨false, false, Or.inr ⟨rfl, rfl⟩⟩) ⟨rfl, rfl⟩
  · intro h
    exact Bool.noConfusion ((h false true false).mp rfl)
  · intro h
    exact Bool.noConfusion (h false true true false rfl (Or.inr ⟨rfl, rfl⟩))
  · exact fun _ _ _ hφ _ => hφ

end FactoringTrustExt
