import FactoringTrustExt.Model

/-!
# Characterization: the baseline used by the extensions

Over a cohesive commitment function at a closed stratum, enduring
verification is `D ∩ C ∩ M`. This is the theorem of DeHerrera and Collier,
reproved here from the definitions. The one new result in this file is
`closure_gap`: at a stratum that is not closed, the three conditions can all
hold while no scheme exists.
-/

namespace FactoringTrustExt

universe u

variable {R X K : Type} {S : Stratum.{u}}

theorem Certifiable.determined {eR : S.Enc R} {φ : R → X → Prop}
    (h : Certifiable S eR φ) : Determined φ := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact fun w ξ ζ => (h w ξ).trans (h w ζ).symm

/-- A sound scheme turns the claim into its own acceptance predicate. -/
theorem Verifiable.accepts {eK : S.Enc K} {κ : R → K} {G : Growth R} {φ : R → X → Prop}
    (h : Verifiable S eK κ G.grow φ) :
    ∃ s : Scheme S eK κ φ, (∀ w ξ, φ w ξ ↔ ∃ c, s.V (κ w) c) ∧ Monotone G φ := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun w ξ => ⟨s.complete w ξ, fun ⟨c, hc⟩ => hs w c hc w ξ (G.refl w)⟩,
    fun w v ξ hφ hg => let ⟨c, hc⟩ := s.complete w ξ hφ; hs w c hc v ξ hg⟩

theorem Verifiable.determined {eK : S.Enc K} {κ : R → K} {G : Growth R} {φ : R → X → Prop}
    (h : Verifiable S eK κ G.grow φ) : Determined φ := by
  obtain ⟨_, hA, -⟩ := h.accepts
  exact fun w ξ ζ => (hA w ξ).trans (hA w ζ).symm

theorem Verifiable.monotone {eK : S.Enc K} {κ : R → K} {G : Growth R} {φ : R → X → Prop}
    (h : Verifiable S eK κ G.grow φ) : Monotone G φ := by
  obtain ⟨_, -, hm⟩ := h.accepts
  exact hm

/-- Enduring verification is certifiability from the record with
    monotonicity. -/
theorem verifiable_iff (hS : S.Closed) {G : Growth R} {eR : S.Enc R} {eK : S.Enc K}
    (κ : R → K) (hκ : S.Fn eR eK κ) (hEq : S.Dec (S.prod eK eK) (fun p => p.1 = p.2))
    (hcoh : Cohesive G κ) (φ : R → X → Prop) :
    Verifiable S eK κ G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  constructor
  · intro h
    refine ⟨?_, h.monotone⟩
    obtain ⟨s, hA, -⟩ := h.accepts
    exact ⟨s.Proof, s.eP, fun w c => s.V (κ w) c,
      hS.dec_comp (f := fun p : R × s.Proof => (κ p.1, p.2)) s.dec
        (hS.fn_pair (hS.fn_comp hκ hS.fn_fst) hS.fn_snd), hA⟩
  · rintro ⟨⟨W, eW, Chk, hD, hiff⟩, hm⟩
    refine ⟨⟨R × W, S.prod eR eW, fun k c => Chk c.1 c.2 ∧ κ c.1 = k, ?_, ?_⟩, ?_⟩
    · exact hS.dec_and (hS.dec_comp (f := Prod.snd) hD hS.fn_snd)
        (hS.dec_comp (f := fun p : K × (R × W) => (κ p.2.1, p.1)) hEq
          (hS.fn_pair (hS.fn_comp hκ (hS.fn_comp hS.fn_fst hS.fn_snd)) hS.fn_fst))
    · intro w ξ hφ
      obtain ⟨t, ht⟩ := (hiff w ξ).mp hφ
      exact ⟨(w, t), ht, rfl⟩
    · rintro w ⟨x, t⟩ ⟨hc, he⟩ v ξ hg
      exact hm w v ξ (hm.star x w ξ ((hiff x ξ).mpr ⟨t, hc⟩) (hcoh x w he)) hg

/-- Certifiability from the record splits into the axes `D` and `C`. -/
theorem certifiable_iff_split (hS : S.Closed) {eR : S.Enc R} (eX : S.Enc X)
    {φ : R → X → Prop} :
    Certifiable S eR φ ↔ Determined φ ∧ CertifiableGiven S eR eX φ := by
  constructor
  · intro h
    refine ⟨h.determined, ?_⟩
    obtain ⟨W, eW, Chk, hD, hiff⟩ := h
    exact ⟨W, eW, fun p t => Chk p.1 t,
      hS.dec_comp (f := fun q : (R × X) × W => (q.1.1, q.2)) hD
        (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) hS.fn_snd), fun p _ => hiff p.1 p.2⟩
  · rintro ⟨hd, W, eW, Chk, hD, hiff⟩
    refine ⟨X × W, S.prod eX eW, fun w c => Chk (w, c.1) c.2, ?_, fun w ξ => ⟨?_, ?_⟩⟩
    · exact hS.dec_comp (f := fun q : R × (X × W) => ((q.1, q.2.1), q.2.2)) hD
        (hS.fn_pair (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd))
          (hS.fn_comp hS.fn_snd hS.fn_snd))
    · intro h
      obtain ⟨t, ht⟩ := (hiff (w, ξ) ()).mp h
      exact ⟨(ξ, t), ht⟩
    · rintro ⟨⟨ζ, t⟩, ht⟩
      exact (hd w ζ ξ).mp ((hiff (w, ζ) ()).mpr ⟨t, ht⟩)

theorem oracle_certifiable_iff (φ : R → X → Prop) :
    Certifiable oracle.{u} PUnit.unit φ ↔ Determined φ :=
  ⟨Certifiable.determined, fun hd => ⟨X, PUnit.unit, φ, trivial,
    fun w ξ => ⟨fun h => ⟨ξ, h⟩, fun ⟨ζ, h⟩ => (hd w ζ ξ).mp h⟩⟩⟩

/-! ## A stratum that is not closed

An encoding is an involution with a flag. A predicate is decidable when the
involution preserves it. Pairing with a flagged left factor forgets the
involution, so checkers that read a record beside its context are
unrestricted while checkers that read a record alone are not. -/

/-- An involution with a flag. -/
structure FlaggedInvolution (α : Type) where
  σ : α → α
  flag : Bool

/-- Pairing forgets the involution once the left factor is flagged. -/
def leaky : Stratum.{0} where
  Enc := FlaggedInvolution
  prod a b := ⟨fun p => if a.flag then p else (a.σ p.1, b.σ p.2), true⟩
  Dec e p := ∀ a, p (e.σ a) ↔ p a
  Fn ea eb f := ∀ a, f (ea.σ a) = eb.σ (f a)

/-- Two records, `false` growing into `true`. -/
def twoStep : Growth Bool :=
  ⟨fun a b => a = b ∨ (a = false ∧ b = true), fun _ => Or.inl rfl⟩

/-- The claim that the record is `true`. -/
def isTrue : Bool → Unit → Prop := fun w _ => w = true

/-- **Closure cannot be dropped.** At `leaky` the identity commitment is
    admissible, injective (so cohesive) and compared, the claim meets all
    three conditions, and no scheme exists. Three of the six closure clauses
    still hold; the first projection is the clause that fails. -/
theorem closure_gap :
    let eR : leaky.Enc Bool := ⟨not, false⟩
    let eX : leaky.Enc Unit := ⟨id, false⟩
    leaky.Fn eR eR id ∧ leaky.Dec (leaky.prod eR eR) (fun p => p.1 = p.2) ∧
      Cohesive twoStep (id : Bool → Bool) ∧
      Determined isTrue ∧ CertifiableGiven leaky eR eX isTrue ∧ Monotone twoStep isTrue ∧
      ¬ Verifiable leaky eR id twoStep.grow isTrue := by
  refine ⟨fun _ => rfl, ?_, fun w v e => ?_, fun _ _ _ => Iff.rfl, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [leaky]
  · cases e
    exact .refl _
  · refine ⟨Unit, ⟨id, false⟩, fun p _ => p.1 = true, ?_, fun p _ => ?_⟩
    · intro a
      simp [leaky]
    · exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  · rintro w v _ h (rfl | ⟨_, h2⟩)
    · exact h
    · exact h2
  · rintro ⟨s, hs⟩
    obtain ⟨c, hc⟩ := s.complete true () rfl
    have h : s.V false (s.eP.σ c) := (s.dec (true, c)).mpr hc
    exact Bool.noConfusion (hs false _ h false () (Or.inl rfl))

/-- The clauses that `leaky` keeps, and one that it breaks. -/
theorem leaky_clauses :
    (∀ {α β : Type} {ea : leaky.Enc α} {eb : leaky.Enc β} {p : β → Prop} {f : α → β},
      leaky.Dec eb p → leaky.Fn ea eb f → leaky.Dec ea (fun a => p (f a))) ∧
    (∀ {α : Type} {ea : leaky.Enc α} {p q : α → Prop},
      leaky.Dec ea p → leaky.Dec ea q → leaky.Dec ea (fun a => p a ∧ q a)) ∧
    (∀ {α β γ : Type} {ea : leaky.Enc α} {eb : leaky.Enc β} {ec : leaky.Enc γ}
      {f : α → β} {g : β → γ}, leaky.Fn eb ec g → leaky.Fn ea eb f →
        leaky.Fn ea ec (fun a => g (f a))) ∧
    ¬ leaky.Closed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β ea eb p f hp hf a
    show p (f (ea.σ a)) ↔ p (f a)
    rw [hf a]
    exact hp (f a)
  · intro α ea p q hp hq a
    exact and_congr (hp a) (hq a)
  · intro α β γ ea eb ec f g hg hf a
    show g (f (ea.σ a)) = ec.σ (g (f a))
    rw [hf a]
    exact hg (f a)
  · intro h
    have := h.fn_fst (ea := (⟨not, true⟩ : leaky.Enc Bool))
      (eb := (⟨id, false⟩ : leaky.Enc Unit)) (true, ())
    simp [leaky] at this

end FactoringTrustExt
