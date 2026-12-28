import FactoringTrustExt.Budget

/-!
# Reflector: two monotone repairs, and which one keeps certificates

`once` closes a claim under its past: it holds when the claim held at some
earlier record. It is the least monotone claim above. `hence` closes under
the future: it holds when the claim holds at every later record. It is the
greatest monotone claim below.

* `once_adjoint`, `hence_adjoint`: the two adjoint laws.
* `once_within`: `once` keeps bounded certificates, given a bounded
  certificate for the growth relation itself.
* `once_budget_drop`: it can fail to when the budget falls.
* `hence_diagonal`: for every enumeration of checkers there is a claim,
  decided by one evaluation, whose `hence` no checker certifies.
* `adjoint_asymmetry`: a concrete verifier with a budget that grows along
  growth, where the least repair above exists and no greatest one below does.
* `best_above_iff`, `best_below_iff`: with checkers that can be changed at
  one record, the exact claims that have a best bounded approximation.
-/

namespace FactoringTrustExt

universe u

variable {R X : Type} {S : Stratum.{u}}

/-- The claim held at some record in the past. -/
def once (G : Growth R) (φ : R → X → Prop) : R → X → Prop := fun w ξ => ∃ v, G.grow v w ∧ φ v ξ

/-- The claim holds at every record in the future. -/
def hence (G : Growth R) (φ : R → X → Prop) : R → X → Prop := fun w ξ => ∀ v, G.grow w v → φ v ξ

/-- `φ` implies `ψ`. -/
def Below (φ ψ : R → X → Prop) : Prop := ∀ w ξ, φ w ξ → ψ w ξ

/-- Growth composes. -/
def Trans (G : Growth R) : Prop := ∀ a b c, G.grow a b → G.grow b c → G.grow a c

theorem once_monotone {G : Growth R} (ht : Trans G) (φ : R → X → Prop) :
    Monotone G (once G φ) :=
  fun _ _ _ ⟨a, ha, hφ⟩ hg => ⟨a, ht _ _ _ ha hg, hφ⟩

theorem hence_monotone {G : Growth R} (ht : Trans G) (φ : R → X → Prop) :
    Monotone G (hence G φ) :=
  fun _ _ _ h hg a ha => h a (ht _ _ _ hg ha)

/-- `once` is left adjoint to the inclusion of the monotone claims. -/
theorem once_adjoint {G : Growth R} {φ ψ : R → X → Prop} (hψ : Monotone G ψ) :
    Below (once G φ) ψ ↔ Below φ ψ :=
  ⟨fun h w ξ hφ => h w ξ ⟨w, G.refl w, hφ⟩,
    fun h w ξ ⟨a, ha, hφ⟩ => hψ a w ξ (h a ξ hφ) ha⟩

/-- `hence` is right adjoint to the inclusion of the monotone claims. -/
theorem hence_adjoint {G : Growth R} {φ ψ : R → X → Prop} (hψ : Monotone G ψ) :
    Below ψ (hence G φ) ↔ Below ψ φ :=
  ⟨fun h w ξ hw => h w ξ hw w (G.refl w), fun h w ξ hw v hg => h v ξ (hψ w v ξ hw hg)⟩

/-! ## `once` and bounded certificates -/

/-- **`once` keeps bounded certificates.** The certificate names a past
    record, a certificate for the claim there, and a certificate for the
    growth. The bound `α` covers the past: at every earlier record it covers
    the record size, the budget there, and the certificate for the step. -/
theorem once_within (hS : S.Closed) (Z : Sizing S) {eR : S.Enc R} {G : Growth R}
    {φ : R → X → Prop} {β α : R → Nat} (hφ : CertifiableWithin Z eR β φ)
    (hβ : ∀ {W : Type} (eW : S.Enc W), S.Dec (S.prod eR eW) (fun p => Z.size eW p.2 ≤ β p.1))
    {Q : Type} (eQ : S.Enc Q) (Step : R × R → Q → Prop)
    (hStep : S.Dec (S.prod (S.prod eR eR) eQ) (fun p => Step p.1 p.2))
    (hsound : ∀ a w q, Step (a, w) q → G.grow a w)
    (hcomplete : ∀ a w, G.grow a w → ∃ q, Z.size eQ q ≤ α w ∧ Step (a, w) q)
    (hpast : ∀ a w, G.grow a w → Z.size eR a ≤ α w ∧ β a ≤ α w) :
    CertifiableWithin Z eR (fun w => 3 * α w + 2 * Z.over) (once G φ) := by
  obtain ⟨W, eW, Chk, hD, hiff⟩ := hφ
  refine ⟨R × (W × Q), S.prod eR (S.prod eW eQ),
    fun w c => (Chk c.1 c.2.1 ∧ Z.size eW c.2.1 ≤ β c.1) ∧ Step (c.1, w) c.2.2, ?_, ?_⟩
  · refine hS.dec_and (hS.dec_and ?_ ?_) ?_
    · exact hS.dec_comp (f := fun q : R × (R × (W × Q)) => (q.2.1, q.2.2.1)) hD
        (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
          (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd)))
    · exact hS.dec_comp (f := fun q : R × (R × (W × Q)) => (q.2.1, q.2.2.1)) (hβ eW)
        (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
          (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd)))
    · exact hS.dec_comp (f := fun q : R × (R × (W × Q)) => ((q.2.1, q.1), q.2.2.2)) hStep
        (hS.fn_pair (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd) hS.fn_fst)
          (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)))
  · intro w ξ
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨t, hb, ht⟩ := (hiff a ξ).mp h
      obtain ⟨q, hq, hs⟩ := hcomplete a w ha
      obtain ⟨h1, h2⟩ := hpast a w ha
      have h3 := Z.pair_le eR (S.prod eW eQ) (a, (t, q))
      have h4 := Z.pair_le eW eQ (t, q)
      refine ⟨(a, (t, q)), ?_, ⟨ht, hb⟩, hs⟩
      simp only at h3 h4 ⊢
      omega
    · rintro ⟨⟨a, t, q⟩, -, ⟨ht, hb⟩, hs⟩
      exact ⟨a, hsound a w q hs, (hiff a ξ).mpr ⟨t, hb, ht⟩⟩

/-- **A falling budget can break `once`.** The claim is certifiable within
    the budget, and the claim that it once held is not. -/
theorem once_budget_drop (eR : sized.Enc Bool) :
    let early : Bool → Unit → Prop := fun w _ => w = false
    CertifiableWithin sizes eR starving early ∧
      ¬ CertifiableWithin sizes eR starving (once twoStep early) := by
  constructor
  · refine ⟨Unit, ⟨fun _ => 1, fun _ => Nat.le_refl 1⟩, fun w _ => w = false, trivial, ?_⟩
    rintro w _
    refine ⟨fun h => ⟨(), ?_, h⟩, fun ⟨_, _, h⟩ => h⟩
    cases h
    decide
  · rintro ⟨W, eW, Chk, -, h⟩
    obtain ⟨t, hb, -⟩ := (h true ()).mp ⟨false, Or.inr ⟨rfl, rfl⟩, rfl⟩
    exact absurd (Nat.le_trans (eW.property t) hb) (by decide)

/-! ## `hence` and the diagonal

A code `e` names a checker `T e`. A record is a code with a counter, and
growth raises the counter. -/

/-- The counter rises, the code stays. -/
def tick (Code : Type) : Growth (Code × Nat) :=
  ⟨fun p q => p.1 = q.1 ∧ p.2 ≤ q.2, fun _ => ⟨rfl, Nat.le_refl _⟩⟩

theorem tick_trans (Code : Type) : Trans (tick Code) :=
  fun _ _ _ h k => ⟨h.1.trans k.1, Nat.le_trans h.2 k.2⟩

/-- The checker `e` does not accept its own record on the certificate `k`. -/
def quiet {Code : Type} (T : Code → Code × Nat → Nat → Bool) : Code × Nat → Unit → Prop :=
  fun p _ => T p.1 (p.1, 0) p.2 = false

/-- Some code certifies the claim. -/
def Coded {Code : Type} (T : Code → Code × Nat → Nat → Bool) (φ : Code × Nat → Unit → Prop) :
    Prop := ∃ e, ∀ p ξ, φ p ξ ↔ ∃ t, T e p t = true

/-- Some code certifies the claim within the budget. -/
def CodedWithin {Code : Type} (T : Code → Code × Nat → Nat → Bool) (β : Code × Nat → Nat)
    (φ : Code × Nat → Unit → Prop) : Prop :=
  ∃ e, ∀ p ξ, φ p ξ ↔ ∃ t, t ≤ β p ∧ T e p t = true

/-- **The diagonal.** For every enumeration of checkers, computable or not,
    no code certifies `hence quiet`. The claim `quiet` itself is decided by
    one evaluation of `T`. -/
theorem hence_diagonal {Code : Type} (T : Code → Code × Nat → Nat → Bool) :
    ¬ Coded T (hence (tick Code) (quiet T)) := by
  rintro ⟨e, he⟩
  have no : ¬ ∃ t, T e (e, 0) t = true := by
    intro h
    have hq := (he (e, 0) ()).mpr h
    obtain ⟨t, ht⟩ := h
    exact Bool.noConfusion (ht.symm.trans (hq (e, t) ⟨rfl, Nat.zero_le t⟩))
  refine no ((he (e, 0) ()).mp ?_)
  rintro ⟨e', k⟩ ⟨h, -⟩
  cases h
  show T e (e, 0) k = false
  cases hk : T e (e, 0) k with
  | false => rfl
  | true => exact absurd ⟨k, hk⟩ no

/-- At a stratum whose certifiable claims all have codes, `hence quiet` is
    not certifiable. -/
theorem hence_not_certifiable {Code : Type} (T : Code → Code × Nat → Nat → Bool)
    (eR : S.Enc (Code × Nat))
    (hT : ∀ φ : Code × Nat → Unit → Prop, Certifiable S eR φ → Coded T φ) :
    ¬ Certifiable S eR (hence (tick Code) (quiet T)) :=
  fun h => hence_diagonal T (hT _ h)

/-- No class of coded claims that holds every principal future has a greatest
    monotone member below `quiet`. -/
theorem no_best_below_quiet {Code : Type} (T : Code → Code × Nat → Nat → Bool)
    (𝒞 : (Code × Nat → Unit → Prop) → Prop) (h𝒞 : ∀ φ, 𝒞 φ → Coded T φ)
    (hup : ∀ p, 𝒞 (fun q _ => (tick Code).grow p q)) :
    ¬ ∃ ψ, 𝒞 ψ ∧ Monotone (tick Code) ψ ∧ Below ψ (quiet T) ∧
      ∀ χ, 𝒞 χ → Monotone (tick Code) χ → Below χ (quiet T) → Below χ ψ := by
  rintro ⟨ψ, hc, hm, hle, hbest⟩
  obtain ⟨e, he⟩ := h𝒞 ψ hc
  refine hence_diagonal T ⟨e, fun p ξ => Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (he p ξ)⟩
  · exact hbest _ (hup p) (fun _ _ _ h1 h2 => tick_trans Code _ _ _ h1 h2)
      (fun q _ hq => h q hq) p ξ ((tick Code).refl p)
  · exact (hence_adjoint hm).mpr hle p ξ h

/-- Codes of a small verifier: `quiet`, the constantly true claim, and the
    futures of single records. -/
inductive Small where
  | quiet
  | top
  | future (a : Small) (j : Nat)
  deriving DecidableEq

/-- The verifier, by recursion on the certificate. -/
def small : Small → Small × Nat → Nat → Bool
  | _, _, 0 => false
  | .quiet, p, t + 1 => p.2 == t && !small p.1 (p.1, 0) t
  | .top, _, _ + 1 => true
  | .future a j, p, _ + 1 => decide (a = p.1 ∧ j ≤ p.2)

/-- Certificates no longer than the counter plus one are enough. -/
theorem small_short (e : Small) (p : Small × Nat) :
    (∃ t, small e p t = true) ↔ ∃ t, t ≤ p.2 + 1 ∧ small e p t = true := by
  refine ⟨?_, fun ⟨t, _, h⟩ => ⟨t, h⟩⟩
  rintro ⟨t, h⟩
  cases t with
  | zero => simp [small] at h
  | succ t =>
    cases e with
    | quiet =>
      refine ⟨t + 1, ?_, h⟩
      simp only [small, Bool.and_eq_true, beq_iff_eq] at h
      omega
    | top => exact ⟨1, by omega, by simp [small]⟩
    | future a j => exact ⟨1, by omega, by simpa [small] using h⟩

theorem small_coded_iff (φ : Small × Nat → Unit → Prop) :
    CodedWithin small (fun p => p.2 + 1) φ ↔ Coded small φ :=
  ⟨fun ⟨e, h⟩ => ⟨e, fun p ξ => (h p ξ).trans (small_short e p).symm⟩,
    fun ⟨e, h⟩ => ⟨e, fun p ξ => (h p ξ).trans (small_short e p)⟩⟩

/-- **Adjoint asymmetry under a bounded budget.** The budget is the counter
    plus one, so it never falls along growth. The claim `quiet small` is
    certifiable within it. So is its least monotone claim above, `once`. Its
    greatest monotone claim below, `hence`, is not certifiable at any budget,
    and no monotone claim certifiable within the budget is greatest below
    `quiet small`. -/
theorem adjoint_asymmetry :
    let β : Small × Nat → Nat := fun p => p.2 + 1
    (∀ p q, (tick Small).grow p q → β p ≤ β q) ∧
    CodedWithin small β (quiet small) ∧
    CodedWithin small β (once (tick Small) (quiet small)) ∧
    ¬ Coded small (hence (tick Small) (quiet small)) ∧
    ¬ ∃ ψ, CodedWithin small β ψ ∧ Monotone (tick Small) ψ ∧ Below ψ (quiet small) ∧
      ∀ χ, CodedWithin small β χ → Monotone (tick Small) χ → Below χ (quiet small) →
        Below χ ψ := by
  refine ⟨fun p q h => Nat.succ_le_succ h.2, (small_coded_iff _).mpr ⟨.quiet, ?_⟩,
    (small_coded_iff _).mpr ⟨.top, ?_⟩, hence_diagonal small,
    no_best_below_quiet small _ (fun φ => (small_coded_iff φ).mp) fun p =>
      (small_coded_iff _).mpr ⟨.future p.1 p.2, ?_⟩⟩
  · rintro ⟨e, k⟩ _
    constructor
    · intro h
      have h : small e (e, 0) k = false := h
      exact ⟨k + 1, by simp [small, h]⟩
    · rintro ⟨t, h⟩
      cases t with
      | zero => simp [small] at h
      | succ t =>
        simp only [small, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨rfl, h⟩ := h
        exact h
  · rintro ⟨e, k⟩ _
    refine ⟨fun _ => ⟨1, by simp [small]⟩, fun _ => ⟨(e, 0), ⟨rfl, Nat.zero_le k⟩, ?_⟩⟩
    show small e (e, 0) 0 = false
    simp [small]
  · rintro ⟨e, k⟩ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨1, by simpa [small] using ⟨h1, h2⟩⟩
    · rintro ⟨t, h⟩
      cases t with
      | zero => simp [small] at h
      | succ t =>
        simp only [small, decide_eq_true_eq] at h
        exact h

/-! ## Best approximations by bounded certifiable claims -/

/-- The claims with a checker from `𝒟` and certificates within the budget. -/
def Within {W : Type} (𝒟 : (R → W → Prop) → Prop) (cost : W → Nat) (β : R → Nat)
    (P : R → Prop) : Prop :=
  ∃ Chk, 𝒟 Chk ∧ ∀ w, P w ↔ ∃ t, cost t ≤ β w ∧ Chk w t

/-- The checkers may be changed at one record. -/
structure PointClosed {W : Type} (𝒟 : (R → W → Prop) → Prop) : Prop where
  remove : ∀ Chk a, 𝒟 Chk → 𝒟 (fun w t => Chk w t ∧ w ≠ a)
  add : ∀ Chk a, 𝒟 Chk → 𝒟 (fun w t => Chk w t ∨ w = a)

/-- Some certificate fits the budget at this record. -/
def Fed {W : Type} (cost : W → Nat) (β : R → Nat) (w : R) : Prop := ∃ t, cost t ≤ β w

variable {W : Type} {𝒟 : (R → W → Prop) → Prop} {cost : W → Nat} {β : R → Nat}

theorem Within.fed {P : R → Prop} (h : Within 𝒟 cost β P) {w : R} (hw : P w) : Fed cost β w := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨t, ht, _⟩ := (h w).mp hw
  exact ⟨t, ht⟩

theorem Within.remove (h𝒟 : PointClosed 𝒟) {P : R → Prop} (h : Within 𝒟 cost β P) (a : R) :
    Within 𝒟 cost β (fun w => P w ∧ w ≠ a) := by
  obtain ⟨Chk, hD, h⟩ := h
  refine ⟨_, h𝒟.remove Chk a hD, fun w => ⟨fun ⟨hP, hne⟩ => ?_, fun ⟨t, hb, ht, hne⟩ =>
    ⟨(h w).mpr ⟨t, hb, ht⟩, hne⟩⟩⟩
  obtain ⟨t, hb, ht⟩ := (h w).mp hP
  exact ⟨t, hb, ht, hne⟩

theorem Within.add (h𝒟 : PointClosed 𝒟) {P : R → Prop} (h : Within 𝒟 cost β P) {a : R}
    (ha : Fed cost β a) : Within 𝒟 cost β (fun w => P w ∨ w = a) := by
  obtain ⟨Chk, hD, h⟩ := h
  refine ⟨_, h𝒟.add Chk a hD, fun w => ⟨?_, ?_⟩⟩
  · rintro (hP | rfl)
    · obtain ⟨t, hb, ht⟩ := (h w).mp hP
      exact ⟨t, hb, Or.inl ht⟩
    · obtain ⟨t, hb⟩ := ha
      exact ⟨t, hb, Or.inr rfl⟩
  · rintro ⟨t, hb, ht | e⟩
    · exact Or.inl ((h w).mpr ⟨t, hb, ht⟩)
    · exact Or.inr e

/-- The constructive core of the upper side: a least certifiable claim above
    `P` holds nowhere that `P` is refuted. No law of excluded middle. -/
theorem best_above_core (h𝒟 : PointClosed 𝒟) {P Q : R → Prop} (hQ : Within 𝒟 cost β Q)
    (hPQ : ∀ w, P w → Q w)
    (hbest : ∀ Q', Within 𝒟 cost β Q' → (∀ w, P w → Q' w) → ∀ w, Q w → Q' w) :
    ∀ w, Q w → ¬ ¬ P w := fun a ha hn =>
  (hbest _ (hQ.remove h𝒟 a) (fun w hw => ⟨hPQ w hw, fun e => hn (e ▸ hw)⟩) a ha).2 rfl

/-- **Best approximation from above, every budget.** A least certifiable
    claim above `P` exists exactly when `P` is already certifiable. -/
theorem best_above_iff (h𝒟 : PointClosed 𝒟) (P : R → Prop) :
    (∃ Q, Within 𝒟 cost β Q ∧ (∀ w, P w → Q w) ∧
      ∀ Q', Within 𝒟 cost β Q' → (∀ w, P w → Q' w) → ∀ w, Q w → Q' w) ↔
      Within 𝒟 cost β P := by
  constructor
  · rintro ⟨Q, hQ, hPQ, hbest⟩
    have e : Q = P := funext fun w => propext
      ⟨fun h => Classical.byContradiction (best_above_core h𝒟 hQ hPQ hbest w h), hPQ w⟩
    exact e ▸ hQ
  · exact fun h => ⟨P, h, fun _ => id, fun _ _ hle => hle⟩

/-- **Best approximation from below, every budget.** A greatest certifiable
    claim below `P` exists exactly when `P`, cut to the records where some
    certificate fits, is certifiable. No law of excluded middle. -/
theorem best_below_iff (h𝒟 : PointClosed 𝒟) (P : R → Prop) :
    (∃ Q, Within 𝒟 cost β Q ∧ (∀ w, Q w → P w) ∧
      ∀ Q', Within 𝒟 cost β Q' → (∀ w, Q' w → P w) → ∀ w, Q' w → Q w) ↔
      Within 𝒟 cost β (fun w => P w ∧ Fed cost β w) := by
  constructor
  · rintro ⟨Q, hQ, hQP, hbest⟩
    have e : Q = fun w => P w ∧ Fed cost β w := funext fun w => propext
      ⟨fun h => ⟨hQP w h, hQ.fed h⟩, fun ⟨hP, hf⟩ =>
        hbest _ (hQ.add h𝒟 hf) (fun v hv => hv.elim (hQP v) fun e => e ▸ hP) w (Or.inr rfl)⟩
    exact e ▸ hQ
  · intro h
    exact ⟨_, h, fun _ h => h.1, fun Q' hQ' hle w hw => ⟨hle w hw, hQ'.fed hw⟩⟩

/-- **The two sides separate at a starved record.** Over all checkers, with a
    budget that starves one record, the constantly true claim has a greatest
    certifiable claim below it and no least one above it. -/
theorem starved_sides :
    let 𝒜 : (Bool → Unit → Prop) → Prop := fun _ => True
    let one : Unit → Nat := fun _ => 1
    (∃ Q, Within 𝒜 one starving Q ∧ (∀ w, Q w → True) ∧
      ∀ Q', Within 𝒜 one starving Q' → (∀ w, Q' w → True) → ∀ w, Q' w → Q w) ∧
    ¬ ∃ Q, Within 𝒜 one starving Q ∧ (∀ w, True → Q w) ∧
      ∀ Q', Within 𝒜 one starving Q' → (∀ w, True → Q' w) → ∀ w, Q w → Q' w := by
  intro 𝒜 one
  have h𝒜 : PointClosed 𝒜 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  constructor
  · exact (best_below_iff h𝒜 fun _ => True).mpr ⟨fun _ _ => True, trivial, fun w =>
      ⟨fun ⟨_, t, ht⟩ => ⟨t, ht, trivial⟩, fun ⟨t, ht, _⟩ => ⟨trivial, t, ht⟩⟩⟩
  · rintro ⟨Q, hQ, hle, -⟩
    obtain ⟨t, ht⟩ := hQ.fed (hle true trivial)
    exact absurd ht (by decide)

end FactoringTrustExt
