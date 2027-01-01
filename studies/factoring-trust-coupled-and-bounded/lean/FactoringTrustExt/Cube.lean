import FactoringTrustExt.Coupled
import FactoringTrustExt.Rank

/-!
# Cube: eight settings of rank three, sixteen settings of rank four

A setting chooses whether the context is hidden from the verifier, whether
the verifier is bounded, and which growth steps are live. The bounded
verifier used here is `gauge`: an encoding is an involution, and a predicate
is decidable when the involution preserves it.

* `verdict_iff`: at every setting the verdict is the conjunction of the
  conditions that the setting puts in force.
* `sixteen_profiles`: one finite system carries a claim for every subset of
  the four conditions.
* `sixteen_settings_rank`: when the frozen steps and the context-moving steps
  are switched separately, the rank is exactly four.
* `eight_settings_rank`: when they are switched together, it is exactly
  three. Coupled growth alone adds no axis.
-/

namespace FactoringTrustExt

variable {R X : Type}

/-- An involution. -/
structure Invol (α : Type) where
  σ : α → α
  inv : ∀ a, σ (σ a) = a

/-- The identity involution. -/
def still (α : Type) : Invol α := ⟨id, fun _ => rfl⟩

/-- Encodings are involutions, decidable predicates are the invariant ones,
    admissible maps are the equivariant ones. -/
def gauge : Stratum.{0} where
  Enc := Invol
  prod a b := ⟨fun p => (a.σ p.1, b.σ p.2), fun p => by rw [a.inv, b.inv]⟩
  Dec e p := ∀ a, p (e.σ a) ↔ p a
  Fn ea eb f := ∀ a, f (ea.σ a) = eb.σ (f a)

theorem gauge_closed : gauge.Closed where
  dec_comp := by
    intro α β ea eb p f hp hf a
    show p (f (ea.σ a)) ↔ p (f a)
    rw [hf a]
    exact hp (f a)
  dec_and := fun hp hq a => and_congr (hp a) (hq a)
  fn_comp := by
    intro α β γ ea eb ec f g hg hf a
    show g (f (ea.σ a)) = ec.σ (g (f a))
    rw [hf a]
    exact hg (f a)
  fn_fst := fun _ => rfl
  fn_snd := fun _ => rfl
  fn_pair := fun hf hg a => Prod.ext (hf a) (hg a)

/-- Equality is decidable at every encoding. -/
theorem gauge_dec_eq {K : Type} (e : Invol K) :
    gauge.Dec (gauge.prod (α := K) (β := K) e e) (fun p => p.1 = p.2) := by
  intro p
  refine ⟨fun h => ?_, fun h => congrArg e.σ h⟩
  have h : e.σ p.1 = e.σ p.2 := h
  show p.1 = p.2
  rw [← e.inv p.1, h, e.inv]

/-- The claim does not separate a record from its image. -/
def Invariant (e : Invol R) (φ : R → X → Prop) : Prop := ∀ w ξ, φ (e.σ w) ξ ↔ φ w ξ

theorem gauge_certifiable_iff (e : Invol R) (φ : R → X → Prop) :
    Certifiable gauge e φ ↔ Determined φ ∧ Invariant e φ := by
  constructor
  · intro h
    refine ⟨h.determined, ?_⟩
    obtain ⟨W, eW, Chk, hD, hiff⟩ := h
    have push : ∀ w t, Chk (e.σ w) (Invol.σ eW t) ↔ Chk w t := fun w t => hD (w, t)
    intro w ξ
    rw [hiff, hiff]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Invol.σ eW t, ?_⟩
      have := (push (e.σ w) t).mpr ht
      rwa [e.inv] at this
    · rintro ⟨t, ht⟩
      exact ⟨_, (push w t).mpr ht⟩
  · rintro ⟨hd, hi⟩
    refine ⟨Unit, still Unit, fun w _ => ∃ ξ, φ w ξ, fun p => ?_, fun w ξ => ?_⟩
    · exact ⟨fun ⟨ξ, h⟩ => ⟨ξ, (hi p.1 ξ).mp h⟩, fun ⟨ξ, h⟩ => ⟨ξ, (hi p.1 ξ).mpr h⟩⟩
    · exact ⟨fun h => ⟨(), ξ, h⟩, fun ⟨_, ζ, h⟩ => (hd w ζ ξ).mp h⟩

/-- Axis `C` at `gauge`, contexts encoded by the identity. -/
theorem gauge_given_iff (e : Invol R) (φ : R → X → Prop) :
    CertifiableGiven gauge e (still X) φ ↔ Invariant e φ := by
  refine (gauge_certifiable_iff (X := Unit) (gauge.prod e (still X)) _).trans ?_
  exact ⟨fun h w ξ => h.2 (w, ξ) (), fun h => ⟨fun _ _ _ => Iff.rfl, fun p _ => h p.1 p.2⟩⟩

/-! ## Settings -/

/-- The growth with its frozen steps and its moving steps switched by `f`
    and `m`. Identity steps are always present. -/
def live (G : Growth (R × X)) (f m : Bool) : Growth (R × X) :=
  ⟨fun p q => p = q ∨
    (G.grow p q ∧ ((p.2 = q.2 ∧ f = true) ∨ (p.2 ≠ q.2 ∧ m = true))), fun _ => Or.inl rfl⟩

theorem monoC_live (G : Growth (R × X)) (φ : R → X → Prop) (f m : Bool) :
    MonoC (live G f m) φ ↔
      (f = true → MonoC (frozen G) φ) ∧ (m = true → MonoC (moving G) φ) := by
  constructor
  · intro h
    refine ⟨fun hf w ξ v ζ hφ hg => h w ξ v ζ hφ (Or.inr ⟨hg.1, Or.inl ⟨hg.2, hf⟩⟩), ?_⟩
    rintro hm w ξ v ζ hφ (hg | hg)
    · exact h w ξ v ζ hφ (Or.inl hg)
    · exact h w ξ v ζ hφ (Or.inr ⟨hg.1, Or.inr ⟨hg.2, hm⟩⟩)
  · rintro ⟨hf, hm⟩ w ξ v ζ hφ (e | ⟨hg, ⟨e, h⟩ | ⟨e, h⟩⟩)
    · cases e
      exact hφ
    · exact hf h w ξ v ζ hφ ⟨hg, e⟩
    · exact hm h w ξ v ζ hφ (Or.inr ⟨hg, e⟩)

/-- Whether `φ` is verifiable at a setting: `h` hides the context, `b`
    bounds the verifier, `f` and `m` switch the two kinds of step. A context
    that is not hidden is part of the record. -/
def Verdict (e : Invol R) (G : Growth (R × X)) (φ : R → X → Prop) (h b f m : Bool) : Prop :=
  match h, b with
  | true, true => CoupledVerifiable gauge e (id : R → R) (live G f m) φ
  | true, false => CoupledVerifiable oracle.{0} PUnit.unit (id : R → R) (live G f m) φ
  | false, true =>
      Verifiable gauge (gauge.prod e (still X)) (id : R × X → R × X) (live G f m).grow (recorded φ)
  | false, false =>
      Verifiable oracle.{0} PUnit.unit (id : R × X → R × X) (live G f m).grow (recorded φ)

/-- **Every setting reads off its own conditions.** -/
theorem verdict_iff (e : Invol R) (G : Growth (R × X)) (φ : R → X → Prop) (h b f m : Bool) :
    Verdict e G φ h b f m ↔
      (h = true → Determined φ) ∧ (b = true → CertifiableGiven gauge e (still X) φ) ∧
        (f = true → MonoC (frozen G) φ) ∧ (m = true → MonoC (moving G) φ) := by
  have hrec : Monotone (live G f m) (recorded φ) ↔ MonoC (live G f m) φ :=
    ⟨fun k w ξ v ζ hφ hg => k (w, ξ) (v, ζ) () hφ hg, fun k p q _ hφ hg => k _ _ _ _ hφ hg⟩
  rw [gauge_given_iff, ← monoC_live]
  cases h <;> cases b
  · refine (verifiable_iff (eR := PUnit.unit) oracle_closed id trivial trivial
      (cohesive_of_injective _ fun _ _ e => e) _).trans ?_
    simp [oracle_certifiable_iff, recorded_determined, hrec]
  · refine (verifiable_iff (eR := gauge.prod e (still X)) gauge_closed id (fun _ => rfl)
      (gauge_dec_eq _) (cohesive_of_injective _ fun _ _ e => e) _).trans ?_
    have hc : Certifiable gauge (gauge.prod e (still X)) (recorded φ) ↔ Invariant e φ :=
      gauge_given_iff e φ
    simp [hc, hrec]
  · refine (coupled_iff_certifiable (eR := PUnit.unit) oracle_closed id trivial trivial
      (cohesive_of_injective _ fun _ _ e => e) _).trans ?_
    simp [oracle_certifiable_iff]
  · refine (coupled_iff_certifiable (eR := e) gauge_closed id (fun _ => rfl)
      (gauge_dec_eq _) (cohesive_of_injective _ fun _ _ e => e) _).trans ?_
    simp [gauge_certifiable_iff, and_assoc]

/-! ## One finite system for all sixteen profiles -/

/-- Four records. The involution swaps the last two. -/
def swap23 : Invol (Fin 4) where
  σ := fun a => match a with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  inv := by decide

/-- Two steps besides the identity steps: `(1, true)` to `(0, false)` moves
    the context, `(3, false)` to `(0, false)` keeps it. -/
def twoMoves : Growth (Fin 4 × Bool) :=
  ⟨fun p q => p = q ∨ (p = (1, true) ∧ q = (0, false)) ∨ (p = (3, false) ∧ q = (0, false)),
    fun _ => Or.inl rfl⟩

/-- The claim with truth table `n`, bit `2 * r + x` at the state `(r, x)`. -/
def table (n : Nat) : Fin 4 → Bool → Prop := fun r x => n.testBit (2 * r.val + x.toNat) = true

/-- A truth table for each subset of the four conditions. -/
def tableFor : Bool → Bool → Bool → Bool → Nat
  | true, true, true, true => 0
  | true, true, true, false => 12
  | true, true, false, true => 240
  | true, true, false, false => 252
  | true, false, true, true => 48
  | true, false, true, false => 60
  | true, false, false, true => 192
  | true, false, false, false => 204
  | false, true, true, true => 1
  | false, true, true, false => 8
  | false, true, false, true => 80
  | false, true, false, false => 88
  | false, false, true, true => 16
  | false, false, true, false => 24
  | false, false, false, true => 64
  | false, false, false, false => 72

instance (n : Nat) (r : Fin 4) (x : Bool) : Decidable (table n r x) :=
  inferInstanceAs (Decidable (_ = true))

instance (p q : Fin 4 × Bool) : Decidable (twoMoves.grow p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (p q : Fin 4 × Bool) : Decidable ((frozen twoMoves).grow p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (p q : Fin 4 × Bool) : Decidable ((moving twoMoves).grow p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **All sixteen profiles occur** on four records, two contexts and two
    steps. -/
theorem sixteen_profiles : ∀ d c f m : Bool,
    (Determined (table (tableFor d c f m)) ↔ d = true) ∧
    (CertifiableGiven gauge swap23 (still Bool) (table (tableFor d c f m)) ↔ c = true) ∧
    (MonoC (frozen twoMoves) (table (tableFor d c f m)) ↔ f = true) ∧
    (MonoC (moving twoMoves) (table (tableFor d c f m)) ↔ m = true) := by
  intro d c f m
  rw [gauge_given_iff]
  unfold Determined Invariant MonoC
  revert d c f m
  decide +kernel

/-! ## The ranks -/

/-- A setting of the four switches. -/
abbrev Setting4 := Bool × Bool × Bool × Bool

/-- A claim fails at a setting when it is not verifiable there. -/
def Fail4 (φ : Fin 4 → Bool → Prop) (s : Setting4) : Prop :=
  ¬ Verdict swap23 twoMoves φ s.1 s.2.1 s.2.2.1 s.2.2.2

/-- Failure at a setting of three switches, one growth switch for both kinds
    of step. -/
def Fail3 (φ : Fin 4 → Bool → Prop) (s : Bool × Bool × Bool) : Prop :=
  ¬ Verdict swap23 twoMoves φ s.1 s.2.1 s.2.2 s.2.2

theorem fail4_iff (φ : Fin 4 → Bool → Prop) (s : Setting4) :
    Fail4 φ s ↔ (¬ Determined φ ∧ s.1 = true) ∨
      (¬ CertifiableGiven gauge swap23 (still Bool) φ ∧ s.2.1 = true) ∨
      (¬ MonoC (frozen twoMoves) φ ∧ s.2.2.1 = true) ∨
      (¬ MonoC (moving twoMoves) φ ∧ s.2.2.2 = true) := by
  unfold Fail4
  rw [verdict_iff]
  simp only [Classical.not_and_iff_not_or_not, Classical.not_imp, and_comm]

theorem fail3_iff (φ : Fin 4 → Bool → Prop) (s : Bool × Bool × Bool) :
    Fail3 φ s ↔ (¬ Determined φ ∧ s.1 = true) ∨
      (¬ CertifiableGiven gauge swap23 (still Bool) φ ∧ s.2.1 = true) ∨
      (¬ MonoC twoMoves φ ∧ s.2.2 = true) := by
  refine (fail4_iff φ (s.1, s.2.1, s.2.2, s.2.2)).trans ?_
  rw [monoC_split twoMoves φ, Classical.not_and_iff_not_or_not, or_and_right]

/-- Four claims, each with exactly one failing condition. -/
def lone (i : Fin 4) : Fin 4 → Bool → Prop :=
  table (tableFor (i != 0) (i != 1) (i != 2) (i != 3))

/-- The four settings with exactly one switch on. -/
def only (i : Fin 4) : Setting4 := (i == 0, i == 1, i == 2, i == 3)

theorem lone_fails (i j : Fin 4) : Fail4 (lone i) (only j) ↔ i = j := by
  rw [fail4_iff]
  obtain ⟨h1, h2, h3, h4⟩ := sixteen_profiles (i != 0) (i != 1) (i != 2) (i != 3)
  unfold lone only
  rw [h1, h2, h3, h4]
  clear h1 h2 h3 h4
  revert i j
  decide

/-- **Rank four.** With the frozen steps and the context-moving steps
    switched separately, four rectangles cover the failure relation and no
    smaller number does. -/
theorem sixteen_settings_rank :
    (∃ (A : Fin 4 → (Fin 4 → Bool → Prop) → Prop) (B : Fin 4 → Setting4 → Prop),
      Cover Fail4 A B) ∧
    ∀ m (A : Fin m → (Fin 4 → Bool → Prop) → Prop) (B : Fin m → Setting4 → Prop),
      Cover Fail4 A B → 4 ≤ m := by
  constructor
  · refine ⟨fun i φ => match i with
      | 0 => ¬ Determined φ
      | 1 => ¬ CertifiableGiven gauge swap23 (still Bool) φ
      | 2 => ¬ MonoC (frozen twoMoves) φ
      | 3 => ¬ MonoC (moving twoMoves) φ, fun i s => match i with
      | 0 => s.1 = true
      | 1 => s.2.1 = true
      | 2 => s.2.2.1 = true
      | 3 => s.2.2.2 = true, fun φ s => (fail4_iff φ s).trans ⟨?_, ?_⟩⟩
    · rintro (h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    · rintro ⟨i, h⟩
      match i with
      | 0 => exact Or.inl h
      | 1 => exact Or.inr (Or.inl h)
      | 2 => exact Or.inr (Or.inr (Or.inl h))
      | 3 => exact Or.inr (Or.inr (Or.inr h))
  · intro m A B hc
    exact cover_lower_bound lone only (fun i => (lone_fails i i).mpr rfl)
      (fun i j hne h => hne ((lone_fails i j).mp h.1)) hc

/-- **Rank three.** With one switch for all growth steps, context-moving
    steps included, three rectangles cover the failure relation and no
    smaller number does. -/
theorem eight_settings_rank :
    (∃ (A : Fin 3 → (Fin 4 → Bool → Prop) → Prop) (B : Fin 3 → Bool × Bool × Bool → Prop),
      Cover Fail3 A B) ∧
    ∀ m (A : Fin m → (Fin 4 → Bool → Prop) → Prop) (B : Fin m → Bool × Bool × Bool → Prop),
      Cover Fail3 A B → 3 ≤ m := by
  constructor
  · refine ⟨fun i φ => match i with
      | 0 => ¬ Determined φ
      | 1 => ¬ CertifiableGiven gauge swap23 (still Bool) φ
      | 2 => ¬ MonoC twoMoves φ, fun i s => match i with
      | 0 => s.1 = true
      | 1 => s.2.1 = true
      | 2 => s.2.2 = true, fun φ s => (fail3_iff φ s).trans ⟨?_, ?_⟩⟩
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨i, h⟩
      match i with
      | 0 => exact Or.inl h
      | 1 => exact Or.inr (Or.inl h)
      | 2 => exact Or.inr (Or.inr h)
  · intro m A B hc
    let f : Fin 3 → Fin 4 := fun i => ⟨i.val, by omega⟩
    let g : Fin 3 → Bool × Bool × Bool := fun i => (i == 0, i == 1, i == 2)
    have key : ∀ i j, Fail3 (lone (f i)) (g j) ↔ i = j := by
      intro i j
      refine (fail4_iff _ ((g j).1, (g j).2.1, (g j).2.2, (g j).2.2)).trans ?_
      obtain ⟨h1, h2, h3, h4⟩ :=
        sixteen_profiles (f i != 0) (f i != 1) (f i != 2) (f i != 3)
      unfold lone
      rw [h1, h2, h3, h4]
      clear h1 h2 h3 h4
      revert i j
      decide
    exact cover_lower_bound (fun i => lone (f i)) g (fun i => (key i i).mpr rfl)
      (fun i j hne h => hne ((key i j).mp h.1)) hc

end FactoringTrustExt
