/-!
# Model: records, contexts, strata, schemes

The definitions of a stratum, a scheme, determination, certifiability,
monotonicity and cohesion follow the public definitions of T. DeHerrera and
Z. Collier, "Factoring Trust: An Exact Representation of Verification"
(github.com/Cyphrme/factoring-trust, Apache-2.0). They are restated here so
that the extensions compile with no dependency. Every proof is written for
this library.
-/

namespace FactoringTrustExt

universe u

/-- A verifier class: encodings, decidable predicates, admissible maps. -/
structure Stratum : Type (u + 1) where
  Enc : Type → Type u
  prod : ∀ {α β : Type}, Enc α → Enc β → Enc (α × β)
  Dec : ∀ {α : Type}, Enc α → (α → Prop) → Prop
  Fn : ∀ {α β : Type}, Enc α → Enc β → (α → β) → Prop

/-- The closure used by the characterization. -/
structure Stratum.Closed (S : Stratum.{u}) : Prop where
  dec_comp : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β} {p : β → Prop} {f : α → β},
    S.Dec eb p → S.Fn ea eb f → S.Dec ea (fun a => p (f a))
  dec_and : ∀ {α : Type} {ea : S.Enc α} {p q : α → Prop},
    S.Dec ea p → S.Dec ea q → S.Dec ea (fun a => p a ∧ q a)
  fn_comp : ∀ {α β γ : Type} {ea : S.Enc α} {eb : S.Enc β} {ec : S.Enc γ}
    {f : α → β} {g : β → γ}, S.Fn eb ec g → S.Fn ea eb f → S.Fn ea ec (fun a => g (f a))
  fn_fst : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β}, S.Fn (S.prod ea eb) ea Prod.fst
  fn_snd : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β}, S.Fn (S.prod ea eb) eb Prod.snd
  fn_pair : ∀ {α β γ : Type} {ea : S.Enc α} {eb : S.Enc β} {ec : S.Enc γ}
    {f : α → β} {g : α → γ},
    S.Fn ea eb f → S.Fn ea ec g → S.Fn ea (S.prod eb ec) (fun a => (f a, g a))

/-- The unbounded verifier. -/
def oracle : Stratum.{u} where
  Enc _ := PUnit
  prod _ _ := PUnit.unit
  Dec _ _ := True
  Fn _ _ _ := True

theorem oracle_closed : oracle.{u}.Closed :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial,
    fun _ _ => trivial⟩

/-- A reflexive relation: `grow w w'` says `w'` is a later state of `w`. -/
structure Growth (R : Type) where
  grow : R → R → Prop
  refl : ∀ w, grow w w

variable {R X : Type}

/-- The reflexive transitive closure of a growth relation. -/
inductive Growth.Star (G : Growth R) : R → R → Prop
  | refl (w : R) : Growth.Star G w w
  | tail {w v u : R} : Growth.Star G w v → G.grow v u → Growth.Star G w u

theorem Growth.Star.trans {G : Growth R} {a b c : R} (h : G.Star a b) (k : G.Star b c) :
    G.Star a c := by
  induction k with
  | refl => exact h
  | tail _ hg ih => exact ih.tail hg

theorem Growth.Star.single {G : Growth R} {a b : R} (h : G.grow a b) : G.Star a b :=
  (Growth.Star.refl a).tail h

/-- A record grows only into itself. -/
def discrete (R : Type) : Growth R := ⟨Eq, fun _ => rfl⟩

/-- Axis `D`: the truth value does not depend on the context. -/
def Determined (φ : R → X → Prop) : Prop := ∀ w ξ ζ, φ w ξ ↔ φ w ζ

/-- Axis `M`: truth persists along growth, the context held fixed. -/
def Monotone (G : Growth R) (φ : R → X → Prop) : Prop :=
  ∀ w v ξ, φ w ξ → G.grow w v → φ v ξ

theorem Monotone.star {G : Growth R} {φ : R → X → Prop} (h : Monotone G φ) :
    ∀ w v ξ, φ w ξ → G.Star w v → φ v ξ := by
  intro w v ξ hφ hs
  induction hs with
  | refl => exact hφ
  | tail _ hg ih => exact h _ _ ξ ih hg

/-- Certifiable from the record alone. -/
def Certifiable (S : Stratum.{u}) (eR : S.Enc R) (φ : R → X → Prop) : Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : R → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧ ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t

/-- Axis `C`: certifiable given the record and the context. -/
def CertifiableGiven (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X)
    (φ : R → X → Prop) : Prop :=
  Certifiable S (S.prod eR eX) (fun (p : R × X) (_ : Unit) => φ p.1 p.2)

/-- A complete verification scheme over the commitment function `κ`. -/
structure Scheme (S : Stratum.{u}) {K : Type} (eK : S.Enc K) (κ : R → K)
    (φ : R → X → Prop) where
  Proof : Type
  eP : S.Enc Proof
  V : K → Proof → Prop
  dec : S.Dec (S.prod eK eP) (fun p => V p.1 p.2)
  complete : ∀ w ξ, φ w ξ → ∃ c, V (κ w) c

/-- Soundness along a reach, the context held outside the reach. -/
def Scheme.Sound {S : Stratum.{u}} {K : Type} {eK : S.Enc K} {κ : R → K}
    {φ : R → X → Prop} (s : Scheme S eK κ φ) (reach : R → R → Prop) : Prop :=
  ∀ w c, s.V (κ w) c → ∀ v ξ, reach w v → φ v ξ

/-- Some scheme for `φ` is sound along `reach`. -/
def Verifiable (S : Stratum.{u}) {K : Type} (eK : S.Enc K) (κ : R → K)
    (reach : R → R → Prop) (φ : R → X → Prop) : Prop :=
  ∃ s : Scheme S eK κ φ, s.Sound reach

/-- Records that `κ` identifies are joined by the closure of growth. -/
def Cohesive {K : Type} (G : Growth R) (κ : R → K) : Prop :=
  ∀ w v, κ w = κ v → G.Star w v

theorem cohesive_of_injective {K : Type} (G : Growth R) {κ : R → K}
    (h : ∀ w v, κ w = κ v → w = v) : Cohesive G κ :=
  fun w v e => h w v e ▸ .refl w

/-- A claim read over the record paired with its context. -/
def recorded (φ : R → X → Prop) : R × X → Unit → Prop := fun p _ => φ p.1 p.2

theorem recorded_determined (φ : R → X → Prop) : Determined (recorded φ) :=
  fun _ _ _ => Iff.rfl

end FactoringTrustExt
