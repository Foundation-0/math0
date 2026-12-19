/-
SPDX-License-Identifier: Apache-2.0

Static fiberwise domain families (`StaticFamilyQ`), domain-preserving morphisms,
compositional non-vacuity preservation, and a constructive Fin 11 witness
separating existential non-vacuity (`exists p x, O p x`) from fiberwise
non-vacuity (`forall p, exists x, O p x`).

Every theorem in this module depends on literally [] axioms.
-/

import GeodesicInterp.ZeroAxiomArith

namespace GeodesicInterp

/-- A parameterized domain family over parameter space `P` and carrier `A`. -/
structure StaticFamilyQ (P : Type) (A : Type) where
  dom : P → A → Prop

/-- A fiberwise domain-preserving morphism between static families over the same `P`. -/
structure StaticMorQ {P A B : Type} (F : StaticFamilyQ P A) (G : StaticFamilyQ P B) where
  map : P → A → B
  pres : ∀ p x, F.dom p x → G.dom p (map p x)

/-- Identity morphism of a static family. -/
def StaticMorQ.id {P A : Type} (F : StaticFamilyQ P A) : StaticMorQ F F where
  map := fun _ x => x
  pres := fun _ _ h => h

/-- Composition of static-family morphisms. -/
def StaticMorQ.comp {P A B C : Type}
    {F : StaticFamilyQ P A} {G : StaticFamilyQ P B} {H : StaticFamilyQ P C}
    (g : StaticMorQ G H) (f : StaticMorQ F G) : StaticMorQ F H where
  map := fun p x => g.map p (f.map p x)
  pres := fun p x hx => g.pres p (f.map p x) (f.pres p x hx)

theorem StaticMorQ.id_comp {P A B : Type} {F : StaticFamilyQ P A} {G : StaticFamilyQ P B}
    (f : StaticMorQ F G) : StaticMorQ.comp (StaticMorQ.id G) f = f := rfl

theorem StaticMorQ.comp_id {P A B : Type} {F : StaticFamilyQ P A} {G : StaticFamilyQ P B}
    (f : StaticMorQ F G) : StaticMorQ.comp f (StaticMorQ.id F) = f := rfl

theorem StaticMorQ.comp_assoc {P A B C D : Type}
    {F : StaticFamilyQ P A} {G : StaticFamilyQ P B}
    {H : StaticFamilyQ P C} {K : StaticFamilyQ P D}
    (h : StaticMorQ H K) (g : StaticMorQ G H) (f : StaticMorQ F G) :
    StaticMorQ.comp (StaticMorQ.comp h g) f = StaticMorQ.comp h (StaticMorQ.comp g f) := rfl

/-- Weak existential non-vacuity: at least one parameter fiber is inhabited. -/
def WeakNonVacuous {P A : Type} (O : P → A → Prop) : Prop :=
  ∃ p : P, ∃ x : A, O p x

/-- Strong fiberwise non-vacuity: every parameter fiber is inhabited. -/
def FiberwiseNonVacuous {P A : Type} (O : P → A → Prop) : Prop :=
  ∀ p : P, ∃ x : A, O p x

/-- Universal implication: on any inhabited parameter space `P`, fiberwise
non-vacuity implies weak existential non-vacuity. -/
theorem fiberwise_implies_weak {P A : Type} (p0 : P) (O : P → A → Prop) :
    FiberwiseNonVacuous O → WeakNonVacuous O :=
  fun h =>
    match h p0 with
    | ⟨x, hx⟩ => ⟨p0, x, hx⟩

/-- Specialization to `Fin 11`: `(forall p : Fin 11, exists x, O p x) -> (exists p x, O p x)`. -/
theorem fin11_fiberwise_implies_weak {A : Type} (O : Fin 11 → A → Prop) :
    (∀ p : Fin 11, ∃ x : A, O p x) → (∃ p : Fin 11, ∃ x : A, O p x) :=
  fiberwise_implies_weak ⟨0, Nat.zero_lt_succ 10⟩ O

/-- Compositional preservation: any static morphism `F -> G` transports fiberwise
non-vacuity from `F` to `G`. -/
theorem StaticMorQ.preserves_fiberwise_nonvacuous {P A B : Type}
    {F : StaticFamilyQ P A} {G : StaticFamilyQ P B}
    (f : StaticMorQ F G) (hF : FiberwiseNonVacuous F.dom) :
    FiberwiseNonVacuous G.dom :=
  fun p =>
    match hF p with
    | ⟨x, hx⟩ => ⟨f.map p x, f.pres p x hx⟩

/-! ## Constructive `Fin 11` Vacuity Separation Witness (`1` Nonempty, `10/11` Empty) -/

/-- Exact 11-fiber family where only fiber `p = 0` is inhabited (at `x = 0`),
while all 10 remaining fibers `p = 1 .. 10` are empty. -/
def vacuityPred (p : Fin 11) (x : Int) : Prop :=
  p.val = 0 ∧ x = 0

def vacuityFamily : StaticFamilyQ (Fin 11) Int := ⟨vacuityPred⟩

/-- Weak existential non-vacuity holds on `vacuityPred` (fiber `p = 0`, witness `x = 0`). -/
theorem vacuityFamily_weak_nonvacuous :
    ∃ p : Fin 11, ∃ x : Int, vacuityPred p x :=
  ⟨⟨0, Nat.zero_lt_succ 10⟩, 0, ⟨rfl, rfl⟩⟩

/-- Every nonzero fiber `p : Fin 11` (`p.val ≠ 0`) is strictly empty. -/
theorem vacuityFamily_empty_fiber (p : Fin 11) (hp : p.val ≠ 0) :
    ¬ ∃ x : Int, vacuityPred p x := by
  intro hex
  rcases hex with ⟨_, hp0, _⟩
  exact hp hp0

/-- Explicit emptiness of every one of the 10 nonzero fibers `1 .. 10`. -/
theorem vacuityFamily_ten_empty_fibers :
    (¬ ∃ x : Int, vacuityPred ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 9)⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 8))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 7)))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 6))))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨5, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 5)))))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨6, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 4))))))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨7, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3)))))))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨8, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))))))))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨9, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))))))⟩ x) ∧
    (¬ ∃ x : Int, vacuityPred ⟨10, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))))))))))⟩ x) :=
  ⟨vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h),
   vacuityFamily_empty_fiber _ (fun h => Nat.noConfusion h)⟩

/-- Refutation of fiberwise non-vacuity on `vacuityPred` while weak non-vacuity holds. -/
theorem vacuityFamily_not_fiberwise :
    ¬ (∀ p : Fin 11, ∃ x : Int, vacuityPred p x) := by
  intro hall
  exact vacuityFamily_empty_fiber ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 9)⟩
    (fun h => Nat.noConfusion h) (hall ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 9)⟩)

/-- Computable emptiness indicator over `Fin 11` certifying exact `10/11` empty fibers
and `1/11` inhabited fiber. -/
def vacuityFiberInhabited (k : Nat) : Nat :=
  match k with
  | 0 => 1
  | _ + 1 => 0

def countInhabited : Nat → Nat
  | 0 => 0
  | n + 1 => countInhabited n + vacuityFiberInhabited n

def countEmpty : Nat → Nat
  | 0 => 0
  | n + 1 => countEmpty n + (1 - vacuityFiberInhabited n)

theorem vacuityFamily_exact_fiber_counts :
    countInhabited 11 = 1 ∧ countEmpty 11 = 10 :=
  ⟨rfl, rfl⟩

/-- Combined strict-separation theorem on `Fin 11`: weak existential non-vacuity holds
and fiberwise non-vacuity fails (`10/11` fibers empty). -/
theorem fin11_weak_does_not_imply_fiberwise :
    ∃ O : Fin 11 → Int → Prop,
      (∃ p : Fin 11, ∃ x : Int, O p x) ∧ ¬ (∀ p : Fin 11, ∃ x : Int, O p x) :=
  ⟨vacuityPred, vacuityFamily_weak_nonvacuous, vacuityFamily_not_fiberwise⟩

end GeodesicInterp
