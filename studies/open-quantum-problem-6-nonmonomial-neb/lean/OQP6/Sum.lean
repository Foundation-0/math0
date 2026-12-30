import Init

/-!
# Finite sums over enumerated types (pure `Init`)
-/

namespace OQP6
open Lean.Grind
attribute [local instance] Semiring.natCast

universe u v

/-- A type with an explicit duplicate-free complete enumeration (`Fintype` surrogate). -/
class Enum (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a : α, a ∈ elems

/-- Number of elements of an enumerated type. -/
def card (α : Type) [Enum α] : Nat := (Enum.elems (α := α)).length

/-- `∑ a ∈ l, f a`. -/
def lsum {α : Type v} {F : Type u} [CommSemiring F] : List α → (α → F) → F
  | [], _ => 0
  | a :: l, f => f a + lsum l f

/-- `∑ a, f a` over an enumerated type. -/
def esum {α : Type} [Enum α] {F : Type u} [CommSemiring F] (f : α → F) : F :=
  lsum Enum.elems f

section lsum
variable {α β : Type v} {F : Type u} [CommSemiring F]

theorem lsum_congr {l : List α} {f g : α → F} (h : ∀ a ∈ l, f a = g a) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem lsum_zero (l : List α) : lsum l (fun _ => (0 : F)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum, ih]; grind

theorem lsum_add (l : List α) (f g : α → F) :
    lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => simp only [lsum]; grind
  | cons a l ih => simp only [lsum, ih]; grind

theorem lsum_mul_left (l : List α) (c : F) (f : α → F) :
    lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp only [lsum]; grind
  | cons a l ih => simp only [lsum, ih]; grind

theorem lsum_mul_right (l : List α) (c : F) (f : α → F) :
    lsum l (fun a => f a * c) = lsum l f * c := by
  induction l with
  | nil => simp only [lsum]; grind
  | cons a l ih => simp only [lsum, ih]; grind

theorem lsum_swap (l : List α) (m : List β) (f : α → β → F) :
    lsum l (fun a => lsum m (fun b => f a b)) = lsum m (fun b => lsum l (fun a => f a b)) := by
  induction l with
  | nil => simp only [lsum, lsum_zero]
  | cons a l ih => simp only [lsum, ih, lsum_add]

theorem lsum_append (l m : List α) (f : α → F) :
    lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => simp only [lsum, List.nil_append]; grind
  | cons a l ih => simp only [lsum, List.cons_append, ih]; grind

theorem lsum_map {α : Type} (l : List α) (g : α → β) (f : β → F) :
    lsum (l.map g) f = lsum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum, List.map_cons, ih]

theorem lsum_flatMap (l : List α) (g : α → List β) (f : β → F) :
    lsum (l.flatMap g) f = lsum l (fun a => lsum (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, lsum_append, lsum, ih]

theorem lsum_ite_not_mem [DecidableEq α] {l : List α} {a : α} (h : a ∉ l) (f : α → F) :
    lsum l (fun x => if x = a then f x else 0) = 0 := by
  refine Eq.trans (lsum_congr ?_) (lsum_zero l)
  intro b hb
  have : b ≠ a := fun e => h (e ▸ hb)
  simp [this]

theorem lsum_ite_mem [DecidableEq α] {l : List α} (hn : l.Nodup) {a : α} (h : a ∈ l)
    (f : α → F) : lsum l (fun x => if x = a then f x else 0) = f a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.nodup_cons] at hn
    simp only [lsum]
    by_cases e : b = a
    · subst e
      rw [lsum_ite_not_mem hn.1]
      simp only [ite_true]; grind
    · have h' : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      rw [ih hn.2 h', ite_eq_right e]; grind

theorem lsum_one (l : List α) : lsum l (fun _ => (1 : F)) = ((l.length : Nat) : F) := by
  induction l with
  | nil => simp only [lsum, List.length_nil, Semiring.natCast_zero]
  | cons a l ih =>
    simp only [lsum, List.length_cons, ih, Semiring.natCast_succ]; grind

theorem lsum_hom {K : Type u} [CommSemiring K] (φ : F → K) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (l : List α) (f : α → F) :
    φ (lsum l f) = lsum l (fun a => φ (f a)) := by
  induction l with
  | nil => exact h0
  | cons a l ih => simp only [lsum, hadd, ih]

end lsum

section esum
variable {α β : Type} [Enum α] [Enum β] {F : Type u} [CommSemiring F]

theorem esum_congr {f g : α → F} (h : ∀ a, f a = g a) : esum f = esum g :=
  lsum_congr (fun a _ => h a)

theorem esum_zero : esum (fun _ : α => (0 : F)) = 0 := lsum_zero _

theorem esum_add (f g : α → F) : esum (fun a => f a + g a) = esum f + esum g := lsum_add _ f g

theorem esum_mul_left (c : F) (f : α → F) : esum (fun a => c * f a) = c * esum f :=
  lsum_mul_left _ c f

theorem esum_mul_right (c : F) (f : α → F) : esum (fun a => f a * c) = esum f * c :=
  lsum_mul_right _ c f

theorem esum_swap (f : α → β → F) :
    esum (fun a => esum (fun b => f a b)) = esum (fun b => esum (fun a => f a b)) :=
  lsum_swap _ _ f

theorem esum_ite [DecidableEq α] (a : α) (f : α → F) :
    esum (fun x => if x = a then f x else 0) = f a :=
  lsum_ite_mem Enum.nodup (Enum.complete a) f

theorem esum_ite' [DecidableEq α] (a : α) (f : α → F) :
    esum (fun x => if a = x then f x else 0) = f a := by
  rw [← esum_ite a f]
  apply esum_congr
  intro x
  by_cases h : x = a
  · simp [h]
  · simp [h, Ne.symm h]

theorem esum_one : esum (fun _ : α => (1 : F)) = ((card α : Nat) : F) := lsum_one _

/-- Reindexing along a bijection. -/
theorem esum_bij [DecidableEq α] [DecidableEq β] (σ : α → β) (τ : β → α)
    (h1 : ∀ a, τ (σ a) = a) (h2 : ∀ b, σ (τ b) = b) (f : β → F) :
    esum (fun a => f (σ a)) = esum f := by
  have e1 : ∀ a : α, f (σ a) = esum (fun b : β => if b = σ a then f b else 0) :=
    fun a => (esum_ite (σ a) f).symm
  rw [esum_congr e1, esum_swap]
  apply esum_congr
  intro b
  refine Eq.trans (esum_congr ?_) (esum_ite (τ b) (fun _ => f b))
  intro a
  by_cases h : b = σ a
  · have : a = τ b := by rw [h, h1]
    rw [ite_eq_left h, ite_eq_left this]
  · have : ¬ a = τ b := fun e => h (by rw [e, h2])
    rw [ite_eq_right h, ite_eq_right this]

theorem esum_hom {K : Type u} [CommSemiring K] (φ : F → K) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (f : α → F) :
    φ (esum f) = esum (fun a => φ (f a)) := lsum_hom φ h0 hadd _ f

end esum

/-! ### Instances -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, e⟩
    exact h.1 (hf _ _ e ▸ hb)

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map_of_inj (fun a b h => Fin.succ_inj.mp h) ih⟩
    rcases List.mem_map.mp h with ⟨b, _, e⟩
    exact Fin.succ_ne_zero b e

instance : Enum (Fin n) where
  elems := List.finRange n
  nodup := nodup_finRange n
  complete := List.mem_finRange

theorem card_fin (n : Nat) : card (Fin n) = n := List.length_finRange

theorem nodup_prod {α β : Type} {l : List α} {m : List β} (hl : l.Nodup) (hm : m.Nodup) :
    (l.flatMap (fun a => m.map (fun b => (a, b)))).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun x y h => (Prod.mk.inj h).2) hm, ih hl.2, ?_⟩
    intro x hx y hy e
    subst e
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    rcases List.mem_flatMap.mp hy with ⟨a', ha', h'⟩
    rcases List.mem_map.mp h' with ⟨b', _, e'⟩
    exact hl.1 ((Prod.mk.inj e').1 ▸ ha')

instance [Enum α] [Enum β] : Enum (α × β) where
  elems := (Enum.elems (α := α)).flatMap (fun a => (Enum.elems (α := β)).map (fun b => (a, b)))
  nodup := nodup_prod Enum.nodup Enum.nodup
  complete := by
    intro ⟨a, b⟩
    exact List.mem_flatMap.mpr ⟨a, Enum.complete a, List.mem_map.mpr ⟨b, Enum.complete b, rfl⟩⟩

/-- Universally quantified decidable statements over enumerated types are decidable. -/
instance (priority := low) decForall {α : Type} [Enum α] (p : α → Prop) [DecidablePred p] :
    Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a ∈ Enum.elems (α := α), p a)
    ⟨fun h a => h a (Enum.complete a), fun h a _ => h a⟩

theorem esum_prod {α β : Type} [Enum α] [Enum β] {F : Type u} [CommSemiring F]
    (f : α × β → F) : esum f = esum (fun a => esum (fun b => f (a, b))) := by
  show lsum _ f = _
  simp only [Enum.elems, lsum_flatMap, lsum_map]
  rfl

theorem lsum_replicate {α : Type v} {F : Type u} [CommSemiring F] (n : Nat) (a : α) (f : α → F) :
    lsum (List.replicate n a) f = ((n : Nat) : F) * f a := by
  induction n with
  | zero => simp only [List.replicate, lsum, Semiring.natCast_zero]; grind
  | succ n ih => simp only [List.replicate, lsum, ih, Semiring.natCast_succ]; grind

/-- Number of elements satisfying a predicate. -/
noncomputable def count {α : Type} [Enum α] (p : α → Prop) : Nat :=
  open Classical in ((Enum.elems (α := α)).filter (fun a => decide (p a))).length

theorem count_eq_esum {α : Type} [Enum α] (p : α → Prop) [DecidablePred p] :
    count p = esum (fun a => if p a then 1 else 0) := by
  unfold count esum
  generalize (Enum.elems (α := α)) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum, ← ih]
    by_cases h : p a
    · simp [h]; omega
    · simp [h]

theorem count_cast {α : Type} [Enum α] {F : Type u} [CommSemiring F] (p : α → Prop)
    [DecidablePred p] : ((count p : Nat) : F) = esum (fun a => if p a then (1 : F) else 0) := by
  rw [count_eq_esum]
  unfold esum
  generalize (Enum.elems (α := α)) = l
  induction l with
  | nil => simp only [lsum]; exact Semiring.natCast_zero
  | cons a l ih =>
    simp only [lsum, Semiring.natCast_add, ih]
    by_cases h : p a
    · simp only [h, ite_true]; rw [Semiring.natCast_one]
    · simp only [h, ite_false]; rw [Semiring.natCast_zero]

theorem count_congr {α : Type} [Enum α] {p q : α → Prop} (h : ∀ a, p a ↔ q a) :
    count p = count q := by
  have : p = q := funext fun a => propext (h a)
  rw [this]

end OQP6
