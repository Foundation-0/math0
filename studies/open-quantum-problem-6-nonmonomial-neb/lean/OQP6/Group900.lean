import OQP6.Defs

/-!
# The index group `G = (F₂² ⋊ C₃) × (F₅² ⋊ C₃)` of order 900 has no subgroup of order 30

`C₃` acts on `F₂²` through `[[0,1],[1,1]]` and on `F₅²` through `[[4,2],[2,0]]`; both matrices have
determinant one, order three and no eigenvector. The first factor is `A₄`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OQP6
open Lean.Grind

/-- `F_p²`. -/
abbrev V (p : Nat) := Fin p × Fin p

/-- An action of `C₃` on `F_p²` by automorphisms. -/
class C3Action (p : Nat) [NeZero p] where
  act : Fin 3 → V p → V p
  act_add : ∀ j (u v : V p), act j (u.1 + v.1, u.2 + v.2) =
    ((act j u).1 + (act j v).1, (act j u).2 + (act j v).2)
  act_act : ∀ j k u, act j (act k u) = act (j + k) u
  act_zero : ∀ u, act 0 u = u

open C3Action

instance : C3Action 2 where
  act j u := match j with
    | 0 => u
    | 1 => (u.2, u.1 + u.2)
    | 2 => (u.1 + u.2, u.1)
  act_add := by decide +kernel
  act_act := by decide +kernel
  act_zero := by decide +kernel

instance : C3Action 5 where
  act j u := match j with
    | 0 => u
    | 1 => (4 * u.1 + 2 * u.2, 2 * u.1)
    | 2 => (3 * u.2, 3 * u.1 + 4 * u.2)
  act_add := by decide +kernel
  act_act := by decide +kernel
  act_zero := by decide +kernel

/-- The semidirect product `F_p² ⋊ C₃`. -/
structure Sd (p : Nat) where
  v : V p
  j : Fin 3
deriving DecidableEq

namespace Sd
variable {p : Nat} [NeZero p] [C3Action p]

instance : Mul (Sd p) :=
  ⟨fun g h => ⟨(g.v.1 + (act g.j h.v).1, g.v.2 + (act g.j h.v).2), g.j + h.j⟩⟩
instance : One (Sd p) := ⟨⟨(0, 0), 0⟩⟩
instance : Inv (Sd p) := ⟨fun g => ⟨act (-g.j) (-g.v.1, -g.v.2), -g.j⟩⟩

theorem mul_def (g h : Sd p) :
    g * h = ⟨(g.v.1 + (act g.j h.v).1, g.v.2 + (act g.j h.v).2), g.j + h.j⟩ := rfl
theorem one_def : (1 : Sd p) = ⟨(0, 0), 0⟩ := rfl
theorem inv_def (g : Sd p) : g⁻¹ = ⟨act (-g.j) (-g.v.1, -g.v.2), -g.j⟩ := rfl

theorem act_o (j : Fin 3) : act j ((0, 0) : V p) = (0, 0) := by
  have h := act_add (p := p) j (0, 0) (0, 0)
  have e : ((0 : Fin p) + 0) = 0 := by grind
  simp only [e] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  apply Prod.ext
  · show _ = (0 : Fin p); grind
  · show _ = (0 : Fin p); grind

instance : Enum (Sd p) where
  elems := (Enum.elems (α := V p × Fin 3)).map (fun x => ⟨x.1, x.2⟩)
  nodup := nodup_map_of_inj (fun a b h => by
    injection h with h1 h2; exact Prod.ext h1 h2) Enum.nodup
  complete := fun g => List.mem_map.mpr ⟨(g.v, g.j), Enum.complete _, rfl⟩

instance : FinGroup (Sd p) where
  mul_assoc a b c := by
    simp only [mul_def, act_add, act_act]
    congr 1
    · apply Prod.ext <;> simp only <;> grind
    · grind
  one_mul a := by
    simp only [mul_def, one_def, act_zero]
    congr 1
    · apply Prod.ext <;> simp only <;> grind
    · grind
  mul_one a := by
    simp only [mul_def, one_def, act_o]
    congr 1
    · apply Prod.ext <;> simp only <;> grind
    · grind
  inv_mul a := by
    simp only [mul_def, one_def, inv_def]
    have h := act_add (p := p) (-a.j) (-a.v.1, -a.v.2) a.v
    have e1 : -a.v.1 + a.v.1 = 0 := by grind
    have e2 : -a.v.2 + a.v.2 = 0 := by grind
    simp only [e1, e2, act_o] at h
    rw [← h]
    congr 1
    grind

theorem esum_sd {F : Type u} [CommSemiring F] (f : Sd p → F) :
    esum f = esum (fun u : V p => esum (fun j : Fin 3 => f ⟨u, j⟩)) := by
  show lsum (List.map _ _) f = _
  rw [lsum_map]
  exact esum_prod (fun x : V p × Fin 3 => f ⟨x.1, x.2⟩)

end Sd

/-- Direct product of groups. -/
structure DP (A B : Type) where
  fst : A
  snd : B
deriving DecidableEq

namespace DP
variable {A B : Type} [FinGroup A] [FinGroup B]

instance : Mul (DP A B) := ⟨fun g h => ⟨g.fst * h.fst, g.snd * h.snd⟩⟩
instance : One (DP A B) := ⟨⟨1, 1⟩⟩
instance : Inv (DP A B) := ⟨fun g => ⟨g.fst⁻¹, g.snd⁻¹⟩⟩

instance : Enum (DP A B) where
  elems := (Enum.elems (α := A × B)).map (fun x => ⟨x.1, x.2⟩)
  nodup := nodup_map_of_inj (fun a b h => by
    injection h with h1 h2; exact Prod.ext h1 h2) Enum.nodup
  complete := fun g => List.mem_map.mpr ⟨(g.fst, g.snd), Enum.complete _, rfl⟩

instance : FinGroup (DP A B) where
  mul_assoc a b c := by
    show DP.mk _ _ = DP.mk _ _
    congr 1 <;> exact FinGroup.mul_assoc _ _ _
  one_mul a := by
    show DP.mk _ _ = a
    cases a; congr 1 <;> exact FinGroup.one_mul _
  mul_one a := by
    show DP.mk _ _ = a
    cases a; congr 1 <;> exact FinGroup.mul_one _
  inv_mul a := by
    show DP.mk _ _ = DP.mk _ _
    congr 1 <;> exact FinGroup.inv_mul _

theorem ext' {g : DP A B} {a : A} {b : B} (h1 : g.fst = a) (h2 : g.snd = b) : g = ⟨a, b⟩ := by
  cases g; cases h1; cases h2; rfl

theorem esum_dp {F : Type u} [CommSemiring F] (f : DP A B → F) :
    esum f = esum (fun a : A => esum (fun b : B => f ⟨a, b⟩)) := by
  show lsum (List.map _ _) f = _
  rw [lsum_map]
  exact esum_prod (fun x : A × B => f ⟨x.1, x.2⟩)

end DP

/-- The index group of order 900. -/
abbrev G900 := DP (Sd 2) (Sd 5)

theorem card_G900 : card G900 = 900 := by decide +kernel

/-! ### Finite facts, checked by the kernel -/

/-- The symplectic form on `F₅²`. -/
def cross (w t : V 5) : Fin 5 := w.1 * t.2 - w.2 * t.1

theorem span_line : ∀ w t : V 5, w ≠ (0, 0) → cross w t = 0 →
    ∃ m : Fin 5, t = (m * w.1, m * w.2) := by decide +kernel

theorem fermat5 : ∀ c : Fin 5, c ≠ 0 → c * c * c * c = 1 := by decide +kernel

/-- Cramer's rule over `F₅`, with `c⁻¹ = c³`. -/
theorem span_plane (w t s : V 5) (hc : cross w t ≠ 0) :
    s = (cross s t * (cross w t * cross w t * cross w t) * w.1 +
          cross w s * (cross w t * cross w t * cross w t) * t.1,
        cross s t * (cross w t * cross w t * cross w t) * w.2 +
          cross w s * (cross w t * cross w t * cross w t) * t.2) := by
  have h4 := fermat5 _ hc
  have k1 : cross s t * w.1 + cross w s * t.1 = cross w t * s.1 := by simp only [cross]; grind
  have k2 : cross s t * w.2 + cross w s * t.2 = cross w t * s.2 := by simp only [cross]; grind
  generalize cross w t = c at *
  generalize cross s t = a at *
  generalize cross w s = b at *
  apply Prod.ext <;> simp only <;> grind

theorem irreducible5 : ∀ (j : Fin 3) (w : V 5), j ≠ 0 → w ≠ (0, 0) →
    cross w (act j w) ≠ 0 := by decide +kernel

theorem irreducible2 : ∀ (i : Fin 3) (w : V 2), i ≠ 0 → w ≠ (0, 0) →
    ∀ t : V 2, t = (0, 0) ∨ t = w ∨ t = act i w ∨ t = (w.1 + (act i w).1, w.2 + (act i w).2) := by
  decide +kernel

theorem count_line : ∀ w : V 5, w ≠ (0, 0) →
    esum (fun t => if cross w t = 0 then 1 else 0) = 5 := by decide +kernel

/-- Additively closed subsets. -/
structure Closed {p : Nat} [NeZero p] (A : V p → Prop) : Prop where
  zero : A (0, 0)
  add : ∀ u v, A u → A v → A (u.1 + v.1, u.2 + v.2)

theorem Closed.smul5 {A : V 5 → Prop} (h : Closed A) (w : V 5) (hw : A w) (m : Fin 5) :
    A (m * w.1, m * w.2) := by
  have e0 : ∀ w : V 5, ((0 : Fin 5) * w.1, (0 : Fin 5) * w.2) = (0, 0) := by decide +kernel
  have e1 : ∀ w : V 5, ((1 : Fin 5) * w.1, (1 : Fin 5) * w.2) = w := by decide +kernel
  have e2 : ∀ w : V 5, ((2 : Fin 5) * w.1, (2 : Fin 5) * w.2) = (w.1 + w.1, w.2 + w.2) := by
    decide +kernel
  have e3 : ∀ w : V 5, ((3 : Fin 5) * w.1, (3 : Fin 5) * w.2) =
    ((2 : Fin 5) * w.1 + w.1, (2 : Fin 5) * w.2 + w.2) := by decide +kernel
  have e4 : ∀ w : V 5, ((4 : Fin 5) * w.1, (4 : Fin 5) * w.2) =
    ((3 : Fin 5) * w.1 + w.1, (3 : Fin 5) * w.2 + w.2) := by decide +kernel
  have h2 : A ((2 : Fin 5) * w.1, (2 : Fin 5) * w.2) := by rw [e2]; exact h.add w w hw hw
  have h3 : A ((3 : Fin 5) * w.1, (3 : Fin 5) * w.2) := by
    rw [e3]; exact h.add ((2 : Fin 5) * w.1, (2 : Fin 5) * w.2) w h2 hw
  have h4 : A ((4 : Fin 5) * w.1, (4 : Fin 5) * w.2) := by
    rw [e4]; exact h.add ((3 : Fin 5) * w.1, (3 : Fin 5) * w.2) w h3 hw
  match m with
  | 0 => rw [e0]; exact h.zero
  | 1 => rw [e1]; exact hw
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4

theorem count_all {α : Type} [Enum α] {A : α → Prop} (h : ∀ a, A a) : count A = card α := by
  rw [count_congr (q := fun _ => True) (fun a => ⟨fun _ => trivial, fun _ => h a⟩), count_eq_esum]
  simp only [ite_true]
  exact esum_one (F := Nat)

theorem Closed.full5 {A : V 5 → Prop} (h : Closed A) {w t : V 5} (hw : A w) (ht : A t)
    (hc : cross w t ≠ 0) : count A = 25 := by
  refine count_all fun s => ?_
  rw [span_plane w t s hc]
  exact h.add _ _ (h.smul5 w hw _) (h.smul5 t ht _)

theorem count_zero5 : count (fun t : V 5 => t = (0, 0)) = 1 := by
  rw [count_eq_esum]; decide +kernel

theorem count_zero2 : count (fun t : V 2 => t = (0, 0)) = 1 := by
  rw [count_eq_esum]; decide +kernel

/-- Subgroups of `F₅²` have order 1, 5 or 25. -/
theorem Closed.count5 {A : V 5 → Prop} (h : Closed A) :
    count A = 1 ∨ count A = 5 ∨ count A = 25 := by
  by_cases h1 : ∃ w, A w ∧ w ≠ (0, 0)
  · obtain ⟨w, hw, hw0⟩ := h1
    by_cases h2 : ∃ t, A t ∧ cross w t ≠ 0
    · obtain ⟨t, ht, hc⟩ := h2
      exact Or.inr (Or.inr (h.full5 hw ht hc))
    · refine Or.inr (Or.inl ?_)
      rw [count_congr (q := fun t => cross w t = 0) (fun t => ⟨fun ht => ?_, fun ht => ?_⟩),
        count_eq_esum, count_line w hw0]
      · exact Classical.byContradiction fun hc => h2 ⟨t, ht, hc⟩
      · obtain ⟨m, e⟩ := span_line w t hw0 ht
        rw [e]; exact h.smul5 w hw m
  · refine Or.inl ?_
    rw [count_congr (q := fun t => t = (0, 0)) (fun t => ⟨fun ht => ?_, fun ht => ?_⟩),
      count_zero5]
    · exact Classical.byContradiction fun hc => h1 ⟨t, ht, hc⟩
    · rw [ht]; exact h.zero

/-- Subgroups of `F₅²` invariant under a nontrivial rotation have order 1 or 25. -/
theorem Closed.count5_inv {A : V 5 → Prop} (h : Closed A) (j : Fin 3) (hj : j ≠ 0)
    (hinv : ∀ u, A u → A (act j u)) : count A = 1 ∨ count A = 25 := by
  by_cases h1 : ∃ w, A w ∧ w ≠ (0, 0)
  · obtain ⟨w, hw, hw0⟩ := h1
    exact Or.inr (h.full5 hw (hinv w hw) (irreducible5 j w hj hw0))
  · refine Or.inl ?_
    rw [count_congr (q := fun t => t = (0, 0)) (fun t => ⟨fun ht => ?_, fun ht => ?_⟩),
      count_zero5]
    · exact Classical.byContradiction fun hc => h1 ⟨t, ht, hc⟩
    · rw [ht]; exact h.zero

theorem esum_V2 (f : V 2 → Nat) : esum f = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  have : esum f = f (0, 0) + (f (0, 1) + (f (1, 0) + (f (1, 1) + 0))) := rfl
  omega

/-- Subgroups of `F₂²` have order 1, 2 or 4. -/
theorem Closed.count2 {A : V 2 → Prop} (h : Closed A) :
    count A = 1 ∨ count A = 2 ∨ count A = 4 := by
  have h0 := h.zero
  have a1 : A (0, 1) → A (1, 0) → A (1, 1) := h.add (0, 1) (1, 0)
  have a2 : A (0, 1) → A (1, 1) → A (1, 0) := h.add (0, 1) (1, 1)
  have a3 : A (1, 0) → A (1, 1) → A (0, 1) := h.add (1, 0) (1, 1)
  have hc : count A = @esum _ _ Nat _ (fun a => @ite _ (A a) (Classical.propDecidable _) 1 0) :=
    @count_eq_esum _ _ A (fun _ => Classical.propDecidable _)
  rw [hc, esum_V2]
  by_cases b1 : A (0, 1) <;> by_cases b2 : A (1, 0) <;> by_cases b3 : A (1, 1) <;>
    simp_all

/-- Subgroups of `F₂²` invariant under a nontrivial rotation have order 1 or 4. -/
theorem Closed.count2_inv {A : V 2 → Prop} (h : Closed A) (i : Fin 3) (hi : i ≠ 0)
    (hinv : ∀ u, A u → A (act i u)) : count A = 1 ∨ count A = 4 := by
  by_cases h1 : ∃ w, A w ∧ w ≠ (0, 0)
  · obtain ⟨w, hw, hw0⟩ := h1
    refine Or.inr (count_all fun t => ?_)
    rcases irreducible2 i w hi hw0 t with e | e | e | e
    · rw [e]; exact h.zero
    · rw [e]; exact hw
    · rw [e]; exact hinv w hw
    · rw [e]; exact h.add _ _ hw (hinv w hw)
  · refine Or.inl ?_
    rw [count_congr (q := fun t => t = (0, 0)) (fun t => ⟨fun ht => ?_, fun ht => ?_⟩),
      count_zero2]
    · exact Classical.byContradiction fun hc => h1 ⟨t, ht, hc⟩
    · rw [ht]; exact h.zero

/-! ### The counting argument -/

/-- Element of the translation part. -/
def tr2 (u : V 2) : Sd 2 := ⟨u, 0⟩
def tr5 (u : V 5) : Sd 5 := ⟨u, 0⟩

theorem conj2 : ∀ (u0 : V 2) (i : Fin 3) (u : V 2),
    (⟨u0, i⟩ : Sd 2) * tr2 u * (⟨u0, i⟩ : Sd 2)⁻¹ = tr2 (act i u) := by decide +kernel
theorem conj5 : ∀ (u0 : V 5) (i : Fin 3) (u : V 5),
    (⟨u0, i⟩ : Sd 5) * tr5 u * (⟨u0, i⟩ : Sd 5)⁻¹ = tr5 (act i u) := by decide +kernel
theorem conj2_one : ∀ (u0 : V 2) (i : Fin 3),
    (⟨u0, i⟩ : Sd 2) * tr2 (0, 0) * (⟨u0, i⟩ : Sd 2)⁻¹ = tr2 (0, 0) := by decide +kernel
theorem conj5_one : ∀ (u0 : V 5) (i : Fin 3),
    (⟨u0, i⟩ : Sd 5) * tr5 (0, 0) * (⟨u0, i⟩ : Sd 5)⁻¹ = tr5 (0, 0) := by decide +kernel
theorem trans2 : ∀ (u u0 : V 2) (i : Fin 3),
    tr2 u * (⟨u0, i⟩ : Sd 2) = ⟨(u.1 + u0.1, u.2 + u0.2), i⟩ := by decide +kernel
theorem trans5 : ∀ (u u0 : V 5) (i : Fin 3),
    tr5 u * (⟨u0, i⟩ : Sd 5) = ⟨(u.1 + u0.1, u.2 + u0.2), i⟩ := by decide +kernel
theorem pow5_2 : ∀ u : V 2, tr2 u * tr2 u * tr2 u * tr2 u * tr2 u = tr2 u := by decide +kernel
theorem pow5_5 : ∀ u : V 5, tr5 u * tr5 u * tr5 u * tr5 u * tr5 u = tr5 (0, 0) := by
  decide +kernel
theorem dbl2 : ∀ u : V 2, tr2 u * tr2 u = tr2 (0, 0) := by decide +kernel
theorem mulz2 : ∀ u : V 2, tr2 u * tr2 (0, 0) = tr2 u := by decide +kernel
theorem mulz5 : ∀ u : V 5, tr5 u * tr5 (0, 0) = tr5 u := by decide +kernel
theorem zmul5 : ∀ u : V 5, tr5 (0, 0) * tr5 u = tr5 u := by decide +kernel

theorem esum_fin3 (f : Fin 3 → Nat) : esum f = f 0 + f 1 + f 2 := by
  have : esum f = f 0 + (f 1 + (f 2 + 0)) := rfl
  omega

end OQP6
