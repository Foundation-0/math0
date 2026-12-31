import OQP6.Group900

/-!
# `G900` has no subgroup of order 30: the counting argument

A subgroup `H` meets each coset of the translation part `F₂² × F₅²` in the empty set or in a
translate of `A × B`, where `A ≤ F₂²`, `B ≤ F₅²`. If `|H| = 30`, then `|A| = 2` or `|B| = 5` meets a
rotation without invariant line; every case is numerically impossible.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace OQP6
open Lean.Grind C3Action

attribute [local irreducible] esum count lsum

theorem count_ite {α : Type} [Enum α] (q : α → Prop) :
    count q = esum (fun a => @ite Nat (q a) (Classical.propDecidable _) 1 0) :=
  @count_eq_esum _ _ q (fun _ => Classical.propDecidable _)

/-- Fibres of a subset of `G900` over `C₃ × C₃`. -/
noncomputable def fib (P : G900 → Prop) (i j : Fin 3) : Nat :=
  count (fun x : V 2 × V 5 => P ⟨⟨x.1, i⟩, ⟨x.2, j⟩⟩)

theorem count_fib (P : G900 → Prop) :
    esum (F := Nat) (fun i : Fin 3 => esum (F := Nat) (fun j : Fin 3 => fib P i j)) = count P := by
  let f : V 2 → Fin 3 → V 5 → Fin 3 → Nat := fun u i v j =>
    @ite Nat (P ⟨⟨u, i⟩, ⟨v, j⟩⟩) (Classical.propDecidable _) 1 0
  have e1 : ∀ i j, fib P i j = esum (fun u : V 2 => esum (fun v : V 5 => f u i v j)) := by
    intro i j
    unfold fib
    rw [count_ite, esum_prod]
  have e2 : count P = esum (fun u : V 2 => esum (fun i : Fin 3 => esum (fun v : V 5 =>
      esum (fun j : Fin 3 => f u i v j)))) := by
    rw [count_ite P, DP.esum_dp, Sd.esum_sd]
    exact esum_congr (F := Nat) fun u => esum_congr (F := Nat) fun i => Sd.esum_sd _
  rw [e2, esum_swap (fun u i => esum (fun v : V 5 => esum (fun j : Fin 3 => f u i v j)))]
  refine esum_congr (F := Nat) fun i => ?_
  rw [esum_congr (fun j => e1 i j), esum_swap (fun j u => esum (fun v : V 5 => f u i v j))]
  exact esum_congr (F := Nat) fun u => esum_swap (fun j v => f u i v j)

/-- **`G900` has no subgroup of order 30.** -/
theorem no_subgroup_order_30 (H : Subgroup G900) : H.order ≠ 30 := by
  intro hH
  let N : Fin 3 → Fin 3 → Nat := fib H.carrier
  let A : V 2 → Prop := fun u => H.carrier ⟨tr2 u, tr5 (0, 0)⟩
  let B : V 5 → Prop := fun u => H.carrier ⟨tr2 (0, 0), tr5 u⟩
  have hA : Closed A := ⟨H.one_mem, fun u v hu hv => by
    have h := H.mul_mem hu hv
    have e : (⟨tr2 u, tr5 (0, 0)⟩ : G900) * ⟨tr2 v, tr5 (0, 0)⟩ =
      ⟨tr2 u * tr2 v, tr5 (0, 0) * tr5 (0, 0)⟩ := rfl
    rw [e, show tr2 u * tr2 v = tr2 (u.1 + v.1, u.2 + v.2) from trans2 u v 0, mulz5] at h
    exact h⟩
  have hB : Closed B := ⟨H.one_mem, fun u v hu hv => by
    have h := H.mul_mem hu hv
    have e : (⟨tr2 (0, 0), tr5 u⟩ : G900) * ⟨tr2 (0, 0), tr5 v⟩ =
      ⟨tr2 (0, 0) * tr2 (0, 0), tr5 u * tr5 v⟩ := rfl
    rw [e, show tr5 u * tr5 v = tr5 (u.1 + v.1, u.2 + v.2) from trans5 u v 0, mulz2] at h
    exact h⟩
  -- total count
  have htot : N 0 0 + N 0 1 + N 0 2 + (N 1 0 + N 1 1 + N 1 2) + (N 2 0 + N 2 1 + N 2 2) = 30 := by
    have t : esum (F := Nat) (fun i : Fin 3 => esum (F := Nat) (fun j : Fin 3 => N i j)) = 30 := (count_fib H.carrier).trans hH
    simp only [esum_fin3] at t
    exact t
  -- every fibre is empty or a translate of the kernel fibre
  have hfib : ∀ i j, N i j = 0 ∨ (N i j = N 0 0 ∧ ∃ u0 v0, H.carrier ⟨⟨u0, i⟩, ⟨v0, j⟩⟩) := by
    intro i j
    by_cases h : ∃ x : V 2 × V 5, H.carrier ⟨⟨x.1, i⟩, ⟨x.2, j⟩⟩
    · obtain ⟨⟨u0, v0⟩, h0⟩ := h
      refine Or.inr ⟨?_, u0, v0, h0⟩
      show count (fun x : V 2 × V 5 => H.carrier ⟨⟨x.1, i⟩, ⟨x.2, j⟩⟩) =
        count (fun x : V 2 × V 5 => H.carrier ⟨tr2 x.1, tr5 x.2⟩)
      have hs : ∀ x : V 2 × V 5, H.carrier ⟨tr2 x.1, tr5 x.2⟩ ↔
          H.carrier ⟨⟨(x.1.1 + u0.1, x.1.2 + u0.2), i⟩, ⟨(x.2.1 + v0.1, x.2.2 + v0.2), j⟩⟩ := by
        intro x
        have e : (⟨tr2 x.1, tr5 x.2⟩ : G900) * ⟨⟨u0, i⟩, ⟨v0, j⟩⟩ =
            ⟨⟨(x.1.1 + u0.1, x.1.2 + u0.2), i⟩, ⟨(x.2.1 + v0.1, x.2.2 + v0.2), j⟩⟩ := by
          exact DP.ext' (trans2 _ _ _) (trans5 _ _ _)
        rw [← e]
        refine ⟨fun h => H.mul_mem h h0, fun h => ?_⟩
        have h' := H.mul_mem h (H.inv_mem h0)
        rw [FinGroup.mul_assoc] at h'
        have hi : (⟨⟨u0, i⟩, ⟨v0, j⟩⟩ : G900) * (⟨⟨u0, i⟩, ⟨v0, j⟩⟩ : G900)⁻¹ = 1 :=
          FinGroup.mul_inv _
        rw [hi, FinGroup.mul_one] at h'
        exact h'
      refine Eq.trans ?_ (count_congr hs).symm
      rw [count_ite, count_ite]
      refine (esum_bij (α := V 2 × V 5) (β := V 2 × V 5)
        (fun x => ((x.1.1 + u0.1, x.1.2 + u0.2), (x.2.1 + v0.1, x.2.2 + v0.2)))
        (fun x => ((x.1.1 - u0.1, x.1.2 - u0.2), (x.2.1 - v0.1, x.2.2 - v0.2))) ?_ ?_
        (fun x => @ite Nat (H.carrier ⟨⟨x.1, i⟩, ⟨x.2, j⟩⟩) (Classical.propDecidable _) 1 0)).symm
      · intro x
        apply Prod.ext <;> apply Prod.ext <;> simp only <;> grind
      · intro x
        apply Prod.ext <;> apply Prod.ext <;> simp only <;> grind
    · refine Or.inl ?_
      show count (fun x : V 2 × V 5 => H.carrier ⟨⟨x.1, i⟩, ⟨x.2, j⟩⟩) = 0
      rw [count_congr (q := fun _ => False) (fun x => ⟨fun hx => h ⟨x, hx⟩, False.elim⟩),
        count_eq_esum]
      simp only [ite_false]
      exact esum_zero
  -- the kernel fibre is a product
  have hker : N 0 0 = count A * count B := by
    have hs : ∀ x : V 2 × V 5, H.carrier ⟨tr2 x.1, tr5 x.2⟩ ↔ (A x.1 ∧ B x.2) := by
      intro x
      constructor
      · intro h
        have h5 := H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem h h) h) h) h
        have e5 : (⟨tr2 x.1, tr5 x.2⟩ : G900) * ⟨tr2 x.1, tr5 x.2⟩ * ⟨tr2 x.1, tr5 x.2⟩ *
            ⟨tr2 x.1, tr5 x.2⟩ * ⟨tr2 x.1, tr5 x.2⟩ = ⟨tr2 x.1, tr5 (0, 0)⟩ := by
          exact DP.ext' (pow5_2 _) (pow5_5 _)
        rw [e5] at h5
        refine ⟨h5, ?_⟩
        have h6 := H.mul_mem h5 h
        have e6 : (⟨tr2 x.1, tr5 (0, 0)⟩ : G900) * ⟨tr2 x.1, tr5 x.2⟩ =
            ⟨tr2 (0, 0), tr5 x.2⟩ := by
          exact DP.ext' (dbl2 _) (zmul5 _)
        rw [e6] at h6
        exact h6
      · intro ⟨ha, hb⟩
        have h := H.mul_mem ha hb
        have e : (⟨tr2 x.1, tr5 (0, 0)⟩ : G900) * ⟨tr2 (0, 0), tr5 x.2⟩ =
            ⟨tr2 x.1, tr5 x.2⟩ := by
          exact DP.ext' (mulz2 _) (zmul5 _)
        rw [e] at h
        exact h
    refine (count_congr hs).trans ?_
    rw [count_ite, count_ite A, count_ite B, esum_prod, ← esum_mul_right]
    refine esum_congr fun a => ?_
    rw [← esum_mul_left]
    refine esum_congr fun b => ?_
    by_cases ha : A a <;> by_cases hb : B b <;> simp [ha, hb]
  -- invariance
  have hinv2 : ∀ i j u0 v0, H.carrier ⟨⟨u0, i⟩, ⟨v0, j⟩⟩ → ∀ u, A u → A (act i u) := by
    intro i j u0 v0 h0 u hu
    have h := H.mul_mem (H.mul_mem h0 hu) (H.inv_mem h0)
    have e : (⟨⟨u0, i⟩, ⟨v0, j⟩⟩ : G900) * ⟨tr2 u, tr5 (0, 0)⟩ * (⟨⟨u0, i⟩, ⟨v0, j⟩⟩ : G900)⁻¹ =
        ⟨tr2 (act i u), tr5 (0, 0)⟩ := by
      exact DP.ext' (conj2 _ _ _) (conj5_one _ _)
    rw [e] at h
    exact h
  have hinv5 : ∀ i j u0 v0, H.carrier ⟨⟨u0, i⟩, ⟨v0, j⟩⟩ → ∀ u, B u → B (act j u) := by
    intro i j u0 v0 h0 u hu
    have h := H.mul_mem (H.mul_mem h0 hu) (H.inv_mem h0)
    have e : (⟨⟨u0, i⟩, ⟨v0, j⟩⟩ : G900) * ⟨tr2 (0, 0), tr5 u⟩ * (⟨⟨u0, i⟩, ⟨v0, j⟩⟩ : G900)⁻¹ =
        ⟨tr2 (0, 0), tr5 (act j u)⟩ := by
      exact DP.ext' (conj2_one _ _) (conj5 _ _ _)
    rw [e] at h
    exact h
  have ca := hA.count2
  have cb := hB.count5
  have fa : ∀ i j, i ≠ 0 → N i j = 0 ∨ (N i j = N 0 0 ∧ (count A = 1 ∨ count A = 4)) := by
    intro i j hi
    rcases hfib i j with h | ⟨h, u0, v0, h0⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hA.count2_inv i hi (hinv2 i j u0 v0 h0)⟩
  have fb : ∀ i j, j ≠ 0 → N i j = 0 ∨ (N i j = N 0 0 ∧ (count B = 1 ∨ count B = 25)) := by
    intro i j hj
    rcases hfib i j with h | ⟨h, u0, v0, h0⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hB.count5_inv j hj (hinv5 i j u0 v0 h0)⟩
  have a10 := fa 1 0 (by decide)
  have a20 := fa 2 0 (by decide)
  have b01 := fb 0 1 (by decide)
  have b02 := fb 0 2 (by decide)
  have b11 := fb 1 1 (by decide)
  have b12 := fb 1 2 (by decide)
  have b21 := fb 2 1 (by decide)
  have b22 := fb 2 2 (by decide)
  rw [hker] at a10 a20 b01 b02 b11 b12 b21 b22 htot
  generalize count A = a at *
  generalize count B = b at *
  rcases ca with rfl | rfl | rfl <;> rcases cb with rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, Nat.reduceEqDiff, or_true, true_or, or_false, and_true, and_false,
      false_or] at a10 a20 b01 b02 b11 b12 b21 b22 htot <;> omega

end OQP6
