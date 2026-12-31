import LubellRigidity.Sets
/-!
# The LYM inequality inside an interval, and the weight of one antichain
-/

namespace LubellRigidity

variable {n : Nat}

/-- Comparability. -/
def Comp (X Y : Sub n) : Prop := Le X Y ∨ Le Y X

instance (X Y : Sub n) : Decidable (Comp X Y) := inferInstanceAs (Decidable (_ ∨ _))

/-- No member contains another one. -/
def Anti (A : List (Sub n)) : Prop := ∀ X, X ∈ A → ∀ Y, Y ∈ A → Le X Y → X = Y

/-- LYM inside the interval `[D, U]`: for an antichain, `∑ |X \ D|! |U \ X|! ≤ |U \ D|!`. -/
theorem lym (D : Sub n) : ∀ (d : Nat) (U : Sub n) (A : List (Sub n)), Le D U → card (diff U D) = d →
    A.Nodup → Anti A → (∀ X, X ∈ A → Le D X ∧ Le X U) →
    tot (fun X => fact (card (diff X D)) * fact (card (diff U X))) A ≤ fact d := by
  intro d
  induction d with
  | zero =>
    intro U A hDU hd hA hanti hI
    have hDe : D = U := by
      by_cases e : D = U
      · exact e
      · have h1 := (hDU.lt_of_ne e).card_lt
        have h2 := card_diff hDU
        rw [hd, Nat.add_zero] at h2
        rw [h2] at h1
        exact absurd h1 (Nat.lt_irrefl _)
    subst hDe
    have hall : ∀ X, X ∈ A → X = D := fun X hX => (hI X hX).2.antisymm (hI X hX).1
    match A, hA, hall with
    | [], _, _ => exact Nat.zero_le _
    | [X], _, h =>
      rw [h X List.mem_cons_self]
      show fact (card (diff D D)) * fact (card (diff D D)) + 0 ≤ fact 0
      rw [hd]; exact Nat.le_refl 1
    | X :: Y :: _, hA, h =>
      refine absurd ?_ (List.nodup_cons.1 hA).1
      rw [h X List.mem_cons_self, ← h Y (List.mem_cons_of_mem _ List.mem_cons_self)]
      exact List.mem_cons_self
  | succ d ih =>
    intro U A hDU hd hA hanti hI
    by_cases hU : U ∈ A
    · rw [tot_remove _ hA hU, tot_eq_zero fun X hX => ?_, hd]
      · have : diff U U = empty n := funext fun i => by
          show (U i && !U i) = false
          cases U i <;> rfl
        rw [this, card_empty]
        show fact (d + 1) * 1 + 0 ≤ _
        rw [Nat.mul_one]; exact Nat.le_refl _
      · have h := mem_remove.1 hX
        exact absurd (hanti X h.1 U hU (hI X h.1).2) h.2
    · let g : Sub n → Nat := fun X => fact (card (diff X D)) * fact (card (diff U X) - 1)
      have h1 : tot (fun X => fact (card (diff X D)) * fact (card (diff U X))) A =
          tot (fun X => tot (fun x => (diff U X x).toNat * g X) (List.finRange n)) A := by
        refine tot_congr fun X hX => ?_
        have hpos : 1 ≤ card (diff U X) := by
          have h2 := card_diff (hI X hX).2
          have h3 := ((hI X hX).2.lt_of_ne fun e => hU (e ▸ hX)).card_lt
          lin [Nat.le_of_eq h2.symm, h3]
        have h4 : tot (fun x => (diff U X x).toNat * g X) (List.finRange n) =
            g X * card (diff U X) := by
          rw [card_eq_tot, ← tot_mul]
          exact tot_congr fun _ _ => Nat.mul_comm _ _
        rw [h4]
        show _ = fact (card (diff X D)) * fact (card (diff U X) - 1) * card (diff U X)
        obtain ⟨k, hk⟩ : ∃ k, card (diff U X) = k + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
        rw [hk, Nat.add_sub_cancel, fact_succ, Nat.mul_assoc, Nat.mul_comm (k + 1)]
      rw [h1, tot_comm]
      have h2 : ∀ x, x ∈ List.finRange n →
          tot (fun X => (diff U X x).toNat * g X) A ≤ fact d * (diff U D x).toNat := by
        intro x _
        cases hx : diff U D x with
        | false =>
          rw [tot_eq_zero fun X hX => ?_]
          · exact Nat.zero_le _
          · have hz : diff U X x = false := by
              cases hxx : diff U X x with
              | false => rfl
              | true =>
                have h3 := mem_diff.1 hxx
                have h4 : diff U D x = true := mem_diff.2 ⟨h3.1, by
                  cases hD : D x with
                  | false => rfl
                  | true => exact absurd ((hI X hX).1 x hD) (by rw [h3.2]; decide)⟩
                rw [hx] at h4; exact absurd h4 (by decide)
            rw [hz]; exact Nat.zero_mul _
        | true =>
          have hxU := (mem_diff.1 hx).1
          have hxD := (mem_diff.1 hx).2
          have key := ih (diff U (single x)) (A.filter fun X => !X x) ?_ ?_ ?_ ?_ ?_
          · show _ ≤ fact d * 1
            rw [Nat.mul_one]
            refine Nat.le_trans (Nat.le_of_eq ?_) key
            rw [tot_filter]
            refine tot_congr fun X hX => ?_
            show (U x && !X x).toNat * _ = _
            rw [hxU, Bool.true_and]
            cases hXx : X x with
            | true => show 0 * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
            | false =>
              have h5 : card (diff U X) = card (diff (diff U (single x)) X) + 1 := by
                have h6 := card_erase (Y := diff U X) (x := x) (mem_diff.2 ⟨hxU, hXx⟩)
                rw [h6]
                have : diff (diff U X) (single x) = diff (diff U (single x)) X := funext fun i => by
                  show ((U i && !X i) && !single x i) = ((U i && !single x i) && !X i)
                  cases U i <;> cases X i <;> cases single x i <;> rfl
                rw [this]
              show 1 * (fact (card (diff X D)) * fact (card (diff U X) - 1)) = 1 * _
              rw [h5, Nat.add_sub_cancel]
          · intro i hi
            refine mem_diff.2 ⟨hDU i hi, decide_eq_false fun e => ?_⟩
            rw [e, hxD] at hi; exact absurd hi (by decide)
          · have h6 := card_erase hx
            have : diff (diff U D) (single x) = diff (diff U (single x)) D := funext fun i => by
              show ((U i && !D i) && !single x i) = ((U i && !single x i) && !D i)
              cases U i <;> cases D i <;> cases single x i <;> rfl
            rw [this, hd] at h6
            exact (Nat.succ.inj h6).symm
          · exact List.Pairwise.filter _ hA
          · exact fun X hX Y hY => hanti X (List.mem_filter.1 hX).1 Y (List.mem_filter.1 hY).1
          · intro X hX
            have hX := List.mem_filter.1 hX
            refine ⟨(hI X hX.1).1, fun i hi => mem_diff.2 ⟨(hI X hX.1).2 i hi, decide_eq_false fun e => ?_⟩⟩
            rw [e] at hi
            have := hX.2
            rw [hi] at this; exact absurd this (by decide)
      refine Nat.le_trans (tot_le h2) ?_
      rw [tot_mul, ← card_eq_tot, hd, Nat.mul_comm]
      exact Nat.le_refl _

/-! ## Weights -/

/-- The weight `|X|! (n-|X|)!`, which is `n!` times the Lubell weight of `X`. -/
def wt (X : Sub n) : Nat := fact (card X) * fact (card (compl X))

theorem wt_compl (X : Sub n) : wt (compl X) = wt X := by
  have : compl (compl X) = X := funext fun i => by show (!!X i) = X i; cases X i <;> rfl
  show fact (card (compl X)) * fact (card (compl (compl X))) = _
  rw [this, Nat.mul_comm]; rfl

theorem wt_pos (X : Sub n) : 0 < wt X := Nat.mul_pos (fact_pos _) (fact_pos _)

/-- `n! = |X|! (n-|X|)! · C(n,|X|)`. -/
theorem wt_mul_choose (X : Sub n) : choose n (card X) * wt X = fact n := by
  have := choose_mul_fact _ (card X) (card (compl X)) rfl
  rwa [card_compl] at this

/-- The local LYM weight in the interval `[D, U]`. -/
def loc (D U X : Sub n) : Nat := fact (card (diff X D)) * fact (card (diff U X))

theorem loc_pos (D U X : Sub n) : 0 < loc D U X := Nat.mul_pos (fact_pos _) (fact_pos _)

/-- If each member costs at most `M` per unit of local weight, an antichain in an interval costs at
most `M`. The slack `K` is saved once. -/
theorem layer_cost {D U : Sub n} {A : List (Sub n)} {K M : Nat} (hA : A.Nodup) (hanti : Anti A)
    (hI : ∀ X, X ∈ A → Le D X ∧ Le X U) (hne : A ≠ [])
    (h : ∀ X, X ∈ A → wt X * fact (card (diff U D)) + K * loc D U X ≤ M * loc D U X) :
    tot wt A + K ≤ M := by
  obtain ⟨X₀, h₀⟩ := List.exists_mem_of_ne_nil A hne
  have hK : K ≤ M := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.le_add_left _ _) (h X₀ h₀)) (loc_pos D U X₀)
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + K := ⟨M - K, (Nat.sub_add_cancel hK).symm⟩
  refine Nat.add_le_add_right ?_ K
  have hl := lym D _ U A ((hI X₀ h₀).1.trans (hI X₀ h₀).2) rfl hA hanti hI
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans ?_ (Nat.mul_le_mul_left M' hl))
    (fact_pos (card (diff U D)))
  rw [← tot_mul, Nat.mul_comm, ← tot_mul]
  refine tot_le fun X hX => ?_
  have := h X hX
  rw [Nat.add_mul] at this
  rw [Nat.mul_comm]
  exact Nat.le_of_add_le_add_right this

end LubellRigidity
