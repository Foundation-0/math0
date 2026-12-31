import LubellMulticolour.Gap
/-!
# Legal families without small or large sets

A legal family whose members all have size between `2` and `n - 2` weighs at most `1 - 1 / C(n, 2)`,
unless it is an antichain. With the gap for antichains this controls every family that contains some
but not all of the pairs.
-/

namespace LubellMulticolour

open LubellRigidity LubellRigidity.Frac

variable {n k : Nat}

instance (A : List (Sub n)) : Decidable (Anti A) :=
  inferInstanceAs (Decidable (∀ X, X ∈ A → ∀ Y, Y ∈ A → (Le X Y → X = Y)))

theorem num_top {a j l : Nat} (hn : a + 2 + j + (l + 2) = n) :
    fact (a + 2 + j) * fact (l + 2) * fact (j + (l + 2)) +
      (excess n + excess n) * (fact j * fact (l + 2)) ≤
    (j + (l + 2)) * unit n * (fact j * fact (l + 2)) := by
  subst hn
  have e1 : a + 2 + j + (l + 2) - 2 = j + (a + 2) + l := by
    rw [show a + 2 + j + (l + 2) = j + (a + 2) + l + 2 by lin [], Nat.add_sub_cancel]
  have e2 : a + 2 + j + (l + 2) - 1 = j + (a + 2) + l + 1 := by
    rw [show a + 2 + j + (l + 2) = j + (a + 2) + l + 1 + 1 by lin [], Nat.add_sub_cancel]
  have hs := fact_split j (a + 2) l
  unfold excess unit
  rw [e1, e2, fact_succ (j + (a + 2) + l), Nat.add_comm (a + 2) j]
  generalize fact (j + (a + 2) + l) = F at hs ⊢
  have e3 : fact (j + (l + 2)) = (j + l + 2) * ((j + l + 1) * fact (j + l)) := rfl
  rw [e3]
  have h1 : fact (j + (a + 2)) * fact (l + 2) * ((j + l + 2) * ((j + l + 1) * fact (j + l))) =
      (j + l + 2) * (j + l + 1) * fact (l + 2) * (fact (j + (a + 2)) * fact (j + l)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have h2 := Nat.mul_le_mul_left ((j + l + 2) * (j + l + 1) * fact (l + 2)) hs
  rw [h1]
  refine Nat.le_trans (Nat.add_le_add_right h2 _) ?_
  have h3 : ∀ s, s * fact (l + 2) * (fact j * F) + (2 * F + 2 * F) * (fact j * fact (l + 2)) =
      (s + 4) * (F * (fact j * fact (l + 2))) := fun s => by
    rw [(Nat.add_mul 2 2 F).symm, Nat.add_mul s 4]
    refine congr (congrArg _ ?_) (Nat.mul_assoc 4 F _)
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have h4 : (j + (l + 2)) * ((j + (a + 2) + l + 1) * F) * (fact j * fact (l + 2)) =
      ((j + l + 2) * (j + (a + 2) + l + 1)) * (F * (fact j * fact (l + 2))) := by
    simp only [Nat.mul_assoc, Nat.add_assoc]
  have h5 : ∀ s, (s + 2) * (s + 1) + 4 ≤ (s + 2) * (s + 1 + (a + 2)) := fun s => by
    rw [Nat.mul_add (s + 2) (s + 1)]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_add_left 2 s) (Nat.le_add_left 2 a)) _
  rw [h3, h4]
  refine Nat.mul_le_mul_right _ ?_
  rw [show j + (a + 2) + l + 1 = (j + l + 1) + (a + 2) by lin []]
  exact h5 (j + l)

/-- A top layer without co-singletons, above a set of size at least two, saves two pairs. -/
theorem top_cost {T : List (Sub n)} (hT : T.Nodup) (hanti : Anti T) (hne : T ≠ []) {D : Sub n}
    (hD : 2 ≤ card D) (h : ∀ X, X ∈ T → Lt D X) (hc : ∀ X, X ∈ T → 2 ≤ card (compl X)) :
    tot wt T + (excess n + excess n) ≤ card (compl D) * unit n := by
  refine layer_cost (D := D) (U := full n) hT hanti (fun X hX => ⟨(h X hX).1, le_full X⟩) hne
    fun X hX => ?_
  show wt X * fact (card (compl D)) + _ * (fact _ * fact (card (compl X))) ≤
    card (compl D) * _ * (fact _ * fact (card (compl X)))
  have e1 := card_diff (h X hX).1
  have e2 := card_compl X
  have e3 := card_compl D
  have e4 : card (compl D) = card (diff X D) + card (compl X) := by
    refine Nat.add_left_cancel (n := card D) ?_
    rw [e3, ← Nat.add_assoc, e1, e2]
  obtain ⟨a, ha⟩ : ∃ a, card D = a + 2 := ⟨_, (Nat.sub_add_cancel hD).symm⟩
  obtain ⟨l, hl⟩ : ∃ l, card (compl X) = l + 2 := ⟨_, (Nat.sub_add_cancel (hc X hX)).symm⟩
  unfold wt
  rw [e4, ← e1, ha, hl]
  exact num_top (by rw [← ha, ← hl, e1, e2])

theorem excess_le_fact (hn : 3 ≤ n) : excess n ≤ unit n ∧ unit n ≤ fact n := by
  refine ⟨excess_le_unit hn, ?_⟩
  rw [fact_eq_unit (Nat.le_trans (by decide) hn)]
  exact Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) hn)

/-- **Stacks lose a pair.** A legal family with all sizes between `2` and `n - 2` that is not an
antichain weighs at most `1 - 1 / C(n, 2)`. -/
theorem stack_gap (hn : 4 ≤ n) {G : List (Sub n)} (hG : Good G) (hs : ∀ X, X ∈ G → 2 ≤ card X)
    (ht : ∀ X, X ∈ G → 2 ≤ card (compl X)) (h : ¬ Anti G) : tot wt G + excess n ≤ fact n := by
  have h3 : 3 ≤ n := Nat.le_of_succ_le hn
  have h1n : 1 ≤ n := Nat.le_of_succ_le (Nat.le_of_succ_le h3)
  obtain ⟨he, _⟩ := excess_le_fact h3
  have hfu := fact_eq_unit h1n
  have hcU := card_compl (union G)
  by_cases hc : 2 ≤ card (compl (union G))
  · have h1 := (hG.bound h3).any_top hc
    have h2 := Nat.mul_le_mul_right (unit n) (Nat.add_le_add_left hc (card (union G)))
    rw [hcU, Nat.add_mul, ← hfu] at h2
    lin [h1, h2, he, he]
  · have hU : union G ∉ G := fun k => hc (ht _ k)
    have hne : G ≠ [] := fun e => h (by rw [e]; exact fun X hX => absurd hX List.not_mem_nil)
    obtain ⟨T, R, D, p⟩ := peel hG hne hU
    have hTG : ∀ X, X ∈ T → X ∈ G := fun X hX => (p.mem X).2 (Or.inl hX)
    cases hR : R with
    | nil =>
      refine absurd (fun X hX Y hY hle => ?_) h
      have hmem : ∀ {Z}, Z ∈ G → Z ∈ T := fun hZ => ((p.mem _).1 hZ).resolve_right fun k => by
        rw [hR] at k; exact absurd k List.not_mem_nil
      exact p.anti X (hmem hX) Y (hmem hY) hle
    | cons Y R' =>
      have hY : Y ∈ R := by rw [hR]; exact List.mem_cons_self
      have hD : 2 ≤ card D := Nat.le_trans (hs Y ((p.mem Y).2 (Or.inr hY))) (card_le (p.below Y hY))
      have h1 := top_cost p.goodT.nodup p.anti p.ne hD (fun X hX => (p.above X hX).1)
        fun X hX => ht X (hTG X hX)
      have hRD : Le (union R) D := union_le p.below
      obtain ⟨X₀, h₀⟩ := List.exists_mem_of_ne_nil T p.ne
      have h2 := (p.goodR.bound h3).any_top (Nat.le_trans (ht X₀ (hTG X₀ h₀))
        (card_le (compl_le (hRD.trans (p.above X₀ h₀).1.1))))
      have h4 := Nat.mul_le_mul_right (unit n) (card_le hRD)
      have h5 : card D * unit n + card (compl D) * unit n = fact n := by
        rw [← Nat.add_mul, card_compl, ← hfu]
      rw [p.sum]
      lin [h1, h2, h4, Nat.le_of_eq h5]

/-! ## Complements -/

theorem mem_dual {G : List (Sub n)} {X : Sub n} : X ∈ G.map compl ↔ compl X ∈ G :=
  ⟨fun h => by obtain ⟨Y, hY, e⟩ := List.mem_map.1 h; rw [← e, compl_compl]; exact hY,
   fun h => List.mem_map.2 ⟨_, h, compl_compl X⟩⟩

theorem compl_inj {X Y : Sub n} (e : compl X = compl Y) : X = Y := by
  rw [← compl_compl X, e, compl_compl]

theorem tot_dual (G : List (Sub n)) : tot wt (G.map compl) = tot wt G := by
  rw [tot_map]; exact tot_congr fun X _ => wt_compl X

theorem nodup_dual {G : List (Sub n)} (h : G.Nodup) : (G.map compl).Nodup :=
  List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (compl_inj e)) h)

theorem anti_dual {G : List (Sub n)} (h : Anti G) : Anti (G.map compl) := fun _ hX _ hY hle =>
  compl_inj (h _ (mem_dual.1 hY) _ (mem_dual.1 hX) (compl_le hle)).symm

theorem card_dual {X Y : Sub n} (h : card X = card Y) : card (compl X) = card (compl Y) := by
  refine Nat.add_left_cancel (n := card X) ?_
  rw [card_compl, h, card_compl]

theorem card_dual_le {X Y : Sub n} (h : card X ≤ card Y) : card (compl Y) ≤ card (compl X) := by
  refine Nat.le_of_add_le_add_left (a := card X) ?_
  exact Nat.le_trans (Nat.add_le_add_right h _)
    (Nat.le_of_eq ((card_compl Y).trans (card_compl X).symm))

/-- The dual of `anti_gap`. -/
theorem anti_gap_dual {A : List (Sub n)} (hA : A.Nodup) (hanti : Anti A) {P M : Sub n}
    (hs : ∀ X, X ∈ A → card X ≤ card P) (hP : P ∈ A) (hM : M ∉ A) (hc : card M = card P) :
    tot wt A + wt P ≤ fact n := by
  have := anti_gap (nodup_dual hA) (anti_dual hanti) (P := compl P) (M := compl M)
    (fun X hX => by
      have h1 := card_dual_le (hs _ (mem_dual.1 hX))
      rwa [compl_compl] at h1)
    (mem_dual.2 (by rw [compl_compl]; exact hP))
    (fun h => hM (by have := mem_dual.1 h; rwa [compl_compl] at this)) (card_dual hc)
  rwa [tot_dual, wt_compl] at this

/-- **Some but not all pairs.** A legal family with sizes between `2` and `n - 2` that contains one
pair and misses another weighs at most `1 - 1 / C(n, 2)`. The same holds for co-pairs. -/
theorem pair_gap (hn : 4 ≤ n) {G : List (Sub n)} (hG : Good G) (hs : ∀ X, X ∈ G → 2 ≤ card X)
    (ht : ∀ X, X ∈ G → 2 ≤ card (compl X)) {P M : Sub n} (hP : P ∈ G) (hM : M ∉ G)
    (h : (card P = 2 ∧ card M = 2) ∨ (card P + 2 = n ∧ card M + 2 = n)) :
    tot wt G + excess n ≤ fact n := by
  by_cases ha : Anti G
  · rw [← wt_of_pair (M := P) (h.imp And.left And.left)]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact anti_gap hG.nodup ha (fun X hX => by rw [h1]; exact hs X hX) hP hM (h2.trans h1.symm)
    · refine anti_gap_dual hG.nodup ha (fun X hX => ?_) hP hM (Nat.add_right_cancel (h2.trans h1.symm))
      refine Nat.le_of_add_le_add_right (b := 2) ?_
      rw [h1]
      exact Nat.le_trans (Nat.add_le_add_left (ht X hX) _) (Nat.le_of_eq (card_compl X))
  · exact stack_gap hn hG hs ht ha

end LubellMulticolour
