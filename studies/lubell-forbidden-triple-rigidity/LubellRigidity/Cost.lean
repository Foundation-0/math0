import LubellRigidity.LYM
/-!
# The cost of a layer, by position

With `m = (n-1)!` and `E = 2 (n-2)!`, the total weight `n!` equals `n · m`, and `E` is the weight of
one set of size two. A layer in `[D, U]` costs at most `|U \ D| · m`, and less when it is not at the
bottom or top.
-/

namespace LubellRigidity

/-- `(n-1)!`, the weight of a singleton. -/
def unit (n : Nat) : Nat := fact (n - 1)
/-- `2 (n-2)!`, the weight of a pair. -/
def excess (n : Nat) : Nat := 2 * fact (n - 2)

theorem num_one {a j l c n : Nat} (hn : a + j + l + c = n) (hj : 1 ≤ j) (h : 1 ≤ l + c ∨ a = 0) :
    fact (a + j) * fact (l + c) * fact (j + l) ≤ (j + l) * unit n * (fact j * fact l) := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  have := layer_width j l a c h
  have e : n - 1 = a + j + l + c := by
    rw [← hn, show a + (j + 1) + l + c = (a + j + l + c) + 1 by lin [], Nat.add_sub_cancel]
  unfold unit
  rw [e]; exact this

theorem num_two {a j l c n : Nat} (hn : a + j + l + c = n) (ha : 1 ≤ a) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hc : 1 ≤ c) :
    fact (a + j) * fact (l + c) * fact (j + l) + excess n * (fact j * fact l) ≤
      (j + l) * unit n * (fact j * fact l) := by
  obtain ⟨a, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by rw [Nat.add_comm, Nat.sub_add_cancel ha]⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
  obtain ⟨c, rfl⟩ : ∃ k, c = 1 + k := ⟨c - 1, by rw [Nat.add_comm, Nat.sub_add_cancel hc]⟩
  have := layer_inner j l a c
  have e : n = (j + l + 2 + a + c) + 2 := by rw [← hn]; lin []
  have e1 : n - 1 = j + l + 2 + a + c + 1 := by rw [e]; rfl
  have e2 : n - 2 = j + l + 2 + a + c := by rw [e]; rfl
  unfold unit excess
  rw [e1, e2]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at this ⊢
  exact this

theorem num_three {a j l c n : Nat} (hn : a + j + l + c = n) (ha : 1 ≤ a) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hc : 2 ≤ c) :
    fact (a + j) * fact (l + c) * fact (j + l) + (excess n + excess n) * (fact j * fact l) ≤
      (j + l) * unit n * (fact j * fact l) := by
  obtain ⟨a, rfl⟩ : ∃ k, a = 1 + k := ⟨a - 1, by rw [Nat.add_comm, Nat.sub_add_cancel ha]⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, (Nat.sub_add_cancel hl).symm⟩
  obtain ⟨c, rfl⟩ : ∃ k, c = 2 + k := ⟨c - 2, by rw [Nat.add_comm, Nat.sub_add_cancel hc]⟩
  have := layer_inner_two j l a c
  have e : n = (j + l + 3 + a + c) + 2 := by rw [← hn]; lin []
  have e1 : n - 1 = j + l + 3 + a + c + 1 := by rw [e]; rfl
  have e2 : n - 2 = j + l + 3 + a + c := by rw [e]; rfl
  unfold unit excess
  rw [e1, e2, ← Nat.add_mul, show 2 + 2 = 4 from rfl]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at this ⊢
  exact this

theorem num_four {j l c n : Nat} (hn : 0 + j + l + c = n) (hj : 2 ≤ j) (hc : 2 ≤ c) :
    fact (0 + j) * fact (l + c) * fact (j + l) + excess n * (fact j * fact l) ≤
      (j + l) * unit n * (fact j * fact l) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, (Nat.sub_add_cancel hj).symm⟩
  obtain ⟨c, rfl⟩ : ∃ k, c = 2 + k := ⟨c - 2, by rw [Nat.add_comm, Nat.sub_add_cancel hc]⟩
  have := layer_bottom k l c
  have e : n = (k + 2 + l + c) + 2 := by rw [← hn]; lin []
  have e1 : n - 1 = k + 2 + l + c + 1 := by rw [e]; rfl
  have e2 : n - 2 = k + 2 + l + c := by rw [e]; rfl
  unfold unit excess
  rw [e1, e2, Nat.zero_add]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at this ⊢
  exact this

theorem excess_le_unit {n : Nat} (hn : 3 ≤ n) : excess n ≤ unit n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  exact Nat.mul_le_mul_right (fact (k + 1)) (Nat.le_add_left 2 k)

theorem two_excess_le_unit {n : Nat} (hn : 5 ≤ n) : excess n + excess n ≤ unit n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, (Nat.sub_add_cancel hn).symm⟩
  show 2 * fact (k + 3) + 2 * fact (k + 3) ≤ (k + 4) * fact (k + 3)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left 4 k)

theorem unit_pos (n : Nat) : 0 < unit n := fact_pos _

theorem excess_pos (n : Nat) : 0 < excess n := Nat.mul_pos (by decide) (fact_pos _)

theorem fact_eq_unit {n : Nat} (hn : 1 ≤ n) : fact n = n * unit n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rfl

variable {n : Nat}

/-- Sizes in an interval. -/
theorem interval {D X U : Sub n} (h₁ : Le D X) (h₂ : Le X U) :
    card X = card D + card (diff X D) ∧ card (compl X) = card (diff U X) + card (compl U) ∧
    card (diff U D) = card (diff X D) + card (diff U X) ∧
    card D + card (diff X D) + card (diff U X) + card (compl U) = n := by
  have a := card_diff h₁
  have b := card_diff h₂
  have c := card_diff (h₁.trans h₂)
  have d := card_compl X
  have e := card_compl U
  refine ⟨a.symm, ?_, ?_, ?_⟩
  · refine Nat.add_left_cancel (n := card X) ?_
    rw [d, ← Nat.add_assoc, b, e]
  · refine Nat.add_left_cancel (n := card D) ?_
    rw [c, ← Nat.add_assoc, a, b]
  · rw [a, b, e]

/-- Any layer above `D`, except one that touches both `D` and the full set. -/
theorem cost_one {D X U : Sub n} (h₁ : Lt D X) (h₂ : Le X U)
    (h : 1 ≤ card (diff U X) + card (compl U) ∨ card D = 0) :
    wt X * fact (card (diff U D)) + 0 * loc D U X ≤ card (diff U D) * unit n * loc D U X := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := interval h₁.1 h₂
  have hj : 1 ≤ card (diff X D) := by lin [Nat.le_of_eq e₁, h₁.card_lt]
  unfold wt loc
  rw [e₁, e₂, e₃, Nat.zero_mul, Nat.add_zero]
  exact num_one e₄ hj h

theorem cost_two {D X U : Sub n} (h₁ : Lt D X) (h₂ : Lt X U) (hD : 1 ≤ card D)
    (hU : 1 ≤ card (compl U)) :
    wt X * fact (card (diff U D)) + excess n * loc D U X ≤ card (diff U D) * unit n * loc D U X := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := interval h₁.1 h₂.1
  have hj : 1 ≤ card (diff X D) := by lin [Nat.le_of_eq e₁, h₁.card_lt]
  have hl : 1 ≤ card (diff U X) := by
    lin [Nat.le_of_eq (card_diff h₂.1).symm, h₂.card_lt]
  unfold wt loc
  rw [e₁, e₂, e₃]
  exact num_two e₄ hD hj hl hU

theorem cost_three {D X U : Sub n} (h₁ : Lt D X) (h₂ : Lt X U) (hD : 1 ≤ card D)
    (hU : 2 ≤ card (compl U)) :
    wt X * fact (card (diff U D)) + (excess n + excess n) * loc D U X ≤
      card (diff U D) * unit n * loc D U X := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := interval h₁.1 h₂.1
  have hj : 1 ≤ card (diff X D) := by lin [Nat.le_of_eq e₁, h₁.card_lt]
  have hl : 1 ≤ card (diff U X) := by
    lin [Nat.le_of_eq (card_diff h₂.1).symm, h₂.card_lt]
  unfold wt loc
  rw [e₁, e₂, e₃]
  exact num_three e₄ hD hj hl hU

theorem cost_four {X U : Sub n} (h₁ : 2 ≤ card X) (h₂ : Le X U) (hU : 2 ≤ card (compl U)) :
    wt X * fact (card (diff U (empty n))) + excess n * loc (empty n) U X ≤
      card (diff U (empty n)) * unit n * loc (empty n) U X := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := interval (empty_le X) h₂
  rw [card_empty] at e₁ e₄
  have hj : 2 ≤ card (diff X (empty n)) := by rw [Nat.zero_add] at e₁; rw [← e₁]; exact h₁
  unfold wt loc
  rw [e₁, e₂, e₃]
  exact num_four e₄ hj hU

theorem diff_empty (U : Sub n) : diff U (empty n) = U := funext fun i => by
  show (U i && !false) = U i; cases U i <;> rfl

/-- A set that is neither empty nor full weighs at most as much as a singleton. -/
theorem wt_le_unit {X : Sub n} (h₁ : 1 ≤ card X) (h₂ : 1 ≤ card (compl X)) : wt X ≤ unit n := by
  obtain ⟨p, hp⟩ : ∃ k, card X = 1 + k := ⟨card X - 1, by rw [Nat.add_comm, Nat.sub_add_cancel h₁]⟩
  obtain ⟨q, hq⟩ : ∃ k, card (compl X) = 1 + k :=
    ⟨card (compl X) - 1, by rw [Nat.add_comm, Nat.sub_add_cancel h₂]⟩
  have e := card_compl X
  have e1 : n - 1 = 1 + p + q := by
    rw [← e, hp, hq, show 1 + p + (1 + q) = 1 + p + q + 1 by lin [], Nat.add_sub_cancel]
  have := fact_split 1 p q
  unfold wt unit
  rw [e1, hp, hq]
  exact Nat.le_trans this (Nat.le_of_eq (Nat.one_mul _))

/-- A set with at least two elements inside and outside weighs at most as much as a pair. -/
theorem wt_le_excess {X : Sub n} (h₁ : 2 ≤ card X) (h₂ : 2 ≤ card (compl X)) : wt X ≤ excess n := by
  obtain ⟨p, hp⟩ : ∃ k, card X = 2 + k := ⟨card X - 2, by rw [Nat.add_comm, Nat.sub_add_cancel h₁]⟩
  obtain ⟨q, hq⟩ : ∃ k, card (compl X) = 2 + k :=
    ⟨card (compl X) - 2, by rw [Nat.add_comm, Nat.sub_add_cancel h₂]⟩
  have e := card_compl X
  have e1 : n - 2 = 2 + p + q := by
    rw [← e, hp, hq, show 2 + p + (2 + q) = 2 + p + q + 2 by lin [], Nat.add_sub_cancel]
  have := fact_split 2 p q
  unfold wt excess
  rw [e1, hp, hq]
  exact this

end LubellRigidity
