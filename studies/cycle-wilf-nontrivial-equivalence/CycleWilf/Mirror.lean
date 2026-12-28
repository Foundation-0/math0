import CycleWilf.Count

/-!
# Reversing a sorted list

`mirror l` exchanges the first and last entries of a strictly increasing list `l`, the second and
the second to last, and so on.
-/

namespace CycleWilf

variable {n : Nat}

/-- The entry of a list at a given position. -/
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, i + 1 => nth l i

theorem nth_mem {α : Type} {x : α} : ∀ {l : List α} {i : Nat}, nth l i = some x → x ∈ l
  | [], _, h => nomatch h
  | y :: l, 0, h => by cases h; exact List.mem_cons_self
  | y :: l, i + 1, h => List.mem_cons_of_mem _ (nth_mem (l := l) (i := i) h)

theorem nth_lt {α : Type} {x : α} : ∀ {l : List α} {i : Nat}, nth l i = some x → i < l.length
  | [], _, h => nomatch h
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: l, i + 1, h => Nat.succ_lt_succ (nth_lt (l := l) (i := i) h)

theorem nth_some {α : Type} : ∀ {l : List α} {i : Nat}, i < l.length → ∃ x, nth l i = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: l, _ + 1, h => nth_some (l := l) (Nat.lt_of_succ_lt_succ h)

theorem mem_nth {α : Type} {x : α} : ∀ {l : List α}, x ∈ l → ∃ i, nth l i = some x
  | y :: l, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨0, congrArg some h.symm⟩
    · obtain ⟨i, hi⟩ := mem_nth h; exact ⟨i + 1, hi⟩

theorem nth_mono {x y : Fin n} : ∀ {l : List (Fin n)}, l.Pairwise (· < ·) → ∀ {i j : Nat},
    nth l i = some x → nth l j = some y → i < j → x < y
  | [], _, _, _, h, _, _ => nomatch h
  | a :: l, hl, 0, j + 1, h, h', _ => by
    cases h
    exact (List.pairwise_cons.mp hl).1 y (nth_mem (l := l) (i := j) h')
  | a :: l, hl, i + 1, j + 1, h, h', hij =>
    nth_mono (l := l) (List.pairwise_cons.mp hl).2 h h' (Nat.lt_of_succ_lt_succ hij)

theorem nth_index {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {x : Fin n} {i j : Nat}
    (h : nth l i = some x) (h' : nth l j = some x) : i = j := by
  rcases Nat.lt_trichotomy i j with e | e | e
  · exact absurd (nth_mono hl h h' e) (Nat.lt_irrefl _)
  · exact e
  · exact absurd (nth_mono hl h' h e) (Nat.lt_irrefl _)

/-- `x` and `y` are at equal distances from the two ends of `l`. -/
def Opp (l : List (Fin n)) (x y : Fin n) : Prop :=
  ∃ i, i < l.length ∧ nth l i = some x ∧ nth l (l.length - (i + 1)) = some y

instance (l : List (Fin n)) (x y : Fin n) : Decidable (Opp l x y) :=
  inferInstanceAs (Decidable (∃ i, i < l.length ∧ _))

theorem Opp.mem {l : List (Fin n)} {x y : Fin n} (h : Opp l x y) : y ∈ l := by
  obtain ⟨_, _, _, h⟩ := h; exact nth_mem h

theorem sub_sub_succ {N i : Nat} (h : i < N) : N - (N - (i + 1) + 1) = i := by
  have h1 : N - (i + 1) + 1 = N - i := by
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
  rw [h1, Nat.sub_sub_self (Nat.le_of_lt h)]

theorem Opp.symm {l : List (Fin n)} {x y : Fin n} (h : Opp l x y) : Opp l y x := by
  obtain ⟨i, h1, h2, h3⟩ := h
  exact ⟨l.length - (i + 1), nth_lt h3, h3, by rw [sub_sub_succ h1]; exact h2⟩

theorem Opp.unique {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {x y z : Fin n} (h : Opp l x y)
    (h' : Opp l x z) : y = z := by
  obtain ⟨i, _, h2, h3⟩ := h
  obtain ⟨j, _, h5, h6⟩ := h'
  have e := nth_index hl h2 h5
  subst e
  exact Option.some.inj (h3.symm.trans h6)

theorem Opp.lt {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {x y x' y' : Fin n} (h : Opp l x x')
    (h' : Opp l y y') (hxy : x < y) : y' < x' := by
  obtain ⟨i, _, h2, h3⟩ := h
  obtain ⟨j, h4, h5, h6⟩ := h'
  have hij : i < j := by
    rcases Nat.lt_trichotomy i j with e | e | e
    · exact e
    · subst e; exact absurd (Option.some.inj (h2.symm.trans h5) ▸ hxy) (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_trans hxy (nth_mono hl h5 h2 e)) (Nat.lt_irrefl _)
  exact nth_mono hl h6 h3 (Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt hij h4) (Nat.succ_lt_succ hij))

theorem Opp.exists {l : List (Fin n)} {x : Fin n} (h : x ∈ l) : ∃ y, Opp l x y := by
  obtain ⟨i, hi⟩ := mem_nth h
  have hlt := nth_lt hi
  obtain ⟨y, hy⟩ := nth_some (l := l) (i := l.length - (i + 1))
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt) (Nat.succ_pos _))
  exact ⟨y, i, hlt, hi, hy⟩

/-- The first entry of a list that satisfies `P`, or `d` if there is none. -/
def pick {α : Type} (P : α → Prop) [DecidablePred P] (d : α) : List α → α
  | [] => d
  | y :: l => if P y then y else pick P d l

theorem pick_spec {α : Type} (P : α → Prop) [DecidablePred P] (d : α) :
    ∀ {l : List α}, (∃ y, y ∈ l ∧ P y) → P (pick P d l)
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | y :: l, ⟨z, h, hz⟩ => by
    unfold pick
    split
    · assumption
    · rename_i hy
      rcases List.mem_cons.mp h with e | e
      · exact absurd (e ▸ hz) hy
      · exact pick_spec P d ⟨z, e, hz⟩

/-- The entry of `l` opposite to `x`. -/
def mirror (l : List (Fin n)) (x : Fin n) : Fin n := pick (Opp l x) x l

theorem opp_mirror {l : List (Fin n)} {x : Fin n} (h : x ∈ l) : Opp l x (mirror l x) := by
  obtain ⟨y, hy⟩ := Opp.exists h
  exact pick_spec _ _ ⟨y, hy.mem, hy⟩

end CycleWilf
