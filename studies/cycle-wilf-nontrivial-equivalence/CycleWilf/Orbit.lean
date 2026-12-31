import CycleWilf.Defs

/-!
# Cycles of a permutation

`Same π x y` says that `x` and `y` lie in one cycle of `π`.
-/

namespace CycleWilf

/-! ## Lists of all elements -/

/-- All elements of `Fin n` in increasing order. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩)

theorem length_finList : ∀ n, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finList, List.length_cons, List.length_map, length_finList n]

/-- `finList n` is strictly increasing. -/
theorem sorted_finList : ∀ n, (finList n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    refine List.Pairwise.cons ?_ ?_
    · intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact Nat.succ_pos _
    · exact List.Pairwise.map _ (fun _ _ h => Nat.succ_lt_succ h) (sorted_finList n)

/-- A list without repetition is no longer than a list that contains all its members. -/
theorem length_le_of_subset {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x, x ∈ l → x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: t, m, hl, hs => by
    obtain ⟨s, u, rfl⟩ := List.append_of_mem (hs x (List.mem_cons_self))
    have ht := (List.nodup_cons.mp hl)
    have : t.length ≤ (s ++ u).length := length_le_of_subset ht.2 fun y hy => by
      have := hs y (List.mem_cons_of_mem _ hy)
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hy) ht.1
      · exact Or.inr h
    simp only [List.length_append, List.length_cons] at this ⊢
    exact Nat.succ_le_succ this

/-- A search through a list. The core instance would bring in the axiom of choice. -/
def decExistsMem {α : Type} (P : α → Prop) [DecidablePred P] :
    (l : List α) → Decidable (∃ x, x ∈ l ∧ P x)
  | [] => isFalse fun ⟨_, h, _⟩ => List.not_mem_nil h
  | y :: l =>
    if h : P y then isTrue ⟨y, List.mem_cons_self, h⟩
    else match decExistsMem P l with
      | isTrue h' => isTrue (h'.elim fun x hx => ⟨x, List.mem_cons_of_mem _ hx.1, hx.2⟩)
      | isFalse h' => isFalse fun ⟨x, h1, h2⟩ => by
        rcases List.mem_cons.mp h1 with e | e
        · exact h (e ▸ h2)
        · exact h' ⟨x, e, h2⟩

instance decExistsFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  match decExistsMem P (finList n) with
  | isTrue h => isTrue (h.elim fun x hx => ⟨x, hx.2⟩)
  | isFalse h => isFalse fun ⟨x, hx⟩ => h ⟨x, mem_finList x, hx⟩

instance decForallFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  match decExistsFin fun x => ¬ P x with
  | isTrue h => isFalse fun h' => h.elim fun x hx => hx (h' x)
  | isFalse h => isTrue fun x => Decidable.of_not_not fun hx => h ⟨x, hx⟩

/-! ## The least number with a property -/

theorem least_below (P : Nat → Prop) [DecidablePred P] :
    ∀ N, (∀ j, j < N → ¬ P j) ∨ ∃ t, t < N ∧ P t ∧ ∀ j, j < t → ¬ P j
  | 0 => Or.inl fun _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => by
    rcases least_below P N with h | ⟨t, h1, h2⟩
    · by_cases hN : P N
      · exact Or.inr ⟨N, Nat.lt_succ_self N, hN, h⟩
      · refine Or.inl fun j hj => ?_
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h' | h'
        · exact h j h'
        · rw [h']; exact hN
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt h1, h2⟩

theorem least (P : Nat → Prop) [DecidablePred P] {N : Nat} (h : P N) :
    ∃ t, t ≤ N ∧ P t ∧ ∀ j, j < t → ¬ P j := by
  rcases least_below P (N + 1) with h' | ⟨t, h1, h2⟩
  · exact absurd h (h' N (Nat.lt_succ_self N))
  · exact ⟨t, Nat.le_of_lt_succ h1, h2⟩

/-! ## Iteration -/

theorem iter_add {α : Type} (f : α → α) (s : Nat) : ∀ (t : Nat) (x : α),
    iter f (t + s) x = iter f s (iter f t x)
  | 0, x => by rw [Nat.zero_add]; rfl
  | t + 1, x => by rw [Nat.succ_add]; exact iter_add f s t (f x)

theorem iter_succ {α : Type} (f : α → α) (t : Nat) (x : α) : iter f (t + 1) x = f (iter f t x) :=
  iter_add f 1 t x

variable {n : Nat}

theorem iter_inj (π : Perm n) : ∀ (t : Nat) {x y : Fin n}, iter π t x = iter π t y → x = y
  | 0, _, _, h => h
  | t + 1, _, _, h => π.inj (iter_inj π t h)

/-- The points `x, π x, ..., π^t x`, last one first. -/
def trail (π : Perm n) (x : Fin n) : Nat → List (Fin n)
  | 0 => [x]
  | t + 1 => iter π (t + 1) x :: trail π x t

theorem mem_trail (π : Perm n) (x : Fin n) {y : Fin n} : ∀ {t : Nat}, y ∈ trail π x t →
    ∃ s, s ≤ t ∧ iter π s x = y
  | 0, h => ⟨0, Nat.le_refl 0, (List.mem_singleton.mp h).symm⟩
  | t + 1, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨t + 1, Nat.le_refl _, h.symm⟩
    · obtain ⟨s, hs, e⟩ := mem_trail π x h
      exact ⟨s, Nat.le_succ_of_le hs, e⟩

theorem length_trail (π : Perm n) (x : Fin n) : ∀ t, (trail π x t).length = t + 1
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (length_trail π x t)

theorem nodup_trail (π : Perm n) (x : Fin n) : ∀ t, (∀ s, 0 < s → s ≤ t → iter π s x ≠ x) →
    (trail π x t).Nodup
  | 0, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.Pairwise.nil⟩
  | t + 1, h => by
    refine List.nodup_cons.mpr
      ⟨fun hm => ?_, nodup_trail π x t fun s h1 h2 => h s h1 (Nat.le_succ_of_le h2)⟩
    obtain ⟨s, hs, e⟩ := mem_trail π x hm
    have hlt : s < t + 1 := Nat.lt_succ_of_le hs
    refine h (t + 1 - s) (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _) (iter_inj π s ?_)
    rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), e]

/-- Every point returns to itself. The least return time `p` is at most `n`. -/
theorem period (π : Perm n) (x : Fin n) :
    ∃ p, 0 < p ∧ p ≤ n ∧ iter π p x = x ∧ ∀ j, 0 < j → j < p → iter π j x ≠ x := by
  rcases least_below (fun t => 0 < t ∧ iter π t x = x) (n + 1) with h | ⟨p, h1, h2, h3⟩
  · have := length_le_of_subset
      (nodup_trail π x n fun s h1 h2 e => h s (Nat.lt_succ_of_le h2) ⟨h1, e⟩)
      (fun y _ => mem_finList y)
    rw [length_trail, length_finList] at this
    exact absurd this (Nat.not_succ_le_self n)
  · exact ⟨p, h2.1, Nat.le_of_lt_succ h1, h2.2, fun j hj hlt e => h3 j hlt ⟨hj, e⟩⟩

/-- If `x` returns after `p` steps, every point reached from `x` is reached in under `p` steps. -/
theorem reach_lt (π : Perm n) {x : Fin n} {p : Nat} (hp : 0 < p) (hx : iter π p x = x) :
    ∀ s, ∃ r, r < p ∧ iter π r x = iter π s x
  | 0 => ⟨0, hp, rfl⟩
  | s + 1 => by
    obtain ⟨r, hr, e⟩ := reach_lt π hp hx s
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr) with h | h
    · exact ⟨r + 1, h, by rw [iter_succ, iter_succ, e]⟩
    · refine ⟨0, hp, ?_⟩
      rw [iter_succ, ← e, ← iter_succ π.toFun, show r + 1 = p from h, hx]
      rfl

/-! ## The relation "in the same cycle" -/

/-- `y` is reached from `x` by applying `π`. -/
def Same (π : Perm n) (x y : Fin n) : Prop := ∃ t, iter π t x = y

theorem Same.refl (π : Perm n) (x : Fin n) : Same π x x := ⟨0, rfl⟩

theorem Same.trans {π : Perm n} {x y z : Fin n} : Same π x y → Same π y z → Same π x z
  | ⟨s, h1⟩, ⟨t, h2⟩ => ⟨s + t, by rw [iter_add, h1, h2]⟩

theorem Same.symm {π : Perm n} {x y : Fin n} (h : Same π x y) : Same π y x := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨p, hp, _, hx, _⟩ := period π x
  obtain ⟨r, hr, e⟩ := reach_lt π hp hx s
  refine ⟨p - r, ?_⟩
  rw [← hs, ← e, ← iter_add, Nat.add_sub_cancel' (Nat.le_of_lt hr), hx]

theorem same_iff (π : Perm n) (x y : Fin n) : Same π x y ↔ ∃ t, t < n ∧ iter π t x = y := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨p, hp, hn, hx, _⟩ := period π x
    obtain ⟨r, hr, e⟩ := reach_lt π hp hx s
    exact ⟨r, Nat.lt_of_lt_of_le hr hn, e.trans hs⟩
  · rintro ⟨t, _, h⟩; exact ⟨t, h⟩

instance decBelow (P : Nat → Prop) [DecidablePred P] (N : Nat) : Decidable (∃ t, t < N ∧ P t) :=
  match N with
  | 0 => isFalse fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h
  | N + 1 =>
    if h : P N then isTrue ⟨N, Nat.lt_succ_self N, h⟩
    else match decBelow P N with
      | isTrue h' => isTrue (h'.elim fun t ht => ⟨t, Nat.lt_succ_of_lt ht.1, ht.2⟩)
      | isFalse h' => isFalse fun ⟨t, h1, h2⟩ => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with e | e
        · exact h' ⟨t, e, h2⟩
        · exact h (e ▸ h2)

instance (π : Perm n) (x y : Fin n) : Decidable (Same π x y) :=
  decidable_of_iff _ (same_iff π x y).symm

end CycleWilf
