import OreStrong.Basic

/-!
# Counting lower bounds for the strong chromatic index

If no two (respectively three) edges of `E` are pairwise non-conflicting, every colour
class of a strong colouring has at most one (respectively two) edges, so a strong
`k`-colouring forces `|E| ≤ k` (respectively `|E| ≤ 2k`).
-/

namespace OreStrong

/-- Number of occurrences of `j` in `l` (stated with `decide` to stay choice-free). -/
def cnt (j : Nat) (l : List Nat) : Nat := l.countP (fun x => decide (x = j))

theorem pairwise_lt_range : ∀ n, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    refine ⟨pairwise_lt_range n, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    exact List.mem_range.mp ha

/-- Pigeonhole: a list of colours below `k`, each used at most `r` times, has length `≤ r * k`. -/
theorem length_le_of_counts (r : Nat) : ∀ (k : Nat) (l : List Nat),
    (∀ x ∈ l, x < k) → (∀ j, cnt j l ≤ r) → l.length ≤ r * k := by
  intro k
  induction k with
  | zero =>
    intro l hl _
    cases l with
    | nil => exact Nat.zero_le _
    | cons a t => exact absurd (hl a (List.mem_cons_self ..)) (Nat.not_lt_zero a)
  | succ k ih =>
    intro l hl hc
    have e := List.length_eq_countP_add_countP (fun x => decide (x = k)) (l := l)
    have h1 : List.countP (fun x => decide (x = k)) l ≤ r := hc k
    have h2 : List.countP (fun a => decide ¬(decide (a = k)) = true) l ≤ r * k := by
      rw [List.countP_eq_length_filter]
      apply ih
      · intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨hx1, hx2⟩ := hx
        have hlt := hl x hx1
        have hne : x ≠ k := by
          intro h; subst h
          simp only [decide_eq_true_eq] at hx2
          exact hx2 trivial
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
      · intro j
        exact Nat.le_trans (List.Sublist.countP_le List.filter_sublist) (hc j)
    rw [e, Nat.mul_succ, Nat.add_comm (r * k) r]
    exact Nat.add_le_add h1 h2

/-- No two edges with distinct indices are non-conflicting. -/
def NoTwoFree (E : List Edge) : Prop :=
  ∀ a b, a < b → b < E.length → conflictB E (nth E a) (nth E b) = true

/-- No three edges with distinct indices are pairwise non-conflicting. -/
def NoThreeFree (E : List Edge) : Prop :=
  ∀ a b d, a < b → b < d → d < E.length →
    conflictB E (nth E a) (nth E b) = true ∨ conflictB E (nth E a) (nth E d) = true ∨
    conflictB E (nth E b) (nth E d) = true

/-- Boolean checker for `NoTwoFree`. -/
def noTwoFreeB (E : List Edge) : Bool :=
  (idx E.length).all (fun a => (idx E.length).all (fun b =>
    !(a < b) || conflictB E (nth E a) (nth E b)))

/-- Boolean checker for `NoThreeFree`; the inner scan only runs over non-conflicting pairs. -/
def noThreeFreeB (E : List Edge) : Bool :=
  (idx E.length).all (fun a => (idx E.length).all (fun b =>
    !(a < b) || conflictB E (nth E a) (nth E b) ||
    (idx E.length).all (fun d => !(b < d) || conflictB E (nth E a) (nth E d) ||
      conflictB E (nth E b) (nth E d))))

theorem noTwoFree_of_check (E : List Edge) (h : noTwoFreeB E = true) : NoTwoFree E := by
  intro a b hab hb
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a
    (List.mem_range.mpr (Nat.lt_trans hab hb))) b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  rcases h1 with h1 | h1
  · exact absurd hab h1
  · exact h1

theorem noThreeFree_of_check (E : List Edge) (h : noThreeFreeB E = true) : NoThreeFree E := by
  intro a b d hab hbd hd
  have hb := Nat.lt_trans hbd hd
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a
    (List.mem_range.mpr (Nat.lt_trans hab hb))) b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  rcases h1 with (h1 | h1) | h1
  · exact absurd hab h1
  · exact Or.inl h1
  · have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    rcases h2 with (h2 | h2) | h2
    · exact absurd hbd h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)

/-- The colour-`j` class, as the increasing list of edge indices with colour `j`. -/
private theorem class_facts (m : Nat) (c : Nat → Nat) (j : Nat) :
    cnt j ((List.range m).map c) = ((List.range m).filter (fun i => decide (c i = j))).length ∧
    ((List.range m).filter (fun i => decide (c i = j))).Pairwise (· < ·) := by
  constructor
  · rw [cnt, List.countP_map, List.countP_eq_length_filter]
    rfl
  · exact List.Pairwise.sublist List.filter_sublist (pairwise_lt_range m)

/-- Under `NoTwoFree`, each colour class of a strong colouring has at most one edge. -/
theorem count_le_one {E : List Edge} {k : Nat} {c : Nat → Nat} (hs : IsStrong E k c)
    (h2 : NoTwoFree E) (j : Nat) : cnt j ((List.range E.length).map c) ≤ 1 := by
  obtain ⟨hcnt, hpw⟩ := class_facts E.length c j
  rw [hcnt]
  generalize hF : (List.range E.length).filter (fun i => decide (c i = j)) = F at hpw
  have mem : ∀ x ∈ F, x < E.length ∧ c x = j := by
    intro x hx
    rw [← hF, List.mem_filter, List.mem_range] at hx
    exact ⟨hx.1, of_decide_eq_true hx.2⟩
  match F, hpw, mem with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_refl _
  | a :: b :: t, hpw, mem =>
    exfalso
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
    have ma := mem a (List.mem_cons_self ..)
    have mb := mem b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact hs.2 a b ma.1 mb.1 (Nat.ne_of_lt hab) (h2 a b hab mb.1) (ma.2.trans mb.2.symm)

/-- Under `NoThreeFree`, each colour class of a strong colouring has at most two edges. -/
theorem count_le_two {E : List Edge} {k : Nat} {c : Nat → Nat} (hs : IsStrong E k c)
    (h3 : NoThreeFree E) (j : Nat) : cnt j ((List.range E.length).map c) ≤ 2 := by
  obtain ⟨hcnt, hpw⟩ := class_facts E.length c j
  rw [hcnt]
  generalize hF : (List.range E.length).filter (fun i => decide (c i = j)) = F at hpw
  have mem : ∀ x ∈ F, x < E.length ∧ c x = j := by
    intro x hx
    rw [← hF, List.mem_filter, List.mem_range] at hx
    exact ⟨hx.1, of_decide_eq_true hx.2⟩
  match F, hpw, mem with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_succ _
  | [_, _], _, _ => exact Nat.le_refl _
  | a :: b :: d :: t, hpw, mem =>
    exfalso
    have p1 := List.pairwise_cons.mp hpw
    have p2 := List.pairwise_cons.mp p1.2
    have hab : a < b := p1.1 b (List.mem_cons_self ..)
    have hbd : b < d := p2.1 d (List.mem_cons_self ..)
    have ma := mem a (List.mem_cons_self ..)
    have mb := mem b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have md := mem d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hab' := Nat.ne_of_lt hab
    have had' := Nat.ne_of_lt (Nat.lt_trans hab hbd)
    have hbd' := Nat.ne_of_lt hbd
    rcases h3 a b d hab hbd md.1 with h | h | h
    · exact hs.2 a b ma.1 mb.1 hab' h (ma.2.trans mb.2.symm)
    · exact hs.2 a d ma.1 md.1 had' h (ma.2.trans md.2.symm)
    · exact hs.2 b d mb.1 md.1 hbd' h (mb.2.trans md.2.symm)

private theorem colors_lt {E : List Edge} {k : Nat} {c : Nat → Nat} (hs : IsStrong E k c) :
    ∀ x ∈ (List.range E.length).map c, x < k := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hs.1 i (List.mem_range.mp hi)

/-- If every two edges conflict, a strong `k`-colouring needs `|E| ≤ k`. -/
theorem length_le_of_noTwoFree {E : List Edge} {k : Nat} (h2 : NoTwoFree E)
    (h : StrongColorable E k) : E.length ≤ k := by
  obtain ⟨c, hs⟩ := h
  have := length_le_of_counts 1 k ((List.range E.length).map c) (colors_lt hs)
    (count_le_one hs h2)
  rw [List.length_map, List.length_range, Nat.one_mul] at this
  exact this

/-- If no three edges are pairwise non-conflicting, a strong `k`-colouring needs `|E| ≤ 2k`. -/
theorem length_le_of_noThreeFree {E : List Edge} {k : Nat} (h3 : NoThreeFree E)
    (h : StrongColorable E k) : E.length ≤ 2 * k := by
  obtain ⟨c, hs⟩ := h
  have := length_le_of_counts 2 k ((List.range E.length).map c) (colors_lt hs)
    (count_le_two hs h3)
  rw [List.length_map, List.length_range] at this
  exact this

end OreStrong
