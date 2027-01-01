import OreStrong.Extremal

/-!
# Adjacency, connectedness and colourings as functions of the two endpoints

`Basic` describes a graph by a list of edges and colours edge indices.  This file adds the
equivalent description used by the general theorems: `Adj`, neighbour lists, connectedness,
complete bipartite graphs in general, and strong colourings given by a function `g u v` of the
endpoints.  The vertices of a graph are the endpoints of its edges, so there are no isolated
vertices.
-/

namespace OreStrong

/-! ## Adjacency and conflicts -/

/-- `u` and `v` are joined by an edge of `E`. -/
def Adj (E : List Edge) (u v : Nat) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

theorem Adj.symm {E : List Edge} {u v : Nat} (h : Adj E u v) : Adj E v u := Or.symm h

theorem adj_of_mem {E : List Edge} {e : Edge} (h : e ∈ E) : Adj E e.1 e.2 := Or.inl h

theorem adjB_iff {E : List Edge} {u v : Nat} : adjB E u v = true ↔ Adj E u v := by
  unfold adjB Adj
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨x, y⟩, hm, h⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hm
    · exact Or.inr hm
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

/-- `e` and `f` are the same undirected edge. -/
def Same (e f : Edge) : Prop := (e.1 = f.1 ∧ e.2 = f.2) ∨ (e.1 = f.2 ∧ e.2 = f.1)

instance (e f : Edge) : Decidable (Same e f) := by unfold Same; infer_instance

theorem Same.symm {e f : Edge} (h : Same e f) : Same f e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem Same.trans {e f g : Edge} (h : Same e f) (h' : Same f g) : Same e g := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
  · exact Or.inr ⟨h1.trans h4, h2.trans h3⟩
  · exact Or.inl ⟨h1.trans h4, h2.trans h3⟩

theorem Same.swapL {u v : Nat} {f : Edge} (h : Same (u, v) f) : Same (v, u) f := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem Same.swapR {x y : Nat} {e : Edge} (h : Same e (x, y)) : Same e (y, x) := Or.symm h

/-- The edges `uv` and `xy` share a vertex or are joined by an edge of `E`. -/
def Conf (E : List Edge) (u v x y : Nat) : Prop :=
  ∃ s t, (s = u ∨ s = v) ∧ (t = x ∨ t = y) ∧ (s = t ∨ Adj E s t)

theorem conflictB_iff {E : List Edge} {e f : Edge} :
    conflictB E e f = true ↔ Conf E e.1 e.2 f.1 f.2 := by
  unfold conflictB Conf
  simp only [Bool.or_eq_true, decide_eq_true_eq, adjB_iff]
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨_, _, Or.inl rfl, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, _, Or.inl rfl, Or.inr rfl, Or.inl h⟩
    · exact ⟨_, _, Or.inr rfl, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, _, Or.inr rfl, Or.inr rfl, Or.inl h⟩
    · exact ⟨_, _, Or.inl rfl, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, _, Or.inl rfl, Or.inr rfl, Or.inr h⟩
    · exact ⟨_, _, Or.inr rfl, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, _, Or.inr rfl, Or.inr rfl, Or.inr h⟩
  · rintro ⟨s, t, rfl | rfl, rfl | rfl, h | h⟩ <;> simp [h]

private theorem same_ends {e : Edge} {u v s : Nat} (h : Same e (u, v)) (hs : s = u ∨ s = v) :
    s = e.1 ∨ s = e.2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs with hs | hs
  · exact Or.inl (hs.trans h1.symm)
  · exact Or.inr (hs.trans h2.symm)
  · exact Or.inr (hs.trans h2.symm)
  · exact Or.inl (hs.trans h1.symm)

theorem Conf.congr {E : List Edge} {e f : Edge} {u v x y : Nat} (he : Same e (u, v))
    (hf : Same f (x, y)) (h : Conf E u v x y) : Conf E e.1 e.2 f.1 f.2 := by
  obtain ⟨s, t, hs, ht, h⟩ := h
  exact ⟨s, t, same_ends he hs, same_ends hf ht, h⟩

/-! ## Simple graphs -/

/-- No repeated edge and no loop. -/
def Simple (E : List Edge) : Prop := E.Pairwise (fun e f => ¬ Same e f) ∧ ∀ e ∈ E, e.1 ≠ e.2

private theorem notSameB (e f : Edge) :
    (!((decide (f.1 = e.1) && decide (f.2 = e.2)) ||
      (decide (f.1 = e.2) && decide (f.2 = e.1)))) = true ↔ ¬ Same e f := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  apply not_congr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- The Boolean test `simpleB` decides `Simple`. -/
theorem simpleB_iff : ∀ E : List Edge, simpleB E = true ↔ Simple E
  | [] => ⟨fun _ => ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩, fun _ => rfl⟩
  | e :: l => by
    unfold simpleB
    rw [Bool.and_eq_true, Bool.and_eq_true, simpleB_iff l, List.all_eq_true]
    simp only [notSameB]
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨List.pairwise_cons.mpr ⟨h2, h3⟩, fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact h1
      · exact h4 f hf
    · rintro ⟨h1, h2⟩
      have h3 := List.pairwise_cons.mp h1
      exact ⟨⟨h2 e (List.mem_cons_self ..), h3.1⟩, h3.2,
        fun f hf => h2 f (List.mem_cons_of_mem _ hf)⟩

theorem Simple.no_loop {E : List Edge} (h : Simple E) (v : Nat) : ¬ Adj E v v := by
  rintro (h1 | h1) <;> exact h.2 _ h1 rfl

theorem pairwise_nth {R : Edge → Edge → Prop} : ∀ {E : List Edge}, E.Pairwise R →
    ∀ i j, i < j → j < E.length → R (nth E i) (nth E j)
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: l, h, 0, j + 1, _, hj =>
    (List.pairwise_cons.mp h).1 _ (nth_mem l j (Nat.lt_of_succ_lt_succ hj))
  | _ :: _, h, i + 1, j + 1, hij, hj =>
    pairwise_nth (List.pairwise_cons.mp h).2 i j (Nat.lt_of_succ_lt_succ hij)
      (Nat.lt_of_succ_lt_succ hj)

theorem Simple.nth_not_same {E : List Edge} (h : Simple E) {i j : Nat} (hi : i < E.length)
    (hj : j < E.length) (hij : i ≠ j) : ¬ Same (nth E i) (nth E j) := by
  rcases Nat.lt_or_gt_of_ne hij with hl | hl
  · exact pairwise_nth h.1 i j hl hj
  · exact fun hs => pairwise_nth h.1 j i hl hi hs.symm

/-! ## Colourings given by a function of the endpoints -/

/-- Position of the edge `uv` in `E`. -/
def findE : List Edge → Nat → Nat → Nat
  | [], _, _ => 0
  | e :: l, u, v => if Same e (u, v) then 0 else findE l u v + 1

theorem findE_spec : ∀ (E : List Edge) (u v : Nat), (∃ e ∈ E, Same e (u, v)) →
    findE E u v < E.length ∧ Same (nth E (findE E u v)) (u, v)
  | [], _, _, h => by obtain ⟨_, h, _⟩ := h; exact absurd h List.not_mem_nil
  | e :: l, u, v, h => by
    unfold findE
    by_cases hs : Same e (u, v)
    · rw [ite_eq_left hs]; exact ⟨Nat.succ_pos _, hs⟩
    · rw [ite_eq_right hs]
      obtain ⟨f, hf, hf'⟩ := h
      rcases List.mem_cons.mp hf with rfl | hf
      · exact absurd hf' hs
      · obtain ⟨h1, h2⟩ := findE_spec l u v ⟨f, hf, hf'⟩
        exact ⟨Nat.succ_lt_succ h1, h2⟩

theorem findE_adj {E : List Edge} {u v : Nat} (h : Adj E u v) :
    findE E u v < E.length ∧ Same (nth E (findE E u v)) (u, v) := by
  apply findE_spec
  rcases h with h | h
  · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

theorem findE_comm : ∀ (E : List Edge) (u v : Nat), findE E u v = findE E v u
  | [], _, _ => rfl
  | e :: l, u, v => by
    unfold findE
    by_cases hs : Same e (u, v)
    · rw [ite_eq_left hs, ite_eq_left hs.swapR]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs (Same.swapR h)), findE_comm l u v]

/-- `g` is a strong edge colouring with colours `0, …, k-1`, where the edge `uv` gets the colour
`g u v = g v u`. -/
structure IsStrongFn (E : List Edge) (k : Nat) (g : Nat → Nat → Nat) : Prop where
  comm : ∀ u v, Adj E u v → g u v = g v u
  lt : ∀ u v, Adj E u v → g u v < k
  ne : ∀ u v x y, Adj E u v → Adj E x y → ¬ Same (u, v) (x, y) → Conf E u v x y → g u v ≠ g x y

/-- An index colouring gives an endpoint colouring. -/
theorem IsStrong.toFn {E : List Edge} {k : Nat} {c : Nat → Nat} (h : IsStrong E k c) :
    IsStrongFn E k (fun u v => c (findE E u v)) := by
  refine ⟨fun u v _ => congrArg c (findE_comm E u v), fun u v huv => h.1 _ (findE_adj huv).1, ?_⟩
  intro u v x y h1 h2 hne hc
  obtain ⟨hi, si⟩ := findE_adj h1
  obtain ⟨hj, sj⟩ := findE_adj h2
  apply h.2 _ _ hi hj
  · intro he
    rw [he] at si
    exact hne (si.symm.trans sj)
  · exact conflictB_iff.mpr (hc.congr si sj)

/-- On a simple graph an endpoint colouring gives an index colouring. -/
theorem IsStrongFn.toStrong {E : List Edge} {k : Nat} {g : Nat → Nat → Nat} (hE : Simple E)
    (h : IsStrongFn E k g) : IsStrong E k (fun i => g (nth E i).1 (nth E i).2) := by
  refine ⟨fun i hi => h.lt _ _ (adj_of_mem (nth_mem E i hi)), ?_⟩
  intro i j hi hj hij hc
  exact h.ne _ _ _ _ (adj_of_mem (nth_mem E i hi)) (adj_of_mem (nth_mem E j hj))
    (hE.nth_not_same hi hj hij) (conflictB_iff.mp hc)

/-- The two notions of strong colourability agree on simple graphs. -/
theorem strongColorable_iff_fn {E : List Edge} (hE : simpleB E = true) (k : Nat) :
    StrongColorable E k ↔ ∃ g, IsStrongFn E k g :=
  ⟨fun ⟨_, h⟩ => ⟨_, h.toFn⟩, fun ⟨_, h⟩ => ⟨_, h.toStrong ((simpleB_iff E).mp hE)⟩⟩

/-! ## Neighbour lists and degrees -/

/-- The endpoint of `e` other than `v`. -/
def other (v : Nat) (e : Edge) : Nat := if e.1 = v then e.2 else e.1

/-- The neighbours of `v`, one entry per edge at `v`. -/
def nbrs (E : List Edge) (v : Nat) : List Nat :=
  (E.filter (fun e => decide (e.1 = v) || decide (e.2 = v))).map (other v)

theorem deg_eq_nbrs (E : List Edge) (v : Nat) : deg E v = (nbrs E v).length := by
  unfold deg nbrs; rw [List.length_map]

private theorem at_iff {e : Edge} {v : Nat} :
    (decide (e.1 = v) || decide (e.2 = v)) = true ↔ e.1 = v ∨ e.2 = v := by
  simp only [Bool.or_eq_true, decide_eq_true_eq]

private theorem same_other {e : Edge} {v : Nat} (h : e.1 = v ∨ e.2 = v) :
    Same e (v, other v e) := by
  unfold other
  by_cases h1 : e.1 = v
  · rw [ite_eq_left h1]; exact Or.inl ⟨h1, rfl⟩
  · rw [ite_eq_right h1]; exact Or.inr ⟨rfl, h.resolve_left h1⟩

private theorem adj_of_same {E : List Edge} {e : Edge} {u v : Nat} (he : e ∈ E)
    (h : Same e (u, v)) : Adj E u v := by
  obtain ⟨x, y⟩ := e
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2; subst h1; subst h2; exact Or.inl he
  · simp only at h1 h2; subst h1; subst h2; exact Or.inr he

theorem mem_nbrs {E : List Edge} {u v : Nat} : u ∈ nbrs E v ↔ Adj E v u := by
  unfold nbrs
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [List.mem_filter, at_iff] at he
    exact adj_of_same he.1 (same_other he.2)
  · rintro (h | h)
    · refine ⟨(v, u), List.mem_filter.mpr ⟨h, at_iff.mpr (Or.inl rfl)⟩, ?_⟩
      unfold other; rw [ite_eq_left rfl]
    · refine ⟨(u, v), List.mem_filter.mpr ⟨h, at_iff.mpr (Or.inr rfl)⟩, ?_⟩
      unfold other
      by_cases h1 : u = v
      · rw [ite_eq_left h1]; exact h1.symm
      · rw [ite_eq_right h1]

theorem nodup_nbrs {E : List Edge} (hE : Simple E) (v : Nat) : (nbrs E v).Pairwise (· ≠ ·) := by
  unfold nbrs
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist List.filter_sublist hE.1)
  intro e f he hf hne heq
  rw [List.mem_filter, at_iff] at he hf
  have h1 := same_other he.2
  rw [heq] at h1
  exact hne (h1.trans (same_other hf.2).symm)

theorem length_le_of_subset : ∀ {l m : List Nat}, l.Pairwise (· ≠ ·) → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, m, hl, hs => by
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem (hs a (List.mem_cons_self ..))
    have hp := List.pairwise_cons.mp hl
    have := length_le_of_subset (m := m1 ++ m2) hp.2 (by
      intro x hx
      have h1 := hs x (List.mem_cons_of_mem _ hx)
      rw [List.mem_append, List.mem_cons] at h1
      rw [List.mem_append]
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1.symm (hp.1 x hx)
      · exact Or.inr h1)
    rw [List.length_append] at this
    rw [List.length_append, List.length_cons, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ this

/-- The degree is the length of any duplicate-free list of the neighbours. -/
theorem deg_eq_of_list {E : List Edge} (hE : Simple E) {v : Nat} {l : List Nat}
    (hl : l.Pairwise (· ≠ ·)) (h : ∀ u, Adj E v u ↔ u ∈ l) : deg E v = l.length := by
  rw [deg_eq_nbrs]
  apply Nat.le_antisymm
  · exact length_le_of_subset (nodup_nbrs hE v) fun u hu => (h u).mp (mem_nbrs.mp hu)
  · exact length_le_of_subset hl fun u hu => mem_nbrs.mpr ((h u).mpr hu)

/-! ## Ore-degree -/

private theorem le_foldr_max : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr Nat.max 0
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left x _
    · exact Nat.le_trans (le_foldr_max l x h) (Nat.le_max_right a _)

private theorem foldr_max_le (t : Nat) : ∀ l : List Nat, (∀ x ∈ l, x ≤ t) → l.foldr Nat.max 0 ≤ t
  | [], _ => Nat.zero_le _
  | a :: l, h => Nat.max_le.mpr ⟨h a (List.mem_cons_self ..),
      foldr_max_le t l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem le_ore {E : List Edge} {u v : Nat} (h : Adj E u v) : deg E u + deg E v ≤ ore E := by
  unfold ore
  rcases h with h | h
  · exact le_foldr_max _ _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  · rw [Nat.add_comm]
    exact le_foldr_max _ _ (List.mem_map.mpr ⟨_, h, rfl⟩)

theorem ore_le {E : List Edge} {t : Nat} (h : ∀ u v, Adj E u v → deg E u + deg E v ≤ t) :
    ore E ≤ t := by
  unfold ore
  apply foldr_max_le
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact h _ _ (adj_of_mem he)

/-- If every edge has degree sum `t` and there is an edge, the Ore-degree is `t`. -/
theorem ore_eq {E : List Edge} {t : Nat} (h : ∀ u v, Adj E u v → deg E u + deg E v = t)
    (hE : ∃ u v, Adj E u v) : ore E = t := by
  apply Nat.le_antisymm
  · exact ore_le fun u v huv => Nat.le_of_eq (h u v huv)
  · obtain ⟨u, v, huv⟩ := hE
    rw [← h u v huv]
    exact le_ore huv

/-! ## Vertices, connectedness, complete bipartite graphs -/

/-- `v` is a vertex of `E`, that is, an endpoint of some edge. -/
def IsVertex (E : List Edge) (v : Nat) : Prop := ∃ u, Adj E v u

/-- `v` can be reached from `u` along edges of `E`. -/
inductive Reach (E : List Edge) (u : Nat) : Nat → Prop
  | refl : Reach E u u
  | step {v w : Nat} : Reach E u v → Adj E v w → Reach E u w

theorem Reach.trans {E : List Edge} {u v w : Nat} (h : Reach E u v) (h' : Reach E v w) :
    Reach E u w := by
  induction h' with
  | refl => exact h
  | step _ ha ih => exact ih.step ha

theorem Reach.symm {E : List Edge} {u v : Nat} (h : Reach E u v) : Reach E v u := by
  induction h with
  | refl => exact .refl
  | step _ ha ih => exact (Reach.refl.step ha.symm).trans ih

/-- Any two vertices of `E` are joined by a path. -/
def Connected (E : List Edge) : Prop := ∀ u v, IsVertex E u → IsVertex E v → Reach E u v

/-- `E` is a complete bipartite graph: for some 2-colouring of the vertices, two vertices are
adjacent exactly when their colours differ. -/
def IsCompleteBipartite (E : List Edge) : Prop :=
  ∃ side : Nat → Bool, ∀ u v, IsVertex E u → IsVertex E v → (Adj E u v ↔ side u ≠ side v)

/-- In a complete bipartite graph any two edges conflict. -/
theorem IsCompleteBipartite.noTwoFree {E : List Edge} (h : IsCompleteBipartite E) :
    NoTwoFree E := by
  obtain ⟨side, h⟩ := h
  intro a b hab hb
  have h1 := adj_of_mem (nth_mem E a (Nat.lt_trans hab hb))
  have h2 := adj_of_mem (nth_mem E b hb)
  rw [conflictB_iff]
  have hx := (h _ _ ⟨_, h2⟩ ⟨_, h2.symm⟩).mp h2
  by_cases hs : side (nth E a).1 = side (nth E b).1
  · refine ⟨_, _, Or.inl rfl, Or.inr rfl, Or.inr ((h _ _ ⟨_, h1⟩ ⟨_, h2.symm⟩).mpr ?_)⟩
    rw [hs]; exact hx
  · exact ⟨_, _, Or.inl rfl, Or.inl rfl, Or.inr ((h _ _ ⟨_, h1⟩ ⟨_, h2⟩).mpr hs)⟩

/-- Two non-conflicting edges rule out a complete bipartite graph. -/
theorem HasFreePair.not_completeBipartite {E : List Edge} (h : HasFreePair E) :
    ¬ IsCompleteBipartite E := fun h' => h h'.noTwoFree

end OreStrong
