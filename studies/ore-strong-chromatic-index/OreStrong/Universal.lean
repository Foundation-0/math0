import OreStrong.Blowup

/-!
# Exact values for `L(a,b,c,d)` and extremal graphs for every `θ ≥ 4`

`L a b c d` has Ore-degree `a+b+c+d` and strong chromatic index `(a+c)(b+d)`.  It is connected
and bipartite but not complete bipartite.  With `a = b = 1`, `c = ⌊θ/2⌋ - 1` and
`d = ⌈θ/2⌉ - 1` this gives, for every `θ ≥ 4`, a graph other than a complete bipartite graph
that attains the bound `⌊θ²/4⌋` of Conjecture 1.1.
-/

namespace OreStrong

/-! ## `K_{p,q}`: simple, degrees, an explicit colouring -/

theorem complete_simple (p q : Nat) : simpleB (complete p q) = true := by
  rw [simpleB_iff]
  constructor
  · unfold complete
    simp only [List.pairwise_flatMap, List.pairwise_map]
    refine ⟨fun x hx => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ (pairwise_lt_range _)
      intro y y' _ _ hl hs
      rw [List.mem_range] at hx
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact Nat.ne_of_lt hl (Nat.add_left_cancel h)
      · simp only at h
        rw [h] at hx
        exact absurd hx (Nat.not_lt.mpr (Nat.le_add_right _ _))
    · refine List.Pairwise.imp_of_mem ?_ (pairwise_lt_range _)
      intro x x' hx _ hl e he f hf hs
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨y', _, rfl⟩ := List.mem_map.mp hf
      rw [List.mem_range] at hx
      rcases hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact Nat.ne_of_lt hl h
      · simp only at h
        rw [h] at hx
        exact absurd hx (Nat.not_lt.mpr (Nat.le_add_right _ _))
  · intro e he h
    obtain ⟨x, y, hx, _, rfl⟩ := mem_complete.mp he
    simp only at h
    rw [h] at hx
    exact absurd hx (Nat.not_lt.mpr (Nat.le_add_right _ _))

theorem complete_deg_low {p q v : Nat} (hv : v < p) : deg (complete p q) v = q := by
  have h := deg_eq_of_list (l := (List.range q).map (fun y => p + y))
    ((simpleB_iff _).mp (complete_simple p q)) (v := v) ?_ ?_
  · rw [h, List.length_map, List.length_range]
  · rw [List.pairwise_map]
    exact (pairwise_lt_range q).imp fun hl h => Nat.ne_of_lt hl (Nat.add_left_cancel h)
  · intro u
    rw [adj_complete, List.mem_map]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨_, h1, _⟩)
      · exact ⟨u - p, List.mem_range.mpr (Nat.sub_lt_left_of_lt_add h1 h2),
          Nat.add_sub_cancel' h1⟩
      · exact absurd hv (Nat.not_lt.mpr h1)
    · rintro ⟨y, hy, rfl⟩
      exact Or.inl ⟨hv, Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp hy) _⟩

theorem complete_deg_high {p q v : Nat} (h1 : p ≤ v) (h2 : v < p + q) :
    deg (complete p q) v = p := by
  have h := deg_eq_of_list (l := List.range p)
    ((simpleB_iff _).mp (complete_simple p q)) (v := v) ?_ ?_
  · rw [h, List.length_range]
  · exact (pairwise_lt_range p).imp fun hl => Nat.ne_of_lt hl
  · intro u
    rw [adj_complete, List.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd h (Nat.not_lt.mpr h1)
      · exact h
    · exact fun h => Or.inr ⟨h, h1, h2⟩

/-- Every edge of `K_{p,q}` has degree sum `p + q`. -/
theorem complete_ore_degree {p q s t : Nat} (h : Adj (complete p q) s t) :
    deg (complete p q) s + deg (complete p q) t = p + q := by
  rcases adj_complete.mp h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [complete_deg_low h1, complete_deg_high h2 h3, Nat.add_comm]
  · rw [complete_deg_low h1, complete_deg_high h2 h3]

/-- `K_{p,q}` satisfies the general definition of a complete bipartite graph. -/
theorem complete_isCompleteBipartite (p q : Nat) : IsCompleteBipartite (complete p q) := by
  refine ⟨completeSide p, fun u v hu hv => ?_⟩
  have low : ∀ {v}, v < p → completeSide p v = false := fun h =>
    decide_eq_false (Nat.not_le.mpr h)
  have high : ∀ {v}, p ≤ v → completeSide p v = true := fun h => decide_eq_true h
  have bound : ∀ {v}, IsVertex (complete p q) v → v < p + q := by
    rintro v ⟨w, h⟩
    rcases adj_complete.mp h with ⟨h, _⟩ | ⟨_, _, h⟩
    · exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    · exact h
  rw [adj_complete]
  rcases Nat.lt_or_ge u p with h1 | h1 <;> rcases Nat.lt_or_ge v p with h2 | h2
  · rw [low h1, low h2]
    refine ⟨?_, fun h => absurd rfl h⟩
    rintro (⟨_, h, _⟩ | ⟨_, h, _⟩)
    · exact absurd h2 (Nat.not_lt.mpr h)
    · exact absurd h1 (Nat.not_lt.mpr h)
  · rw [low h1, high h2]
    exact ⟨fun _ => Bool.false_ne_true, fun _ => Or.inl ⟨h1, h2, bound hv⟩⟩
  · rw [high h1, low h2]
    exact ⟨fun _ h => Bool.false_ne_true h.symm, fun _ => Or.inr ⟨h2, h1, bound hu⟩⟩
  · rw [high h1, high h2]
    refine ⟨?_, fun h => absurd rfl h⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact absurd h (Nat.not_lt.mpr h1)
    · exact absurd h (Nat.not_lt.mpr h2)

/-- The colour of the edge `st` of `K_{p,q}`: `x q + y` if its ends are `x` and `p + y`. -/
def completeColor (p q s t : Nat) : Nat :=
  if s < p then s * q + (t - p) else t * q + (s - p)

private theorem mul_add_lt {x y p q : Nat} (hx : x < p) (hy : y < q) : x * q + y < p * q := by
  have h1 : x * q + y < (x + 1) * q := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left hy _
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right q hx)

private theorem mul_add_inj {x y x' y' q : Nat} (hy : y < q) (hy' : y' < q)
    (h : x * q + y = x' * q + y') : x = x' ∧ y = y' := by
  rcases Nat.lt_trichotomy x x' with hl | rfl | hl
  · have := Nat.lt_of_lt_of_le (mul_add_lt hl hy) (Nat.le_add_right _ y')
    rw [h] at this; exact absurd this (Nat.lt_irrefl _)
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have := Nat.lt_of_lt_of_le (mul_add_lt hl hy') (Nat.le_add_right _ y)
    rw [h] at this; exact absurd this (Nat.lt_irrefl _)

theorem completeColor_isStrong (p q : Nat) :
    IsStrongFn (complete p q) (p * q) (completeColor p q) := by
  have norm : ∀ s t, Adj (complete p q) s t → ∃ x y, x < p ∧ y < q ∧ Same (s, t) (x, p + y) ∧
      completeColor p q s t = x * q + y ∧ completeColor p q t s = x * q + y := by
    intro s t h
    unfold completeColor
    rcases adj_complete.mp h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨s, t - p, h1, Nat.sub_lt_left_of_lt_add h2 h3,
        Or.inl ⟨rfl, (Nat.add_sub_cancel' h2).symm⟩, ?_, ?_⟩
      · rw [ite_eq_left h1]
      · rw [ite_eq_right (Nat.not_lt.mpr h2)]
    · refine ⟨t, s - p, h1, Nat.sub_lt_left_of_lt_add h2 h3,
        Or.inr ⟨(Nat.add_sub_cancel' h2).symm, rfl⟩, ?_, ?_⟩
      · rw [ite_eq_right (Nat.not_lt.mpr h2)]
      · rw [ite_eq_left h1]
  refine ⟨fun s t h => ?_, fun s t h => ?_, fun s t u v h h' hne _ he => ?_⟩
  · obtain ⟨x, y, _, _, _, h1, h2⟩ := norm s t h
    rw [h1, h2]
  · obtain ⟨x, y, hx, hy, _, h1, _⟩ := norm s t h
    rw [h1]; exact mul_add_lt hx hy
  · obtain ⟨x, y, _, hy, hs, h1, _⟩ := norm s t h
    obtain ⟨x', y', _, hy', hs', h1', _⟩ := norm u v h'
    rw [h1, h1'] at he
    obtain ⟨rfl, rfl⟩ := mul_add_inj hy hy' he
    exact hne (hs.trans hs'.symm)

/-! ## `L(a,b,c,d)`: degrees -/

/-- Every edge `uv` of `L(a,b,c,d)` has `deg u + deg v = a + b + c + d`. -/
theorem L_ore_degree (a b c d : Nat) {u v : Nat} (h : Adj (L a b c d) u v) :
    deg (L a b c d) u + deg (L a b c d) v = a + b + c + d := by
  have hf := L_cover a b c d
  have hG := L_simple a b c d
  have hH := complete_simple (a + c) (b + d)
  rw [hf.deg_eq hG hH ⟨v, h⟩, hf.deg_eq hG hH ⟨u, h.symm⟩, complete_ore_degree (hf.hom u v h)]
  simp only [Nat.add_assoc, Nat.add_left_comm]

theorem wts_pos {a b c d : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ∀ i, i < 8 → 0 < nthC (wts a b c d) i
  | 0, _ => ha | 1, _ => hb | 2, _ => hc | 3, _ => hd
  | 4, _ => ha | 5, _ => hb | 6, _ => hc | 7, _ => hd
  | n + 8, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 8 n))

section Positive
variable {a b c d : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
include ha hb hc hd

/-- First vertices of classes `i` and `j` are adjacent exactly when the classes are. -/
private theorem adj_rep {i j : Nat} (hi : i < 8) (hj : j < 8) :
    Adj (L a b c d) (vtx a b c d i 0) (vtx a b c d j 0) ↔ cadj i j = true :=
  adj_vtx hi hj (wts_pos ha hb hc hd i hi) (wts_pos ha hb hc hd j hj)

/-- `θ(L(a,b,c,d)) = a + b + c + d`. -/
theorem L_ore : ore (L a b c d) = a + b + c + d :=
  ore_eq (fun _ _ h => L_ore_degree a b c d h)
    ⟨_, _, (adj_rep ha hb hc hd (i := 0) (j := 1) (by decide) (by decide)).mpr (by decide)⟩

/-- The vertices of `L(a,b,c,d)` are exactly `0, …, 2(a+b+c+d) - 1`. -/
theorem L_vertex_iff (v : Nat) : IsVertex (L a b c d) v ↔ v < 2 * (a + b + c + d) := by
  have h8 : base (wts a b c d) 8 = 2 * (a + b + c + d) := by
    show a + (b + (c + (d + (a + (b + (c + (d + 0))))))) = _
    rw [Nat.two_mul]
    simp only [Nat.add_zero, Nat.add_assoc]
  rw [← h8]
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨i, j, x, y, hi, _, _, hx, _, rfl, _⟩ := adj_L.mp h
    exact base_block _ hi hx
  · intro h
    obtain ⟨i, x, hi, hx, rfl⟩ := base_surj _ 8 v h
    have hj : (i + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
    exact ⟨_, (adj_vtx hi hj hx (wts_pos ha hb hc hd _ hj)).mpr (by simp [cadj])⟩

/-! ## Connected, bipartite, not complete bipartite -/

/-- `L(a,b,c,d)` is connected. -/
theorem L_connected : Connected (L a b c d) := by
  have rep : ∀ j, j < 8 → Reach (L a b c d) (vtx a b c d j 0) (vtx a b c d 0 0) := by
    intro j
    induction j with
    | zero => exact fun _ => .refl
    | succ j ih =>
      intro hj
      have hj' := Nat.lt_of_succ_lt hj
      refine Reach.trans (Reach.refl.step ((adj_rep ha hb hc hd hj hj').mpr ?_)) (ih hj')
      simp [cadj, Nat.mod_eq_of_lt hj]
  have all : ∀ u, IsVertex (L a b c d) u → Reach (L a b c d) u (vtx a b c d 0 0) := by
    rintro u ⟨v, h⟩
    obtain ⟨i, j, x, y, hi, hj, hij, hx, _, rfl, _⟩ := adj_L.mp h
    exact Reach.trans (Reach.refl.step
      ((adj_vtx hi hj hx (wts_pos ha hb hc hd j hj)).mpr hij)) (rep j hj)
  exact fun u v hu hv => (all u hu).trans (all v hv).symm

/-- The first vertices of classes 0 and 3 are on opposite sides and are not adjacent. -/
theorem L_opposite_not_adj :
    liftSide a b c d (vtx a b c d 0 0) ≠ liftSide a b c d (vtx a b c d 3 0) ∧
    ¬ Adj (L a b c d) (vtx a b c d 0 0) (vtx a b c d 3 0) := by
  constructor
  · rw [liftSide_vtx (by decide) (wts_pos ha hb hc hd 0 (by decide)),
      liftSide_vtx (by decide) (wts_pos ha hb hc hd 3 (by decide))]
    decide
  · rw [adj_rep ha hb hc hd (by decide) (by decide)]
    decide

/-- `L(a,b,c,d)` is not a complete bipartite graph, for any choice of the two sides. -/
theorem L_not_complete_bipartite : ¬ IsCompleteBipartite (L a b c d) := by
  rintro ⟨side, h⟩
  have e01 := (adj_rep ha hb hc hd (i := 0) (j := 1) (by decide) (by decide)).mpr (by decide)
  have e12 := (adj_rep ha hb hc hd (i := 1) (j := 2) (by decide) (by decide)).mpr (by decide)
  have e23 := (adj_rep ha hb hc hd (i := 2) (j := 3) (by decide) (by decide)).mpr (by decide)
  have h01 := (h _ _ ⟨_, e01⟩ ⟨_, e12⟩).mp e01
  have h12 := (h _ _ ⟨_, e12⟩ ⟨_, e23⟩).mp e12
  have h23 := (h _ _ ⟨_, e23⟩ ⟨_, e23.symm⟩).mp e23
  have h03 : side (vtx a b c d 0 0) ≠ side (vtx a b c d 3 0) := by
    revert h01 h12 h23
    generalize side (vtx a b c d 0 0) = p
    generalize side (vtx a b c d 1 0) = q
    generalize side (vtx a b c d 2 0) = r
    generalize side (vtx a b c d 3 0) = s
    revert p q r s
    decide
  exact (L_opposite_not_adj ha hb hc hd).2 ((h _ _ ⟨_, e01⟩ ⟨_, e23.symm⟩).mpr h03)

/-- `L(a,b,c,d)` has two edges that do not conflict (one in class 0, one in class 4). -/
theorem L_hasFreePair : HasFreePair (L a b c d) := by
  intro h2
  have e01 := (adj_rep ha hb hc hd (i := 0) (j := 1) (by decide) (by decide)).mpr (by decide)
  have e45 := (adj_rep ha hb hc hd (i := 4) (j := 5) (by decide) (by decide)).mpr (by decide)
  obtain ⟨hi, si⟩ := findE_adj e01
  obtain ⟨hj, sj⟩ := findE_adj e45
  have key : ∀ i, i < 8 → ∀ j, j < 8 → ¬ ((i = 0 ∨ i = 1) ∧ (j = 4 ∨ j = 5)) ∨
      (i ≠ j ∧ cadj i j = false) := by decide
  have free : ¬ Conf (L a b c d) (vtx a b c d 0 0) (vtx a b c d 1 0)
      (vtx a b c d 4 0) (vtx a b c d 5 0) := by
    rintro ⟨s, t, hs, ht, hst⟩
    have hs : ∃ i, i < 8 ∧ (i = 0 ∨ i = 1) ∧ s = vtx a b c d i 0 := by
      rcases hs with rfl | rfl
      · exact ⟨0, by decide, Or.inl rfl, rfl⟩
      · exact ⟨1, by decide, Or.inr rfl, rfl⟩
    have ht : ∃ j, j < 8 ∧ (j = 4 ∨ j = 5) ∧ t = vtx a b c d j 0 := by
      rcases ht with rfl | rfl
      · exact ⟨4, by decide, Or.inl rfl, rfl⟩
      · exact ⟨5, by decide, Or.inr rfl, rfl⟩
    obtain ⟨i, hi8, hi, rfl⟩ := hs
    obtain ⟨j, hj8, hj, rfl⟩ := ht
    obtain ⟨h1, h2⟩ := (key i hi8 j hj8).resolve_left fun h => h ⟨hi, hj⟩
    rcases hst with h | h
    · exact h1 (base_inj _ (wts_pos ha hb hc hd i hi8) (wts_pos ha hb hc hd j hj8) h).1
    · rw [adj_rep ha hb hc hd hi8 hj8, h2] at h
      exact Bool.false_ne_true h
  have back : Conf (L a b c d) _ _ _ _ → False := fun h => free (h.congr si.symm sj.symm)
  rcases Nat.lt_trichotomy (findE (L a b c d) (vtx a b c d 0 0) (vtx a b c d 1 0))
    (findE (L a b c d) (vtx a b c d 4 0) (vtx a b c d 5 0)) with hl | he | hl
  · exact back (conflictB_iff.mp (h2 _ _ hl hj))
  · refine back ⟨_, _, Or.inl rfl, Or.inl rfl, Or.inl ?_⟩
    rw [he]
  · obtain ⟨s, t, hs, ht, h⟩ := conflictB_iff.mp (h2 _ _ hl hi)
    exact back ⟨t, s, ht, hs, h.imp Eq.symm Adj.symm⟩

end Positive

/-! ## Strong chromatic index -/

/-- The colour of the edge `uv` of `L(a,b,c,d)`: the colour of its image in `K_{a+c,b+d}`. -/
def LColor (a b c d u v : Nat) : Nat :=
  completeColor (a + c) (b + d) (proj a b c d u) (proj a b c d v)

/-- `LColor` is a strong edge colouring with `(a+c)(b+d)` colours. -/
theorem LColor_isStrong (a b c d : Nat) :
    IsStrongFn (L a b c d) ((a + c) * (b + d)) (LColor a b c d) :=
  strong_coloring_pullback (L_cover a b c d) (complete_simple _ _) (completeColor_isStrong _ _)

/-- Matching edges of the opposite classes `i` and `i + 4` get the same colour. -/
theorem LColor_opposite (a b c d : Nat) {i x y : Nat} (hi : i < 4)
    (hx : x < nthC (wts a b c d) i) (hy : y < nthC (wts a b c d) (i + 1)) :
    LColor a b c d (vtx a b c d i x) (vtx a b c d (i + 1) y) =
      LColor a b c d (vtx a b c d (i + 4) x) (vtx a b c d ((i + 5) % 8) y) := by
  have key : ∀ i, i < 4 → i < 8 ∧ i + 1 < 8 ∧ i + 4 < 8 ∧ (i + 5) % 8 < 8 ∧
      quo (i + 4) = quo i ∧ quo ((i + 5) % 8) = quo (i + 1) := by decide
  obtain ⟨h1, h2, h3, h4, q1, q2⟩ := key i hi
  have hx' : x < nthC (wts a b c d) (i + 4) := by
    rw [← quo_size a b c d _ h3, q1, quo_size a b c d _ h1]; exact hx
  have hy' : y < nthC (wts a b c d) ((i + 5) % 8) := by
    rw [← quo_size a b c d _ h4, q2, quo_size a b c d _ h2]; exact hy
  unfold LColor
  rw [proj_vtx h1 hx, proj_vtx h2 hy, proj_vtx h3 hx', proj_vtx h4 hy', q1, q2]

/-- Upper bound: `χ'_s(L(a,b,c,d)) ≤ (a+c)(b+d)`. -/
theorem L_colorable (a b c d : Nat) : StrongColorable (L a b c d) ((a + c) * (b + d)) :=
  (strongColorable_iff_fn (L_simple a b c d) _).mpr ⟨_, LColor_isStrong a b c d⟩

/-- Edge classes `i` (joining `vᵢ, vᵢ₊₁`) and `j` have endpoints in consecutive vertex classes;
this holds exactly when `i` and `j` are at cyclic distance at most 2. -/
def near (i j : Nat) : Bool :=
  cadj i j || cadj i ((j + 1) % 8) || cadj ((i + 1) % 8) j || cadj ((i + 1) % 8) ((j + 1) % 8)

theorem near_iff_distance : ∀ i, i < 8 → ∀ j, j < 8 →
    (near i j = true ↔ (j + 8 - i) % 8 ≤ 2 ∨ (i + 8 - j) % 8 ≤ 2) := by decide

/-- Among any three edge classes, two are at cyclic distance at most 2. -/
theorem three_classes : ∀ i, i < 8 → ∀ j, j < 8 → ∀ k, k < 8 →
    near i j = true ∨ near i k = true ∨ near j k = true := by decide

/-- No three edges of `L(a,b,c,d)` are pairwise free of conflict. -/
theorem L_noThreeFree (a b c d : Nat) : NoThreeFree (L a b c d) := by
  have key : ∀ {e f : Edge} {i x y j x' y' : Nat}, i < 8 → j < 8 →
      x < nthC (wts a b c d) i → y < nthC (wts a b c d) ((i + 1) % 8) →
      x' < nthC (wts a b c d) j → y' < nthC (wts a b c d) ((j + 1) % 8) →
      e = (vtx a b c d i x, vtx a b c d ((i + 1) % 8) y) →
      f = (vtx a b c d j x', vtx a b c d ((j + 1) % 8) y') → near i j = true →
      conflictB (L a b c d) e f = true := by
    intro e f i x y j x' y' hi hj hx hy hx' hy' he hf hn
    subst he; subst hf
    have hi' : (i + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
    have hj' : (j + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [conflictB_iff]
    simp only [near, Bool.or_eq_true] at hn
    rcases hn with ((h | h) | h) | h
    · exact ⟨_, _, Or.inl rfl, Or.inl rfl, Or.inr ((adj_vtx hi hj hx hx').mpr h)⟩
    · exact ⟨_, _, Or.inl rfl, Or.inr rfl, Or.inr ((adj_vtx hi hj' hx hy').mpr h)⟩
    · exact ⟨_, _, Or.inr rfl, Or.inl rfl, Or.inr ((adj_vtx hi' hj hy hx').mpr h)⟩
    · exact ⟨_, _, Or.inr rfl, Or.inr rfl, Or.inr ((adj_vtx hi' hj' hy hy').mpr h)⟩
  intro r s t hrs hst ht
  have hs := Nat.lt_trans hst ht
  obtain ⟨i, x, y, hi, hx, hy, e1⟩ := mem_L.mp (nth_mem _ r (Nat.lt_trans hrs hs))
  obtain ⟨j, x', y', hj, hx', hy', e2⟩ := mem_L.mp (nth_mem _ s hs)
  obtain ⟨k, x'', y'', hk, hx'', hy'', e3⟩ := mem_L.mp (nth_mem _ t ht)
  rcases three_classes i hi j hj k hk with h | h | h
  · exact Or.inl (key hi hj hx hy hx' hy' e1 e2 h)
  · exact Or.inr (Or.inl (key hi hk hx hy hx'' hy'' e1 e3 h))
  · exact Or.inr (Or.inr (key hj hk hx' hy' hx'' hy'' e2 e3 h))

/-- Lower bound: a strong `k`-colouring of `L(a,b,c,d)` needs `(a+c)(b+d) ≤ k`. -/
theorem L_lower (a b c d : Nat) {k : Nat} (h : StrongColorable (L a b c d) k) :
    (a + c) * (b + d) ≤ k := by
  have h1 := length_le_of_noThreeFree (L_noThreeFree a b c d) h
  rw [L_length] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-- **Exact value**, for all natural numbers `a, b, c, d`:
`χ'_s(L(a,b,c,d)) = (a+c)(b+d)`. -/
theorem L_exact (a b c d k : Nat) : StrongColorable (L a b c d) k ↔ (a + c) * (b + d) ≤ k :=
  ⟨L_lower a b c d, (L_colorable a b c d).mono⟩

/-! ## Every `θ ≥ 4` -/

private theorem halves : ∀ n : Nat, ∃ m, n = 2 * m ∨ n = 2 * m + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨m, h | h⟩ := halves n
    · exact ⟨m, Or.inr (by rw [h])⟩
    · exact ⟨m + 1, Or.inl (by rw [h, Nat.mul_succ])⟩

private theorem half_even (m : Nat) : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by decide)

private theorem half_odd (m : Nat) : (2 * m + 1) / 2 = m := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide)]; exact Nat.zero_add m

/-- `⌊θ/2⌋ + ⌈θ/2⌉ = θ` and `⌊θ/2⌋ ⌈θ/2⌉ = ⌊θ²/4⌋`. -/
theorem half_facts (θ : Nat) :
    θ / 2 + (θ + 1) / 2 = θ ∧ θ / 2 * ((θ + 1) / 2) = θ * θ / 4 := by
  obtain ⟨m, rfl | rfl⟩ := halves θ
  · rw [half_even, half_odd]
    refine ⟨(Nat.two_mul m).symm, ?_⟩
    have : 2 * m * (2 * m) = 4 * (m * m) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc 2 2]
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  · have h2 : (2 * m + 1 + 1) / 2 = m + 1 := half_even (m + 1)
    rw [half_odd, h2]
    refine ⟨by rw [Nat.two_mul, Nat.add_assoc], ?_⟩
    have : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by
      have h4 : 2 * m * (2 * m) = 4 * (m * m) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc 2 2]
      have h5 : 4 * m = 2 * m + 2 * m := by rw [← Nat.add_mul]
      rw [Nat.succ_mul, Nat.mul_succ, h4, Nat.mul_succ m m, Nat.mul_add 4, h5]
      simp only [Nat.add_assoc]
    rw [this, Nat.add_comm (4 * (m * (m + 1))) 1,
      Nat.add_mul_div_left _ _ (by decide)]
    exact (Nat.zero_add _).symm

/-- The weights `(1, 1, ⌊θ/2⌋ - 1, ⌈θ/2⌉ - 1)` used for Ore-degree `θ`. -/
abbrev Ltheta (θ : Nat) : List Edge := L 1 1 (θ / 2 - 1) ((θ + 1) / 2 - 1)

/-- The 2-colouring of `Ltheta θ`. -/
abbrev LthetaSide (θ : Nat) : Nat → Bool := liftSide 1 1 (θ / 2 - 1) ((θ + 1) / 2 - 1)

/-- **Extremal graphs that are not complete bipartite exist for every `θ ≥ 4`.**
`L(1, 1, ⌊θ/2⌋ - 1, ⌈θ/2⌉ - 1)` is simple, bipartite and connected, every edge has degree sum
`θ`, its Ore-degree is `θ`, its strong chromatic index is exactly `⌊θ²/4⌋`, and it is not
complete bipartite.  It has `2θ` vertices and `2⌊θ²/4⌋` edges. -/
theorem noncomplete_extremal_all_theta (θ : Nat) (hθ : 4 ≤ θ) :
    simpleB (Ltheta θ) = true ∧ bipartiteB (Ltheta θ) (LthetaSide θ) = true ∧
    Connected (Ltheta θ) ∧ ¬ IsCompleteBipartite (Ltheta θ) ∧
    (∀ u v, Adj (Ltheta θ) u v → deg (Ltheta θ) u + deg (Ltheta θ) v = θ) ∧
    ore (Ltheta θ) = θ ∧ (∀ k, StrongColorable (Ltheta θ) k ↔ θ * θ / 4 ≤ k) ∧
    (∀ v, IsVertex (Ltheta θ) v ↔ v < 2 * θ) ∧ (Ltheta θ).length = 2 * (θ * θ / 4) := by
  have h1 : 2 ≤ θ / 2 := Nat.div_le_div_right (c := 2) hθ
  have h2 : 2 ≤ (θ + 1) / 2 :=
    Nat.div_le_div_right (c := 2) (Nat.le_trans hθ (Nat.le_succ θ))
  have hc : 1 ≤ θ / 2 - 1 := Nat.sub_le_sub_right h1 1
  have hd : 1 ≤ (θ + 1) / 2 - 1 := Nat.sub_le_sub_right h2 1
  have e1 : 1 + (θ / 2 - 1) = θ / 2 := Nat.add_sub_cancel' (Nat.le_of_succ_le h1)
  have e2 : 1 + ((θ + 1) / 2 - 1) = (θ + 1) / 2 := Nat.add_sub_cancel' (Nat.le_of_succ_le h2)
  have hsum : 1 + 1 + (θ / 2 - 1) + ((θ + 1) / 2 - 1) = θ := by
    rw [Nat.add_assoc 1 1, e1, Nat.add_right_comm, e2, Nat.add_comm]
    exact (half_facts θ).1
  have hprod : (1 + (θ / 2 - 1)) * (1 + ((θ + 1) / 2 - 1)) = θ * θ / 4 := by
    rw [e1, e2]; exact (half_facts θ).2
  have one : 1 ≤ 1 := Nat.le_refl 1
  refine ⟨L_simple _ _ _ _, L_bipartite _ _ _ _, L_connected one one hc hd,
    L_not_complete_bipartite one one hc hd, fun u v h => ?_, ?_, fun k => ?_, fun v => ?_, ?_⟩
  · rw [L_ore_degree _ _ _ _ h, hsum]
  · rw [L_ore one one hc hd, hsum]
  · rw [L_exact, hprod]
  · rw [L_vertex_iff one one hc hd, hsum]
  · rw [L_length, hprod]

/-- The same graphs in the form used for the instances in `Extremal`. -/
theorem Ltheta_extremal (θ : Nat) (hθ : 4 ≤ θ) : Extremal (Ltheta θ) (LthetaSide θ) θ := by
  obtain ⟨h1, h2, _, _, _, h3, h4, _⟩ := noncomplete_extremal_all_theta θ hθ
  exact ⟨h1, h2, h3, h4⟩

end OreStrong
