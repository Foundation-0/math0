import SimplicialTopology.SpernerBrouwer

/-!
# The triangular grid of every size and discrete Brouwer theorems

`gridRegion N` is the triangle subdivided into `N ^ 2` small triangles, built
as an actual region for every `N`. Sperner's lemma on it gives a fixed-point
theorem for displacement labels.
-/

namespace SimplicialTopology

/-! ## Index pairs and vertex numbers -/

/-- Pairs `(i, j)` with `i + j < n`. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => (List.range (n - i)).map (fun j => (i, j)))

theorem mem_pairs {n : Nat} {p : Nat × Nat} : p ∈ pairs n ↔ p.1 + p.2 < n := by
  obtain ⟨i, j⟩ := p
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; omega
  · intro h; exact ⟨i, by omega, j, by omega, rfl, rfl⟩

theorem pairs_nodup (n : Nat) : (pairs n).Nodup := by
  unfold pairs
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h' => h (Prod.mk.inj h').2) List.nodup_range
  · refine List.Pairwise.imp ?_ (List.nodup_range (n := n))
    intro a b hab x hx y hy hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact hab (Prod.mk.inj hxy).1

theorem length_flatMap_nsum {α β : Type} (L : List α) (g : α → List β) :
    (L.flatMap g).length = nsum L (fun a => (g a).length) := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.length_append, ih, nsum_cons]

/-- Twice the number of pairs with `i + j < n` is `n (n + 1)`. -/
theorem pairs_length (n : Nat) : 2 * (pairs n).length = n * (n + 1) := by
  unfold pairs
  rw [length_flatMap_nsum]
  have : nsum (List.range n) (fun a => ((List.range (n - a)).map (fun j => (a, j))).length)
      = nsum (List.range n) (fun a => n - a) := nsum_congr (fun a _ => by simp)
  rw [this]
  have key : ∀ m, m ≤ n → 2 * nsum (List.range m) (fun a => n - a) + m * m = 2 * (n * m) + m := by
    intro m
    induction m with
    | zero => intro _; simp [nsum_nil]
    | succ m ih =>
      intro hm
      have := ih (by omega)
      rw [List.range_succ, nsum_append, nsum_cons, nsum_nil]
      have e1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by grind
      have e2 : n * (m + 1) = n * m + n := by grind
      omega
  have := key n (Nat.le_refl n)
  have e3 : n * (n + 1) = n * n + n := by grind
  omega

/-- The number of the grid point `(i, j)` in the grid of size `N`. -/
def code (N i j : Nat) : Nat := i * (N + 1) + j

theorem code_div {N i j : Nat} (h : j ≤ N) : code N i j / (N + 1) = i := by
  unfold code
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  omega

theorem code_mod {N i j : Nat} (h : j ≤ N) : code N i j % (N + 1) = j := by
  unfold code
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem code_inj {N i j k l : Nat} (h1 : j ≤ N) (h2 : l ≤ N) :
    code N i j = code N k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    constructor
    · rw [← code_div (i := i) h1, h, code_div h2]
    · rw [← code_mod (i := i) h1, h, code_mod h2]
  · rintro ⟨rfl, rfl⟩; rfl

theorem code_lt {N i j k l : Nat} (h1 : j ≤ N) (h : i < k ∨ (i = k ∧ j < l)) :
    code N i j < code N k l := by
  unfold code
  rcases h with h | ⟨rfl, h⟩
  · have : (i + 1) * (N + 1) ≤ k * (N + 1) := Nat.mul_le_mul_right _ h
    have e : (i + 1) * (N + 1) = i * (N + 1) + (N + 1) := by grind
    omega
  · omega

/-! ## Cells of the grid -/

/-- Edge from `(i, j)` to `(i, j + 1)`. -/
def eV (N : Nat) (p : Nat × Nat) : Edge := (code N p.1 p.2, code N p.1 (p.2 + 1))
/-- Edge from `(i, j)` to `(i + 1, j)`. -/
def eH (N : Nat) (p : Nat × Nat) : Edge := (code N p.1 p.2, code N (p.1 + 1) p.2)
/-- Edge from `(i, j + 1)` to `(i + 1, j)`. -/
def eD (N : Nat) (p : Nat × Nat) : Edge := (code N p.1 (p.2 + 1), code N (p.1 + 1) p.2)

/-- Triangle on `(i, j)`, `(i, j + 1)`, `(i + 1, j)`. -/
def tU (N : Nat) (p : Nat × Nat) : Tri :=
  (code N p.1 p.2, code N p.1 (p.2 + 1), code N (p.1 + 1) p.2)
/-- Triangle on `(i, j + 1)`, `(i + 1, j)`, `(i + 1, j + 1)`. -/
def tD (N : Nat) (p : Nat × Nat) : Tri :=
  (code N p.1 (p.2 + 1), code N (p.1 + 1) p.2, code N (p.1 + 1) (p.2 + 1))

theorem eV_inj {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 < N) :
    eV N p = eV N q ↔ p = q := by
  unfold eV
  rw [Prod.mk.injEq, code_inj (by omega) (by omega), code_inj (by omega) (by omega), Prod.ext_iff]
  omega

theorem eH_inj {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 < N) :
    eH N p = eH N q ↔ p = q := by
  unfold eH
  rw [Prod.mk.injEq, code_inj (by omega) (by omega), code_inj (by omega) (by omega), Prod.ext_iff]
  omega

theorem eD_inj {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 < N) :
    eD N p = eD N q ↔ p = q := by
  unfold eD
  rw [Prod.mk.injEq, code_inj (by omega) (by omega), code_inj (by omega) (by omega), Prod.ext_iff]
  omega

theorem eV_ne_eH {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 < N) : eV N p ≠ eH N q := by
  unfold eV eH
  rw [Ne, Prod.mk.injEq, code_inj (by omega) (by omega), code_inj (by omega) (by omega)]
  omega

theorem eV_ne_eD {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 < N) : eV N p ≠ eD N q := by
  unfold eV eD
  rw [Ne, Prod.mk.injEq, code_inj (by omega) (by omega), code_inj (by omega) (by omega)]
  omega

theorem eH_ne_eD {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 < N) : eH N p ≠ eD N q := by
  unfold eH eD
  rw [Ne, Prod.mk.injEq, code_inj (by omega) (by omega), code_inj (by omega) (by omega)]
  omega

theorem triFaces_tU (N : Nat) (p : Nat × Nat) : triFaces (tU N p) = [eD N p, eH N p, eV N p] := rfl

theorem triFaces_tD (N : Nat) (p : Nat × Nat) :
    triFaces (tD N p) = [eV N (p.1 + 1, p.2), eH N (p.1, p.2 + 1), eD N p] := rfl

theorem nodup_map_of {α β : Type} {L : List α} (hL : L.Nodup) {f : α → β}
    (h : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb hne heq => hne (h _ ha _ hb heq)) hL

def gridVerts (N : Nat) : List Nat := (pairs (N + 1)).map (fun p => code N p.1 p.2)
def gridEdges (N : Nat) : List Edge :=
  (pairs N).map (eV N) ++ ((pairs N).map (eH N) ++ (pairs N).map (eD N))
def gridTris (N : Nat) : List Tri := (pairs N).map (tU N) ++ (pairs (N - 1)).map (tD N)

theorem mem_gridEdges {N : Nat} {e : Edge} :
    e ∈ gridEdges N ↔ ∃ p : Nat × Nat, p.1 + p.2 < N ∧ (e = eV N p ∨ e = eH N p ∨ e = eD N p) := by
  simp only [gridEdges, List.mem_append, List.mem_map, mem_pairs]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, .inl rfl⟩
    · exact ⟨p, hp, .inr (.inl rfl)⟩
    · exact ⟨p, hp, .inr (.inr rfl)⟩
  · rintro ⟨p, hp, rfl | rfl | rfl⟩
    · exact .inl ⟨p, hp, rfl⟩
    · exact .inr (.inl ⟨p, hp, rfl⟩)
    · exact .inr (.inr ⟨p, hp, rfl⟩)

theorem mem_gridTris {N : Nat} {t : Tri} : t ∈ gridTris N ↔
    (∃ p : Nat × Nat, p.1 + p.2 < N ∧ t = tU N p) ∨
      ∃ p : Nat × Nat, p.1 + p.2 + 1 < N ∧ t = tD N p := by
  simp only [gridTris, List.mem_append, List.mem_map, mem_pairs]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact .inl ⟨p, hp, rfl⟩
    · exact .inr ⟨p, by omega, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact .inl ⟨p, hp, rfl⟩
    · exact .inr ⟨p, by omega, rfl⟩

/-- The triangle with `N` small edges on each side, as a complex. -/
def gridComplex (N : Nat) : Complex where
  verts := gridVerts N
  edges := gridEdges N
  tris := gridTris N
  tets := []
  verts_nodup := by
    apply nodup_map_of (pairs_nodup _)
    intro a ha b hb h
    rw [mem_pairs] at ha hb
    rw [code_inj (by omega) (by omega)] at h
    exact Prod.ext h.1 h.2
  edges_nodup := by
    have hp := pairs_nodup N
    unfold gridEdges
    rw [List.nodup_append, List.nodup_append]
    refine ⟨nodup_map_of hp ?_, ⟨nodup_map_of hp ?_, nodup_map_of hp ?_, ?_⟩, ?_⟩
    · intro a ha b hb h
      rw [mem_pairs] at ha hb
      exact (eV_inj (by omega) (by omega)).1 h
    · intro a ha b hb h
      rw [mem_pairs] at ha hb
      exact (eH_inj (by omega) (by omega)).1 h
    · intro a ha b hb h
      rw [mem_pairs] at ha hb
      exact (eD_inj (by omega) (by omega)).1 h
    · intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      rw [mem_pairs] at hp hq
      exact eH_ne_eD (by omega) (by omega)
    · intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      rw [mem_pairs] at hp
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
        rw [mem_pairs] at hq
        exact eV_ne_eH (by omega) (by omega)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
        rw [mem_pairs] at hq
        exact eV_ne_eD (by omega) (by omega)
  edge_lt := by
    intro e he
    obtain ⟨p, hp, rfl | rfl | rfl⟩ := mem_gridEdges.1 he <;> exact code_lt (by omega) (by omega)
  edge_left := by
    intro e he
    obtain ⟨p, hp, rfl | rfl | rfl⟩ := mem_gridEdges.1 he
    · exact List.mem_map.2 ⟨p, mem_pairs.2 (by omega), rfl⟩
    · exact List.mem_map.2 ⟨p, mem_pairs.2 (by omega), rfl⟩
    · exact List.mem_map.2 ⟨(p.1, p.2 + 1), mem_pairs.2 (by simp only; omega), rfl⟩
  edge_right := by
    intro e he
    obtain ⟨p, hp, rfl | rfl | rfl⟩ := mem_gridEdges.1 he
    · exact List.mem_map.2 ⟨(p.1, p.2 + 1), mem_pairs.2 (by simp only; omega), rfl⟩
    · exact List.mem_map.2 ⟨(p.1 + 1, p.2), mem_pairs.2 (by simp only; omega), rfl⟩
    · exact List.mem_map.2 ⟨(p.1 + 1, p.2), mem_pairs.2 (by simp only; omega), rfl⟩
  tris_nodup := by
    unfold gridTris
    rw [List.nodup_append]
    refine ⟨nodup_map_of (pairs_nodup _) ?_, nodup_map_of (pairs_nodup _) ?_, ?_⟩
    · intro a ha b hb h
      rw [mem_pairs] at ha hb
      have := (Prod.mk.inj h).1
      rw [code_inj (by omega) (by omega)] at this
      exact Prod.ext this.1 this.2
    · intro a ha b hb h
      rw [mem_pairs] at ha hb
      have := (Prod.mk.inj h).1
      rw [code_inj (by omega) (by omega)] at this
      exact Prod.ext this.1 (by omega)
    · intro a ha b hb h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      rw [mem_pairs] at hp hq
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [code_inj (by omega) (by omega)] at h1 h2
      omega
  tets_nodup := by simp
  tri_lt := by
    intro t ht
    rcases mem_gridTris.1 ht with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨code_lt (by omega) (by omega), code_lt (by omega) (by omega)⟩
    · exact ⟨code_lt (by omega) (by omega), code_lt (by omega) (by omega)⟩
  tet_lt := by simp
  tri_faces := by
    intro t ht e he
    rcases mem_gridTris.1 ht with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [triFaces_tU] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact mem_gridEdges.2 ⟨p, hp, by rcases he with h | h | h <;> simp [h]⟩
    · rw [triFaces_tD] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact mem_gridEdges.2 ⟨(p.1 + 1, p.2), by simp only; omega, .inl rfl⟩
      · exact mem_gridEdges.2 ⟨(p.1, p.2 + 1), by simp only; omega, .inr (.inl rfl)⟩
      · exact mem_gridEdges.2 ⟨p, by omega, .inr (.inr rfl)⟩
  tet_faces := by simp

/-- The grid of size `N` has `(N+1)(N+2)/2` vertices, `3N(N+1)/2` edges and `N²` triangles. -/
theorem grid_counts (N : Nat) :
    2 * (gridComplex N).verts.length = (N + 1) * (N + 2) ∧
    2 * (gridComplex N).edges.length = 3 * (N * (N + 1)) ∧
    (gridComplex N).tris.length = N * N := by
  have h1 := pairs_length (N + 1)
  have h2 := pairs_length N
  have h3 := pairs_length (N - 1)
  refine ⟨?_, ?_, ?_⟩
  · show 2 * ((pairs (N + 1)).map _).length = _
    rw [List.length_map]; exact h1
  · show 2 * (gridEdges N).length = _
    simp only [gridEdges, List.length_append, List.length_map]; omega
  · show (gridTris N).length = _
    simp only [gridTris, List.length_append, List.length_map]
    cases N with
    | zero => rfl
    | succ n =>
      simp only [Nat.add_sub_cancel] at h3 ⊢
      have e1 : (n + 1) * (n + 1 + 1) = n * n + 3 * n + 2 := by grind
      have e2 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
      have e3 : n * (n + 1) = n * n + n := by grind
      omega

/-! ## Every edge lies in one or two small triangles -/

theorem triCount_grid (N : Nat) (e : Edge) : triCount (gridTris N) e
    = (pairs N).countP (fun p => decide (e ∈ triFaces (tU N p)))
      + (pairs (N - 1)).countP (fun p => decide (e ∈ triFaces (tD N p))) := by
  unfold triCount gridTris
  rw [List.countP_append, List.countP_map, List.countP_map]
  rfl

theorem upCount {N : Nat} {p : Nat × Nat} (hp : p.1 + p.2 < N) {e : Edge}
    (he : e = eV N p ∨ e = eH N p ∨ e = eD N p) :
    (pairs N).countP (fun q => decide (e ∈ triFaces (tU N q))) = 1 := by
  apply countP_unique (pairs_nodup N) (mem_pairs.2 hp)
  intro q hq
  rw [mem_pairs] at hq
  rw [decide_eq_true_eq, triFaces_tU]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have k1 : p.2 < N := by omega
  have k2 : q.2 < N := by omega
  rcases he with rfl | rfl | rfl
  · rw [eV_inj k1 k2]
    constructor
    · rintro (h | h | h)
      · exact absurd h (eV_ne_eD k1 k2)
      · exact absurd h (eV_ne_eH k1 k2)
      · exact h.symm
    · intro h; exact .inr (.inr h.symm)
  · rw [eH_inj k1 k2]
    constructor
    · rintro (h | h | h)
      · exact absurd h (eH_ne_eD k1 k2)
      · exact h.symm
      · exact absurd h.symm (eV_ne_eH k2 k1)
    · intro h; exact .inr (.inl h.symm)
  · rw [eD_inj k1 k2]
    constructor
    · rintro (h | h | h)
      · exact h.symm
      · exact absurd h.symm (eH_ne_eD k2 k1)
      · exact absurd h.symm (eV_ne_eD k2 k1)
    · intro h; exact .inl h.symm

theorem mem_down_eV {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 + 1 < N) :
    eV N p ∈ triFaces (tD N q) ↔ p = (q.1 + 1, q.2) := by
  rw [triFaces_tD]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [eV_inj hp (by simp only; omega)]
  constructor
  · rintro (h | h | h)
    · exact h
    · exact absurd h (eV_ne_eH hp hq)
    · exact absurd h (eV_ne_eD hp (by omega))
  · intro h; exact .inl h

theorem mem_down_eH {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 + 1 < N) :
    eH N p ∈ triFaces (tD N q) ↔ p = (q.1, q.2 + 1) := by
  rw [triFaces_tD]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [eH_inj hp hq]
  constructor
  · rintro (h | h | h)
    · exact absurd h.symm (eV_ne_eH (by simp only; omega) hp)
    · exact h
    · exact absurd h (eH_ne_eD hp (by omega))
  · intro h; exact .inr (.inl h)

theorem mem_down_eD {N : Nat} {p q : Nat × Nat} (hp : p.2 < N) (hq : q.2 + 1 < N) :
    eD N p ∈ triFaces (tD N q) ↔ p = q := by
  rw [triFaces_tD]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [eD_inj hp (by omega)]
  constructor
  · rintro (h | h | h)
    · exact absurd h.symm (eV_ne_eD (by simp only; omega) hp)
    · exact absurd h.symm (eH_ne_eD hq hp)
    · exact h
  · intro h; exact .inr (.inr h)

theorem triCount_eV {N : Nat} {p : Nat × Nat} (hp : p.1 + p.2 < N) :
    triCount (gridTris N) (eV N p) = if p.1 = 0 then 1 else 2 := by
  rw [triCount_grid, upCount hp (.inl rfl)]
  by_cases h : p.1 = 0
  · rw [List.countP_eq_zero.2 (fun q hq hm => by
      rw [mem_pairs] at hq
      rw [decide_eq_true_eq, mem_down_eV (by omega) (by omega)] at hm
      rw [hm] at h; simp at h)]
    simp [h]
  · rw [countP_unique (b := (p.1 - 1, p.2)) (pairs_nodup _) (mem_pairs.2 (by simp only; omega))
      (fun q hq => by
        rw [mem_pairs] at hq
        rw [decide_eq_true_eq, mem_down_eV (by omega) (by omega), Prod.ext_iff, Prod.ext_iff]
        simp only
        omega)]
    simp [h]

theorem triCount_eH {N : Nat} {p : Nat × Nat} (hp : p.1 + p.2 < N) :
    triCount (gridTris N) (eH N p) = if p.2 = 0 then 1 else 2 := by
  rw [triCount_grid, upCount hp (.inr (.inl rfl))]
  by_cases h : p.2 = 0
  · rw [List.countP_eq_zero.2 (fun q hq hm => by
      rw [mem_pairs] at hq
      rw [decide_eq_true_eq, mem_down_eH (by omega) (by omega)] at hm
      rw [hm] at h; simp at h)]
    simp [h]
  · rw [countP_unique (b := (p.1, p.2 - 1)) (pairs_nodup _) (mem_pairs.2 (by simp only; omega))
      (fun q hq => by
        rw [mem_pairs] at hq
        rw [decide_eq_true_eq, mem_down_eH (by omega) (by omega), Prod.ext_iff, Prod.ext_iff]
        simp only
        omega)]
    simp [h]

theorem triCount_eD {N : Nat} {p : Nat × Nat} (hp : p.1 + p.2 < N) :
    triCount (gridTris N) (eD N p) = if p.1 + p.2 + 1 = N then 1 else 2 := by
  rw [triCount_grid, upCount hp (.inr (.inr rfl))]
  by_cases h : p.1 + p.2 + 1 = N
  · rw [List.countP_eq_zero.2 (fun q hq hm => by
      rw [mem_pairs] at hq
      rw [decide_eq_true_eq, mem_down_eD (by omega) (by omega)] at hm
      rw [hm] at h; omega)]
    simp [h]
  · rw [countP_unique (b := p) (pairs_nodup _) (mem_pairs.2 (by omega))
      (fun q hq => by
        rw [mem_pairs] at hq
        rw [decide_eq_true_eq, mem_down_eD (by omega) (by omega)]
        exact eq_comm)]
    simp [h]

/-! ## The three sides -/

theorem pathEdges_map_range (f : Nat → Nat) : ∀ n, pathEdges ((List.range (n + 1)).map f)
    = (List.range n).map (fun k => mkE (f k) (f (k + 1))) := by
  intro n
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun k => f (k + 1))
    have e1 : (List.range (n + 1 + 1)).map f
        = f 0 :: (List.range (n + 1)).map (fun k => f (k + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    have e2 : (List.range (n + 1)).map (fun k => f (k + 1))
        = f 1 :: (List.range n).map (fun k => f (k + 1 + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    have e3 : (List.range (n + 1)).map (fun k => mkE (f k) (f (k + 1)))
        = mkE (f 0) (f 1) :: (List.range n).map (fun k => mkE (f (k + 1)) (f (k + 1 + 1))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [e1, e3, ← h1, e2]
    rfl

def gridSide01 (N : Nat) : List Nat := (List.range (N + 1)).map (fun k => code N k 0)
def gridSide12 (N : Nat) : List Nat := (List.range (N + 1)).map (fun k => code N (N - k) k)
def gridSide02 (N : Nat) : List Nat := (List.range (N + 1)).map (fun k => code N 0 k)

theorem gridSide01_edges (N : Nat) :
    pathEdges (gridSide01 N) = (List.range N).map (fun k => eH N (k, 0)) := by
  unfold gridSide01
  rw [pathEdges_map_range]
  apply List.map_congr_left
  intro k _
  unfold mkE eH
  rw [ite_eq_left (code_lt (by omega) (by omega))]

theorem gridSide02_edges (N : Nat) :
    pathEdges (gridSide02 N) = (List.range N).map (fun k => eV N (0, k)) := by
  unfold gridSide02
  rw [pathEdges_map_range]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  unfold mkE eV
  rw [ite_eq_left (code_lt (by omega) (by omega))]

theorem gridSide12_edges (N : Nat) :
    pathEdges (gridSide12 N) = (List.range N).map (fun k => eD N (N - (k + 1), k)) := by
  unfold gridSide12
  rw [pathEdges_map_range]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have h1 := code_lt (N := N) (i := N - (k + 1)) (j := k + 1) (k := N - k) (l := k)
    (by omega) (.inl (by omega))
  have h2 : N - (k + 1) + 1 = N - k := by omega
  unfold mkE eD
  simp only
  rw [ite_eq_right (by omega), h2]

theorem mem_gridBoundary {N : Nat} {e : Edge} :
    e ∈ pathEdges (gridSide01 N) ++ pathEdges (gridSide12 N) ++ pathEdges (gridSide02 N) ↔
      ∃ p : Nat × Nat, p.1 + p.2 < N ∧
        ((e = eH N p ∧ p.2 = 0) ∨ (e = eD N p ∧ p.1 + p.2 + 1 = N) ∨ (e = eV N p ∧ p.1 = 0)) := by
  rw [gridSide01_edges, gridSide12_edges, gridSide02_edges]
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact ⟨(k, 0), by simpa using hk, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨(N - (k + 1), k), by simp only; omega, .inr (.inl ⟨rfl, by simp only; omega⟩)⟩
    · exact ⟨(0, k), by simpa using hk, .inr (.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨⟨i, j⟩, hp, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · simp only at h hp; subst h
      exact .inl (.inl ⟨i, by omega, rfl⟩)
    · simp only at h hp
      refine .inl (.inr ⟨j, by omega, ?_⟩)
      have : N - (j + 1) = i := by omega
      rw [this]
    · simp only at h hp; subst h
      exact .inr ⟨j, by omega, rfl⟩

theorem gridBoundary_nodup (N : Nat) :
    (pathEdges (gridSide01 N) ++ pathEdges (gridSide12 N) ++ pathEdges (gridSide02 N)).Nodup := by
  rw [gridSide01_edges, gridSide12_edges, gridSide02_edges, List.nodup_append, List.nodup_append]
  have hr := List.nodup_range (n := N)
  refine ⟨⟨nodup_map_of hr ?_, nodup_map_of hr ?_, ?_⟩, nodup_map_of hr ?_, ?_⟩
  · intro a ha b hb h
    rw [List.mem_range] at ha hb
    exact (Prod.mk.inj ((eH_inj (by simp only; omega) (by simp only; omega)).1 h)).1
  · intro a ha b hb h
    rw [List.mem_range] at ha hb
    exact (Prod.mk.inj ((eD_inj (by simp only; omega) (by simp only; omega)).1 h)).2
  · intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hp hq
    exact eH_ne_eD (by simp only; omega) (by simp only; omega)
  · intro a ha b hb h
    rw [List.mem_range] at ha hb
    exact (Prod.mk.inj ((eV_inj (by simp only; omega) (by simp only; omega)).1 h)).2
  · intro a ha b hb h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hq
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_range] at hp
      exact eV_ne_eH (by simp only; omega) (by simp only; omega) h.symm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_range] at hp
      exact eV_ne_eD (by simp only; omega) (by simp only; omega) h.symm

/-- The subdivided triangle `T_N` is a triangulated region, for every `N`. -/
def gridRegion (N : Nat) : Region where
  toComplex := gridComplex N
  no_tets := rfl
  p0 := code N 0 0
  p1 := code N N 0
  p2 := code N 0 N
  side01 := gridSide01 N
  side12 := gridSide12 N
  side02 := gridSide02 N
  head01 := by simp [gridSide01, List.range_succ_eq_map]
  last01 := by simp [gridSide01, List.range_succ]
  head12 := by simp [gridSide12, List.range_succ_eq_map]
  last12 := by simp [gridSide12, List.range_succ]
  head02 := by simp [gridSide02, List.range_succ_eq_map]
  last02 := by simp [gridSide02, List.range_succ]
  bdry_nodup := gridBoundary_nodup N
  bdry_mem := by
    intro e he
    obtain ⟨p, hp, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ := mem_gridBoundary.1 he
    · exact mem_gridEdges.2 ⟨p, hp, .inr (.inl h)⟩
    · exact mem_gridEdges.2 ⟨p, hp, .inr (.inr h)⟩
    · exact mem_gridEdges.2 ⟨p, hp, .inl h⟩
  bdry_one := by
    intro e he
    obtain ⟨p, hp, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := mem_gridBoundary.1 he
    · exact (triCount_eH hp).trans (by rw [ite_eq_left h])
    · exact (triCount_eD hp).trans (by rw [ite_eq_left h])
    · exact (triCount_eV hp).trans (by rw [ite_eq_left h])
  inner_two := by
    intro e he hb
    obtain ⟨p, hp, rfl | rfl | rfl⟩ := mem_gridEdges.1 he
    · refine (triCount_eV hp).trans (ite_eq_right (fun h => hb ?_))
      exact mem_gridBoundary.2 ⟨p, hp, .inr (.inr ⟨rfl, h⟩)⟩
    · refine (triCount_eH hp).trans (ite_eq_right (fun h => hb ?_))
      exact mem_gridBoundary.2 ⟨p, hp, .inl ⟨rfl, h⟩⟩
    · refine (triCount_eD hp).trans (ite_eq_right (fun h => hb ?_))
      exact mem_gridBoundary.2 ⟨p, hp, .inr (.inl ⟨rfl, h⟩)⟩

/-- Sperner's lemma on the grid of every size. -/
theorem sperner_grid (N : Nat) (c : Nat → Fin 3) (h : IsSperner (gridRegion N) c) :
    (gridTris N).countP (isRainbow c) % 2 = 1 := sperner_2d (gridRegion N) c h

/-- The subdivided triangle does not retract simplicially onto its boundary, for every `N`. -/
theorem no_retraction_grid (N : Nat) (r : Nat → Nat)
    (hr : IsSimplicialMap (gridComplex N) hollowTriangle r)
    (h01 : ∀ v ∈ gridSide01 N, r v = 0 ∨ r v = 1) (h12 : ∀ v ∈ gridSide12 N, r v = 1 ∨ r v = 2)
    (h02 : ∀ v ∈ gridSide02 N, r v = 0 ∨ r v = 2) : False :=
  no_retraction (gridRegion N) r hr h01 h12 h02

/-! ## A discrete Brouwer fixed-point theorem -/

/-- Barycentric coordinates. -/
abbrev Pt := Nat × Nat × Nat

/-- The point lies in the grid of size `N`: its coordinates add up to `N`. -/
def OnGrid (N : Nat) (x : Pt) : Prop := x.1 + x.2.1 + x.2.2 = N

/-- Two grid points of one small triangle differ by at most one in every coordinate. -/
def Near (x y : Pt) : Prop :=
  x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1 ∧ x.2.1 ≤ y.2.1 + 1 ∧ y.2.1 ≤ x.2.1 + 1 ∧
    x.2.2 ≤ y.2.2 + 1 ∧ y.2.2 ≤ x.2.2 + 1

/-- The grid point `(N - i - j, i, j)`. -/
def bary (N i j : Nat) : Pt := (N - i - j, i, j)

/-- The displacement label at `x` with image `y`: the first coordinate that `y` lowers. -/
def dispLabel (D : Nat) (x y : Pt) : Fin 3 :=
  if y.1 < D * x.1 then 0 else if y.2.1 < D * x.2.1 then 1 else 2

/-- **Discrete Brouwer theorem.** Let `f` send the points of the grid of size `N` to points with
coordinate sum `D N`, that is to points of the same triangle on a grid `D` times finer. Then `f`
has a fixed point, or there is a small triangle with vertices `u₀, u₁, u₂` such that `f` strictly
lowers coordinate `k` at `u_k`. -/
theorem discrete_brouwer (N D : Nat) (f : Pt → Pt) (hf : ∀ x, OnGrid N x → OnGrid (D * N) (f x)) :
    (∃ x, OnGrid N x ∧ f x = (D * x.1, D * x.2.1, D * x.2.2)) ∨
    ∃ u0 u1 u2 : Pt, OnGrid N u0 ∧ OnGrid N u1 ∧ OnGrid N u2 ∧ Near u0 u1 ∧ Near u0 u2 ∧
      Near u1 u2 ∧ (f u0).1 < D * u0.1 ∧ (f u1).2.1 < D * u1.2.1 ∧ (f u2).2.2 < D * u2.2.2 := by
  by_cases hfix : ∃ x, OnGrid N x ∧ f x = (D * x.1, D * x.2.1, D * x.2.2)
  · exact .inl hfix
  right
  have hsum : ∀ x, OnGrid N x → D * x.1 + D * x.2.1 + D * x.2.2 = D * N := by
    intro x hx
    unfold OnGrid at hx
    rw [← hx]; grind
  have hlab : ∀ x, OnGrid N x →
      (dispLabel D x (f x) = 0 → (f x).1 < D * x.1) ∧
      (dispLabel D x (f x) = 1 → (f x).2.1 < D * x.2.1) ∧
      (dispLabel D x (f x) = 2 → (f x).2.2 < D * x.2.2) := by
    intro x hx
    have h1 := hsum x hx
    have h2 : (f x).1 + (f x).2.1 + (f x).2.2 = D * N := hf x hx
    have h3 : ¬ ((f x).1 = D * x.1 ∧ (f x).2.1 = D * x.2.1 ∧ (f x).2.2 = D * x.2.2) := by
      rintro ⟨a, b, c⟩
      exact hfix ⟨x, hx, Prod.ext a (Prod.ext b c)⟩
    unfold dispLabel
    by_cases h4 : (f x).1 < D * x.1
    · simp [h4]
    · by_cases h5 : (f x).2.1 < D * x.2.1
      · simp [h4, h5]
      · simp [h4, h5]; omega
  let c : Nat → Fin 3 := fun v =>
    let x := bary N (v / (N + 1)) (v % (N + 1))
    dispLabel D x (f x)
  have hcode : ∀ i j, j ≤ N → c (code N i j) = dispLabel D (bary N i j) (f (bary N i j)) := by
    intro i j hj
    simp only [c, code_div hj, code_mod hj]
  have hon : ∀ i j, i + j ≤ N → OnGrid N (bary N i j) := by
    intro i j h; unfold OnGrid bary; simp only; omega
  have hs : IsSperner (gridRegion N) c := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (show v ∈ gridSide01 N from hv)
      rw [List.mem_range] at hk
      rw [hcode _ _ (by omega)]
      intro h
      have := (hlab _ (hon k 0 (by omega))).2.2 h
      simp [bary] at this
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (show v ∈ gridSide12 N from hv)
      rw [List.mem_range] at hk
      rw [hcode _ _ (by omega)]
      intro h
      have := (hlab _ (hon (N - k) k (by omega))).1 h
      have e : N - (N - k) - k = 0 := by omega
      simp [bary, e] at this
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (show v ∈ gridSide02 N from hv)
      rw [List.mem_range] at hk
      rw [hcode _ _ (by omega)]
      intro h
      have := (hlab _ (hon 0 k (by omega))).2.1 h
      simp [bary] at this
  obtain ⟨t, ht, hk⟩ := sperner_2d_exists (gridRegion N) c hs
  -- the three vertices of the rainbow triangle as grid points
  have hpts : ∃ x y z : Pt, OnGrid N x ∧ OnGrid N y ∧ OnGrid N z ∧ Near x y ∧ Near x z ∧
      Near y z ∧ c t.1 = dispLabel D x (f x) ∧ c t.2.1 = dispLabel D y (f y) ∧
      c t.2.2 = dispLabel D z (f z) := by
    rcases mem_gridTris.1 (show t ∈ gridTris N from ht) with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · refine ⟨bary N p.1 p.2, bary N p.1 (p.2 + 1), bary N (p.1 + 1) p.2, hon _ _ (by omega),
        hon _ _ (by omega), hon _ _ (by omega), ?_, ?_, ?_, hcode _ _ (by omega),
        hcode _ _ (by omega), hcode _ _ (by omega)⟩ <;>
      · unfold Near bary; simp only; omega
    · refine ⟨bary N p.1 (p.2 + 1), bary N (p.1 + 1) p.2, bary N (p.1 + 1) (p.2 + 1),
        hon _ _ (by omega), hon _ _ (by omega), hon _ _ (by omega), ?_, ?_, ?_,
        hcode _ _ (by omega), hcode _ _ (by omega), hcode _ _ (by omega)⟩ <;>
      · unfold Near bary; simp only; omega
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, ex, ey, ez⟩ := hpts
  rw [ex, ey, ez] at hk
  have hin : ∀ k : Fin 3, ∃ u : Pt, (u = x ∨ u = y ∨ u = z) ∧ dispLabel D u (f u) = k := by
    intro k
    rcases hk k with h | h | h
    · exact ⟨x, .inl rfl, h⟩
    · exact ⟨y, .inr (.inl rfl), h⟩
    · exact ⟨z, .inr (.inr rfl), h⟩
  have hgrid : ∀ u : Pt, (u = x ∨ u = y ∨ u = z) → OnGrid N u := by
    rintro u (rfl | rfl | rfl) <;> assumption
  have hself : ∀ u : Pt, Near u u := by intro u; unfold Near; omega
  have hsym : ∀ {u v : Pt}, Near u v → Near v u := by intro u v h; unfold Near at *; omega
  have hnear : ∀ u v : Pt, (u = x ∨ u = y ∨ u = z) → (v = x ∨ v = y ∨ v = z) → Near u v := by
    rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
      first | exact hself _ | assumption | exact hsym (by assumption)
  obtain ⟨u0, m0, l0⟩ := hin 0
  obtain ⟨u1, m1, l1⟩ := hin 1
  obtain ⟨u2, m2, l2⟩ := hin 2
  exact ⟨u0, u1, u2, hgrid _ m0, hgrid _ m1, hgrid _ m2, hnear _ _ m0 m1, hnear _ _ m0 m2,
    hnear _ _ m1 m2, (hlab _ (hgrid _ m0)).1 l0, (hlab _ (hgrid _ m1)).2.1 l1,
    (hlab _ (hgrid _ m2)).2.2 l2⟩

/-- **Approximate fixed points.** If `f` moves coordinates of neighbouring grid points apart by at
most `L`, some grid point has every coordinate raised by less than `L + D`. On the scale of the
triangle this is `(L + D) / (D N)`, which tends to zero along finer grids when `L / (D N)` does. -/
theorem approximate_brouwer (N D L : Nat) (hD : 0 < D) (f : Pt → Pt)
    (hf : ∀ x, OnGrid N x → OnGrid (D * N) (f x))
    (hL : ∀ x y, OnGrid N x → OnGrid N y → Near x y →
      (f x).1 ≤ (f y).1 + L ∧ (f x).2.1 ≤ (f y).2.1 + L ∧ (f x).2.2 ≤ (f y).2.2 + L) :
    ∃ x, OnGrid N x ∧ (f x).1 < D * x.1 + (L + D) ∧ (f x).2.1 < D * x.2.1 + (L + D) ∧
      (f x).2.2 < D * x.2.2 + (L + D) := by
  have step : ∀ a b : Nat, a ≤ b + 1 → D * a ≤ D * b + D := by
    intro a b h
    have := Nat.mul_le_mul_left D h
    rwa [Nat.mul_add, Nat.mul_one] at this
  rcases discrete_brouwer N D f hf with ⟨x, hx, h⟩ | ⟨u0, u1, u2, g0, g1, g2, n1, n2, _, h0, h1, h2⟩
  · exact ⟨x, hx, by rw [h]; simp only; omega⟩
  · refine ⟨u0, g0, by omega, ?_, ?_⟩
    · have a := (hL u0 u1 g0 g1 n1).2.1
      have b := step u1.2.1 u0.2.1 n1.2.2.2.1
      omega
    · have a := (hL u0 u2 g0 g2 n2).2.2
      have b := step u2.2.2 u0.2.2 n2.2.2.2.2.2
      omega

/-- For a map of the grid to itself that keeps neighbours near each other, some point is moved by
at most one unit up in every coordinate, and so by at most two units down. -/
theorem brouwer_simplicial (N : Nat) (f : Pt → Pt) (hf : ∀ x, OnGrid N x → OnGrid N (f x))
    (hL : ∀ x y, OnGrid N x → OnGrid N y → Near x y → Near (f x) (f y)) :
    ∃ x, OnGrid N x ∧ (f x).1 ≤ x.1 + 1 ∧ (f x).2.1 ≤ x.2.1 + 1 ∧ (f x).2.2 ≤ x.2.2 + 1 ∧
      x.1 ≤ (f x).1 + 2 ∧ x.2.1 ≤ (f x).2.1 + 2 ∧ x.2.2 ≤ (f x).2.2 + 2 := by
  obtain ⟨x, hx, h1, h2, h3⟩ := approximate_brouwer N 1 1 (by omega) f
    (fun x hx => by rw [Nat.one_mul]; exact hf x hx)
    (fun x y hx hy h => by have := hL x y hx hy h; unfold Near at this; omega)
  have h4 : x.1 + x.2.1 + x.2.2 = N := hx
  have h5 : (f x).1 + (f x).2.1 + (f x).2.2 = N := hf x hx
  exact ⟨x, hx, by omega⟩

end SimplicialTopology
