import SimplicialTopology.ChainComplex

/-!
# Local moves that keep the Euler characteristic

Edge subdivision, stellar subdivision of a triangle and edge flips are carried
out on actual complexes. Each construction returns a valid complex, so the
face counts are theorems about the new object and not only arithmetic.
All three moves are stated for complexes without tetrahedra.
-/

namespace SimplicialTopology

open Lean.Grind (Field)

/-- The edge on two vertices, in increasing order. -/
def mkE (a b : Nat) : Edge := if a < b then (a, b) else (b, a)

/-- The triangle on three vertices, in increasing order. -/
def mkT (a b c : Nat) : Tri :=
  if a < b then
    if b < c then (a, b, c) else if a < c then (a, c, b) else (c, a, b)
  else
    if a < c then (b, a, c) else if b < c then (b, c, a) else (c, b, a)

theorem mkE_comm {a b : Nat} : mkE a b = mkE b a := by unfold mkE; grind

theorem mkE_lt {a b : Nat} (h : a ≠ b) : (mkE a b).1 < (mkE a b).2 := by unfold mkE; grind

theorem mkE_ends {S : List Nat} {a b : Nat} (hl : (mkE a b).1 ∈ S) (hr : (mkE a b).2 ∈ S) :
    a ∈ S ∧ b ∈ S := by
  unfold mkE at hl hr
  by_cases h : a < b
  · simp only [h, ↓reduceIte] at hl hr; exact ⟨hl, hr⟩
  · simp only [h, ↓reduceIte] at hl hr; exact ⟨hr, hl⟩

theorem mkT_lt {a b c : Nat} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    (mkT a b c).1 < (mkT a b c).2.1 ∧ (mkT a b c).2.1 < (mkT a b c).2.2 := by
  unfold mkT; grind

theorem mem_triFaces_mkT {a b c : Nat} (e : Edge) :
    e ∈ triFaces (mkT a b c) ↔ e = mkE a b ∨ e = mkE a c ∨ e = mkE b c := by
  obtain ⟨x, y⟩ := e
  unfold mkT mkE triFaces
  split <;> split <;> (try split) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> grind

theorem face_lt {t : Tri} (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) {e : Edge} (he : e ∈ triFaces t) :
    e.1 < e.2 := by
  simp only [triFaces, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp only <;> omega

/-! ## Stellar subdivision of a triangle -/

/-- Replace the triangle `t` by the three triangles joining its edges to a new vertex `w`. -/
def Complex.stellar (X : Complex) (t : Tri) (ht : t ∈ X.tris) (_h3 : X.tets = []) (w : Nat)
    (hw : ∀ v ∈ X.verts, v < w) : Complex :=
  have hE : ∀ e ∈ triFaces t, e ∈ X.edges := X.tri_faces t ht
  have h1 : t.1 ∈ X.verts := X.edge_left _ (hE (t.1, t.2.1) (by simp [triFaces]))
  have h2 : t.2.1 ∈ X.verts := X.edge_left _ (hE (t.2.1, t.2.2) (by simp [triFaces]))
  have h3' : t.2.2 ∈ X.verts := X.edge_right _ (hE (t.2.1, t.2.2) (by simp [triFaces]))
  have hlt := X.tri_lt t ht
  have hwE : ∀ e ∈ X.edges, e.2 < w := fun e he => hw _ (X.edge_right e he)
  have hwT : ∀ s ∈ X.tris, s.2.2 < w := fun s hs =>
    hwE (s.1, s.2.2) (X.tri_faces s hs _ (by simp [triFaces]))
  { verts := w :: X.verts
    edges := (t.1, w) :: (t.2.1, w) :: (t.2.2, w) :: X.edges
    tris := (t.1, t.2.1, w) :: (t.1, t.2.2, w) :: (t.2.1, t.2.2, w) :: X.tris.erase t
    tets := []
    verts_nodup := by
      rw [List.nodup_cons]
      exact ⟨fun h => Nat.lt_irrefl _ (hw w h), X.verts_nodup⟩
    edges_nodup := by
      have := X.edges_nodup
      have k : ∀ v, (v, w) ∉ X.edges := fun v h => Nat.lt_irrefl _ (hwE _ h)
      simp only [List.nodup_cons, List.mem_cons, not_or, Prod.mk.injEq]
      have := k t.1; have := k t.2.1; have := k t.2.2
      grind
    edge_lt := by
      intro e he
      have := hw _ h1; have := hw _ h2; have := hw _ h3'
      simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | he
      · assumption
      · assumption
      · assumption
      · exact X.edge_lt e he
    edge_left := by
      intro e he
      simp only [List.mem_cons] at he ⊢
      rcases he with rfl | rfl | rfl | he
      · exact .inr h1
      · exact .inr h2
      · exact .inr h3'
      · exact .inr (X.edge_left e he)
    edge_right := by
      intro e he
      simp only [List.mem_cons] at he ⊢
      rcases he with rfl | rfl | rfl | he
      · exact .inl rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (X.edge_right e he)
    tris_nodup := by
      have hn := X.tris_nodup.erase t
      have k : ∀ u v, (u, v, w) ∉ X.tris.erase t := fun u v h =>
        Nat.lt_irrefl _ (hwT _ (List.mem_of_mem_erase h))
      have := k t.1 t.2.1; have := k t.1 t.2.2; have := k t.2.1 t.2.2
      simp only [List.nodup_cons, List.mem_cons, not_or, Prod.mk.injEq]
      grind
    tets_nodup := by simp
    tri_lt := by
      intro s hs
      have := hw _ h1; have := hw _ h2; have := hw _ h3'
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | rfl | hs
      · exact ⟨hlt.1, by assumption⟩
      · exact ⟨by simp only; omega, by assumption⟩
      · exact ⟨hlt.2, by assumption⟩
      · exact X.tri_lt s (List.mem_of_mem_erase hs)
    tet_lt := by simp
    tri_faces := by
      have k1 := hE (t.1, t.2.1) (by simp [triFaces])
      have k2 := hE (t.1, t.2.2) (by simp [triFaces])
      have k3 := hE (t.2.1, t.2.2) (by simp [triFaces])
      intro s hs e he
      simp only [List.mem_cons] at hs ⊢
      rcases hs with rfl | rfl | rfl | hs
      · simp only [triFaces, List.mem_cons, List.not_mem_nil, or_false] at he; grind
      · simp only [triFaces, List.mem_cons, List.not_mem_nil, or_false] at he; grind
      · simp only [triFaces, List.mem_cons, List.not_mem_nil, or_false] at he; grind
      · exact .inr (.inr (.inr (X.tri_faces s (List.mem_of_mem_erase hs) e he)))
    tet_faces := by simp }

/-- Stellar subdivision changes the face counts by `(+1, +3, +2)`. -/
theorem Complex.stellar_counts (X : Complex) (t : Tri) (ht : t ∈ X.tris) (h3 : X.tets = [])
    (w : Nat) (hw : ∀ v ∈ X.verts, v < w) :
    (X.stellar t ht h3 w hw).verts.length = X.verts.length + 1 ∧
    (X.stellar t ht h3 w hw).edges.length = X.edges.length + 3 ∧
    (X.stellar t ht h3 w hw).tris.length = X.tris.length + 2 := by
  have := List.length_erase_of_mem ht
  have := List.length_pos_of_mem ht
  refine ⟨rfl, rfl, ?_⟩
  show (X.tris.erase t).length + 1 + 1 + 1 = _
  omega

/-- **Stellar subdivision of a triangle keeps the Euler characteristic.** -/
theorem Complex.stellar_chi (X : Complex) (t : Tri) (ht : t ∈ X.tris) (h3 : X.tets = [])
    (w : Nat) (hw : ∀ v ∈ X.verts, v < w) : (X.stellar t ht h3 w hw).chi = X.chi := by
  obtain ⟨h0, h1, h2⟩ := X.stellar_counts t ht h3 w hw
  have : (X.stellar t ht h3 w hw).tets.length = 0 := rfl
  have : X.tets.length = 0 := by rw [h3]; rfl
  unfold Complex.chi
  omega

/-! ## Edge subdivision -/

/-- The vertex of `t` that is not on the edge `e` (meaningful when `e` is a face of `t`). -/
def opp (t : Tri) (e : Edge) : Nat :=
  if e = (t.2.1, t.2.2) then t.1 else if e = (t.1, t.2.2) then t.2.1 else t.2.2

theorem eq_mkT_of_face {t : Tri} (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) {e : Edge}
    (he : e ∈ triFaces t) :
    t = mkT e.1 e.2 (opp t e) ∧ opp t e ≠ e.1 ∧ opp t e ≠ e.2 := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨x, y⟩ := e
  simp only [triFaces, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he h
  unfold opp mkT
  simp only [Prod.mk.injEq]
  grind

/-- The two halves of a triangle when its edge `e` is cut by the new vertex `w`. -/
def halves (w : Nat) (e : Edge) (t : Tri) : List Tri :=
  [mkT e.1 (opp t e) w, mkT e.2 (opp t e) w]

/-- Cut the edge `e` by a new vertex `w` and cut every triangle on `e` into two. -/
def Complex.subdivideEdge (X : Complex) (e : Edge) (he : e ∈ X.edges) (_h3 : X.tets = [])
    (w : Nat) (hw : ∀ v ∈ X.verts, v < w) : Complex :=
  have hwE : ∀ f ∈ X.edges, f.2 < w := fun f hf => hw _ (X.edge_right f hf)
  have hwT : ∀ s ∈ X.tris, s.2.2 < w := fun s hs =>
    hwE (s.1, s.2.2) (X.tri_faces s hs _ (by simp [triFaces]))
  have ha := X.edge_left e he
  have hb := X.edge_right e he
  have hab := X.edge_lt e he
  have hP : ∀ t ∈ X.tris.filter (fun t => decide (e ∈ triFaces t)),
      t ∈ X.tris ∧ e ∈ triFaces t := fun t ht => by simpa using ht
  have hopp : ∀ t ∈ X.tris.filter (fun t => decide (e ∈ triFaces t)),
      opp t e ∈ X.verts ∧ opp t e ≠ e.1 ∧ opp t e ≠ e.2 ∧ t = mkT e.1 e.2 (opp t e) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hP t ht
    obtain ⟨h4, h5, h6⟩ := eq_mkT_of_face (X.tri_lt t h1) h2
    refine ⟨?_, h5, h6, h4⟩
    have hf : mkE e.1 (opp t e) ∈ X.edges := X.tri_faces t h1 _ (by
      rw [h4, mem_triFaces_mkT]; exact .inr (.inl (by rw [← h4])))
    exact (mkE_ends (X.edge_left _ hf) (X.edge_right _ hf)).2
  { verts := w :: X.verts
    edges := (e.1, w) :: (e.2, w) ::
      ((X.tris.filter (fun t => decide (e ∈ triFaces t))).map (fun t => (opp t e, w))
        ++ X.edges.erase e)
    tris := (X.tris.filter (fun t => decide (e ∈ triFaces t))).flatMap (halves w e)
        ++ X.tris.filter (fun t => !decide (e ∈ triFaces t))
    tets := []
    verts_nodup := by
      rw [List.nodup_cons]
      exact ⟨fun h => Nat.lt_irrefl _ (hw w h), X.verts_nodup⟩
    edges_nodup := by
      have hn := X.edges_nodup.erase e
      have k : ∀ v, (v, w) ∉ X.edges.erase e := fun v h =>
        Nat.lt_irrefl _ (hwE _ (List.mem_of_mem_erase h))
      have hm : ((X.tris.filter (fun t => decide (e ∈ triFaces t))).map
          (fun t => ((opp t e, w) : Edge))).Nodup := by
        have hf := X.tris_nodup.filter (fun t => decide (e ∈ triFaces t))
        unfold List.Nodup at hf ⊢
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hf
        intro s t hs ht hst heq
        apply hst
        rw [(hopp s hs).2.2.2, (hopp t ht).2.2.2, (Prod.mk.inj heq).1]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
      refine ⟨?_, ?_, hm, hn, ?_⟩
      · simp only [List.mem_cons, List.mem_append, List.mem_map, not_or, not_exists, not_and]
        refine ⟨by simp; omega, fun t ht heq => (hopp t ht).2.1 (Prod.mk.inj heq).1, k _⟩
      · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and]
        exact ⟨fun t ht heq => (hopp t ht).2.2.1 (Prod.mk.inj heq).1, k _⟩
      · intro f hf g hg hfg
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
        exact k _ (by rw [hfg]; exact hg)
    edge_lt := by
      intro f hf
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hf
      rcases hf with rfl | rfl | ⟨t, ht, rfl⟩ | hf
      · exact hw _ ha
      · exact hw _ hb
      · exact hw _ (hopp t ht).1
      · exact X.edge_lt f (List.mem_of_mem_erase hf)
    edge_left := by
      intro f hf
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hf ⊢
      rcases hf with rfl | rfl | ⟨t, ht, rfl⟩ | hf
      · exact .inr ha
      · exact .inr hb
      · exact .inr (hopp t ht).1
      · exact .inr (X.edge_left f (List.mem_of_mem_erase hf))
    edge_right := by
      intro f hf
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hf ⊢
      rcases hf with rfl | rfl | ⟨t, ht, rfl⟩ | hf
      · exact .inl rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (X.edge_right f (List.mem_of_mem_erase hf))
    tris_nodup := by
      have key : ∀ t ∈ X.tris.filter (fun t => decide (e ∈ triFaces t)), ∀ s ∈ halves w e t,
          s.2.2 = w ∧ ((s.1 = e.1 ∧ s.2.1 = opp t e) ∨ (s.1 = opp t e ∧ s.2.1 = e.1) ∨
            (s.1 = e.2 ∧ s.2.1 = opp t e) ∨ (s.1 = opp t e ∧ s.2.1 = e.2)) := by
        intro t ht s hs
        obtain ⟨h1, h2, h3, _⟩ := hopp t ht
        have := hw _ h1; have := hw _ ha; have := hw _ hb
        simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> unfold mkT <;> grind
      rw [List.nodup_append]
      refine ⟨?_, X.tris_nodup.filter _, ?_⟩
      · have hf := X.tris_nodup.filter (fun t => decide (e ∈ triFaces t))
        rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
        constructor
        · intro t ht
          obtain ⟨h1, h2, h3, _⟩ := hopp t ht
          have := hw _ h1; have := hw _ ha; have := hw _ hb
          simp only [halves, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
          unfold mkT; grind
        · refine List.Pairwise.imp_of_mem ?_ hf
          intro s t hs ht hst x hx y hy hxy
          have h1 := key s hs x hx
          have h2 := key t ht y hy
          subst hxy
          apply hst
          have h5 := hopp s hs
          have h6 := hopp t ht
          have : opp s e = opp t e := by grind
          rw [h5.2.2.2, h6.2.2.2, this]
      · intro s hs t ht hst
        obtain ⟨u, hu, hs⟩ := List.mem_flatMap.1 hs
        have h1 := (key u hu s hs).1
        have h2 := hwT t (List.mem_filter.1 ht |>.1)
        rw [← hst, h1] at h2
        exact Nat.lt_irrefl _ h2
    tets_nodup := by simp
    tri_lt := by
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
        obtain ⟨h1, h2, h3, _⟩ := hopp t ht
        have := hw _ h1; have := hw _ ha; have := hw _ hb
        simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact mkT_lt (by omega) (by omega) (by omega)
        · exact mkT_lt (by omega) (by omega) (by omega)
      · exact X.tri_lt s (List.mem_filter.1 hs |>.1)
    tet_lt := by simp
    tri_faces := by
      intro s hs f hf
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
        obtain ⟨h1, h2, h3, h4⟩ := hopp t ht
        have := hw _ h1; have hwa := hw _ ha; have hwb := hw _ hb
        have hts := hP t ht
        have hsub : ∀ v, v = e.1 ∨ v = e.2 → mkE v (opp t e) ∈ X.edges.erase e := by
          intro v hv
          rw [X.edges_nodup.mem_erase_iff]
          constructor
          · intro heq
            have : e.1 = (mkE v (opp t e)).1 ∧ e.2 = (mkE v (opp t e)).2 := by rw [heq]; simp
            unfold mkE at this
            grind
          · apply X.tri_faces t hts.1
            rw [h4, mem_triFaces_mkT, ← h4]
            rcases hv with rfl | rfl
            · exact .inr (.inl rfl)
            · exact .inr (.inr rfl)
        have e1 : ∀ v, v < w → mkE v w = (v, w) := fun v hv => by simp [mkE, hv]
        simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · rw [mem_triFaces_mkT] at hf
          rcases hf with rfl | rfl | rfl
          · exact .inr (.inr (.inr (hsub _ (.inl rfl))))
          · exact .inl (e1 _ hwa)
          · exact .inr (.inr (.inl ⟨t, ht, (e1 _ (by omega)).symm⟩))
        · rw [mem_triFaces_mkT] at hf
          rcases hf with rfl | rfl | rfl
          · exact .inr (.inr (.inr (hsub _ (.inr rfl))))
          · exact .inr (.inl (e1 _ hwb))
          · exact .inr (.inr (.inl ⟨t, ht, (e1 _ (by omega)).symm⟩))
      · refine .inr (.inr (.inr ?_))
        rw [List.mem_filter] at hs
        rw [X.edges_nodup.mem_erase_iff]
        refine ⟨fun h => ?_, X.tri_faces s hs.1 f hf⟩
        subst h
        simp [hf] at hs
    tet_faces := by simp }

theorem length_flatMap_two {α β : Type} (L : List α) (g : α → List β)
    (h : ∀ a ∈ L, (g a).length = 2) : (L.flatMap g).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      ih (fun b hb => h b (by simp [hb])), List.length_cons]
    omega

theorem length_filter_add_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun a => !p a)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases h : p a <;> simp [h] <;> omega

/-- If the edge lies in `k` triangles, subdivision changes the counts by `(+1, +1+k, +k)`. -/
theorem Complex.subdivideEdge_counts (X : Complex) (e : Edge) (he : e ∈ X.edges)
    (h3 : X.tets = []) (w : Nat) (hw : ∀ v ∈ X.verts, v < w) :
    (X.subdivideEdge e he h3 w hw).verts.length = X.verts.length + 1 ∧
    (X.subdivideEdge e he h3 w hw).edges.length
      = X.edges.length + 1 + (X.tris.filter (fun t => decide (e ∈ triFaces t))).length ∧
    (X.subdivideEdge e he h3 w hw).tris.length
      = X.tris.length + (X.tris.filter (fun t => decide (e ∈ triFaces t))).length := by
  have h1 := List.length_erase_of_mem he
  have h2 := List.length_pos_of_mem he
  have h4 := length_filter_add_not X.tris (fun t => decide (e ∈ triFaces t))
  have h5 := length_flatMap_two (X.tris.filter (fun t => decide (e ∈ triFaces t))) (halves w e)
    (fun _ _ => rfl)
  refine ⟨rfl, ?_, ?_⟩
  · show (_ ++ X.edges.erase e).length + 1 + 1 = _
    rw [List.length_append, List.length_map]
    omega
  · show (_ ++ X.tris.filter _).length = _
    rw [List.length_append]
    omega

/-- **Edge subdivision keeps the Euler characteristic**, in a graph and in a 2-complex. -/
theorem Complex.subdivideEdge_chi (X : Complex) (e : Edge) (he : e ∈ X.edges)
    (h3 : X.tets = []) (w : Nat) (hw : ∀ v ∈ X.verts, v < w) :
    (X.subdivideEdge e he h3 w hw).chi = X.chi := by
  obtain ⟨h0, h1, h2⟩ := X.subdivideEdge_counts e he h3 w hw
  have : (X.subdivideEdge e he h3 w hw).tets.length = 0 := rfl
  have : X.tets.length = 0 := by rw [h3]; rfl
  unfold Complex.chi
  omega

/-- In a graph, cutting an edge adds one vertex and one edge. -/
theorem Graph.subdivideEdge_counts (G : Graph) (e : Edge) (he : e ∈ G.edges) (w : Nat)
    (hw : ∀ v ∈ G.verts, v < w) :
    (G.toComplex.subdivideEdge e he rfl w hw).verts.length = G.verts.length + 1 ∧
    (G.toComplex.subdivideEdge e he rfl w hw).edges.length = G.edges.length + 1 ∧
    (G.toComplex.subdivideEdge e he rfl w hw).tris = [] := by
  obtain ⟨h0, h1, _⟩ := G.toComplex.subdivideEdge_counts e he rfl w hw
  exact ⟨h0, h1, rfl⟩

/-! ## Edge flips -/

/-- Two triangles `abc` and `abd` on a common edge `ab` that lies in no further triangle, with
`cd` not yet an edge. -/
structure FlipData (X : Complex) (a b c d : Nat) : Prop where
  no_tets : X.tets = []
  distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  left : mkT a b c ∈ X.tris
  right : mkT a b d ∈ X.tris
  only : ∀ t ∈ X.tris, mkE a b ∈ triFaces t → t = mkT a b c ∨ t = mkT a b d
  fresh : mkE c d ∉ X.edges

theorem mkT_ne_of_ne {a b c d : Nat} (h : c ≠ d) : mkT a b c ≠ mkT a b d := by
  unfold mkT; grind

theorem mkT_ne_of_ne_left {a b c d : Nat} (hab : a ≠ b) : mkT a c d ≠ mkT b c d := by
  unfold mkT; grind

theorem mkE_inj {a b c d : Nat} (h : mkE a b = mkE c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkE at h; grind

/-- Replace the diagonal `ab` of the square `acbd` by the diagonal `cd`. -/
def Complex.flip (X : Complex) (a b c d : Nat) (F : FlipData X a b c d) : Complex :=
  have he : mkE a b ∈ X.edges := X.tri_faces _ F.left _ (by rw [mem_triFaces_mkT]; exact .inl rfl)
  have hac := X.tri_faces _ F.left (mkE a c) (by rw [mem_triFaces_mkT]; exact .inr (.inl rfl))
  have hbc := X.tri_faces _ F.left (mkE b c) (by rw [mem_triFaces_mkT]; exact .inr (.inr rfl))
  have had := X.tri_faces _ F.right (mkE a d) (by rw [mem_triFaces_mkT]; exact .inr (.inl rfl))
  have hbd := X.tri_faces _ F.right (mkE b d) (by rw [mem_triFaces_mkT]; exact .inr (.inr rfl))
  have hD := F.distinct
  have hn1 := X.tris_nodup.erase (mkT a b c)
  have hmem : ∀ t, t ∈ (X.tris.erase (mkT a b c)).erase (mkT a b d) →
      t ∈ X.tris ∧ mkE a b ∉ triFaces t := by
    intro t ht
    rw [hn1.mem_erase_iff, X.tris_nodup.mem_erase_iff] at ht
    refine ⟨ht.2.2, fun h => ?_⟩
    rcases F.only t ht.2.2 h with h | h
    · exact ht.2.1 h
    · exact ht.1 h
  have hends : ∀ x y, x ≠ y → mkE x y ∈ X.edges → x ∈ X.verts ∧ y ∈ X.verts := by
    intro x y _ h
    exact mkE_ends (X.edge_left _ h) (X.edge_right _ h)
  have hcV := (hends a c hD.2.1 hac).2
  have hdV := (hends a d hD.2.2.1 had).2
  { verts := X.verts
    edges := mkE c d :: X.edges.erase (mkE a b)
    tris := mkT a c d :: mkT b c d :: (X.tris.erase (mkT a b c)).erase (mkT a b d)
    tets := []
    verts_nodup := X.verts_nodup
    edges_nodup := by
      rw [List.nodup_cons]
      exact ⟨fun h => F.fresh (List.mem_of_mem_erase h), X.edges_nodup.erase _⟩
    edge_lt := by
      intro e h
      rcases List.mem_cons.1 h with rfl | h
      · exact mkE_lt hD.2.2.2.2.2
      · exact X.edge_lt e (List.mem_of_mem_erase h)
    edge_left := by
      intro e h
      rcases List.mem_cons.1 h with rfl | h
      · unfold mkE; split <;> assumption
      · exact X.edge_left e (List.mem_of_mem_erase h)
    edge_right := by
      intro e h
      rcases List.mem_cons.1 h with rfl | h
      · unfold mkE; split <;> assumption
      · exact X.edge_right e (List.mem_of_mem_erase h)
    tris_nodup := by
      have k : ∀ x, mkT x c d ∉ (X.tris.erase (mkT a b c)).erase (mkT a b d) := fun x h =>
        F.fresh (X.tri_faces _ (hmem _ h).1 _ (by rw [mem_triFaces_mkT]; exact .inr (.inr rfl)))
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨mkT_ne_of_ne_left hD.1, k a⟩,
        k b, hn1.erase _⟩
    tets_nodup := by simp
    tri_lt := by
      intro t h
      rcases List.mem_cons.1 h with rfl | h
      · exact mkT_lt hD.2.1 hD.2.2.1 hD.2.2.2.2.2
      · rcases List.mem_cons.1 h with rfl | h
        · exact mkT_lt hD.2.2.2.1 hD.2.2.2.2.1 hD.2.2.2.2.2
        · exact X.tri_lt t (hmem t h).1
    tet_lt := by simp
    tri_faces := by
      have keep : ∀ x y, mkE x y ∈ X.edges → ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
          mkE x y ∈ mkE c d :: X.edges.erase (mkE a b) := by
        intro x y h1 h2
        apply List.mem_cons_of_mem
        rw [X.edges_nodup.mem_erase_iff]
        exact ⟨fun h => h2 (mkE_inj h), h1⟩
      intro t h e hf
      rcases List.mem_cons.1 h with rfl | h
      · rw [mem_triFaces_mkT] at hf
        rcases hf with rfl | rfl | rfl
        · exact keep _ _ hac (by omega)
        · exact keep _ _ had (by omega)
        · exact List.mem_cons_self
      · rcases List.mem_cons.1 h with rfl | h
        · rw [mem_triFaces_mkT] at hf
          rcases hf with rfl | rfl | rfl
          · exact keep _ _ hbc (by omega)
          · exact keep _ _ hbd (by omega)
          · exact List.mem_cons_self
        · apply List.mem_cons_of_mem
          rw [X.edges_nodup.mem_erase_iff]
          exact ⟨fun heq => (hmem t h).2 (heq ▸ hf), X.tri_faces t (hmem t h).1 e hf⟩
    tet_faces := by simp }

/-- An edge flip changes none of the face counts. -/
theorem Complex.flip_counts (X : Complex) (a b c d : Nat) (F : FlipData X a b c d) :
    (X.flip a b c d F).verts.length = X.verts.length ∧
    (X.flip a b c d F).edges.length = X.edges.length ∧
    (X.flip a b c d F).tris.length = X.tris.length := by
  have he : mkE a b ∈ X.edges := X.tri_faces _ F.left _ (by rw [mem_triFaces_mkT]; exact .inl rfl)
  have h1 := List.length_erase_of_mem he
  have h2 := List.length_pos_of_mem he
  have h3 := List.length_erase_of_mem F.left
  have h4 : mkT a b d ∈ X.tris.erase (mkT a b c) := by
    rw [X.tris_nodup.mem_erase_iff]
    have hD := F.distinct
    exact ⟨(mkT_ne_of_ne hD.2.2.2.2.2).symm,
      F.right⟩
  have h5 := List.length_erase_of_mem h4
  have h6 := List.length_pos_of_mem h4
  refine ⟨rfl, ?_, ?_⟩
  · show (X.edges.erase _).length + 1 = _
    omega
  · show ((X.tris.erase _).erase _).length + 1 + 1 = _
    omega

/-- **An edge flip keeps the Euler characteristic.** -/
theorem Complex.flip_chi (X : Complex) (a b c d : Nat) (F : FlipData X a b c d) :
    (X.flip a b c d F).chi = X.chi := by
  obtain ⟨h0, h1, h2⟩ := X.flip_counts a b c d F
  have : (X.flip a b c d F).tets.length = 0 := rfl
  have : X.tets.length = 0 := by rw [F.no_tets]; rfl
  unfold Complex.chi
  omega

/-- The alternating Betti sum is unchanged by all three moves, over every field. -/
theorem Complex.betti_sum_eq_of_chi_eq {K : Type} [Field K] {X Y : Complex}
    (h : X.chi = Y.chi) :
    (X.betti0 K : Int) - X.betti1 K + X.betti2 K - X.betti3 K
      = (Y.betti0 K : Int) - Y.betti1 K + Y.betti2 K - Y.betti3 K := by
  rw [← X.euler_poincare, ← Y.euler_poincare, h]

end SimplicialTopology
