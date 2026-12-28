import SimplicialTopology.Checker

/-!
# Every accepted certificate proves its claim

`Claim c` spells out what a certificate says about actual complexes, surfaces
and graphs. `check_sound` derives it from acceptance.
-/

namespace SimplicialTopology

open Lean.Grind (Field)

/-! ## Reading lemmas -/

theorem all_iff {α : Type} {L : List α} {p : α → Bool} : L.all p = true ↔ ∀ a ∈ L, p a = true :=
  List.all_eq_true

theorem checkGraph_none {v : List Nat} {e : List Edge} {k : Option Fault}
    (h : checkGraph v e k = none) : (∃ G : Graph, G.verts = v ∧ G.edges = e) ∧ k = none := by
  unfold checkGraph at h
  simp only [need_none, all_iff, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨⟨v, e, nodupB_sound h1, nodupB_sound h3, h2, fun x hx => (h4 x hx).1,
    fun x hx => (h4 x hx).2⟩, rfl, rfl⟩, h5⟩

/-- The complex has exactly the listed simplices. -/
def Encodes (r : Raw) (X : Complex) : Prop :=
  X.verts = r.verts ∧ X.edges = r.edges ∧ X.tris = r.tris ∧ X.tets = r.tets

theorem checkRaw_none {r : Raw} {k : Option Fault} (h : checkRaw r k = none) :
    (∃ X : Complex, Encodes r X) ∧ k = none := by
  unfold checkRaw at h
  obtain ⟨⟨G, hv, he⟩, h⟩ := checkGraph_none h
  simp only [need_none, all_iff, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  let X : Complex :=
    { toGraph := G
      tris := r.tris
      tets := r.tets
      tris_nodup := nodupB_sound h2
      tets_nodup := nodupB_sound h5
      tri_lt := h1
      tet_lt := h4
      tri_faces := by rw [he]; exact h3
      tet_faces := h6 }
  exact ⟨⟨X, hv, he, rfl, rfl⟩, h7⟩

theorem withRaw_none {v e t q : List Int} {k : Raw → Option Fault}
    (h : withRaw v e t q k = none) :
    (∃ X : Complex, Encodes (decode v e t q) X) ∧ k (decode v e t q) = none := by
  unfold withRaw at h
  rw [need_none, need_none] at h
  exact checkRaw_none h.2.2

section Coefficients

variable {σ : Type} [DecidableEq σ]

theorem coefOf_cons_ne {a s : σ} {L : List σ} {c : Int} {cs : List Int} (h : s ≠ a) :
    coefOf (a :: L) (c :: cs) s = coefOf L cs s := by simp [coefOf, h]

theorem coefOf_not_mem : ∀ {L : List σ} {cs : List Int} {s : σ}, s ∉ L → coefOf L cs s = 0
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: L, c :: cs, s, h => by
    rw [List.mem_cons, not_or] at h
    rw [coefOf_cons_ne h.1]; exact coefOf_not_mem h.2

theorem zipSum_eq (f : σ → Int) : ∀ {L : List σ} {cs : List Int}, L.Nodup →
    zipSum f L cs = lsum L (fun s => coefOf L cs s * f s)
  | [], _, _ => rfl
  | a :: L, [], _ => by
    show (0 : Int) = _
    exact (lsum_eq_zero (fun s _ => Int.zero_mul _)).symm
  | a :: L, c :: cs, h => by
    rw [List.nodup_cons] at h
    have h1 : lsum L (fun s => coefOf (a :: L) (c :: cs) s * f s)
        = lsum L (fun s => coefOf L cs s * f s) :=
      lsum_congr (fun s hs => by rw [coefOf_cons_ne (fun h' => h.1 (by rw [← h']; exact hs))])
    have h2 : coefOf (a :: L) (c :: cs) a = c := by simp [coefOf]
    rw [lsum_cons, h1, h2, ← zipSum_eq f h.2]
    show (if c = 0 then zipSum f L cs else c * f a + zipSum f L cs) = _
    by_cases hc : c = 0
    · rw [ite_eq_left hc, hc, Int.zero_mul, Int.zero_add]
    · rw [ite_eq_right hc]

theorem matchesB_sound {f : σ → Int} : ∀ {L : List σ} {cs : List Int}, L.Nodup →
    matchesB f L cs = true → ∀ s ∈ L, f s = coefOf L cs s
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp [matchesB] at h
  | a :: L, c :: cs, hn, h => by
    rw [List.nodup_cons] at hn
    rw [matchesB, Bool.and_eq_true, beq_iff_eq] at h
    intro s hs
    by_cases hsa : s = a
    · subst hsa; rw [h.1]; simp [coefOf]
    · rw [coefOf_cons_ne hsa]
      exact matchesB_sound hn.2 h.2 s ((List.mem_cons.1 hs).resolve_left hsa)

omit [DecidableEq σ] in
theorem pick_sound {L : List σ} : ∀ {is : List Int} {r : List σ}, pick L is = some r →
    ∀ a ∈ r, a ∈ L
  | [], r, h => by
    have : r = [] := (Option.some.inj h).symm
    subst this; simp
  | .negSucc _ :: _, _, h => by simp [pick] at h
  | .ofNat n :: is, r, h => by
    unfold pick at h
    simp only at h
    match h1 : L[n]?, h2 : pick L is with
    | some a, some r2 =>
      rw [h1, h2] at h
      have : r = a :: r2 := (Option.some.inj h).symm
      subst this
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact List.mem_of_getElem? h1
      · exact pick_sound h2 b hb
    | none, _ => rw [h1] at h; simp at h
    | some _, none => rw [h1, h2] at h; simp at h

omit [DecidableEq σ] in
theorem readRows_sound {τ : Type} {L : List σ} {N : List τ} {k : Int} :
    ∀ {rows : List (List Int)} {A : List (List σ × τ)}, readRows L N k rows = some A →
      ∀ w ∈ A, ∀ a ∈ w.1, a ∈ L
  | [], A, h => by
    have : A = [] := (Option.some.inj h).symm
    subst this; simp
  | [] :: rows, A, h => readRows_sound (rows := rows) h
  | [_] :: rows, A, h => readRows_sound (rows := rows) h
  | (j :: p :: is) :: rows, A, h => by
    unfold readRows at h
    by_cases hj : j = k
    · rw [ite_eq_left hj] at h
      match h1 : pick N [p], h2 : pick L is, h3 : readRows L N k rows with
      | some [y], some c, some r =>
        rw [h1, h2, h3] at h
        have : A = (c, y) :: r := (Option.some.inj h).symm
        subst this
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact pick_sound h2
        · exact readRows_sound h3 w hw
      | none, _, _ => rw [h1] at h; simp at h
      | some [], _, _ => rw [h1] at h; simp at h
      | some (_ :: _ :: _), _, _ => rw [h1] at h; simp at h
      | some [_], none, _ => rw [h1, h2] at h; simp at h
      | some [_], some _, none => rw [h1, h2, h3] at h; simp at h
    · rw [ite_eq_right hj] at h
      exact readRows_sound (rows := rows) h

/-- An accepted rank certificate hands the true rank on. -/
theorem checkRank_none {τ : Type} {inc : σ → τ → F2} {L : List σ} {N : List τ} {i j : Int}
    {rows : List (List Int)} {f : Fault} {k : Nat → Option Fault} (hL : L.Nodup)
    (hN : ∀ s ∈ L, ∀ t, t ∉ N → inc s t = 0) (h : checkRank inc L N i j rows f k = none) :
    k (rankOn F2 (fun (z : σ → F2) (t : τ) => lsum L (fun s => z s * inc s t)) L) = none := by
  unfold checkRank at h
  match h1 : readRows L N i rows, h2 : readRows L L j rows with
  | some A, some B =>
    rw [h1, h2] at h
    simp only [need_none, beq_iff_eq] at h
    rw [rankB_sound hL hN (readRows_sound h1) (readRows_sound h2) h.2.1 h.1]
    exact h.2.2
  | none, _ => rw [h1] at h; simp at h
  | some _, none => rw [h1, h2] at h; simp at h

end Coefficients

/-! ## Claims -/

/-- What a certificate says. -/
def Claim : Cert → Prop
  | (0, [v, e, t, q, c3, b2, c2, b1]) => ∃ X : Complex, Encodes (decode v e t q) X ∧
      (∀ f, bd3 X.tets (coefOf X.tets c3) f = coefOf X.tris b2 f) ∧
      (∀ f, bd2 X.tris (coefOf X.tris c2) f = coefOf X.edges b1 f) ∧
      (∀ f, bd2 X.tris (coefOf X.tris b2) f = 0) ∧ ∀ u, bd1 X.edges (coefOf X.edges b1) u = 0
  | (1, v :: e :: t :: q :: claim :: _) => ∃ X : Complex, Encodes (decode v e t q) X ∧
      claim = [X.chi, (X.betti0 F2 : Int), (X.betti1 F2 : Int), (X.betti2 F2 : Int),
        (X.betti3 F2 : Int)]
  | (2, [v, e, t, q, s01, s12, s02, cols, count]) => ∃ T : Region,
      Encodes (decode v e t q) T.toComplex ∧ T.side01 = s01.map Int.toNat ∧
      T.side12 = s12.map Int.toNat ∧ T.side02 = s02.map Int.toNat ∧
      IsSperner T (colourOf T.verts cols) ∧
      count = [((T.tris.countP (isRainbow (colourOf T.verts cols)) : Nat) : Int)] ∧
      T.tris.countP (isRainbow (colourOf T.verts cols)) % 2 = 1
  | (3, [v, e, t, q, signs]) => ∃ S : ClosedSurface, Encodes (decode v e t q) S.toComplex ∧
      S.Connected ∧ S.IsManifold ∧
      ((∀ u ∈ S.tris, coefOf S.tris signs u = 1 ∨ coefOf S.tris signs u = -1) ∧
        ∀ f, bd2 S.tris (coefOf S.tris signs) f = 0) ∧ S.Orientable ∧ S.TorsionFree ∧
      ∀ (K : Type) [Field K], S.betti0 K = 1 ∧ (S.betti1 K : Int) = 2 - S.chi ∧ S.betti2 K = 1
  | (4, [v, e, t, q, _, half]) => ∃ S : ClosedSurface, Encodes (decode v e t q) S.toComplex ∧
      S.Connected ∧ S.IsManifold ∧ ¬ S.Orientable ∧
      (S.IsCycle1 (coefOf S.edges half) ∧ ¬ S.IsBoundary1 (coefOf S.edges half) ∧
        S.IsBoundary1 (fun f => 2 * coefOf S.edges half f)) ∧ S.TorsionZ2 ∧
      S.betti0 Rat = 1 ∧ (S.betti1 Rat : Int) = 1 - S.chi ∧ S.betti2 Rat = 0
  | (5, [v, e, _, _, _]) => ∃ G : Graph, G.verts = v.map Int.toNat ∧
      G.edges = pairUp (e.map Int.toNat) ∧ ¬ G.Planar
  | _ => False

/-! ## Soundness, kind by kind -/

theorem checkChain_sound {X : Complex} {c3 b2 c2 b1 : List Int}
    (h : checkChain ⟨X.verts, X.edges, X.tris, X.tets⟩ c3 b2 c2 b1 = none) :
    (∀ f, bd3 X.tets (coefOf X.tets c3) f = coefOf X.tris b2 f) ∧
      (∀ f, bd2 X.tris (coefOf X.tris c2) f = coefOf X.edges b1 f) ∧
      (∀ f, bd2 X.tris (coefOf X.tris b2) f = 0) ∧
      ∀ u, bd1 X.edges (coefOf X.edges b1) u = 0 := by
  unfold checkChain at h
  simp only [need_none] at h
  obtain ⟨_, h1, h2, _⟩ := h
  have k1 : ∀ f, bd3 X.tets (coefOf X.tets c3) f = coefOf X.tris b2 f := by
    intro f
    by_cases hf : f ∈ X.tris
    · rw [← matchesB_sound X.tris_nodup h1 f hf]
      exact (zipSum_eq _ X.tets_nodup).symm
    · rw [bd3_supported X _ f hf, coefOf_not_mem hf]
  have k2 : ∀ f, bd2 X.tris (coefOf X.tris c2) f = coefOf X.edges b1 f := by
    intro f
    by_cases hf : f ∈ X.edges
    · rw [← matchesB_sound X.edges_nodup h2 f hf]
      exact (zipSum_eq _ X.tris_nodup).symm
    · rw [bd2_supported X _ f hf, coefOf_not_mem hf]
  refine ⟨k1, k2, fun f => ?_, fun u => ?_⟩
  · rw [← funext k1]; exact X.bd2_bd3_int _ f
  · rw [← funext k2]; exact X.bd1_bd2_int _ u

theorem inc1_eq_zero (X : Complex) : ∀ s ∈ X.edges, ∀ t, t ∉ X.verts → (inc1 s t : F2) = 0 := by
  intro s hs t ht
  unfold inc1
  rw [ind_ne (fun h => ht (by rw [h]; exact X.edge_right s hs)),
    ind_ne (fun h => ht (by rw [h]; exact X.edge_left s hs))]
  decide

theorem checkEuler_sound {X : Complex} {claim : List Int} {rows : List (List Int)}
    (h : checkEuler ⟨X.verts, X.edges, X.tris, X.tets⟩ claim rows = none) :
    claim = [X.chi, (X.betti0 F2 : Int), (X.betti1 F2 : Int), (X.betti2 F2 : Int),
      (X.betti3 F2 : Int)] := by
  unfold checkEuler at h
  rw [need_none, need_none] at h
  have h := h.2.2
  have h := checkRank_none X.edges_nodup (inc1_eq_zero X) h
  have h := checkRank_none X.tris_nodup
    (fun s hs t ht => inc2_eq_zero (fun h => ht (X.tri_faces s hs t h))) h
  have h := checkRank_none X.tets_nodup
    (fun s hs t ht => inc3_eq_zero (fun h => ht (X.tet_faces s hs t h))) h
  simp only [need_none, beq_iff_eq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  have c0 : X.betti0 F2 + rankOn F2 (fun (z : Edge → F2) (t : Nat) =>
      lsum X.edges (fun s => z s * inc1 s t)) X.edges = X.verts.length := X.count0
  have c1 : rankOn F2 (fun (z : Tri → F2) (t : Edge) => lsum X.tris (fun s => z s * inc2 s t))
      X.tris + X.betti1 F2 + rankOn F2 (fun (z : Edge → F2) (t : Nat) =>
      lsum X.edges (fun s => z s * inc1 s t)) X.edges = X.edges.length := X.count1
  have c2 : rankOn F2 (fun (z : Tet → F2) (t : Tri) => lsum X.tets (fun s => z s * inc3 s t))
      X.tets + X.betti2 F2 + rankOn F2 (fun (z : Tri → F2) (t : Edge) =>
      lsum X.tris (fun s => z s * inc2 s t)) X.tris = X.tris.length := X.count2
  have c3 : X.betti3 F2 + rankOn F2 (fun (z : Tet → F2) (t : Tri) =>
      lsum X.tets (fun s => z s * inc3 s t)) X.tets = X.tets.length := X.count3
  generalize rankOn F2 (fun (z : Edge → F2) (t : Nat) =>
    lsum X.edges (fun s => z s * inc1 s t)) X.edges = r1 at h2 c0 c1
  generalize rankOn F2 (fun (z : Tri → F2) (t : Edge) =>
    lsum X.tris (fun s => z s * inc2 s t)) X.tris = r2 at h2 c1 c2
  generalize rankOn F2 (fun (z : Tet → F2) (t : Tri) =>
    lsum X.tets (fun s => z s * inc3 s t)) X.tets = r3 at h2 c2 c3
  match claim, h1, h2 with
  | a :: rest, h1, h2 =>
    have h1 : a = X.chi := Option.some.inj h1
    have h2 : rest = _ := h2
    rw [h1, h2]
    have e0 : (X.verts.length : Int) - r1 = X.betti0 F2 := by omega
    have e1 : (X.edges.length : Int) - r1 - r2 = X.betti1 F2 := by omega
    have e2 : (X.tris.length : Int) - r2 - r3 = X.betti2 F2 := by omega
    have e3 : (X.tets.length : Int) - r3 = X.betti3 F2 := by omega
    rw [← e0, ← e1, ← e2, ← e3]

theorem checkSperner_sound {X : Complex} {s01 s12 s02 cols count : List Int}
    (h : checkSperner ⟨X.verts, X.edges, X.tris, X.tets⟩ s01 s12 s02 cols count = none) :
    ∃ T : Region, T.toComplex = X ∧ T.side01 = s01.map Int.toNat ∧
      T.side12 = s12.map Int.toNat ∧ T.side02 = s02.map Int.toNat ∧
      IsSperner T (colourOf T.verts cols) ∧
      count = [((T.tris.countP (isRainbow (colourOf T.verts cols)) : Nat) : Int)] ∧
      T.tris.countP (isRainbow (colourOf T.verts cols)) % 2 = 1 := by
  unfold checkSperner at h
  simp only [need_none, Bool.and_eq_true, all_iff, beq_iff_eq, bne_iff_ne, Bool.or_eq_true,
    List.contains_iff_mem, List.isEmpty_iff, and_true] at h
  obtain ⟨h1, _, _, ⟨h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9⟩, h10, _, ⟨h11, h12, h13⟩, h14⟩ := h
  obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨p1, hp1⟩ := Option.isSome_iff_exists.1 h4
  have hne : s02.map Int.toNat ≠ [] := by
    intro h; rw [h] at h6; simp at h6
  let T : Region :=
    { toComplex := X
      no_tets := h1
      p0 := p0
      p1 := p1
      p2 := (s02.map Int.toNat).getLast hne
      side01 := s01.map Int.toNat
      side12 := s12.map Int.toNat
      side02 := s02.map Int.toNat
      head01 := hp0
      last01 := h5.trans hp1
      head12 := hp1
      last12 := h7.trans (List.getLast?_eq_some_getLast hne)
      head02 := h3.symm.trans hp0
      last02 := List.getLast?_eq_some_getLast hne
      bdry_nodup := nodupB_sound h8
      bdry_mem := fun e he => (h9 e he).1
      bdry_one := fun e he => (h9 e he).2
      inner_two := fun e he hn => (h10 e he).resolve_left hn }
  have hs : IsSperner T (colourOf T.verts cols) := ⟨h11, h12, h13⟩
  exact ⟨T, rfl, rfl, rfl, rfl, hs, h14, sperner_2d T _ hs⟩

theorem checkSurface_none {X : Complex} {k : Option Fault}
    (h : checkSurface ⟨X.verts, X.edges, X.tris, X.tets⟩ k = none) :
    (∃ S : ClosedSurface, S.toComplex = X ∧ S.Connected ∧ S.IsManifold) ∧ k = none := by
  unfold checkSurface at h
  rw [need_none, need_none, need_none, need_none] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let S : ClosedSurface :=
    { toComplex := X
      no_tets := List.isEmpty_iff.1 h1
      two := fun e he => beq_iff_eq.1 (all_iff.1 h2 e he) }
  exact ⟨⟨S, rfl, connectedB_sound S h3, ringB_sound S h4⟩, h5⟩

theorem mem_coefOf {σ : Type} [DecidableEq σ] : ∀ {L : List σ} {cs : List Int},
    cs.length = L.length → ∀ s ∈ L, coefOf L cs s ∈ cs
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: L, c :: cs, h => by
    intro s hs
    by_cases hsa : s = a
    · subst hsa; simp [coefOf]
    · rw [coefOf_cons_ne hsa]
      exact List.mem_cons_of_mem _
        (mem_coefOf (by simpa using h) s ((List.mem_cons.1 hs).resolve_left hsa))

theorem checkOrientable_sound {X : Complex} {signs : List Int}
    (h : checkOrientable ⟨X.verts, X.edges, X.tris, X.tets⟩ signs = none) :
    ∃ S : ClosedSurface, S.toComplex = X ∧ S.Connected ∧ S.IsManifold ∧
      (∀ u ∈ S.tris, coefOf S.tris signs u = 1 ∨ coefOf S.tris signs u = -1) ∧
      ∀ f, bd2 S.tris (coefOf S.tris signs) f = 0 := by
  unfold checkOrientable at h
  obtain ⟨⟨S, rfl, hc, hm⟩, h⟩ := checkSurface_none h
  simp only [need_none, all_iff, beq_iff_eq, Bool.or_eq_true, and_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨S, rfl, hc, hm, fun u hu => h2 _ (mem_coefOf h1 u hu), fun f => ?_⟩
  by_cases hf : f ∈ S.edges
  · rw [← h3 f hf]; exact (zipSum_eq _ S.tris_nodup).symm
  · exact bd2_supported S.toComplex _ f hf

theorem coefOf_double {σ : Type} [DecidableEq σ] : ∀ (L : List σ) (cs : List Int) (s : σ),
    coefOf L (cs.map (fun c => 2 * c)) s = 2 * coefOf L cs s
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: L, c :: cs, s => by
    by_cases h : s = a
    · simp [coefOf, h]
    · rw [List.map_cons, coefOf_cons_ne h, coefOf_cons_ne h]; exact coefOf_double L cs s

theorem checkNonorientable_sound {X : Complex} {walk half : List Int}
    (h : checkNonorientable ⟨X.verts, X.edges, X.tris, X.tets⟩ walk half = none) :
    ∃ S : ClosedSurface, S.toComplex = X ∧ S.Connected ∧ S.IsManifold ∧ ¬ S.Orientable ∧
      halfBoundary S.toComplex = coefOf S.edges half := by
  unfold checkNonorientable at h
  obtain ⟨⟨S, rfl, hc, hm⟩, h⟩ := checkSurface_none h
  rw [need_none] at h
  obtain ⟨_, h⟩ := h
  simp only at h
  match hw : pick S.tris walk with
  | none => rw [hw] at h; simp at h
  | some w =>
    rw [hw] at h
    simp only [need_none, and_true] at h
    refine ⟨S, rfl, hc, hm, reversingB_sound S h.1, funext fun e => ?_⟩
    by_cases he : e ∈ S.edges
    · have h1 := matchesB_sound S.edges_nodup h.2 e he
      rw [coefOf_double] at h1
      have h2 := S.two_half e
      have h3 : bd2 S.tris (fun _ => (1 : Int)) e = lsum S.tris (fun t => inc2 t e) :=
        lsum_congr (fun t _ => Int.one_mul _)
      omega
    · rw [S.half_cycle.1 e he, coefOf_not_mem he]

theorem checkPlanar_sound {G H : Graph} {g : List Int}
    (h : checkPlanar G.verts G.edges H.verts H.edges g = none) : ¬ G.Planar := by
  unfold checkPlanar at h
  rw [need_none, need_none] at h
  obtain ⟨_, h1, h2⟩ := h
  have hsub : ∀ e ∈ H.edges, e ∈ G.edges := fun e he => List.contains_iff_mem.1 (all_iff.1 h1 e he)
  refine not_planar_of_subgraph hsub (fun hH => ?_)
  split at h2
  · simp only [need_none, Bool.and_eq_true, decide_eq_true_eq, and_true] at h2
    have := hH.edges_le h2.1
    omega
  · simp only [need_none, Bool.and_eq_true, decide_eq_true_eq, and_true] at h2
    have := hH.edges_le_triangleFree (triangleFreeB_sound H h2.1) h2.2.1
    omega
  · simp at h2

theorem encodes_eq {r : Raw} {X : Complex} (h : Encodes r X) :
    r = ⟨X.verts, X.edges, X.tris, X.tets⟩ := by
  obtain ⟨v, e, t, q⟩ := r
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- **Soundness of the checker.** Every accepted certificate, of all six kinds, proves its claim
about actual complexes, surfaces and graphs. -/
theorem check_sound (c : Cert) (h : check c = none) : Claim c := by
  obtain ⟨tag, rows⟩ := c
  match tag with
  | 0 =>
    unfold check at h
    simp only at h
    split at h
    · obtain ⟨⟨X, hX⟩, h⟩ := withRaw_none h
      rw [encodes_eq hX] at h
      exact ⟨X, hX, checkChain_sound h⟩
    · simp at h
  | 1 =>
    unfold check at h
    simp only at h
    split at h
    · obtain ⟨⟨X, hX⟩, h⟩ := withRaw_none h
      rw [encodes_eq hX] at h
      exact ⟨X, hX, checkEuler_sound h⟩
    · simp at h
  | 2 =>
    unfold check at h
    simp only at h
    split at h
    · obtain ⟨⟨X, hX⟩, h⟩ := withRaw_none h
      rw [encodes_eq hX] at h
      obtain ⟨T, rfl, hT⟩ := checkSperner_sound h
      exact ⟨T, hX, hT⟩
    · simp at h
  | 3 =>
    unfold check at h
    simp only at h
    split at h
    · obtain ⟨⟨X, hX⟩, h⟩ := withRaw_none h
      rw [encodes_eq hX] at h
      obtain ⟨S, rfl, hc, hm, hs⟩ := checkOrientable_sound h
      have ho : S.Orientable := ⟨_, hs⟩
      refine ⟨S, hX, hc, hm, hs, ho, fun _ _ => S.torsion_free hc ho, fun K _ => ?_⟩
      obtain ⟨b0, b1, b2, _⟩ := S.betti_orientable (K := K) hc ho
      exact ⟨b0, b1, b2⟩
    · simp at h
  | 4 =>
    unfold check at h
    simp only at h
    split at h
    · obtain ⟨⟨X, hX⟩, h⟩ := withRaw_none h
      rw [encodes_eq hX] at h
      obtain ⟨S, rfl, hc, hm, hn, hz⟩ := checkNonorientable_sound h
      obtain ⟨b0, b1, b2, _⟩ := S.betti_nonorientable (K := Rat) hc hn Rat_char_ne_two
      refine ⟨S, hX, hc, hm, hn, ?_, S.torsionZ2 hc hn, b0, b1, b2⟩
      rw [← hz]; exact S.half_torsion hn
    · simp at h
  | 5 =>
    unfold check at h
    simp only at h
    split at h
    · rw [need_none, need_none] at h
      obtain ⟨⟨G, hv, he⟩, h⟩ := checkGraph_none h.2.2
      obtain ⟨⟨H, hv2, he2⟩, h⟩ := checkGraph_none h
      rw [← hv, ← he, ← hv2, ← he2] at h
      exact ⟨G, hv, he, checkPlanar_sound h⟩
    · simp at h
  | n + 6 => exact absurd h (by unfold check; simp)

/-- Verdict zero means acceptance, so it also proves the claim. -/
theorem verdict_sound (c : Cert) (h : verdict c = 0) : Claim c := by
  apply check_sound
  unfold verdict at h
  match hc : check c with
  | none => rfl
  | some f => rw [hc] at h; cases f <;> simp [Fault.code] at h

end SimplicialTopology
