import SimplicialTopology.SurfaceTheory

/-!
# Decision procedures for connectedness, manifold points and orientability

Small Boolean programs with soundness proofs. They are used on the explicit
surfaces and by the certificate checker.
-/

namespace SimplicialTopology

/-- Two triangles share an edge accepted by `P`. -/
def touches (P : Edge → Bool) (t s : Tri) : Bool :=
  (triFaces t).any (fun e => P e && (triFaces s).contains e)

/-- Breadth-first search: do all triangles of the last list join the frontier? -/
def bfs (P : Edge → Bool) : Nat → List Tri → List Tri → Bool
  | _, _, [] => true
  | 0, _, _ => false
  | n + 1, F, U => bfs P n (U.filter (fun u => F.any (fun f => touches P f u)))
      (U.filter (fun u => !F.any (fun f => touches P f u)))

theorem bfs_sound {ts : List Tri} {P : Edge → Bool} {t0 : Tri} : ∀ (n : Nat) (F U : List Tri),
    (∀ f ∈ F, f ∈ ts ∧ Linked ts (fun e => P e = true) t0 f) → (∀ u ∈ U, u ∈ ts) →
    bfs P n F U = true → ∀ u ∈ U, Linked ts (fun e => P e = true) t0 u
  | _, _, [], _, _, _ => by simp
  | 0, _, _ :: _, _, _, h => by simp [bfs] at h
  | n + 1, F, a :: U, hF, hU, h => by
    have hN : ∀ f ∈ (a :: U).filter (fun u => F.any (fun f => touches P f u)),
        f ∈ ts ∧ Linked ts (fun e => P e = true) t0 f := by
      intro u hu
      rw [List.mem_filter, List.any_eq_true] at hu
      obtain ⟨hu, f, hf, ht⟩ := hu
      unfold touches at ht
      rw [List.any_eq_true] at ht
      obtain ⟨e, he, hp⟩ := ht
      rw [Bool.and_eq_true, List.contains_iff_mem] at hp
      exact ⟨hU u hu, .step e (hF f hf).2 (hF f hf).1 (hU u hu) hp.1 he hp.2⟩
    have ih := bfs_sound n _ _ hN (fun u hu => hU u (List.mem_filter.1 hu).1) h
    intro u hu
    by_cases hc : F.any (fun f => touches P f u) = true
    · exact (hN u (List.mem_filter.2 ⟨hu, hc⟩)).2
    · exact ih u (List.mem_filter.2 ⟨hu, by simpa using hc⟩)

theorem Linked.mono {ts ts2 : List Tri} {P Q : Edge → Prop} (h1 : ∀ t ∈ ts, t ∈ ts2)
    (h2 : ∀ e, P e → Q e) {t s : Tri} (h : Linked ts P t s) : Linked ts2 Q t s := by
  induction h with
  | refl => exact .refl _
  | step e _ hs hr hp he hf ih => exact .step e ih (h1 _ hs) (h1 _ hr) (h2 _ hp) he hf

/-- Every triangle is linked to the first one, and every vertex is used. -/
def connectedB (verts : List Nat) : List Tri → Bool
  | [] => false
  | t :: ts => bfs (fun _ => true) ts.length [t] ts
      && verts.all (fun v => (t :: ts).any (fun s => (triVerts s).contains v))

theorem connectedB_sound (S : ClosedSurface) (h : connectedB S.verts S.tris = true) :
    S.Connected := by
  unfold ClosedSurface.Connected
  generalize S.verts = vs at h ⊢
  generalize S.tris = ts at h ⊢
  cases ts with
  | nil => simp [connectedB] at h
  | cons t ts =>
    rw [connectedB, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨t, by simp, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .refl _
      · exact (bfs_sound (ts := t :: ts) _ [t] ts
          (fun f hf => by
            have hf : f = t := by simpa using hf
            subst hf; exact ⟨by simp, .refl _⟩)
          (fun u hu => List.mem_cons_of_mem _ hu) h.1 s hs).mono (fun _ h => h) (fun _ _ => trivial)
    · intro v hv
      have := h.2 v hv
      rw [List.any_eq_true] at this
      obtain ⟨s, hs, hc⟩ := this
      exact ⟨s, hs, List.contains_iff_mem.1 hc⟩

/-- The triangles around `v` form a single ring. -/
def ringB (ts : List Tri) (v : Nat) : Bool :=
  match ts.filter (fun t => (triVerts t).contains v) with
  | [] => false
  | t :: rest => bfs (fun e => e.1 == v || e.2 == v) rest.length [t] rest

theorem ringB_sound (S : ClosedSurface) (h : S.verts.all (ringB S.tris) = true) :
    S.IsManifold := by
  intro v hv
  have h := List.all_eq_true.1 h v hv
  unfold ringB at h
  have hm : ∀ u, u ∈ S.tris.filter (fun t => (triVerts t).contains v) ↔
      u ∈ S.tris ∧ v ∈ triVerts u := by
    intro u; rw [List.mem_filter, List.contains_iff_mem]
  match hf : S.tris.filter (fun t => (triVerts t).contains v) with
  | [] => rw [hf] at h; exact absurd h Bool.false_ne_true
  | t :: rest =>
    rw [hf] at h hm
    simp only at h
    have ht := (hm t).1 (by simp)
    refine ⟨t, ht.1, ht.2, ?_⟩
    intro s hs hvs
    rcases List.mem_cons.1 ((hm s).2 ⟨hs, hvs⟩) with rfl | hs'
    · exact .refl _
    · refine (bfs_sound (ts := S.tris) _ [t] rest ?_
        (fun u hu => ((hm u).1 (List.mem_cons_of_mem _ hu)).1) h s hs').mono (fun _ h => h) ?_
      · intro f hf
        have hf : f = t := by simpa using hf
        subst hf; exact ⟨ht.1, .refl _⟩
      · intro e he
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at he
        rcases he with h | h
        · exact .inl h.symm
        · exact .inr h.symm

/-! ## Signs and orientation-reversing walks -/

/-- A list of signs, read off along the list of triangles. -/
def signOf : List Tri → List Int → Tri → Int
  | t :: ts, s :: ss, u => if u = t then s else signOf ts ss u
  | _, _, _ => 0

/-- The first common edge of two triangles. -/
def commonEdge (t s : Tri) : Option Edge := (triFaces t).find? (fun e => (triFaces s).contains e)

/-- The sign by which an integer cycle changes from `t` to its neighbour `s`; zero if they are
equal or have no common edge. -/
def stepSign (t s : Tri) : Int :=
  if t = s then 0 else match commonEdge t s with
    | none => 0
    | some e => -(inc2 t e * inc2 s e)

theorem stepSign_spec (S : ClosedSurface) {z : Tri → Int} (hz : ∀ e, bd2 S.tris z e = 0)
    {t s : Tri} (ht : t ∈ S.tris) (hs : s ∈ S.tris) (h : stepSign t s ≠ 0) :
    z s = stepSign t s * z t := by
  unfold stepSign at h ⊢
  by_cases hts : t = s
  · simp [hts] at h
  · rw [ite_eq_right hts] at h ⊢
    match hc : commonEdge t s with
    | none => simp [hc] at h
    | some e =>
      simp only
      have he1 := List.mem_of_find?_eq_some hc
      have he2 := List.find?_some hc
      rw [List.contains_iff_mem] at he2
      have h1 := S.bd2_at ht hs hts he1 he2 z
      rw [hz e] at h1
      rcases inc2_unit (R := Int) (S.tri_lt t ht) he1 with h3 | h3 <;>
        rcases inc2_unit (R := Int) (S.tri_lt s hs) he2 with h4 | h4 <;>
        rw [h3, h4] at h1 ⊢ <;> omega

/-- Product of the signs along a walk of triangles. -/
def walkSign : List Tri → Int
  | t :: s :: r => stepSign t s * walkSign (s :: r)
  | _ => 1

theorem walkSign_spec (S : ClosedSurface) {z : Tri → Int} (hz : ∀ e, bd2 S.tris z e = 0) :
    ∀ (r : List Tri) (t l : Tri), (∀ u ∈ t :: r, u ∈ S.tris) → (t :: r).getLast? = some l →
      walkSign (t :: r) ≠ 0 → z l = walkSign (t :: r) * z t
  | [], t, l, _, hl, _ => by
    have : t = l := by simpa using hl
    subst this; simp [walkSign]
  | s :: r, t, l, hm, hl, hne => by
    have h0 : walkSign (t :: s :: r) = stepSign t s * walkSign (s :: r) := rfl
    rw [h0] at hne ⊢
    have h1 : stepSign t s ≠ 0 := fun h => hne (by rw [h, Int.zero_mul])
    have h2 : walkSign (s :: r) ≠ 0 := fun h => hne (by rw [h, Int.mul_zero])
    have h3 := stepSign_spec S hz (hm t (by simp)) (hm s (by simp)) h1
    have h4 := walkSign_spec S hz r s l (fun u hu => hm u (List.mem_cons_of_mem _ hu))
      (by rw [List.getLast?_cons_cons] at hl; exact hl) h2
    rw [h4, h3]; grind

/-- A closed walk of triangles that reverses orientation (the core of a Möbius band). -/
def reversingB (ts w : List Tri) : Bool :=
  w.all (fun t => ts.contains t) && (w.head? == w.getLast? && walkSign w == -1)

/-- An orientation-reversing walk rules out every orientation. -/
theorem reversingB_sound (S : ClosedSurface) {w : List Tri} (h : reversingB S.tris w = true) :
    ¬ S.Orientable := by
  rintro ⟨o, ho, hz⟩
  rw [reversingB, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    beq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases w with
  | nil => simp [walkSign] at h3
  | cons t r =>
    have hm : ∀ u ∈ t :: r, u ∈ S.tris := fun u hu => List.contains_iff_mem.1 (h1 u hu)
    have h4 := walkSign_spec S hz r t t hm h2.symm (by rw [h3]; decide)
    rw [h3] at h4
    rcases ho t (hm t (by simp)) with h5 | h5 <;> rw [h5] at h4 <;> omega

/-- Signs that orient the surface: each is `1` or `-1` and the boundary vanishes on every edge. -/
def orientB (es : List Edge) (ts : List Tri) (o : Tri → Int) : Bool :=
  ts.all (fun t => o t == 1 || o t == -1) && es.all (fun e => bd2 ts o e == 0)

theorem orientB_sound (S : ClosedSurface) {o : Tri → Int} (h : orientB S.edges S.tris o = true) :
    S.Orientable := by
  rw [orientB, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨o, fun t ht => by simpa using h.1 t ht, fun e => ?_⟩
  by_cases he : e ∈ S.edges
  · simpa using h.2 e he
  · exact bd2_supported S.toComplex o e he

end SimplicialTopology
