import SimplicialTopology.Surfaces

/-!
# Cycle spaces of graphs, planar bounds and Kuratowski's two graphs

Planarity is expressed combinatorially by MacLane's criterion: some family of
cycles spans the cycle space modulo 2 and uses every edge at most twice. Both
Euler bounds, the failure of planarity for `K₅` and `K₃,₃`, a vertex of degree
at most five and a proper colouring with six colours follow from it.
-/

namespace SimplicialTopology

open Lean.Grind (Field)

/-! ## Graph homology -/

section GraphHomology

variable {K : Type} [Field K]

theorem Graph.betti2_zero (G : Graph) : G.toComplex.betti2 K = 0 := by
  have h := G.toComplex.count2 (K := K)
  have h1 : G.toComplex.tris.length = 0 := rfl
  omega

/-- **Euler-Poincaré for graphs:** `f₀ - f₁ = β₀ - β₁`. -/
theorem Graph.euler_poincare (G : Graph) : (G.verts.length : Int) - G.edges.length
    = (G.toComplex.betti0 K : Int) - G.toComplex.betti1 K := by
  have h := G.toComplex.euler_poincare_two (K := K) rfl
  rw [G.betti2_zero] at h
  have h1 : G.toComplex.chi = (G.verts.length : Int) - G.edges.length := by
    unfold Complex.chi
    show (G.verts.length : Int) - G.edges.length + (0 : Nat) - (0 : Nat) = _
    omega
  omega

/-- **Cyclomatic number:** a connected graph has `β₁ = E - V + 1`, over every field. -/
theorem Graph.cyclomatic (G : Graph) (h : G.Connected) :
    (G.toComplex.betti1 K : Int) = (G.edges.length : Int) - G.verts.length + 1 := by
  have h1 := G.euler_poincare (K := K)
  have h2 := G.toComplex.betti0_connected (K := K) h
  omega

end GraphHomology

/-! ## Euler's bound as arithmetic -/

/-- Numbers with `V - E + F = 2` and `g F ≤ 2 E` satisfy `(g - 2) E ≤ g (V - 2)`. -/
theorem euler_bound {V E F g : Nat} (h : V + F = E + 2) (hf : g * F ≤ 2 * E) :
    g * E + 2 * g ≤ g * V + 2 * E := by
  have h1 : g * V + g * F = g * E + 2 * g := by rw [← Nat.mul_add, h]; grind
  omega

theorem euler_bound_three {V E F : Nat} (h : V + F = E + 2) (hf : 3 * F ≤ 2 * E) :
    E + 6 ≤ 3 * V := by omega

theorem euler_bound_four {V E F : Nat} (h : V + F = E + 2) (hf : 4 * F ≤ 2 * E) :
    E + 4 ≤ 2 * V := by omega

/-- No number of faces fits the counts of `K₅`, `K₃,₃` (with faces of length at least four) or
`K₇` on the sphere, while 14 triangles fit `K₇` on the torus. -/
theorem no_face_count :
    (¬ ∃ F, 5 + F = 10 + 2 ∧ 3 * F ≤ 2 * 10) ∧ (¬ ∃ F, 6 + F = 9 + 2 ∧ 4 * F ≤ 2 * 9) ∧
      (¬ ∃ F, 7 + F = 21 + 2 ∧ 3 * F ≤ 2 * 21) ∧ (7 + 14 = 21 ∧ 3 * 14 = 2 * 21) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩ <;> rintro ⟨F, h1, h2⟩ <;> omega

/-! ## Spans of lists of chains modulo two -/

abbrev Chain := Edge → F2

/-- `z` is a combination of the listed chains. -/
def InSpan : List Chain → Chain → Prop
  | [], z => ∀ e, z e = 0
  | B :: L, z => ∃ c : F2, InSpan L (fun e => z e - c * B e)

theorem inSpan_add : ∀ {L : List Chain} {z w : Chain}, InSpan L z → InSpan L w →
    InSpan L (fun e => z e + w e)
  | [], z, w, hz, hw => fun e => by
    show z e + w e = 0
    rw [hz e, hw e]; grind
  | B :: L, z, w, ⟨c, hc⟩, ⟨d, hd⟩ => by
    refine ⟨c + d, ?_⟩
    have := inSpan_add hc hd
    have e1 : (fun e => z e + w e - (c + d) * B e)
        = fun e => (z e - c * B e) + (w e - d * B e) := by funext e; grind
    rw [e1]; exact this

theorem inSpan_smul (a : F2) : ∀ {L : List Chain} {z : Chain}, InSpan L z →
    InSpan L (fun e => a * z e)
  | [], z, hz => fun e => by
    show a * z e = 0
    rw [hz e]; grind
  | B :: L, z, ⟨c, hc⟩ => by
    refine ⟨a * c, ?_⟩
    have := inSpan_smul a hc
    have e1 : (fun e => a * z e - a * c * B e) = fun e => a * (z e - c * B e) := by
      funext e; grind
    rw [e1]; exact this

theorem inSpan_zero : ∀ L : List Chain, InSpan L (fun _ => 0)
  | [] => fun _ => rfl
  | B :: L => by
    refine ⟨0, ?_⟩
    have e1 : (fun e => (0 : F2) - 0 * B e) = fun _ => 0 := by funext e; grind
    rw [e1]; exact inSpan_zero L

theorem inSpan_cons {L : List Chain} {z : Chain} (B : Chain) (h : InSpan L z) :
    InSpan (B :: L) z := by
  refine ⟨0, ?_⟩
  have e1 : (fun e => z e - 0 * B e) = z := by funext e; grind
  rw [e1]; exact h

theorem inSpan_perm {L M : List Chain} (h : L.Perm M) : ∀ {z : Chain}, InSpan L z → InSpan M z := by
  induction h with
  | nil => exact fun h => h
  | cons B _ ih => rintro z ⟨c, hc⟩; exact ⟨c, ih hc⟩
  | swap A B t =>
    rintro z ⟨c, d, h⟩
    refine ⟨d, c, ?_⟩
    have e1 : (fun e => z e - d * A e - c * B e) = fun e => z e - c * B e - d * A e := by
      funext e; grind
    rw [e1]; exact h
  | trans _ _ h1 h2 => exact fun h => h2 (h1 h)

/-- Modulo two, a combination vanishes wherever all its members vanish. -/
theorem inSpan_vanish {e : Edge} : ∀ {L : List Chain} {z : Chain}, (∀ B ∈ L, B e = 0) →
    InSpan L z → z e = 0
  | [], _, _, h => h e
  | B :: L, z, hB, ⟨c, hc⟩ => by
    have h1 := inSpan_vanish (fun A hA => hB A (List.mem_cons_of_mem _ hA)) hc
    have h2 := hB B (by simp)
    simp only [h2] at h1
    grind

/-- The sum of all listed chains. -/
def total (L : List Chain) : Chain := fun e => lsum L (fun B => B e)

theorem inSpan_total : ∀ L : List Chain, InSpan L (total L)
  | [] => fun _ => rfl
  | B :: L => by
    refine ⟨1, ?_⟩
    have e1 : (fun e => total (B :: L) e - 1 * B e) = total L := by
      funext e; unfold total; rw [lsum_cons]; grind
    rw [e1]; exact inSpan_total L

/-- A combination, written with coefficients indexed by positions in the list. -/
theorem inSpan_coeffs : ∀ {L : List Chain} {z : Chain}, InSpan L z →
    ∃ x : Nat → F2, ∀ e, z e = lincomb (List.range L.length) x (fun j => L.getD j (fun _ => 0)) e
  | [], z, h => ⟨fun _ => 0, fun e => by rw [h e]; rfl⟩
  | B :: L, z, ⟨c, hc⟩ => by
    obtain ⟨x, hx⟩ := inSpan_coeffs hc
    refine ⟨fun j => match j with | 0 => c | j + 1 => x j, fun e => ?_⟩
    have h1 := hx e
    unfold lincomb at h1 ⊢
    rw [List.length_cons, List.range_succ_eq_map, lsum_cons, lsum_map]
    have h2 : lsum (List.range L.length) (fun a => x a * (B :: L).getD (a.succ) (fun _ => 0) e)
        = lsum (List.range L.length) (fun a => x a * L.getD a (fun _ => 0) e) := rfl
    show z e = c * B e + lsum (List.range L.length)
      (fun a => x a * (B :: L).getD (a.succ) (fun _ => 0) e)
    rw [h2, ← h1]; grind

/-! ## Cycles modulo two and planarity -/

/-- A cycle modulo two, supported on the listed edges. -/
def IsCyc (es : List Edge) (z : Chain) : Prop := Supported es z ∧ ∀ v, bd1 es z v = 0

theorem isCyc_add {es : List Edge} {z w : Chain} (hz : IsCyc es z) (hw : IsCyc es w) :
    IsCyc es (fun e => z e + w e) :=
  (kerOn_isSub (bd1_isLin es) (supported_isSub es)).add _ _ hz hw

theorem isCyc_perm {es fs : List Edge} (h : es.Perm fs) {z : Chain} (hz : IsCyc es z) :
    IsCyc fs z := by
  refine ⟨fun e he => hz.1 e (fun h' => he (h.mem_iff.1 h')), fun v => ?_⟩
  have := hz.2 v
  unfold bd1 at this ⊢
  rw [← lsum_perm h]; exact this

/-- A list of cycles that spans the cycle space modulo two and uses every edge at most twice. -/
structure TwoBasis (es : List Edge) (L : List Chain) : Prop where
  cyc : ∀ B ∈ L, IsCyc es B
  twice : ∀ e, L.countP (fun B => B e == 1) ≤ 2
  span : ∀ z, IsCyc es z → InSpan L z

/-- **Planarity by MacLane's criterion.** A graph is planar exactly when its cycle space modulo two
has a spanning family that uses every edge at most twice; in a drawing the face boundaries form
such a family. -/
def Graph.Planar (G : Graph) : Prop := ∃ L, TwoBasis G.edges L

theorem F2.ne_zero {a : F2} : a ≠ 0 ↔ a = 1 := by revert a; decide

theorem F2.beq_one {a : F2} : (a == 1) = true ↔ a ≠ 0 := by revert a; decide

theorem twoBasis_perm {es fs : List Edge} (h : es.Perm fs) {L : List Chain} (hL : TwoBasis es L) :
    TwoBasis fs L :=
  ⟨fun B hB => isCyc_perm h (hL.cyc B hB), hL.twice, fun z hz => hL.span z (isCyc_perm h.symm hz)⟩

theorem isCyc_cons {e : Edge} {es : List Edge} (he : e ∉ es) {z : Chain} :
    IsCyc es z ↔ IsCyc (e :: es) z ∧ z e = 0 := by
  have hb : ∀ v, bd1 (e :: es) z v = z e * inc1 e v + bd1 es z v := fun _ => rfl
  constructor
  · intro h
    have h0 : z e = 0 := h.1 e he
    refine ⟨⟨fun f hf => h.1 f (fun h' => hf (List.mem_cons_of_mem _ h')), fun v => ?_⟩, h0⟩
    rw [hb, h0, h.2 v]; grind
  · rintro ⟨h, h0⟩
    refine ⟨fun f hf => ?_, fun v => ?_⟩
    · by_cases hfe : f = e
      · rw [hfe]; exact h0
      · exact h.1 f (fun h' => (List.mem_cons.1 h').elim hfe hf)
    · have := h.2 v
      rw [hb, h0] at this
      show bd1 es z v = 0
      grind

/-- **Deleting an edge keeps planarity:** the two cycles through the edge are replaced by their
sum. -/
theorem twoBasis_delete {e : Edge} {es : List Edge} (he : e ∉ es) {L : List Chain}
    (hL : TwoBasis (e :: es) L) : ∃ M, TwoBasis es M := by
  let p : Chain → Bool := fun B => B e == 1
  let N := L.filter (fun B => !p B)
  have hperm : L.Perm (L.filter p ++ N) := (List.filter_append_perm p L).symm
  have hN0 : ∀ B ∈ N, B e = 0 := by
    intro B hB
    have := (List.mem_filter.1 hB).2
    rcases F2.cases (B e) with h | h
    · exact h
    · simp [p, h] at this
  have hNc : ∀ B ∈ N, IsCyc es B := fun B hB =>
    (isCyc_cons he).2 ⟨hL.cyc B (List.mem_filter.1 hB).1, hN0 B hB⟩
  have hM1 : ∀ B ∈ L.filter p, B e = 1 := fun B hB => by
    have := (List.mem_filter.1 hB).2
    simpa [p] using this
  have hMc : ∀ B ∈ L.filter p, IsCyc (e :: es) B := fun B hB => hL.cyc B (List.mem_filter.1 hB).1
  have hcount : ∀ f, (L.filter p).countP (fun B => B f == 1) + N.countP (fun B => B f == 1) ≤ 2 := by
    intro f
    have := hL.twice f
    rw [hperm.countP_eq, List.countP_append] at this
    exact this
  have hlen : (L.filter p).length ≤ 2 := by
    rw [← List.countP_eq_length_filter]; exact hL.twice e
  have hspan : ∀ z, IsCyc es z → InSpan (L.filter p ++ N) z ∧ z e = 0 := fun z hz =>
    ⟨inSpan_perm hperm (hL.span z ((isCyc_cons he).1 hz).1), ((isCyc_cons he).1 hz).2⟩
  match hM : L.filter p, hlen with
  | [], _ =>
    refine ⟨N, hNc, fun f => by have := hcount f; omega, fun z hz => ?_⟩
    have := (hspan z hz).1
    rw [hM] at this; exact this
  | [B], _ =>
    rw [hM] at hM1
    refine ⟨N, hNc, fun f => by have := hcount f; omega, fun z hz => ?_⟩
    obtain ⟨h1, h0⟩ := hspan z hz
    rw [hM] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 := inSpan_vanish hN0 hc
    rw [h0, hM1 B (by simp)] at h2
    have hc0 : c = 0 := by grind
    subst hc0
    have e1 : (fun e => z e - 0 * B e) = z := by funext e; grind
    rw [e1] at hc; exact hc
  | [A, B], _ =>
    rw [hM] at hM1 hMc
    have hA := hM1 A (by simp)
    have hB := hM1 B (by simp)
    refine ⟨(fun f => A f + B f) :: N, ?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_cons.1 hC with rfl | hC
      · refine (isCyc_cons he).2 ⟨isCyc_add (hMc A (by simp)) (hMc B (by simp)), ?_⟩
        rw [hA, hB]; decide
      · exact hNc C hC
    · intro f
      have := hcount f
      rw [hM] at this
      simp only [List.countP_cons, List.countP_nil] at this ⊢
      rcases F2.cases (A f) with h1 | h1 <;> rcases F2.cases (B f) with h2 | h2 <;>
        simp [h1, h2] at this ⊢ <;> omega
    · intro z hz
      obtain ⟨h1, h0⟩ := hspan z hz
      rw [hM] at h1
      obtain ⟨c, d, hc⟩ := h1
      have h2 := inSpan_vanish hN0 hc
      have h2 : z e - c * A e - d * B e = 0 := h2
      rw [h0, hA, hB] at h2
      have hcd : d = c := by
        rcases F2.cases c with rfl | rfl <;> rcases F2.cases d with rfl | rfl <;>
          first | rfl | exact absurd h2 (by decide)
      subst hcd
      refine ⟨d, ?_⟩
      have e1 : (fun e => z e - d * (A e + B e)) = fun e => z e - d * A e - d * B e := by
        funext e; grind
      rw [e1]; exact hc

/-- **Every subgraph of a planar graph is planar.** -/
theorem Graph.Planar.subgraph {G H : Graph} (hG : G.Planar) (h : ∀ e ∈ H.edges, e ∈ G.edges) :
    H.Planar := by
  have drop : ∀ (M es : List Edge), (M ++ es).Nodup → (∃ L, TwoBasis (M ++ es) L) →
      ∃ L, TwoBasis es L := by
    intro M
    induction M with
    | nil => exact fun _ _ h => h
    | cons e M ih =>
      rintro es hn ⟨L, hL⟩
      rw [List.cons_append, List.nodup_cons] at hn
      exact ih es hn.2 (twoBasis_delete hn.1 hL)
  have hp : G.edges.Perm (G.edges.filter (fun e => !decide (e ∈ H.edges)) ++ H.edges) := by
    rw [List.perm_ext_iff_of_nodup G.edges_nodup]
    · intro e
      simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases he : e ∈ H.edges
      · simp [he, h e he]
      · simp [he]
    · rw [List.nodup_append]
      refine ⟨G.edges_nodup.filter _, H.edges_nodup, ?_⟩
      intro a ha b hb hab
      have := (List.mem_filter.1 ha).2
      simp [hab, hb] at this
  obtain ⟨L, hL⟩ := hG
  have hn := hp.nodup_iff.1 G.edges_nodup
  exact drop _ _ hn ⟨L, twoBasis_perm hp hL⟩

/-! ## Edge counts of cycles -/

/-- Number of edges in a chain modulo two. -/
def weight (es : List Edge) (z : Chain) : Nat := es.countP (fun e => z e == 1)

/-- `v` is an end of the edge. -/
def IsEnd (v : Nat) (e : Edge) : Prop := v = e.1 ∨ v = e.2

instance (v : Nat) (e : Edge) : Decidable (IsEnd v e) := inferInstanceAs (Decidable (_ ∨ _))

theorem inc1_ne_zero {e : Edge} (h : e.1 < e.2) (v : Nat) : (inc1 e v : F2) ≠ 0 ↔ IsEnd v e := by
  rw [inc1_F2 e h]
  unfold IsEnd
  by_cases hv : v = e.1 ∨ v = e.2 <;> simp [hv]

theorem F2.mul_ne_zero {a b : F2} : a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by revert a b; decide

/-- A cycle that enters a vertex leaves it by another edge. -/
theorem Graph.other_edge (G : Graph) {z : Chain} (hz : IsCyc G.edges z) {e : Edge}
    (he : e ∈ G.edges) (hne : z e ≠ 0) {v : Nat} (hv : IsEnd v e) :
    ∃ f ∈ G.edges, f ≠ e ∧ z f ≠ 0 ∧ IsEnd v f := by
  obtain ⟨f, hf, hfe, h⟩ := exists_other_of_lsum_zero (f := fun f => z f * inc1 f v) G.edges_nodup
    (hz.2 v) he (F2.mul_ne_zero.2 ⟨hne, (inc1_ne_zero (G.edge_lt e he) v).2 hv⟩)
  have h := F2.mul_ne_zero.1 h
  exact ⟨f, hf, hfe, h.1, (inc1_ne_zero (G.edge_lt f hf) v).1 h.2⟩

theorem exists_other_end {e : Edge} (h : e.1 < e.2) {v : Nat} (hv : IsEnd v e) :
    ∃ w, w ≠ v ∧ e = mkE v w := by
  obtain ⟨a, b⟩ := e
  rcases hv with rfl | rfl
  · exact ⟨b, by simp only at h ⊢; omega, by simp only at h ⊢; simp [mkE, h]⟩
  · refine ⟨a, by simp only at h ⊢; omega, ?_⟩
    simp only at h ⊢
    rw [mkE_comm]; simp [mkE, h]

theorem isEnd_mkE {v a b : Nat} : IsEnd v (mkE a b) ↔ v = a ∨ v = b := by
  unfold IsEnd mkE; split <;> simp only <;> omega

/-- No three vertices are pairwise joined. -/
def Graph.TriangleFree (G : Graph) : Prop :=
  ∀ a b c, mkE a b ∈ G.edges → mkE b c ∈ G.edges → mkE a c ∉ G.edges

theorem weight_ge_of {es : List Edge} {z : Chain} {L : List Edge} (hL : L.Nodup)
    (h : ∀ e ∈ L, e ∈ es ∧ z e ≠ 0) : L.length ≤ weight es z := by
  unfold weight
  rw [List.countP_eq_length_filter]
  exact hL.length_le_of_subset (fun e he => List.mem_filter.2 ⟨(h e he).1, F2.beq_one.2 (h e he).2⟩)

/-- **Girth.** A nonzero cycle of a simple graph has at least three edges, and at least four if
the graph has no triangle. -/
theorem Graph.cycle_weight (G : Graph) {z : Chain} (hz : IsCyc G.edges z) {e0 : Edge}
    (hne : z e0 ≠ 0) :
    3 ≤ weight G.edges z ∧ (G.TriangleFree → 4 ≤ weight G.edges z) := by
  have he0 : e0 ∈ G.edges := Classical.byContradiction (fun h => hne (hz.1 e0 h))
  obtain ⟨b, hab, eq0⟩ := exists_other_end (G.edge_lt e0 he0) (v := e0.1) (.inl rfl)
  generalize e0.1 = a at hab eq0
  subst eq0
  obtain ⟨e1, he1, n1, z1, hb1⟩ := G.other_edge hz he0 hne (v := b) (isEnd_mkE.2 (.inr rfl))
  obtain ⟨c, hcb, eq1⟩ := exists_other_end (G.edge_lt e1 he1) hb1
  subst eq1
  have hca : c ≠ a := fun h => n1 (by rw [h, mkE_comm])
  obtain ⟨e2, he2, n2, z2, hc2⟩ := G.other_edge hz he1 z1 (v := c) (isEnd_mkE.2 (.inr rfl))
  obtain ⟨d, hdc, eq2⟩ := exists_other_end (G.edge_lt e2 he2) hc2
  subst eq2
  have hdb : d ≠ b := fun h => n2 (by rw [h, mkE_comm])
  have n20 : mkE c d ≠ mkE a b := by
    intro h
    have := isEnd_mkE.1 (h ▸ hc2 : IsEnd c (mkE a b))
    omega
  constructor
  · exact weight_ge_of (L := [mkE a b, mkE b c, mkE c d]) (by simp [n1.symm, n20.symm, n2.symm])
      (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨he0, hne⟩
        · exact ⟨he1, z1⟩
        · exact ⟨he2, z2⟩)
  · intro hT
    have hda : d ≠ a := by
      intro h
      subst h
      exact hT d b c he0 he1 (by rw [mkE_comm]; exact he2)
    obtain ⟨e3, he3, n3, z3, hd3⟩ := G.other_edge hz he2 z2 (v := d) (isEnd_mkE.2 (.inr rfl))
    have n30 : e3 ≠ mkE a b := by
      intro h
      have := isEnd_mkE.1 (h ▸ hd3 : IsEnd d (mkE a b))
      omega
    have n31 : e3 ≠ mkE b c := by
      intro h
      have := isEnd_mkE.1 (h ▸ hd3 : IsEnd d (mkE b c))
      omega
    exact weight_ge_of (L := [mkE a b, mkE b c, mkE c d, e3])
      (by simp [n1.symm, n20.symm, n2.symm, n3.symm, n30.symm, n31.symm])
      (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨he0, hne⟩
        · exact ⟨he1, z1⟩
        · exact ⟨he2, z2⟩
        · exact ⟨he3, z3⟩)

/-! ## The planar edge bounds -/

theorem exists_min_length {α : Type} {P : List α → Prop} (h : ∃ L, P L) :
    ∃ L, P L ∧ ∀ M, P M → L.length ≤ M.length := by
  apply Classical.byContradiction
  intro hno
  have : ∀ n, ∀ L, P L → n ≤ L.length := by
    intro n
    induction n with
    | zero => intro L _; omega
    | succ n ih =>
      intro L hL
      apply Classical.byContradiction
      intro hlt
      exact hno ⟨L, hL, fun M hM => by have := ih M hM; omega⟩
  obtain ⟨L, hL⟩ := h
  have := this (L.length + 1) L hL
  omega

/-- In a spanning family of least length no member is a combination of the others. -/
theorem twoBasis_irredundant {es : List Edge} {L : List Chain} (hL : TwoBasis es L)
    (hmin : ∀ M, TwoBasis es M → L.length ≤ M.length) {B : Chain} {M : List Chain}
    (hp : L.Perm (B :: M)) : ¬ InSpan M B := by
  intro hB
  have hM : TwoBasis es M := by
    refine ⟨fun A hA => hL.cyc A (hp.mem_iff.2 (List.mem_cons_of_mem _ hA)), fun e => ?_,
      fun z hz => ?_⟩
    · have := hL.twice e
      rw [hp.countP_eq, List.countP_cons] at this
      omega
    · obtain ⟨c, hc⟩ := inSpan_perm hp (hL.span z hz)
      have := inSpan_add hc (inSpan_smul c hB)
      have e1 : (fun e => z e - c * B e + c * B e) = z := by funext e; grind
      rw [e1] at this; exact this
  have h1 := hmin M hM
  have h2 := hp.length_eq
  rw [List.length_cons] at h2
  omega

theorem lsum_F2_parity {α : Type} (f : α → F2) : ∀ L : List α,
    lsum L f = if L.countP (fun a => f a == 1) % 2 = 1 then 1 else 0
  | [] => rfl
  | a :: t => by
    rw [lsum_cons, lsum_F2_parity f t, List.countP_cons]
    generalize t.countP (fun a => f a == 1) = n
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rcases F2.cases (f a) with h1 | h1 <;>
      simp [h, h1, Nat.add_mod]

/-- The members of the family and their sum use every edge at most twice together. -/
theorem weight_sum_le {es : List Edge} {L : List Chain}
    (h : ∀ e, L.countP (fun B => B e == 1) ≤ 2) :
    nsum L (weight es) + weight es (total L) ≤ 2 * es.length := by
  have h1 : nsum L (weight es) = nsum es (fun e => L.countP (fun B => B e == 1)) := by
    have : nsum L (weight es)
        = nsum L (fun B => nsum es (fun e => if (B e == 1) = true then 1 else 0)) :=
      nsum_congr (fun B _ => countP_eq_nsum _ _)
    rw [this, nsum_comm]
    exact nsum_congr (fun e _ => (countP_eq_nsum _ _).symm)
  unfold weight at h1 ⊢
  rw [h1, countP_eq_nsum, ← nsum_add, ← nsum_const]
  apply nsum_le
  intro e _
  have h2 := h e
  have h3 := lsum_F2_parity (fun B : Chain => B e) L
  unfold total
  rw [h3]
  generalize L.countP (fun B => B e == 1) = n at h2 ⊢
  match n, h2 with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

/-- **MacLane count.** If every nonzero cycle of a planar graph has at least `g` edges, then
either there is no cycle or `g (β₁ + 1) ≤ 2 E`. -/
theorem Graph.Planar.girth_count {G : Graph} (hG : G.Planar) {g : Nat}
    (hg : ∀ z, IsCyc G.edges z → ∀ e, z e ≠ 0 → g ≤ weight G.edges z) :
    G.toComplex.betti1 F2 = 0 ∨ g * (G.toComplex.betti1 F2 + 1) ≤ 2 * G.edges.length := by
  obtain ⟨L, hL, hmin⟩ := exists_min_length hG
  -- the family is at least as long as the dimension of the cycle space
  have hdim : G.toComplex.betti1 F2 ≤ L.length := by
    have hI := imOn_isSub (bd2_isLin (K := F2) []) (supported_isSub [])
    obtain ⟨ι, J, v, hb, hJ⟩ := hasDim_qdim (Z := KerOn (bd1 (R := F2) G.edges)
      (Supported G.edges)) hI G.edges (fun z h => h.1)
    have := length_le_of_span (B := ImOn (bd2 (R := F2) []) (Supported []))
      (Z := KerOn (bd1 (R := F2) G.edges) (Supported G.edges)) hI
      (J := List.range L.length) (v := fun j => L.getD j (fun _ => 0))
      (fun z hz => by
        obtain ⟨x, hx⟩ := inSpan_coeffs (hL.span z hz)
        refine ⟨x, ?_⟩
        have e1 : (fun s => z s - lincomb (List.range L.length) x
            (fun j => L.getD j (fun _ => 0)) s) = fun _ => 0 := by
          funext s; rw [← hx s]; grind
        rw [e1]; exact hI.zero) hb.nodup hb.mem hb.indep
    rw [List.length_range, hJ] at this
    exact this
  cases hLc : L with
  | nil => left; rw [hLc] at hdim; simpa using hdim
  | cons A M =>
    right
    have hpos : ∀ B ∈ L, g ≤ weight G.edges B := by
      intro B hB
      obtain ⟨X, Y, hXY⟩ := List.append_of_mem hB
      have hp : L.Perm (B :: (X ++ Y)) := by rw [hXY]; exact List.perm_middle
      have hnot := twoBasis_irredundant hL hmin hp
      have : ∃ e, B e ≠ 0 := Classical.byContradiction (fun h => hnot (by
        have : B = fun _ => 0 := funext (fun e => Classical.byContradiction (fun h' => h ⟨e, h'⟩))
        rw [this]; exact inSpan_zero _))
      obtain ⟨e, he⟩ := this
      exact hg B (hL.cyc B hB) e he
    have htot : g ≤ weight G.edges (total L) := by
      have hnot := twoBasis_irredundant hL hmin (B := A) (M := M) (by rw [hLc])
      have hcyc : IsCyc G.edges (total L) := by
        have hsub := kerOn_isSub (bd1_isLin (K := F2) G.edges) (supported_isSub G.edges)
        have : ∀ N : List Chain, (∀ B ∈ N, IsCyc G.edges B) → IsCyc G.edges (total N) := by
          intro N
          induction N with
          | nil => intro _; exact hsub.zero
          | cons B N ih =>
            intro h
            exact hsub.add _ _ (h B (by simp)) (ih (fun C hC => h C (by simp [hC])))
        exact this L hL.cyc
      have : ∃ e, total L e ≠ 0 := Classical.byContradiction (fun h => hnot (by
        have h0 : ∀ e, A e + total M e = 0 := by
          intro e
          have : total L e = 0 := Classical.byContradiction (fun h' => h ⟨e, h'⟩)
          rw [hLc] at this; exact this
        have hs := inSpan_smul (-1) (inSpan_total M)
        have e1 : (fun e => -1 * total M e) = A := by
          funext e; have := h0 e; grind
        rw [e1] at hs; exact hs))
      obtain ⟨e, he⟩ := this
      exact hg _ hcyc e he
    have hsum := weight_sum_le (es := G.edges) hL.twice
    have hlow : g * L.length ≤ nsum L (weight G.edges) := by
      rw [← nsum_const]; exact nsum_le hpos
    have hmul : g * (G.toComplex.betti1 F2 + 1) ≤ g * (L.length + 1) :=
      Nat.mul_le_mul_left g (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [hLc] at hmul hlow hsum htot
    rw [Nat.mul_add] at hmul ⊢
    omega

/-- **Euler's formula for planar graphs.** A connected planar graph has a number `F` of faces,
namely `β₁ + 1`, with `V - E + F = 2`; if it has a cycle then `3 F ≤ 2 E`. -/
theorem Graph.Planar.euler_formula {G : Graph} (hG : G.Planar) (hc : G.Connected) :
    ∃ F, G.verts.length + F = G.edges.length + 2 ∧ (F = 1 ∨ 3 * F ≤ 2 * G.edges.length) := by
  have h1 := G.cyclomatic (K := F2) hc
  refine ⟨G.toComplex.betti1 F2 + 1, by omega, ?_⟩
  rcases hG.girth_count (g := 3) (fun z hz e he => (G.cycle_weight hz he).1) with h | h
  · left; omega
  · right; exact h

/-- **A planar graph with `V ≥ 3` vertices has at most `3 V - 6` edges.** It need not be
connected. -/
theorem Graph.Planar.edges_le {G : Graph} (hG : G.Planar) (hV : 3 ≤ G.verts.length) :
    G.edges.length + 6 ≤ 3 * G.verts.length := by
  have h0 := G.toComplex.betti0_pos (K := F2) (List.ne_nil_of_length_pos (by
    show 0 < G.verts.length; omega))
  have h1 := G.euler_poincare (K := F2)
  rcases hG.girth_count (g := 3) (fun z hz e he => (G.cycle_weight hz he).1) with h | h <;> omega

/-- **A triangle-free planar graph with `V ≥ 3` vertices has at most `2 V - 4` edges.** -/
theorem Graph.Planar.edges_le_triangleFree {G : Graph} (hG : G.Planar) (hT : G.TriangleFree)
    (hV : 3 ≤ G.verts.length) : G.edges.length + 4 ≤ 2 * G.verts.length := by
  have h0 := G.toComplex.betti0_pos (K := F2) (List.ne_nil_of_length_pos (by
    show 0 < G.verts.length; omega))
  have h1 := G.euler_poincare (K := F2)
  rcases hG.girth_count (g := 4) (fun z hz e he => (G.cycle_weight hz he).2 hT) with h | h <;> omega

/-! ## Kuratowski's graphs -/

/-- Triangle test over the listed edges. -/
def triangleFreeB (es : List Edge) : Bool :=
  es.all (fun e => es.all (fun f => !(e.2 == f.1 && es.contains (e.1, f.2))))

theorem triangleFreeB_sound (G : Graph) (h : triangleFreeB G.edges = true) : G.TriangleFree := by
  have key : ∀ a b c, a < b → b < c → (a, b) ∈ G.edges → (b, c) ∈ G.edges → (a, c) ∉ G.edges := by
    intro a b c _ _ h1 h2 h3
    unfold triangleFreeB at h
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 h _ h1) _ h2
    simp [h3] at h4
  intro a b c h1 h2 h3
  have n1 : a ≠ b := by
    intro h; subst h; have := G.edge_lt _ h1; simp [mkE] at this
  have n2 : b ≠ c := by
    intro h; subst h; have := G.edge_lt _ h2; simp [mkE] at this
  have n3 : a ≠ c := by
    intro h; subst h; have := G.edge_lt _ h3; simp [mkE] at this
  unfold mkE at h1 h2 h3
  by_cases c1 : a < b <;> by_cases c2 : b < c <;> by_cases c3 : a < c <;>
    simp only [c1, c2, c3, ↓reduceIte] at h1 h2 h3
  · exact key a b c c1 c2 h1 h2 h3
  · omega
  · exact key a c b c3 (by omega) h3 h2 h1
  · exact key c a b (by omega) c1 h3 h1 h2
  · exact key b a c (by omega) c3 h1 h3 h2
  · exact key b c a c2 (by omega) h2 h3 h1
  · omega
  · exact key c b a (by omega) (by omega) h2 h1 h3

/-- The complete graph on five vertices. -/
def K5 : Graph where
  verts := [0, 1, 2, 3, 4]
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  verts_nodup := by decide
  edges_nodup := by decide
  edge_lt := by decide
  edge_left := by decide
  edge_right := by decide

/-- The complete bipartite graph on `{0, 1, 2}` and `{3, 4, 5}`. -/
def K33 : Graph where
  verts := [0, 1, 2, 3, 4, 5]
  edges := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
  verts_nodup := by decide
  edges_nodup := by decide
  edge_lt := by decide
  edge_left := by decide
  edge_right := by decide

/-- **`K₅` is not planar.** -/
theorem K5_not_planar : ¬ K5.Planar := fun h => absurd (h.edges_le (by decide)) (by decide)

theorem K33_triangleFree : K33.TriangleFree := triangleFreeB_sound _ (by decide +kernel)

/-- **`K₃,₃` is not planar.** -/
theorem K33_not_planar : ¬ K33.Planar :=
  fun h => absurd (h.edges_le_triangleFree K33_triangleFree (by decide)) (by decide)

/-- A graph containing a listed copy of a non-planar graph is not planar. -/
theorem not_planar_of_subgraph {G H : Graph} (h : ∀ e ∈ H.edges, e ∈ G.edges) (hH : ¬ H.Planar) :
    ¬ G.Planar := fun hG => hH (hG.subgraph h)

/-- **`K₇` triangulates the torus but is not planar:** 21 edges exceed the bound 15. -/
theorem K7_torus_not_planar : torus7.verts.length = 7 ∧ torus7.edges.length = 21 ∧
    ¬ torus7.toGraph.Planar :=
  ⟨rfl, rfl, fun h => absurd (h.edges_le (by decide)) (by decide)⟩

/-- The edge graph of the 6-vertex projective plane, which is `K₆`, is not planar. -/
theorem K6_not_planar : ¬ proj6.toGraph.Planar :=
  fun h => absurd (h.edges_le (by decide)) (by decide)

/-! ## Edge graphs of spheres are planar -/

theorem inSpan_map_bd2 (c : Tri → F2) : ∀ ts : List Tri,
    InSpan (ts.map (fun t => (inc2 t : Edge → F2))) (bd2 ts c)
  | [] => fun _ => rfl
  | t :: ts => by
    refine ⟨c t, ?_⟩
    have e1 : (fun e => bd2 (t :: ts) c e - c t * inc2 t e) = bd2 ts c := by
      funext e
      have : bd2 (t :: ts) c e = c t * inc2 t e + bd2 ts c e := rfl
      rw [this]; grind
    rw [e1]; exact inSpan_map_bd2 c ts

/-- **The edge graph of a triangulated sphere is planar:** when `β₁ = 0` modulo two, the triangles
span the cycle space, and every edge lies in two of them. -/
theorem ClosedSurface.planar_of_betti1 (S : ClosedSurface) (h : S.betti1 F2 = 0) :
    S.toGraph.Planar := by
  refine ⟨S.tris.map (fun t => (inc2 t : Edge → F2)), ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hB
    refine ⟨fun e he => inc2_eq_zero (fun h => he (S.tri_faces t ht e h)), fun v => ?_⟩
    have h1 := S.bd1_bd2_F2 (fun s => ind s t) v
    have h2 : bd2 S.tris (fun s => ind s t) = (inc2 t : Edge → F2) :=
      funext (fun e => lsum_ind S.tris_nodup ht (fun s => inc2 s e))
    rw [h2] at h1; exact h1
  · intro e
    rw [List.countP_map]
    by_cases he : e ∈ S.edges
    · have h2 := S.two e he
      unfold triCount at h2
      have h3 : S.tris.countP ((fun B : Chain => B e == 1) ∘ fun t => inc2 t)
          = S.tris.countP (fun t => decide (e ∈ triFaces t)) := by
        apply List.countP_congr
        intro t ht
        simp only [Function.comp, inc2_F2 t (S.tri_lt t ht), decide_eq_true_eq]
        by_cases h : e ∈ triFaces t <;> simp [h]
      omega
    · rw [List.countP_eq_zero.2 (fun t ht => ?_)]
      · omega
      · simp only [Function.comp]
        rw [inc2_eq_zero (fun h => he (S.tri_faces t ht e h))]; decide
  · intro z hz
    have hI := imOn_isSub (bd2_isLin (K := F2) S.tris) (supported_isSub S.tris)
    obtain ⟨ι, J, v, hb, hJ⟩ := hasDim_qdim (Z := KerOn (bd1 (R := F2) S.edges)
      (Supported S.edges)) hI S.edges (fun z h => h.1)
    have hJ : J.length = 0 := hJ.trans h
    have hJ := List.length_eq_zero_iff.1 hJ
    subst hJ
    obtain ⟨x, c, _, hc⟩ := hb.span z hz
    have : z = bd2 S.tris c := by
      rw [hc]; funext e
      show z e = z e - 0
      grind
    rw [this]; exact inSpan_map_bd2 c S.tris

/-- A connected closed surface with Euler characteristic two has a planar edge graph. -/
theorem ClosedSurface.planar_of_chi_two (S : ClosedSurface) (hc : S.Connected) (h : S.chi = 2) :
    S.toGraph.Planar := by
  have := (S.betti_char_two (K := F2) hc F2_char_two).2.1
  exact S.planar_of_betti1 (by omega)

theorem sphere_skeleta_planar : sphere4.toGraph.Planar ∧ sphere6.toGraph.Planar :=
  ⟨sphere4.planar_of_chi_two sphere4_connected chi_table.1,
    sphere6.planar_of_chi_two sphere6_connected chi_table.2.1⟩

/-! ## Both graphs are critical -/

/-- The double pyramid over a triangle, a sphere on five vertices with every edge except `(3, 4)`. -/
def sphere5 : ClosedSurface where
  verts := [0, 1, 2, 3, 4]
  edges :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
  tris :=
    [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (1, 2, 3), (1, 2, 4)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-- A sphere on six vertices that carries `K₃,₃` without the edge `(2, 5)`. -/
def sphere6b : ClosedSurface where
  verts := [0, 1, 2, 3, 4, 5]
  edges :=
    [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 5),
    (4, 5)]
  tris :=
    [(0, 2, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5), (1, 2, 3), (1, 2, 4), (1, 3, 5), (1, 4, 5)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-- Remove one edge from a graph and keep all vertices. -/
def Graph.deleteEdge (G : Graph) (e : Edge) : Graph where
  verts := G.verts
  edges := G.edges.erase e
  verts_nodup := G.verts_nodup
  edges_nodup := G.edges_nodup.erase e
  edge_lt := fun f hf => G.edge_lt f (List.mem_of_mem_erase hf)
  edge_left := fun f hf => G.edge_left f (List.mem_of_mem_erase hf)
  edge_right := fun f hf => G.edge_right f (List.mem_of_mem_erase hf)

/-- **One edge less and both graphs are planar.** All edges of `K₅` are alike, and so are all edges
of `K₃,₃`, so the removed edge stands for any of them. -/
theorem kuratowski_critical :
    (K5.deleteEdge (3, 4)).Planar ∧ (K33.deleteEdge (2, 5)).Planar := by
  have h5 : sphere5.toGraph.Planar := sphere5.planar_of_chi_two
    (connectedB_sound _ (by decide +kernel)) (by decide +kernel)
  have h6 : sphere6b.toGraph.Planar := sphere6b.planar_of_chi_two
    (connectedB_sound _ (by decide +kernel)) (by decide +kernel)
  exact ⟨h5.subgraph (by decide +kernel), h6.subgraph (by decide +kernel)⟩

/-! ## Degrees, degeneracy and colourings -/

/-- The degree of a vertex. -/
def Graph.degree (G : Graph) (v : Nat) : Nat := G.edges.countP (fun e => decide (IsEnd v e))

/-- **Handshake lemma.** -/
theorem Graph.degree_sum (G : Graph) : nsum G.verts G.degree = 2 * G.edges.length := by
  have h1 : nsum G.verts G.degree
      = nsum G.verts (fun v => nsum G.edges (fun e => if decide (IsEnd v e) then 1 else 0)) :=
    nsum_congr (fun v _ => countP_eq_nsum _ _)
  rw [h1, nsum_comm, ← nsum_const]
  apply nsum_congr
  intro e he
  rw [← countP_eq_nsum, List.countP_eq_length_filter]
  have hlt := G.edge_lt e he
  have hp : (G.verts.filter (fun v => decide (IsEnd v e))).Perm [e.1, e.2] := by
    rw [List.perm_ext_iff_of_nodup (G.verts_nodup.filter _) (by simp; omega)]
    intro v
    rw [List.mem_filter, decide_eq_true_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨G.edge_left e he, .inl rfl⟩
      · exact ⟨G.edge_right e he, .inr rfl⟩
  exact hp.length_eq

/-- If the edges are fewer than `(d + 1) V / 2`, some vertex has degree at most `d`. -/
theorem Graph.exists_low_degree (G : Graph) (d : Nat)
    (h : 2 * G.edges.length < (d + 1) * G.verts.length) : ∃ v ∈ G.verts, G.degree v ≤ d := by
  apply Classical.byContradiction
  intro hno
  have h1 : nsum G.verts (fun _ => d + 1) ≤ nsum G.verts G.degree :=
    nsum_le (fun v hv => Classical.byContradiction (fun h => hno ⟨v, hv, by omega⟩))
  rw [nsum_const, G.degree_sum] at h1
  omega

/-- **Every nonempty planar graph has a vertex of degree at most five.** -/
theorem Graph.Planar.degree_le_five {G : Graph} (hG : G.Planar) (hV : G.verts ≠ []) :
    ∃ v ∈ G.verts, G.degree v ≤ 5 := by
  apply G.exists_low_degree
  have hp := List.length_pos_iff.2 hV
  by_cases h3 : 3 ≤ G.verts.length
  · have := hG.edges_le h3; omega
  · have h := G.edges_le
    have : G.verts.length = 1 ∨ G.verts.length = 2 := by omega
    rcases this with h1 | h1 <;> rw [h1] at h ⊢ <;> omega

/-- A nonempty triangle-free planar graph has a vertex of degree at most three. -/
theorem Graph.Planar.degree_le_three {G : Graph} (hG : G.Planar) (hT : G.TriangleFree)
    (hV : G.verts ≠ []) : ∃ v ∈ G.verts, G.degree v ≤ 3 := by
  apply G.exists_low_degree
  have hp := List.length_pos_iff.2 hV
  by_cases h3 : 3 ≤ G.verts.length
  · have := hG.edges_le_triangleFree hT h3; omega
  · have h := G.edges_le
    have : G.verts.length = 1 ∨ G.verts.length = 2 := by omega
    rcases this with h1 | h1 <;> rw [h1] at h ⊢ <;> omega

/-- Remove a vertex and all edges at it. -/
def Graph.deleteVertex (G : Graph) (v : Nat) : Graph where
  verts := G.verts.erase v
  edges := G.edges.filter (fun e => !decide (IsEnd v e))
  verts_nodup := G.verts_nodup.erase v
  edges_nodup := G.edges_nodup.filter _
  edge_lt := fun e he => G.edge_lt e (List.mem_filter.1 he).1
  edge_left := by
    intro e he
    have h := List.mem_filter.1 he
    rw [G.verts_nodup.mem_erase_iff]
    exact ⟨fun h' => by simp [IsEnd, h'] at h, G.edge_left e h.1⟩
  edge_right := by
    intro e he
    have h := List.mem_filter.1 he
    rw [G.verts_nodup.mem_erase_iff]
    exact ⟨fun h' => by simp [IsEnd, h'] at h, G.edge_right e h.1⟩

theorem Graph.deleteVertex_edges (G : Graph) (v : Nat) :
    ∀ e ∈ (G.deleteVertex v).edges, e ∈ G.edges := fun _ he => (List.mem_filter.1 he).1

/-- A list of at most `d` colours misses one of `d + 1`. -/
theorem exists_unused {d : Nat} (L : List (Fin (d + 1))) (h : L.length ≤ d) : ∃ k, k ∉ L := by
  apply Classical.byContradiction
  intro hno
  have hn : (List.finRange (d + 1)).Nodup := List.nodup_finRange _
  have := hn.length_le_of_subset (l₂ := L)
    (fun k _ => Classical.byContradiction (fun h => hno ⟨k, h⟩))
  rw [List.length_finRange] at this
  omega

/-- **Greedy colouring.** In a class of graphs closed under deleting vertices, where every
nonempty member has a vertex of degree at most `d`, all members have a proper colouring with
`d + 1` colours. -/
theorem greedy_coloring (d : Nat) (P : Graph → Prop) (hdel : ∀ G v, P G → P (G.deleteVertex v))
    (hlow : ∀ G, P G → G.verts ≠ [] → ∃ v ∈ G.verts, G.degree v ≤ d) :
    ∀ G, P G → ∃ c : Nat → Fin (d + 1), ∀ e ∈ G.edges, c e.1 ≠ c e.2 := by
  have key : ∀ n, ∀ G : Graph, G.verts.length = n → P G →
      ∃ c : Nat → Fin (d + 1), ∀ e ∈ G.edges, c e.1 ≠ c e.2 := by
    intro n
    induction n with
    | zero =>
      intro G hn _
      refine ⟨fun _ => 0, fun e he => ?_⟩
      have := G.edge_left e he
      rw [List.length_eq_zero_iff.1 hn] at this
      simp at this
    | succ n ih =>
      intro G hn hP
      obtain ⟨v, hv, hd⟩ := hlow G hP (List.ne_nil_of_length_pos (by omega))
      obtain ⟨c, hc⟩ := ih (G.deleteVertex v)
        (by show (G.verts.erase v).length = n; rw [List.length_erase_of_mem hv]; omega)
        (hdel G v hP)
      obtain ⟨k, hk⟩ := exists_unused
        ((G.edges.filter (fun e => decide (IsEnd v e))).map
          (fun e => if e.1 = v then c e.2 else c e.1))
        (by rw [List.length_map, ← List.countP_eq_length_filter]; exact hd)
      refine ⟨fun u => if u = v then k else c u, fun e he => ?_⟩
      have hlt := G.edge_lt e he
      by_cases h1 : e.1 = v
      · have h2 : e.2 ≠ v := by omega
        simp only [eq_true h1, eq_false h2, ↓reduceIte]
        intro h
        apply hk
        refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, ?_⟩
        · simp [IsEnd, h1]
        · rw [ite_eq_left h1]; exact h.symm
      · by_cases h2 : e.2 = v
        · simp only [eq_false h1, eq_true h2, ↓reduceIte]
          intro h
          apply hk
          refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, ?_⟩
          · simp [IsEnd, h2]
          · rw [ite_eq_right h1]; exact h
        · simp only [eq_false h1, eq_false h2, ↓reduceIte]
          apply hc e
          refine List.mem_filter.2 ⟨he, ?_⟩
          have : ¬ IsEnd v e := fun h => h.elim (fun h => h1 h.symm) (fun h => h2 h.symm)
          rw [decide_eq_false this]; rfl
  exact fun G hP => key _ G rfl hP

/-- **Six colours suffice for every planar graph.** -/
theorem Graph.Planar.six_colorable {G : Graph} (hG : G.Planar) :
    ∃ c : Nat → Fin 6, ∀ e ∈ G.edges, c e.1 ≠ c e.2 :=
  greedy_coloring 5 Graph.Planar (fun G v h => h.subgraph (G.deleteVertex_edges v))
    (fun _ h hV => h.degree_le_five hV) G hG

/-- Four colours suffice for every triangle-free planar graph. -/
theorem Graph.Planar.four_colorable {G : Graph} (hG : G.Planar) (hT : G.TriangleFree) :
    ∃ c : Nat → Fin 4, ∀ e ∈ G.edges, c e.1 ≠ c e.2 :=
  greedy_coloring 3 (fun G => G.Planar ∧ G.TriangleFree)
    (fun G v h => ⟨h.1.subgraph (G.deleteVertex_edges v), fun a b c h1 h2 h3 =>
      h.2 a b c (G.deleteVertex_edges v _ h1) (G.deleteVertex_edges v _ h2)
        (G.deleteVertex_edges v _ h3)⟩)
    (fun _ h hV => h.1.degree_le_three h.2 hV) G ⟨hG, hT⟩

end SimplicialTopology
