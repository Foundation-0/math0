/-!
# Finite sums over lists and dimensions of quotient spaces

Vectors are functions `σ → K` on an arbitrary index type `σ`. Finiteness enters
only through a finite list that carries the support. The central notion is the
dimension of a quotient `Z / B`, given by a family that is independent modulo
`B` and spans `Z` modulo `B`. Ordinary dimension is the case `B = 0`, and Betti
numbers are the case `cycles / boundaries`.
-/

namespace SimplicialTopology

open Lean.Grind (CommRing Field)

/-! ## Sums over lists -/

section Sums

variable {R : Type} [CommRing R] {ι κ : Type}

/-- Sum of `f` over the entries of a list. -/
def lsum : List ι → (ι → R) → R
  | [], _ => 0
  | a :: t, f => f a + lsum t f

theorem lsum_nil (f : ι → R) : lsum [] f = 0 := rfl

theorem lsum_cons (a : ι) (t : List ι) (f : ι → R) : lsum (a :: t) f = f a + lsum t f := rfl

theorem lsum_append (L M : List ι) (f : ι → R) : lsum (L ++ M) f = lsum L f + lsum M f := by
  induction L with
  | nil => simp only [List.nil_append, lsum_nil]; grind
  | cons a t ih => simp only [List.cons_append, lsum_cons, ih]; grind

theorem lsum_congr {L : List ι} {f g : ι → R} (h : ∀ a ∈ L, f a = g a) : lsum L f = lsum L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [lsum_cons, lsum_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem lsum_eq_zero {L : List ι} {f : ι → R} (h : ∀ a ∈ L, f a = 0) : lsum L f = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [lsum_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]; grind

theorem lsum_add (L : List ι) (f g : ι → R) :
    lsum L (fun a => f a + g a) = lsum L f + lsum L g := by
  induction L with
  | nil => simp only [lsum_nil]; grind
  | cons a t ih => simp only [lsum_cons, ih]; grind

theorem lsum_sub (L : List ι) (f g : ι → R) :
    lsum L (fun a => f a - g a) = lsum L f - lsum L g := by
  induction L with
  | nil => simp only [lsum_nil]; grind
  | cons a t ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_left (L : List ι) (c : R) (f : ι → R) :
    lsum L (fun a => c * f a) = c * lsum L f := by
  induction L with
  | nil => simp only [lsum_nil]; grind
  | cons a t ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_right (L : List ι) (c : R) (f : ι → R) :
    lsum L (fun a => f a * c) = lsum L f * c := by
  induction L with
  | nil => simp only [lsum_nil]; grind
  | cons a t ih => simp only [lsum_cons, ih]; grind

/-- Exchange of two finite sums. -/
theorem lsum_comm (L : List ι) (M : List κ) (f : ι → κ → R) :
    lsum L (fun a => lsum M (f a)) = lsum M (fun b => lsum L (fun a => f a b)) := by
  induction L with
  | nil => simp only [lsum_nil]; exact (lsum_eq_zero (fun _ _ => rfl)).symm
  | cons a t ih => simp only [lsum_cons, ih, lsum_add]

theorem lsum_map (L : List κ) (g : κ → ι) (f : ι → R) :
    lsum (L.map g) f = lsum L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, lsum_cons, ih]

theorem lsum_flatMap (L : List κ) (g : κ → List ι) (f : ι → R) :
    lsum (L.flatMap g) f = lsum L (fun a => lsum (g a) f) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, lsum_append, lsum_cons, ih]

/-- Pull one entry to the front of a sum. -/
theorem lsum_middle (A B : List ι) (a : ι) (f : ι → R) :
    lsum (A ++ a :: B) f = f a + lsum (A ++ B) f := by
  simp only [lsum_append, lsum_cons]; grind

/-- The indicator of equality, with values in any commutative ring. -/
def ind [DecidableEq ι] (a b : ι) : R := if a = b then 1 else 0

theorem ind_self [DecidableEq ι] (a : ι) : (ind a a : R) = 1 := by simp [ind]

theorem ind_ne [DecidableEq ι] {a b : ι} (h : a ≠ b) : (ind a b : R) = 0 := by simp [ind, h]

theorem ind_comm [DecidableEq ι] (a b : ι) : (ind a b : R) = ind b a := by
  unfold ind; grind

/-- Summing against an indicator over a duplicate-free list picks out one value. -/
theorem lsum_ind [DecidableEq ι] {L : List ι} (hL : L.Nodup) {b : ι} (hb : b ∈ L) (g : ι → R) :
    lsum L (fun a => ind a b * g a) = g b := by
  induction L with
  | nil => simp at hb
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [lsum_cons]
    by_cases hab : a = b
    · subst hab
      rw [ind_self, lsum_eq_zero (fun c hc => by
        have : c ≠ a := fun h => hL.1 (by rw [← h]; exact hc)
        rw [ind_ne this]; grind)]
      grind
    · have hb' : b ∈ t := by
        rcases List.mem_cons.1 hb with h | h
        · exact absurd h.symm hab
        · exact h
      rw [ih hL.2 hb', ind_ne hab]; grind

/-- If a sum vanishes and one entry is nonzero, a different entry is nonzero. -/
theorem exists_other_of_lsum_zero {L : List ι} (hL : L.Nodup) {f : ι → R} (h : lsum L f = 0)
    {a : ι} (ha : a ∈ L) (hfa : f a ≠ 0) : ∃ b ∈ L, b ≠ a ∧ f b ≠ 0 := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
  apply Classical.byContradiction
  intro hno
  rw [lsum_middle] at h
  have hz : lsum (A ++ B) f = 0 := by
    apply lsum_eq_zero
    intro c hc
    apply Classical.byContradiction
    intro hfc
    refine hno ⟨c, ?_, ?_, hfc⟩
    · grind
    · intro hca
      subst hca
      rw [List.nodup_append] at hL
      grind
  rw [hz] at h
  apply hfa
  grind

end Sums

/-! ## Subspaces, spanning and independence modulo a subspace -/

section Dimension

variable {K : Type} [Field K] {σ τ ι κ : Type}

/-- A linear combination of the family `v` over the index list `J`. -/
def lincomb (J : List ι) (x : ι → K) (v : ι → σ → K) : σ → K :=
  fun s => lsum J (fun j => x j * v j s)

/-- A linear subspace of the space of functions `σ → K`. -/
structure IsSub (S : (σ → K) → Prop) : Prop where
  zero : S (fun _ => 0)
  add : ∀ u v, S u → S v → S (fun s => u s + v s)
  smul : ∀ (c : K) u, S u → S (fun s => c * u s)

theorem IsSub.sub {S : (σ → K) → Prop} (hS : IsSub S) {u v : σ → K} (hu : S u) (hv : S v) :
    S (fun s => u s - v s) := by
  have := hS.add u _ hu (hS.smul (-1) v hv)
  have e : (fun s => u s - v s) = (fun s => u s + -1 * v s) := by funext s; grind
  rw [e]; exact this

theorem IsSub.lincomb {S : (σ → K) → Prop} (hS : IsSub S) (J : List ι) (x : ι → K)
    (v : ι → σ → K) (h : ∀ j ∈ J, S (v j)) : S (lincomb J x v) := by
  induction J with
  | nil => exact hS.zero
  | cons a t ih =>
    exact hS.add _ _ (hS.smul (x a) (v a) (h a (by simp))) (ih (fun j hj => h j (by simp [hj])))

/-- More unknowns than equations: a homogeneous linear system has a nonzero solution. -/
theorem exists_nontrivial_relation (L : List σ) : ∀ (J : List ι) (v : ι → σ → K), J.Nodup →
    L.length < J.length →
    ∃ x : ι → K, (∃ j ∈ J, x j ≠ 0) ∧ ∀ s ∈ L, lincomb J x v s = 0 := by
  induction L with
  | nil =>
    intro J v _ hlt
    cases J with
    | nil => simp at hlt
    | cons a t =>
      exact ⟨fun _ => 1, ⟨a, by simp, fun h => Field.zero_ne_one h.symm⟩, by simp⟩
  | cons s L ih =>
    intro J v hJ hlt
    by_cases hall : ∀ j ∈ J, v j s = 0
    · obtain ⟨x, hx, hsol⟩ := ih J v hJ (by simp at hlt; omega)
      refine ⟨x, hx, ?_⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact lsum_eq_zero (fun j hj => by rw [hall j hj]; grind)
      · exact hsol t ht
    · have : ∃ j ∈ J, v j s ≠ 0 := by
        apply Classical.byContradiction
        intro h
        exact hall (fun j hj => Classical.byContradiction (fun h' => h ⟨j, hj, h'⟩))
      obtain ⟨p, hp, hps⟩ := this
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
      have hnd : (A ++ B).Nodup ∧ p ∉ A ++ B := by
        have := (List.perm_middle (a := p) (l₁ := A) (l₂ := B)).nodup_iff.1 hJ
        rw [List.nodup_cons] at this
        exact ⟨this.2, this.1⟩
      obtain ⟨x, ⟨j, hj, hxj⟩, hsol⟩ := ih (A ++ B) (fun j t => v j t - v j s * (v p s)⁻¹ * v p t)
        hnd.1 (by simp at hlt ⊢; omega)
      classical
      let y : ι → K := fun j =>
        if j = p then - lsum (A ++ B) (fun j => x j * (v j s * (v p s)⁻¹)) else x j
      have hy : ∀ t, lincomb (A ++ p :: B) y v t
          = lincomb (A ++ B) x (fun j t => v j t - v j s * (v p s)⁻¹ * v p t) t := by
        intro t
        unfold lincomb
        rw [lsum_middle]
        have h1 : lsum (A ++ B) (fun j => y j * v j t) = lsum (A ++ B) (fun j => x j * v j t) := by
          apply lsum_congr
          intro a ha
          have : a ≠ p := fun h => hnd.2 (h ▸ ha)
          simp [y, this]
        have h2 : lsum (A ++ B) (fun j => x j * (v j t - v j s * (v p s)⁻¹ * v p t))
            = lsum (A ++ B) (fun j => x j * v j t)
              - lsum (A ++ B) (fun j => x j * (v j s * (v p s)⁻¹)) * v p t := by
          rw [← lsum_mul_right, ← lsum_sub]
          apply lsum_congr
          intro a _
          grind
        rw [h1, h2]
        have h3 : y p = - lsum (A ++ B) (fun j => x j * (v j s * (v p s)⁻¹)) := by simp [y]
        rw [h3]
        grind
      refine ⟨y, ⟨j, by grind, ?_⟩, ?_⟩
      · have : j ≠ p := fun h => hnd.2 (h ▸ hj)
        simpa [y, this] using hxj
      · intro t ht
        rw [hy]
        rcases List.mem_cons.1 ht with rfl | ht
        · apply lsum_eq_zero
          intro a _
          have := Field.mul_inv_cancel hps
          grind
        · exact hsol t ht

/-- The family `v` over `J` is a basis of the quotient `Z / B`. -/
structure RelBasis (B Z : (σ → K) → Prop) (J : List ι) (v : ι → σ → K) : Prop where
  nodup : J.Nodup
  mem : ∀ j ∈ J, Z (v j)
  indep : ∀ x : ι → K, B (lincomb J x v) → ∀ j ∈ J, x j = 0
  span : ∀ z, Z z → ∃ x : ι → K, B (fun s => z s - lincomb J x v s)

/-- The quotient `Z / B` has dimension `d`. -/
def HasDim (B Z : (σ → K) → Prop) (d : Nat) : Prop :=
  ∃ (ι : Type) (J : List ι) (v : ι → σ → K), RelBasis B Z J v ∧ J.length = d

/-- A family that spans `Z` modulo `B` is at least as long as an independent one. -/
theorem length_le_of_span {B Z : (σ → K) → Prop} (hB : IsSub B) {J : List ι} {v : ι → σ → K}
    (hspan : ∀ z, Z z → ∃ x : ι → K, B (fun s => z s - lincomb J x v s)) {J' : List κ}
    {w : κ → σ → K} (hnd : J'.Nodup)
    (hmem : ∀ j ∈ J', Z (w j)) (hind : ∀ x : κ → K, B (lincomb J' x w) → ∀ j ∈ J', x j = 0) :
    J'.length ≤ J.length := by
  apply Classical.byContradiction
  intro hlt
  have hM : ∀ k : κ, ∃ m : ι → K, k ∈ J' → B (fun s => w k s - lincomb J m v s) := by
    intro k
    by_cases hk : k ∈ J'
    · obtain ⟨m, hm⟩ := hspan (w k) (hmem k hk)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  obtain ⟨M, hM⟩ := Classical.axiomOfChoice hM
  obtain ⟨x, ⟨j, hj, hxj⟩, hsol⟩ := exists_nontrivial_relation J J' M hnd (by omega)
  apply hxj
  refine hind x ?_ j hj
  have hb := hB.lincomb J' x (fun k s => w k s - lincomb J (M k) v s) hM
  have e : lincomb J' x (fun k s => w k s - lincomb J (M k) v s) = lincomb J' x w := by
    funext s
    unfold lincomb
    have h1 : lsum J' (fun k => x k * (w k s - lsum J (fun i => M k i * v i s)))
        = lsum J' (fun k => x k * w k s)
          - lsum J' (fun k => lsum J (fun i => x k * (M k i * v i s))) := by
      rw [← lsum_sub]
      apply lsum_congr
      intro k _
      rw [lsum_mul_left]
      grind
    rw [h1, lsum_comm]
    have h2 : lsum J (fun i => lsum J' (fun k => x k * (M k i * v i s))) = 0 := by
      apply lsum_eq_zero
      intro i hi
      have := hsol i hi
      unfold lincomb at this
      have e2 : lsum J' (fun k => x k * (M k i * v i s))
          = lsum J' (fun k => x k * M k i) * v i s := by
        rw [← lsum_mul_right]
        apply lsum_congr
        intro k _
        grind
      rw [e2, this]
      grind
    rw [h2]
    grind
  rw [e] at hb
  exact hb

theorem RelBasis.length_le {B Z : (σ → K) → Prop} (hB : IsSub B) {J : List ι} {v : ι → σ → K}
    (h : RelBasis B Z J v) {J' : List κ} {w : κ → σ → K} (hnd : J'.Nodup)
    (hmem : ∀ j ∈ J', Z (w j)) (hind : ∀ x : κ → K, B (lincomb J' x w) → ∀ j ∈ J', x j = 0) :
    J'.length ≤ J.length := length_le_of_span hB h.span hnd hmem hind

/-- The dimension of a quotient is well defined. -/
theorem HasDim.unique {B Z : (σ → K) → Prop} (hB : IsSub B) {d e : Nat} (hd : HasDim B Z d)
    (he : HasDim B Z e) : d = e := by
  obtain ⟨_, J, v, h, rfl⟩ := hd
  obtain ⟨_, J', w, h', rfl⟩ := he
  have h1 := h.length_le hB h'.nodup h'.mem h'.indep
  have h2 := h'.length_le hB h.nodup h.mem h.indep
  omega

/-- Functions supported on the list `L`. -/
def Supported (L : List σ) (z : σ → K) : Prop := ∀ s, s ∉ L → z s = 0

theorem supported_isSub (L : List σ) : IsSub (Supported (K := K) L) where
  zero := fun _ _ => rfl
  add := fun u v hu hv s hs => by simp only [hu s hs, hv s hs]; grind
  smul := fun c u hu s hs => by simp only [hu s hs]; grind

/-- The zero subspace. -/
def IsZero (z : σ → K) : Prop := ∀ s, z s = 0

theorem isZero_isSub : IsSub (IsZero (K := K) (σ := σ)) where
  zero := fun _ => rfl
  add := fun u v hu hv s => by simp only [hu s, hv s]; grind
  smul := fun c u hu s => by simp only [hu s]; grind

theorem exists_last {P : Nat → Prop} (h0 : P 0) (n : Nat) (hn : ∀ d, P d → d ≤ n) :
    ∃ d, P d ∧ ¬ P (d + 1) := by
  apply Classical.byContradiction
  intro h
  have : ∀ d, P d := by
    intro d
    induction d with
    | zero => exact h0
    | succ d ih => exact Classical.byContradiction (fun h' => h ⟨d, ih, h'⟩)
  have := hn (n + 1) (this (n + 1))
  omega

/-- A quotient of finitely supported spaces has a dimension. -/
theorem HasDim.exists {B Z : (σ → K) → Prop} (hB : IsSub B) (L : List σ)
    (hZ : ∀ z, Z z → Supported L z) : ∃ d, HasDim B Z d := by
  let P : Nat → Prop := fun d => ∃ (ι : Type) (J : List ι) (v : ι → σ → K), J.Nodup ∧
    J.length = d ∧ (∀ j ∈ J, Z (v j)) ∧
    ∀ x : ι → K, B (lincomb J x v) → ∀ j ∈ J, x j = 0
  have h0 : P 0 := ⟨Nat, [], fun _ _ => 0, by simp, rfl, by simp, by simp⟩
  have hn : ∀ d, P d → d ≤ L.length := by
    rintro d ⟨ι, J, v, hnd, rfl, hm, hi⟩
    apply Classical.byContradiction
    intro hlt
    obtain ⟨x, ⟨j, hj, hxj⟩, hsol⟩ := exists_nontrivial_relation L J v hnd (by omega)
    apply hxj
    refine hi x ?_ j hj
    have : lincomb J x v = fun _ => 0 := by
      funext s
      by_cases hs : s ∈ L
      · exact hsol s hs
      · exact lsum_eq_zero (fun j hj => by rw [hZ _ (hm j hj) s hs]; grind)
    rw [this]
    exact hB.zero
  obtain ⟨d, ⟨ι, J, v, hnd, hl, hm, hi⟩, hmax⟩ := exists_last h0 L.length hn
  refine ⟨d, ι, J, v, ⟨hnd, hm, hi, ?_⟩, hl⟩
  intro z hz
  apply Classical.byContradiction
  intro hno
  apply hmax
  refine ⟨Option ι, none :: J.map some, fun o => o.elim z v, ?_, by simp [hl], ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨by simp, ?_⟩
    exact List.Pairwise.map some (fun a b h h' => h (Option.some.inj h')) hnd
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact hz
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
      exact hm a ha
  · intro x hx
    have e : ∀ s, lincomb (none :: J.map some) x (fun o => o.elim z v) s
        = x none * z s + lincomb J (fun j => x (some j)) v s := by
      intro s
      unfold lincomb
      rw [lsum_cons, lsum_map]
      rfl
    by_cases hc : x none = 0
    · have : lincomb (none :: J.map some) x (fun o => o.elim z v)
          = lincomb J (fun j => x (some j)) v := by
        funext s
        rw [e s, hc]; grind
      rw [this] at hx
      have hx' := hi _ hx
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hc
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
        exact hx' a ha
    · exfalso
      apply hno
      refine ⟨fun j => -(x none)⁻¹ * x (some j), ?_⟩
      have := hB.smul (x none)⁻¹ _ hx
      have e2 : (fun s => z s - lincomb J (fun j => -(x none)⁻¹ * x (some j)) v s)
          = fun s => (x none)⁻¹ * lincomb (none :: J.map some) x (fun o => o.elim z v) s := by
        funext s
        rw [e s]
        have e3 : lincomb J (fun j => -(x none)⁻¹ * x (some j)) v s
            = -(x none)⁻¹ * lincomb J (fun j => x (some j)) v s := by
          unfold lincomb
          rw [← lsum_mul_left]
          apply lsum_congr
          intro a _
          grind
        rw [e3]
        have := Field.mul_inv_cancel hc
        grind
      rw [e2]
      exact this

/-- Dimensions add along `A ⊆ B ⊆ Z`. -/
theorem HasDim.add {A B Z : (σ → K) → Prop} (hB : IsSub B)
    (hAB : ∀ z, A z → B z) (hBZ : ∀ z, B z → Z z) {b d : Nat} (h1 : HasDim A B b)
    (h2 : HasDim B Z d) : HasDim A Z (b + d) := by
  obtain ⟨ι, J, v, hv, rfl⟩ := h1
  obtain ⟨κ, J', w, hw, rfl⟩ := h2
  have key : ∀ (x : ι ⊕ κ → K) s,
      lincomb (J.map Sum.inl ++ J'.map Sum.inr) x (fun i => Sum.elim v w i) s
        = lincomb J (fun i => x (.inl i)) v s + lincomb J' (fun i => x (.inr i)) w s := by
    intro x s
    unfold lincomb
    rw [lsum_append, lsum_map, lsum_map]
    rfl
  refine ⟨ι ⊕ κ, J.map Sum.inl ++ J'.map Sum.inr, fun i => Sum.elim v w i, ⟨?_, ?_, ?_, ?_⟩,
    by simp⟩
  · rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b h h' => h (Sum.inl.inj h')) hv.nodup,
      List.Pairwise.map _ (fun a b h h' => h (Sum.inr.inj h')) hw.nodup, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      exact hBZ _ (hv.mem a ha)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      exact hw.mem a ha
  · intro x hx
    have hBv : B (lincomb J (fun i => x (.inl i)) v) := hB.lincomb _ _ _ hv.mem
    have hBw : B (lincomb J' (fun i => x (.inr i)) w) := by
      have := hB.sub (hAB _ hx) hBv
      have e : lincomb J' (fun i => x (.inr i)) w = fun s =>
          lincomb (J.map Sum.inl ++ J'.map Sum.inr) x (fun i => Sum.elim v w i) s
            - lincomb J (fun i => x (.inl i)) v s := by
        funext s; rw [key]; grind
      rw [e]; exact this
    have h0 := hw.indep _ hBw
    have hAv : A (lincomb J (fun i => x (.inl i)) v) := by
      have e : lincomb J (fun i => x (.inl i)) v
          = lincomb (J.map Sum.inl ++ J'.map Sum.inr) x (fun i => Sum.elim v w i) := by
        funext s
        rw [key]
        have : lincomb J' (fun i => x (.inr i)) w s = 0 :=
          lsum_eq_zero (fun j hj => by show x (.inr j) * w j s = 0; rw [h0 j hj]; grind)
        rw [this]; grind
      rw [e]; exact hx
    have h0' := hv.indep _ hAv
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      exact h0' a ha
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      exact h0 a ha
  · intro z hz
    obtain ⟨y, hy⟩ := hw.span z hz
    obtain ⟨x, hx⟩ := hv.span _ hy
    refine ⟨fun i => Sum.elim x y i, ?_⟩
    have e : (fun s => z s - lincomb (J.map Sum.inl ++ J'.map Sum.inr) (fun i => Sum.elim x y i)
        (fun i => Sum.elim v w i) s)
        = fun s => z s - lincomb J' y w s - lincomb J x v s := by
      funext s
      rw [key]
      simp only [Sum.elim_inl, Sum.elim_inr]
      grind
    rw [e]; exact hx

/-- The coordinate space on a duplicate-free list has the length of the list as dimension. -/
theorem hasDim_supported [DecidableEq σ] {L : List σ} (hL : L.Nodup) :
    HasDim (IsZero (K := K)) (Supported L) L.length := by
  have key : ∀ (x : σ → K) s, s ∈ L → lincomb L x (fun j s => ind j s) s = x s := by
    intro x s hs
    unfold lincomb
    rw [← lsum_ind hL hs x]
    apply lsum_congr
    intro a _
    grind
  have off : ∀ (x : σ → K) s, s ∉ L → lincomb L x (fun j s => ind j s) s = 0 := by
    intro x s hs
    apply lsum_eq_zero
    intro a ha
    have : a ≠ s := fun h => hs (h ▸ ha)
    show x a * ind a s = 0
    rw [ind_ne this]; grind
  refine ⟨σ, L, fun j s => ind j s, ⟨hL, ?_, ?_, ?_⟩, rfl⟩
  · intro j hj s hs
    exact ind_ne (fun h => hs (h ▸ hj))
  · intro x hx j hj
    rw [← key x j hj]; exact hx j
  · intro z hz
    refine ⟨z, fun s => ?_⟩
    show z s - _ = 0
    by_cases hs : s ∈ L
    · rw [key z s hs]; grind
    · rw [off z s hs, hz s hs]; grind

/-- A linear map between function spaces. -/
structure IsLin (T : (σ → K) → (τ → K)) : Prop where
  add : ∀ u v, T (fun s => u s + v s) = fun t => T u t + T v t
  smul : ∀ (c : K) u, T (fun s => c * u s) = fun t => c * T u t

theorem IsLin.zero {T : (σ → K) → (τ → K)} (hT : IsLin T) : T (fun _ => 0) = fun _ => 0 := by
  have := hT.smul 0 (fun _ => 0)
  have e : (fun _ : σ => (0 : K) * 0) = fun _ => 0 := by funext; grind
  rw [e] at this
  rw [this]
  funext t
  grind

theorem IsLin.sub {T : (σ → K) → (τ → K)} (hT : IsLin T) (u v : σ → K) :
    T (fun s => u s - v s) = fun t => T u t - T v t := by
  have e : (fun s => u s - v s) = fun s => u s + (-1) * v s := by funext; grind
  rw [e, hT.add u (fun s => (-1) * v s), hT.smul]
  funext t
  grind

theorem IsLin.map_lincomb {T : (σ → K) → (τ → K)} (hT : IsLin T) (J : List ι) (x : ι → K)
    (v : ι → σ → K) : T (lincomb J x v) = lincomb J x (fun j => T (v j)) := by
  induction J with
  | nil => exact hT.zero
  | cons a t ih =>
    have : lincomb (a :: t) x v = fun s => (fun s => x a * v a s) s + lincomb t x v s := rfl
    rw [this, hT.add, hT.smul, ih]
    rfl

/-- Vectors of `S` that `T` sends to zero. -/
def KerOn (T : (σ → K) → (τ → K)) (S : (σ → K) → Prop) (z : σ → K) : Prop := S z ∧ IsZero (T z)

/-- Images under `T` of vectors of `S`. -/
def ImOn (T : (σ → K) → (τ → K)) (S : (σ → K) → Prop) (y : τ → K) : Prop := ∃ z, S z ∧ T z = y

theorem kerOn_isSub {T : (σ → K) → (τ → K)} (hT : IsLin T) {S : (σ → K) → Prop} (hS : IsSub S) :
    IsSub (KerOn T S) where
  zero := ⟨hS.zero, fun t => by rw [hT.zero]⟩
  add := fun u v hu hv => ⟨hS.add _ _ hu.1 hv.1, by
    rw [hT.add]; exact isZero_isSub.add _ _ hu.2 hv.2⟩
  smul := fun c u hu => ⟨hS.smul _ _ hu.1, by rw [hT.smul]; exact isZero_isSub.smul _ _ hu.2⟩

theorem imOn_isSub {T : (σ → K) → (τ → K)} (hT : IsLin T) {S : (σ → K) → Prop} (hS : IsSub S) :
    IsSub (ImOn T S) where
  zero := ⟨_, hS.zero, hT.zero⟩
  add := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, hS.add _ _ ha hb, hT.add a b⟩
  smul := by
    rintro c _ ⟨a, ha, rfl⟩
    exact ⟨_, hS.smul c _ ha, hT.smul c a⟩

/-- First isomorphism theorem at the level of dimensions. -/
theorem HasDim.image {T : (σ → K) → (τ → K)} (hT : IsLin T) {S : (σ → K) → Prop} (hS : IsSub S)
    {d : Nat} (h : HasDim (KerOn T S) S d) : HasDim (IsZero (K := K)) (ImOn T S) d := by
  obtain ⟨ι, J, v, hv, rfl⟩ := h
  refine ⟨ι, J, fun j => T (v j), ⟨hv.nodup, fun j hj => ⟨_, hv.mem j hj, rfl⟩, ?_, ?_⟩, rfl⟩
  · intro x hx
    apply hv.indep
    exact ⟨hS.lincomb _ _ _ hv.mem, by rw [hT.map_lincomb]; exact hx⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := hv.span z hz
    refine ⟨x, ?_⟩
    have := hx.2
    rw [hT.sub, hT.map_lincomb] at this
    exact this

/-- **Rank and nullity.** The dimensions of kernel and image add up to that of the source. -/
theorem rank_nullity {T : (σ → K) → (τ → K)} (hT : IsLin T) (L : List σ) {S : (σ → K) → Prop}
    (hS : IsSub S) (hSL : ∀ z, S z → Supported L z) {a r n : Nat}
    (ha : HasDim (IsZero (K := K)) (KerOn T S) a) (hr : HasDim (IsZero (K := K)) (ImOn T S) r)
    (hn : HasDim (IsZero (K := K)) S n) : a + r = n := by
  have hk := kerOn_isSub hT hS
  obtain ⟨d, hd⟩ := HasDim.exists (B := KerOn T S) (Z := S) hk L hSL
  have h1 := (hd.image hT hS).unique isZero_isSub hr
  subst h1
  refine (HasDim.add hk ?_ (fun z h => h.1) ha hd).unique isZero_isSub hn
  intro z hz
  have : z = fun _ => 0 := funext hz
  rw [this]; exact hk.zero

open Classical in
/-- The dimension of the quotient `Z / B` as a number (`0` when there is none). -/
noncomputable def qdim (B Z : (σ → K) → Prop) : Nat :=
  if h : ∃ d, HasDim B Z d then Classical.choose h else 0

theorem HasDim.qdim_eq {B Z : (σ → K) → Prop} (hB : IsSub B) {d : Nat} (h : HasDim B Z d) :
    qdim B Z = d := by
  have hex : ∃ d, HasDim B Z d := ⟨d, h⟩
  unfold qdim
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).unique hB h

theorem hasDim_qdim {B Z : (σ → K) → Prop} (hB : IsSub B) (L : List σ)
    (hZ : ∀ z, Z z → Supported L z) : HasDim B Z (qdim B Z) := by
  obtain ⟨d, hd⟩ := HasDim.exists hB L hZ
  rw [hd.qdim_eq hB]; exact hd

/-- Dimensions of nested spaces: a subspace has no larger dimension. -/
theorem HasDim.mono {A B Z : (σ → K) → Prop} (hA : IsSub A)
    (hBZ : ∀ z, B z → Z z) {b d : Nat} (h1 : HasDim A B b)
    (h2 : HasDim A Z d) : b ≤ d := by
  obtain ⟨ι, J, v, hv, rfl⟩ := h1
  obtain ⟨κ, J', w, hw, rfl⟩ := h2
  exact hw.length_le hA hv.nodup (fun j hj => hBZ _ (hv.mem j hj)) hv.indep

end Dimension

end SimplicialTopology
