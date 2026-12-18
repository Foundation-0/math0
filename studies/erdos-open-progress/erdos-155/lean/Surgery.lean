import Erdos155Partial

/-!
# Obstructions to moving arbitrary subsets in Erdős problem 155

Every one-mark deletion of a violating set is still too large for [1,N].
For any partition of the survivors, ask which positive translations of the
first part put the whole configuration in an interval of N positions.
A collision among translated sums forces one of two explicit relations on
the four original marks. Arbitrary partitions give directed paths, while
cuts through empty gaps give entire intervals of forbidden translations.
-/

open Erdos155Partial

namespace Surgery

/-- Pull back failure of a Sidon embedding to an equality on the source.
An identification of two marks also gives a nontrivial equality. -/
private theorem collision {S : Finset ℕ} {f : ℕ → ℕ}
    (hfail : ¬(Set.InjOn f (S : Set ℕ) ∧ IsSidon (S.image f : Set ℕ))) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      f a + f b = f c + f d ∧ ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  by_contra! h
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb he
    have hh := h a ha a ha b hb b hb (by rw [he])
    tauto
  have ht : IsSidon ((S.image f : Finset ℕ) : Set ℕ) := by
    intro x hx y hy u hu v hv he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    rcases h a ha b hb c hc d hd he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  exact hfail ⟨hi,ht⟩

open Classical in
/-- The marks on side L move by h. -/
noncomputable def move (L : Set ℕ) (h x : ℕ) : ℕ :=
  if x ∈ L then x+h else x

/-- The first two marks lie on different sides of the partition.
The remaining two either have equal colors (one-step obstruction)
or have the same ordered colors as the first pair (two-step obstruction). -/
def Block (S : Finset ℕ) (L : Set ℕ) (h : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ∈ L ∧ y ∉ L ∧ ∃ u ∈ S, ∃ v ∈ S,
    (((u ∈ L ↔ v ∈ L) ∧ y + v = x + u + h) ∨
     (u ∈ L ∧ v ∉ L ∧ y + v = x + u + 2*h))

private theorem block_of_failure {S : Finset ℕ} {L : Set ℕ} {h : ℕ}
    (hS : IsSidon (S : Set ℕ))
    (hf : ¬(Set.InjOn (move L h) (S : Set ℕ) ∧ IsSidon (S.image (move L h) : Set ℕ))) :
    Block S L h := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, d, hd, he, hne⟩ := collision hf
  have h0 : a + b ≠ c + d := fun e => hne (hS a ha c hc b hb d hd e)
  dsimp [move] at he
  by_cases pa : a ∈ L <;> by_cases pb : b ∈ L <;>
    by_cases pc : c ∈ L <;> by_cases pd : d ∈ L <;>
    simp only [pa,pb,pc,pd, if_true, if_false] at he <;>
    try omega
  · exact ⟨a,ha,d,hd,pa,pd,b,hb,c,hc,Or.inl ⟨iff_of_true pb pc, by omega⟩⟩
  · exact ⟨a,ha,c,hc,pa,pc,b,hb,d,hd,Or.inl ⟨iff_of_true pb pd, by omega⟩⟩
  · exact ⟨a,ha,c,hc,pa,pc,b,hb,d,hd,Or.inr ⟨pb,pd, by omega⟩⟩
  · exact ⟨c,hc,b,hb,pc,pb,d,hd,a,ha,Or.inl ⟨iff_of_true pd pa, by omega⟩⟩
  · exact ⟨a,ha,c,hc,pa,pc,b,hb,d,hd,Or.inl ⟨iff_of_false pb pd, by omega⟩⟩
  · exact ⟨c,hc,a,ha,pc,pa,d,hd,b,hb,Or.inl ⟨iff_of_true pd pb, by omega⟩⟩
  · exact ⟨b,hb,c,hc,pb,pc,a,ha,d,hd,Or.inl ⟨iff_of_false pa pd, by omega⟩⟩
  · exact ⟨c,hc,a,ha,pc,pa,d,hd,b,hb,Or.inr ⟨pd,pb, by omega⟩⟩
  · exact ⟨c,hc,a,ha,pc,pa,d,hd,b,hb,Or.inl ⟨iff_of_false pd pb, by omega⟩⟩
  · exact ⟨d,hd,a,ha,pd,pa,c,hc,b,hb,Or.inl ⟨iff_of_false pc pb, by omega⟩⟩

/-- Exact characterization for every translation and partition.
An identification of marks and a genuine Sidon collision are both counted. -/
theorem block_iff {S : Finset ℕ} {L : Set ℕ} {h : ℕ} (hS : IsSidon (S : Set ℕ)) :
    Block S L h ↔
      ¬(Set.InjOn (move L h) (S : Set ℕ) ∧ IsSidon (S.image (move L h) : Set ℕ)) := by
  refine ⟨?_, block_of_failure hS⟩
  rintro ⟨x,hx,y,hy,hL,hR,u,hu,v,hv,he⟩ ⟨hi,ht⟩
  have hm : move L h x + move L h u = move L h y + move L h v := by
    rcases he with ⟨hp,he⟩ | ⟨hp,hq,he⟩
    · by_cases hvL : v ∈ L <;> simp only [move,hL,hR,hp,hvL,if_true,if_false] <;> omega
    · simp only [move,hL,hR,hp,hq,if_true,if_false]
      omega
  have him (a) (ha : a ∈ S) : move L h a ∈ (S.image (move L h) : Set ℕ) :=
    Finset.mem_image_of_mem _ ha
  rcases ht _ (him x hx) _ (him y hy) _ (him u hu) _ (him v hv) hm with
    ⟨hxy,_⟩ | ⟨hxv,huy⟩
  · exact hR (hi hx hy hxy ▸ hL)
  · have hvL : v ∈ L := hi hx hv hxv ▸ hL
    have huR : u ∉ L := fun e => hR (hi hu hy huy ▸ e)
    rcases he with ⟨hp,_⟩ | ⟨hp,_⟩
    · exact huR (hp.mpr hvL)
    · exact huR hp

/-- A global obstruction for arbitrary partitions. The same statement
applies to every deletion retaining more than F(N) marks. -/
theorem partition_block {N w h : ℕ} {S : Finset ℕ}
    (hS : IsSidon (S : Set ℕ)) (hbig : F N < S.card)
    (L : Set ℕ)
    (hl : ∀ x ∈ S, x ∈ L → w < x + h ∧ x + h ≤ w + N)
    (hr : ∀ x ∈ S, x ∉ L → w < x ∧ x ≤ w + N) :
    Block S L h := by
  classical
  apply (block_iff hS).mpr
  rintro ⟨hi,ht⟩
  have hfit : S.image (move L h) ⊆ Finset.Icc (w + 1) (w + N) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_Icc.mpr
    dsimp [move]
    split
    · exact hl x hx ‹_›
    · exact hr x hx ‹_›
  have hbound := card_le_F_of_subset_shift hfit ht
  rw [Finset.card_image_of_injOn hi] at hbound
  exact (not_lt_of_ge hbound) hbig

/-- A directed edge from one summand of the lower sum to one of the
higher sum. The two pairs must have disjoint support, and every
mark used to witness the edge must belong to the survivors. -/
def Arc (S : Finset ℕ) (h x y : ℕ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∃ u ∈ S, ∃ v ∈ S,
    x ≠ y ∧ x ≠ v ∧ u ≠ y ∧ u ≠ v ∧
    (y + v = x + u + h ∨ y + v = x + u + 2*h)

private theorem arc_of_block {S : Finset ℕ} {L : Set ℕ} {h : ℕ} (hb : Block S L h) :
    ∃ x ∈ L, ∃ y ∉ L, Arc S h x y := by
  obtain ⟨x,hx,y,hy,hL,hR,u,hu,v,hv,he⟩ := hb
  have hn {x y : ℕ} (hx : x ∈ L) (hy : y ∉ L) : x ≠ y := fun e => hy (e ▸ hx)
  have direct {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hl : x ∈ L) (hr : y ∉ L)
      (hxy : y = x+h) : ∃ x ∈ L, ∃ y ∉ L, Arc S h x y := by
    have hne := hn hl hr
    exact ⟨x,hl,y,hr,hx,hy,x,hx,y,hy,hne,hne,hne,hne,Or.inr (by omega)⟩
  rcases he with ⟨hp,he⟩ | ⟨huL,hvR,he⟩
  · by_cases h1 : x = v
    · exact direct hu hy (hp.mpr (h1 ▸ hL)) hR (by omega)
    by_cases h2 : u = y
    · exact direct hx hv hL (fun e => hR (h2 ▸ hp.mpr e)) (by omega)
    by_cases h3 : u = v
    · exact direct hx hy hL hR (by omega)
    exact ⟨x,hL,y,hR,hx,hy,u,hu,v,hv,hn hL hR,h1,h2,h3,Or.inl he⟩
  · exact ⟨x,hL,y,hR,hx,hy,u,hu,v,hv,
      hn hL hR,hn hL hvR,hn huL hR,hn huL hvR,Or.inr he⟩

/-- Every binary assignment of displacements 0 and h is obstructed,
so the directed graph of near sum equalities joins the forced sides. -/
theorem directed_path {N k h w : ℕ} {S : Finset ℕ}
    (hS : IsSidon (S : Set ℕ)) (hbig : F N < S.card)
    (hb : S ⊆ Finset.Icc 1 (N+k)) (hkw : k ≤ w) (hwh : w ≤ h) :
    ∃ a ∈ S, ∃ b ∈ S, a ≤ w ∧ N+w < b+h ∧ Relation.ReflTransGen (Arc S h) a b := by
  let L : Set ℕ := {y | y ∈ S ∧
    ∃ a ∈ S, a ≤ w ∧ Relation.ReflTransGen (Arc S h) a y}
  by_contra! hn
  have hl : ∀ x ∈ S, x ∈ L → w < x + h ∧ x + h ≤ w + N := by
    intro x hx hL
    obtain ⟨_, a, ha, haw, hax⟩ := hL
    have := Finset.mem_Icc.mp (hb hx)
    exact ⟨by omega, by by_contra! hh; exact hn a ha x hx haw (by omega) hax⟩
  have hr : ∀ x ∈ S, x ∉ L → w < x ∧ x ≤ w + N := by
    intro x hx hL
    have := Finset.mem_Icc.mp (hb hx)
    refine ⟨?_, by omega⟩
    by_contra! hxw
    exact hL ⟨hx, x, hx, hxw, .refl⟩
  obtain ⟨x,hL,y,hR,harc⟩ := arc_of_block (partition_block hS hbig L hl hr)
  obtain ⟨_,a,ha,haw,hax⟩ := hL
  apply hR
  exact ⟨harc.2.1,a,ha,haw,hax.tail harc⟩

/-- Erasing any specified mark of a double jump still forces the path.
When h ≤ N the forced sides do not meet, so the path has positive length. -/
theorem bad_path {N k h w : ℕ} {R : Finset ℕ}
    (hs : IsSidon (R : Set ℕ)) (hb : R ⊆ Finset.Icc 1 (N+k))
    (hbad : F N + 2 ≤ R.card) (hkw : k ≤ w) (hwh : w ≤ h) (r : ℕ) :
    ∃ a ∈ R.erase r, ∃ b ∈ R.erase r,
      a ≤ w ∧ N+w < b+h ∧ Relation.ReflTransGen (Arc (R.erase r) h) a b := by
  have hsub := Finset.erase_subset r R
  have hc : F N < (R.erase r).card := by
    have : R.card - 1 ≤ (R.erase r).card := Finset.pred_card_le_card_erase
    omega
  exact directed_path (hs.mono hsub) hc (hsub.trans hb) hkw hwh

/-- If (c,c+g) is empty, shifting the left portion by any h in
[k,N+g-1] fits the survivors into N positions. Consequently all those
shifts must be blocked. -/
theorem gap_block {N k c g h : ℕ} {S : Finset ℕ}
    (hs : IsSidon (S : Set ℕ)) (hb : S ⊆ Finset.Icc 1 (N+k))
    (hbig : F N < S.card) (hcg : c+g ≤ N+k) (hg : k < g)
    (hgap : ∀ x ∈ S, x ≤ c ∨ c+g ≤ x) (hlo : k ≤ h) (hhi : h < N+g) :
    Block S (Set.Iic c) h := by
  apply partition_block (w := max k (c+h-N)) hs hbig
  · intro x hx hL
    have := Finset.mem_Icc.mp (hb hx)
    change x ≤ c at hL
    omega
  · intro x hx hR
    have := Finset.mem_Icc.mp (hb hx)
    have := hgap x hx
    change ¬x ≤ c at hR
    omega

/-- For shifts preserving or reversing the order of the two blocks,
a two-step collision is impossible. Every h in [k,g-1] or
[N+k,N+g-1] has a representation y−x+v−u with y−x crossing the cut
and v−u internal, after any single deletion. -/
theorem bad_gap {N k c g h : ℕ} {R : Finset ℕ}
    (hs : IsSidon (R : Set ℕ)) (hb : R ⊆ Finset.Icc 1 (N+k))
    (hbad : F N + 2 ≤ R.card) (hcg : c+g ≤ N+k) (hg : k < g)
    (hgap : ∀ x ∈ R, x ≤ c ∨ c+g ≤ x)
    (hh : (k ≤ h ∧ h < g) ∨ (N+k ≤ h ∧ h < N+g)) (r : ℕ) :
    ∃ x ∈ R.erase r, ∃ y ∈ R.erase r, ∃ u ∈ R.erase r, ∃ v ∈ R.erase r,
      x ≤ c ∧ c+g ≤ y ∧ (u ≤ c ↔ v ≤ c) ∧ y+v = x+u+h := by
  have hsub := Finset.erase_subset r R
  have hc : F N < (R.erase r).card := by
    have : R.card - 1 ≤ (R.erase r).card := Finset.pred_card_le_card_erase
    omega
  have hgap' (z) (hz : z ∈ R.erase r) := hgap z (hsub hz)
  obtain ⟨x,hx,y,hy,hL,hR,u,hu,v,hv,he⟩ :=
    gap_block (hs.mono hsub) (hsub.trans hb) hc hcg hg hgap' (h := h) (by omega) (by omega)
  simp only [Set.mem_Iic] at hL hR he
  have := hgap' y hy
  rcases he with h1 | ⟨huL,hvR,he⟩
  · exact ⟨x,hx,y,hy,u,hu,v,hv,hL,by omega,h1⟩
  · have := hgap' v hv
    have := Finset.mem_Icc.mp (hb (hsub hx))
    have := Finset.mem_Icc.mp (hb (hsub hy))
    have := Finset.mem_Icc.mp (hb (hsub hu))
    have := Finset.mem_Icc.mp (hb (hsub hv))
    omega

end Surgery

#print axioms Surgery.block_iff
#print axioms Surgery.partition_block
#print axioms Surgery.bad_path
#print axioms Surgery.bad_gap
