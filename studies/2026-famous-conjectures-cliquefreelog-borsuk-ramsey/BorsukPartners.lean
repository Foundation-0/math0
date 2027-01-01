import BorsukIncidence

/-! Finite obstruction for the support complex in the openai/math BorsukNine
problem. All hypotheses below concern finite sets of labels. -/

namespace BorsukIncidence

open Finset

private theorem sharp {ι : Type} {f : ι → ℕ} {s : Finset ι} {k : ℕ}
    (lower : ∀ i ∈ s, k ≤ f i) (upper : ∑ i ∈ s, f i ≤ s.card * k) :
    ∀ i ∈ s, f i = k := by
  intro i hi
  apply le_antisymm _ (lower i hi)
  by_contra! h
  have hlt : (∑ _j ∈ s, k) < ∑ j ∈ s, f j :=
    sum_lt_sum lower ⟨i, hi, h⟩
  simp only [sum_const, smul_eq_mul] at hlt
  omega

/-- On six labels, two extensions for each pair and exclusion of complementary
triples force equality for every pair. -/
theorem twofold_of_lower_bound {T : Finset Triangle}
    (three : ∀ t ∈ T, t.card = 3)
    (avoid : ∀ t ∈ T, tᶜ ∉ T)
    (pairs : ∀ i j : Label, i ≠ j → 2 ≤ (T.filter fun t => i ∈ t ∧ j ∈ t).card) :
    Twofold T := by
  have cap : T.card ≤ 10 := by
    have hd : Disjoint T (T.image compl) := by
      apply disjoint_left.mpr
      intro t ht ht'
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht'
      exact avoid u hu ht
    have sub : T ∪ T.image compl ⊆ (univ : Finset Label).powersetCard 3 := by
      intro t ht
      refine mem_powersetCard.mpr ⟨subset_univ t, ?_⟩
      rcases mem_union.mp ht with h | h
      · exact three t h
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
        simp [card_compl, three u hu, Label]
    have hc := card_le_card sub
    rw [card_union_of_disjoint hd, card_image_of_injective _ compl_injective,
      card_powersetCard, card_univ, Fintype.card_fin] at hc
    have : Nat.choose 6 3 = 20 := by decide
    omega
  let col := fun (i j : Label) => (T.filter fun t => i ∈ t ∧ j ∈ t).card
  let others := fun (i : Label) => (univ : Finset Label).erase i
  have num (i : Label) : (others i).card = 5 := by
    simp [others, card_erase_of_mem, Label]
  have lo (i : Label) (j : Label) (hj : j ∈ others i) : 2 ≤ col i j :=
    pairs i j (mem_erase.mp hj).1.symm
  have row (i : Label) : ∑ j ∈ others i, col i j = (through T i).card * 2 := by
    calc
      _ = ∑ j ∈ others i, ∑ t ∈ through T i, if j ∈ t then 1 else 0 := by
        apply sum_congr rfl
        intro j _
        rw [← card_filter, through, filter_filter]
      _ = _ := by
        rw [sum_comm, ← smul_eq_mul]
        apply sum_eq_card_nsmul
        intro t ht
        obtain ⟨htT, hit⟩ := mem_filter.mp ht
        have hi : others i ∩ t = t.erase i := by
          ext j
          simp [others]
        rw [← card_filter, filter_mem_eq_inter, hi, card_erase_of_mem hit, three t htT]
  have low (i : Label) (_ : i ∈ univ) : 5 ≤ (through T i).card := by
    have h : (∑ _j ∈ others i, (2 : ℕ)) ≤ ∑ j ∈ others i, col i j :=
      sum_le_sum (lo i)
    rw [sum_const, smul_eq_mul, num, row] at h
    omega
  have total : (∑ i : Label, (through T i).card) = T.card * 3 := by
    simp only [through, card_filter]
    rw [sum_comm, ← smul_eq_mul]
    apply sum_eq_card_nsmul
    intro t ht
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
    exact three t ht
  have deg (i : Label) : (through T i).card = 5 := by
    apply sharp (f := fun j => (through T j).card) low _ i (mem_univ _)
    rw [total, card_univ, Fintype.card_fin]
    omega
  refine ⟨three, ?_⟩
  intro i j hne
  apply sharp (lo i) _ j (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
  rw [row, deg, num]

abbrev TenLabel := Fin 10
abbrev Block := Finset TenLabel

/-- A triangular face through x and y in the complement of S. -/
def Outside (F : Finset Block) (S : Block) (x y : TenLabel) (t : Block) : Prop :=
  t.card = 3 ∧ t ⊆ Sᶜ ∧ x ∈ t ∧ y ∈ t ∧ ∃ U ∈ F, t ⊆ U

/-- Only lower bounds on incidences are needed. The final condition is the
common perpendicular obstruction for three witness lines. -/
structure SupportConditions (F : Finset Block) : Prop where
  exists_facet : F.Nonempty
  four : ∀ S ∈ F, S.card = 4
  extend : ∀ S ∈ F, ∀ t ⊆ S, t.card = 3 →
    ∃ x y : TenLabel, x ≠ y ∧ insert x t ∈ F ∧ insert y t ∈ F
  pairs : ∀ S ∈ F, ∀ x ∈ Sᶜ, ∀ y ∈ Sᶜ, x ≠ y →
    ∃ t u, t ≠ u ∧ Outside F S x y t ∧ Outside F S x y u
  miss : ∀ S ∈ F, ∀ U ∈ F, ∀ V ∈ F, S ∪ (U ∪ V) ≠ univ

variable {F : Finset Block} {S U : Block}

/-- Two disjoint facets would leave a pair of labels. Some third facet
contains this pair, giving a forbidden cover. -/
theorem SupportConditions.meet (h : SupportConditions F) (hs : S ∈ F) (hu : U ∈ F) :
    ∃ x ∈ S, x ∈ U := by
  by_contra! hmiss
  have hd : Disjoint S U := disjoint_left.mpr fun {x} hx => hmiss x hx
  have hc : (S ∪ U)ᶜ.card = 2 := by
    rw [card_compl, card_union_of_disjoint hd, h.four S hs, h.four U hu]
    decide
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp hc
  have ho : ∀ z ∈ ({x,y} : Block), z ∈ Sᶜ := by
    intro z hz
    rw [← he, compl_union] at hz
    exact (mem_inter.mp hz).1
  obtain ⟨t, _, _, ht, _⟩ := h.pairs S hs x (ho x (by simp)) y (ho y (by simp)) hxy
  obtain ⟨_, _, hxt, hyt, V, hv, hsub⟩ := ht
  apply h.miss S hs U hu V hv
  apply Subset.antisymm (subset_univ _)
  intro z _
  by_cases hz : z ∈ S ∪ U
  · rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ hz
    · exact mem_union_right _ (mem_union_left _ hz)
  · have hz' := mem_compl.mpr hz
    rw [he, mem_insert, mem_singleton] at hz'
    apply mem_union_right
    apply mem_union_right
    rcases hz' with rfl | rfl
    · exact hsub hxt
    · exact hsub hyt

private theorem enumerate_block {n : ℕ} (s : Block) (hc : s.card = n) :
    ∃ e : Fin n ↪ TenLabel, univ.map e = s := by
  refine ⟨(s.orderEmbOfFin hc).toEmbedding, ?_⟩
  rw [map_eq_image]
  exact s.image_orderEmbOfFin_univ hc

private theorem lift_subset (a : Label ↪ TenLabel) (ha : univ.map a = Sᶜ)
    {t : Block} (ht : t ⊆ Sᶜ) : ∃ b : Triangle, b.map a = t := by
  refine ⟨univ.filter fun k => a k ∈ t, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hk).2
  · intro hx
    have hx' := ht hx
    rw [← ha] at hx'
    obtain ⟨k, _, rfl⟩ := mem_map.mp hx'
    exact (mem_map' a).mpr (mem_filter.mpr ⟨mem_univ _, hx⟩)

/-- Pull the triangular faces back along an enumeration of six labels. -/
def pulled (F : Finset Block) (a : Label ↪ TenLabel) : Finset Triangle :=
  univ.filter fun t => t.card = 3 ∧ ∃ U ∈ F, t.map a ⊆ U

theorem mem_pulled {a : Label ↪ TenLabel} {t : Triangle} :
    t ∈ pulled F a ↔ t.card = 3 ∧ ∃ U ∈ F, t.map a ⊆ U := by
  simp only [pulled, mem_filter, mem_univ, true_and]

theorem SupportConditions.system (h : SupportConditions F) (hs : S ∈ F)
    (a : Label ↪ TenLabel) (ha : univ.map a = Sᶜ) : Twofold (pulled F a) := by
  apply twofold_of_lower_bound (fun _ ht => (mem_pulled.mp ht).1)
  · intro t ht ht'
    obtain ⟨_, U, hu, htU⟩ := mem_pulled.mp ht
    obtain ⟨_, V, hv, htV⟩ := mem_pulled.mp ht'
    apply h.miss S hs U hu V hv
    have hc : Sᶜ ⊆ U ∪ V := by
      rw [← ha, ← union_compl t, map_union]
      exact union_subset_union htU htV
    exact Subset.antisymm (subset_univ _) ((union_compl S) ▸
      (show S ∪ Sᶜ ⊆ S ∪ (U ∪ V) from union_subset_union (Subset.refl _) hc))
  · intro i j hne
    have ho (k : Label) : a k ∈ Sᶜ := by
      rw [← ha]
      exact (mem_map' a).mpr (mem_univ _)
    obtain ⟨t, u, htu, ht, hu⟩ :=
      h.pairs S hs (a i) (ho i) (a j) (ho j) (a.injective.ne hne)
    let D := (pulled F a).filter fun b => i ∈ b ∧ j ∈ b
    have liftOne (v : Block) (hv : Outside F S (a i) (a j) v) : ∃ b ∈ D, b.map a = v := by
      obtain ⟨b, rfl⟩ := lift_subset a ha hv.2.1
      obtain ⟨hc, _, hi, hj, hf⟩ := hv
      rw [card_map] at hc
      exact ⟨b, mem_filter.mpr ⟨mem_pulled.mpr ⟨hc, hf⟩,
        (mem_map' a).mp hi, (mem_map' a).mp hj⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := liftOne t ht
    obtain ⟨q, hq, rfl⟩ := liftOne u hu
    exact one_lt_card.mpr ⟨p, hp, q, hq, fun e => htu (congrArg (map a) e)⟩

/-- Every vertex of a facet has a replacement outside it. -/
theorem SupportConditions.replace_one (h : SupportConditions F) (hs : S ∈ F)
    (a : Label ↪ TenLabel) (ha : univ.map a = Sᶜ) (v : TenLabel) (hv : v ∈ S) :
    ∃ j : Label, insert (a j) (S.erase v) ∈ F := by
  have hc : (S.erase v).card = 3 := by rw [card_erase_of_mem hv, h.four S hs]
  obtain ⟨x, y, hxy, hx, hy⟩ := h.extend S hs (S.erase v) (erase_subset _ _) hc
  have other : ∃ z, z ≠ v ∧ insert z (S.erase v) ∈ F := by
    by_cases he : x = v
    · exact ⟨y, he ▸ hxy.symm, hy⟩
    · exact ⟨x, he, hx⟩
  obtain ⟨z, hne, hz⟩ := other
  have ho : z ∈ Sᶜ := by
    apply mem_compl.mpr
    intro hm
    rw [insert_eq_of_mem (mem_erase.mpr ⟨hne, hm⟩)] at hz
    have := h.four _ hz
    omega
  rw [← ha] at ho
  obtain ⟨j, _, rfl⟩ := mem_map.mp ho
  exact ⟨j, hz⟩

/-- For a triangle outside S, every extension uses a vertex of S.
The extending facet also meets the facet obtained by replacing this
vertex. The only possible intersection is the replacement label. -/
theorem SupportConditions.hit (h : SupportConditions F) (hs : S ∈ F)
    (a : Label ↪ TenLabel) (ha : univ.map a = Sᶜ)
    (b : Fin 4 ↪ TenLabel) (hb : univ.map b = S)
    (p : Fin 4 → Label) (hp : ∀ i, insert (a (p i)) (S.erase (b i)) ∈ F)
    (t : Triangle) (x : TenLabel) (hx : insert x (t.map a) ∈ F) :
    ∃ i, p i ∈ t ∧ b i = x := by
  have out : t.map a ⊆ Sᶜ := by
    rw [← ha]
    exact map_subset_map.mpr (subset_univ _)
  have only (z : TenLabel) (hz : z ∈ S) (hz' : z ∈ insert x (t.map a)) : z = x := by
    rcases mem_insert.mp hz' with he | hm
    · exact he
    · exact (mem_compl.mp (out hm) hz).elim
  obtain ⟨z, hz, hz'⟩ := h.meet hs hx
  have xs : x ∈ S := (only z hz hz') ▸ hz
  have xi := xs
  rw [← hb] at xi
  obtain ⟨i, _, hi⟩ := mem_map.mp xi
  refine ⟨i, ?_, hi⟩
  obtain ⟨y, hy, hy'⟩ := h.meet (hp i) hx
  rcases mem_insert.mp hy with rfl | hy
  · rcases mem_insert.mp hy' with he | hm
    · have ho : a (p i) ∈ Sᶜ := by
        rw [← ha]
        exact (mem_map' a).mpr (mem_univ _)
      exact (mem_compl.mp ho (he.symm ▸ xs)).elim
    · exact (mem_map' a).mp hm
  · obtain ⟨hne, hmem⟩ := mem_erase.mp hy
    exact (hne ((only y hmem hy').trans hi.symm)).elim

/-- No family of facets on ten labels satisfies the four-dimensional
extension and common perpendicular tests and the lower pair counts
from the three-dimensional restrictions. -/
theorem support_obstruction (F : Finset Block) : ¬ SupportConditions F := by
  intro h
  obtain ⟨S, hs⟩ := h.exists_facet
  have hc : Sᶜ.card = 6 := by
    rw [card_compl, h.four S hs]
    decide
  obtain ⟨a, ha⟩ := enumerate_block Sᶜ hc
  obtain ⟨b, hb⟩ := enumerate_block S (h.four S hs)
  have inside (i : Fin 4) : b i ∈ S := by
    rw [← hb]
    exact (mem_map' b).mpr (mem_univ _)
  choose p hp using fun i => h.replace_one hs a ha (b i) (inside i)
  apply (h.system hs a ha).obstruction p
  intro t ht
  obtain ⟨htc, U, hu, hsub⟩ := mem_pulled.mp ht
  obtain ⟨x, y, hxy, hx, hy⟩ :=
    h.extend U hu (t.map a) hsub (by rw [card_map, htc])
  obtain ⟨i, hi, hix⟩ := h.hit hs a ha b hb p hp t x hx
  obtain ⟨j, hj, hjy⟩ := h.hit hs a ha b hb p hp t y hy
  exact one_lt_card.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩,
    j, mem_filter.mpr ⟨mem_univ _, hj⟩,
    fun e => hxy (hix.symm.trans ((congrArg b e).trans hjy))⟩

abbrev Direction := EuclideanSpace ℝ (Fin 4)

/-- Three vectors in four-space have a common unit perpendicular, even
if the given vectors are dependent. -/
theorem common_perpendicular (v : Fin 3 → Direction) :
    ∃ w : Direction, ‖w‖ = 1 ∧ ∀ i, ∑ j, v i j * w j = 0 := by
  let L : Direction →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun i => innerₗ Direction (v i)
  have hk : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Direction, finrank_euclideanSpace]
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖w‖⁻¹ • w from rfl, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  refine ⟨u, hu, ?_⟩
  intro i
  have hwi : inner ℝ (v i) w = 0 := congrFun (LinearMap.mem_ker.mp hw) i
  have hui : inner ℝ (v i) u = 0 := by
    rw [show u = ‖w‖⁻¹ • w from rfl, inner_smul_right, hwi, mul_zero]
  simpa [PiLp.inner_apply, Real.inner_apply, mul_comm] using hui

/-- Every realized facet uses labels disjoint from those on its perpendicular
space. This proves the last field of SupportConditions. -/
theorem three_miss (f : Direction → Block)
    (nonempty : ∀ x, ‖x‖ = 1 → (f x).Nonempty)
    (separate : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 →
      (∑ i, x i * y i) = 0 → Disjoint (f x) (f y))
    (realize : ∀ S ∈ F, ∃ x, ‖x‖ = 1 ∧ S ⊆ f x) :
    ∀ S ∈ F, ∀ U ∈ F, ∀ V ∈ F, S ∪ (U ∪ V) ≠ univ := by
  intro S hs U hu V hv cover
  obtain ⟨x, hx, sx⟩ := realize S hs
  obtain ⟨y, hy, sy⟩ := realize U hu
  obtain ⟨z, hz, sz⟩ := realize V hv
  obtain ⟨w, hw, perp⟩ := common_perpendicular ![x,y,z]
  obtain ⟨i, hi⟩ := nonempty w hw
  have hmem : i ∈ S ∪ (U ∪ V) := by rw [cover]; exact mem_univ i
  rw [mem_union, mem_union] at hmem
  rcases hmem with h | h | h
  · exact disjoint_left.mp (separate x w hx hw (perp 0)) (sx h) hi
  · exact disjoint_left.mp (separate y w hy hw (perp 1)) (sy h) hi
  · exact disjoint_left.mp (separate z w hz hw (perp 2)) (sz h) hi

end BorsukIncidence
